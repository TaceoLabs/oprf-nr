// Helpers for the BN254 scalar field Fq (the BabyJubJub base field), shared by the
// hash-to-curve and Tate subgroup check hints, plus an arithmetic conditional mux (`cmux`).

/// Returns `if_true` if `cond`, else `if_false`, computed as `if_false + cond * (if_true - if_false)`.
/// Unlike `if cond { .. } else { .. }`, this never predicates a call on `cond`, so an unconstrained
/// call in the branches cannot be skipped by the ACVM (cache side channel on secret conditions).
pub(crate) fn cmux(cond: bool, if_true: Field, if_false: Field) -> Field {
    if_false + (cond as Field) * (if_true - if_false)
}

/// The canonical 254 little-endian bits of `x`, like `x.to_le_bits()` but cheaper.
///
/// `Field::to_le_bits` compares all 254 bits against the modulus bit by bit. Here
/// `bn254::decompose` returns the two 128-bit limbs of `x` and checks hi:lo < p with range checks,
/// and the limbs are then decomposed separately. Below 254 bits `to_le_bits` only constrains
/// booleanity and recomposition, and a limb cannot wrap around the modulus.
pub(crate) fn to_le_bits_254(x: Field) -> [bool; 254] {
    let (lo, hi) = std::field::bn254::decompose(x);
    let lo_bits: [bool; 128] = lo.to_le_bits();
    // hi < 2^126 because p < 2^254.
    let hi_bits: [bool; 126] = hi.to_le_bits();
    let mut bits = [false; 254];
    for i in 0..128 {
        bits[i] = lo_bits[i];
    }
    for i in 0..126 {
        bits[128 + i] = hi_bits[i];
    }
    bits
}

/// 5 is the smallest quadratic non-residue in Fq.
pub(crate) global NON_RESIDUE: Field = 5;
// Q - 1 = 2^TWO_ADICITY * T_ODD with T_ODD odd.
global TWO_ADICITY: u32 = 28;
// (T_ODD - 1) / 2
global T_ODD_MINUS_ONE_HALF: Field =
    40770029410420498293352137776570907027550720424234931066070132305055;
// NON_RESIDUE^T_ODD, a primitive 2^TWO_ADICITY-th root of unity.
global ROOT_OF_UNITY: Field =
    19103219067921713944291392827692070036145651957329286315305642004821462161904;

pub(crate) unconstrained fn pow(base: Field, exponent: Field) -> Field {
    let bits: [bool; 254] = exponent.to_le_bits();
    let mut result = 1;
    for i in 0..254 {
        result *= result;
        if bits[254 - 1 - i] {
            result *= base;
        }
    }
    result
}

/// Legendre symbol of x as a field element in {-1, 0, 1}.
pub(crate) unconstrained fn legendre(x: Field) -> Field {
    pow(x, (0 - 1) / 2)
}

/// Tonelli-Shanks square root (constant-shape variant of RFC 9380, appendix I.4). Returns a square
/// root of x if x is a square (0 for x == 0); for a non-square the result is not a square root, so
/// callers must constrain or otherwise validate it.
pub(crate) unconstrained fn sqrt(x: Field) -> Field {
    let mut z = pow(x, T_ODD_MINUS_ONE_HALF);
    let mut t = z * z * x;
    z *= x;
    let mut b = t;
    let mut c = ROOT_OF_UNITY;

    for i in 0..(TWO_ADICITY - 1) {
        for _j in 1..(TWO_ADICITY - i - 1) {
            b *= b;
        }

        let done = b == 1;
        z *= cmux(done, 1, c);

        c *= c;

        t *= cmux(done, 1, c);

        b = t;
    }

    z
}

#[test]
fn test_pow() {
    // Safety: test only.
    let (p, c) = unsafe { (pow(3, 5), pow(NON_RESIDUE, 2 * T_ODD_MINUS_ONE_HALF + 1)) };
    assert_eq(p, 243);
    assert_eq(c, ROOT_OF_UNITY);
}

#[test]
fn test_sqrt() {
    let x = 123456789;
    // Safety: test only.
    let (s, zero) = unsafe { (sqrt(x * x), sqrt(0)) };
    assert((s == x) | (s == -x));
    assert_eq(zero, 0);
}

#[test]
fn test_legendre() {
    // Safety: test only.
    let (zero, square, non_square) = unsafe { (legendre(0), legendre(4), legendre(NON_RESIDUE)) };
    assert_eq(zero, 0);
    assert_eq(square, 1);
    assert_eq(non_square, -1);
}

#[test]
fn test_to_le_bits_254_matches_to_le_bits() {
    // p = P_HI * 2^128 + P_LO
    let p_lo = 53438638232309528389504892708671455233;
    let p_hi = 64323764613183177041862057485226039389;
    let two_pow_128 = 0x100000000000000000000000000000000;
    let xs = [
        0,
        1,
        -1,
        -2,
        p_lo - 1,
        p_lo,
        two_pow_128 - 1,
        two_pow_128,
        p_hi * two_pow_128 - 1,
        p_hi * two_pow_128,
        (p_hi - 1) * two_pow_128 + p_lo,
        12345678901234567890123456789012345678901234567890,
    ];
    for x in xs {
        let expected: [bool; 254] = x.to_le_bits();
        assert_eq(to_le_bits_254(x), expected);
    }
}

#[test]
fn test_to_le_bits_254_fuzz(x: Field) {
    let expected: [bool; 254] = x.to_le_bits();
    assert_eq(to_le_bits_254(x), expected);
}
