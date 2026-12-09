// Helpers for the BN254 scalar field Fq (the BabyJubJub base field), shared by the
// hash-to-curve and Tate subgroup check hints, plus an arithmetic conditional mux (`cmux`).

/// Returns `if_true` if `cond`, else `if_false`, computed as `if_false + cond * (if_true - if_false)`.
/// Unlike `if cond { .. } else { .. }`, this never predicates a call on `cond`, so an unconstrained
/// call in the branches cannot be skipped by the ACVM (cache side channel on secret conditions).
pub(crate) fn cmux(cond: bool, if_true: Field, if_false: Field) -> Field {
    if_false + (cond as Field) * (if_true - if_false)
}

// p - 1 = MODULUS_M1_HI * 2^128 + MODULUS_M1_LO for the Noir field modulus p.
global MODULUS_M1_LO: Field = 53438638232309528389504892708671455232;
global MODULUS_M1_HI: Field = 64323764613183177041862057485226039389;
global TWO_POW_128: Field = 0x100000000000000000000000000000000;

unconstrained fn le_bits_hint(x: Field) -> ([bool; 254], bool) {
    let bits: [bool; 254] = x.to_le_bits();
    let mut lo = 0;
    let mut pow = 1;
    for i in 0..128 {
        lo += (bits[i] as Field) * pow;
        pow *= 2;
    }
    (bits, (lo as u128) > (MODULUS_M1_LO as u128))
}

/// The canonical 254 little-endian bits of `x`, like `x.to_le_bits()` but cheaper: the bits are
/// checked against p - 1 with two 128-bit range checks instead of a bit-by-bit comparison.
pub(crate) fn to_le_bits_254(x: Field) -> [bool; 254] {
    // Safety: the bits recompose to x below and their limbs are checked to be at most p - 1.
    let (bits, borrow) = unsafe { le_bits_hint(x) };
    assert_canonical_le_bits_254(x, bits, borrow);
    bits
}

fn assert_canonical_le_bits_254(x: Field, bits: [bool; 254], borrow: bool) {
    std::static_assert(
        MODULUS_M1_HI * TWO_POW_128 + MODULUS_M1_LO == -1,
        "Modulus limbs do not recompose to p - 1",
    );
    let mut lo = 0;
    let mut hi = 0;
    let mut pow = 1;
    for i in 0..128 {
        lo += (bits[i] as Field) * pow;
        pow *= 2;
    }
    pow = 1;
    for i in 128..254 {
        hi += (bits[i] as Field) * pow;
        pow *= 2;
    }
    assert(lo + hi * TWO_POW_128 == x, "Bit decomposition does not recompose");
    // hi:lo <= p - 1, with `borrow` from the low limb. A difference that wraps lands above
    // p - 2^128 and fails the range check.
    (MODULUS_M1_LO - lo + (borrow as Field) * TWO_POW_128).assert_max_bit_size::<128>();
    (MODULUS_M1_HI - hi - (borrow as Field)).assert_max_bit_size::<128>();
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
    let xs = [
        0,
        1,
        -1,
        -2,
        MODULUS_M1_LO,
        MODULUS_M1_LO + 1,
        MODULUS_M1_HI * TWO_POW_128,
        MODULUS_M1_HI * TWO_POW_128 - 1,
        TWO_POW_128 - 1,
        (MODULUS_M1_HI - 1) * TWO_POW_128 + MODULUS_M1_LO + 1,
        12345678901234567890123456789012345678901234567890,
    ];
    for x in xs {
        let expected: [bool; 254] = x.to_le_bits();
        assert_eq(to_le_bits_254(x), expected);
    }
}

// Bits of `p + v` for a small v: the non-canonical decomposition of v.
unconstrained fn non_canonical_bits(v: Field) -> [bool; 254] {
    let mut bits: [bool; 254] = (-1).to_le_bits();
    let mut carry = true;
    let v_bits: [bool; 8] = v.to_le_bits();
    for i in 0..254 {
        let a = bits[i];
        let b = if i < 8 { v_bits[i] } else { false };
        bits[i] = a ^ b ^ carry;
        carry = (a & b) | (carry & (a ^ b));
    }
    bits
}

#[test(should_fail)]
fn test_canonical_rejects_p_with_borrow() {
    // Safety: test only.
    let bits = unsafe { non_canonical_bits(0) };
    assert_canonical_le_bits_254(0, bits, true);
}

#[test(should_fail)]
fn test_canonical_rejects_p_without_borrow() {
    // Safety: test only.
    let bits = unsafe { non_canonical_bits(0) };
    assert_canonical_le_bits_254(0, bits, false);
}

#[test(should_fail)]
fn test_canonical_rejects_p_plus_one() {
    // Safety: test only.
    let bits = unsafe { non_canonical_bits(1) };
    assert_canonical_le_bits_254(1, bits, true);
}

#[test(should_fail)]
fn test_canonical_rejects_wrong_borrow_at_lo_limit() {
    let x = MODULUS_M1_LO;
    let bits: [bool; 254] = x.to_le_bits();
    assert_canonical_le_bits_254(x, bits, true);
}

#[test(should_fail)]
fn test_canonical_rejects_wrong_borrow_above_lo_limit() {
    let x = MODULUS_M1_LO + 1;
    let bits: [bool; 254] = x.to_le_bits();
    assert_canonical_le_bits_254(x, bits, false);
}
