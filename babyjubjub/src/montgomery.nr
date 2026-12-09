use super::{BabyJubJubPoint, field::cmux};

// Reference: https://github.com/iden3/circomlib/blob/master/circuits/montgomery.circom

pub(crate) struct MontgomeryPoint {
    pub(crate) u: Field,
    pub(crate) v: Field,
}
global MONT_A: Field = 168698;
global MONT_B: Field = 1;

impl BabyJubJubPoint {
    /*
               1 + y       1 + y
    [u, v] = [ -------  , ---------- ]
                1 - y      (1 - y)x
    */
    unconstrained fn to_montgomery_unconstrained(self) -> (Field, Field) {
        let u = (1 + self.y) / (1 - self.y);
        let v = u / self.x;
        (u, v)
    }

    // Precondition: Point does not have y == 1 or x == 0
    pub(crate) fn to_montgomery(self) -> MontgomeryPoint {
        // Safety: cast to unconstrained field
        let (u, v) = unsafe { self.to_montgomery_unconstrained() };

        assert(
            u * (1 - self.y) == 1 + self.y,
            "Montgomery u mapping constraint failed: u*(1-y) != 1+y",
        );
        assert(v * self.x == u, "Montgomery v mapping constraint failed: v*x != u");

        MontgomeryPoint { u, v }
    }
    /*
                u    u - 1
    [x, y] = [ ---, ------- ]
                v    u + 1
    */
    pub(crate) unconstrained fn from_montgomery_unconstrained(
        p: MontgomeryPoint,
    ) -> (Field, Field) {
        let x = p.u / p.v;
        let y = (p.u - 1) / (p.u + 1);
        (x, y)
    }

    // Precondition: Point does not have u == -1 or v == 0
    pub(crate) fn from_montgomery(p: MontgomeryPoint) -> Self {
        // Safety: cast to unconstrained field
        let (x, y) = unsafe { Self::from_montgomery_unconstrained(p) };

        assert(x * p.v == p.u, "From Montgomery x constraint failed: x*v != u");
        assert(y * (p.u + 1) == p.u - 1, "From Montgomery y constraint failed: y*(u+1) != (u-1)");

        BabyJubJubPoint { x, y }
    }
}

/// A point of order 8r outside the prime-order subgroup (EIP-2494 `Generator`, with 8T = B), in
/// Edwards and Montgomery coordinates. It offsets the ladder's accumulator.
global OFFSET_X: Field =
    995203441582195749578291179787384436505546430278305826713579947235728471134;
global OFFSET_Y: Field =
    5472060717959818805561601436314318772137091100104008585924551046643952123905;
global OFFSET_U: Field = 7;
global OFFSET_V: Field =
    4258727773875940690362607550498304598101071202821725296872974770776423442226;

/// `bits * p` (little-endian bits) for `p` in the prime-order subgroup.
///
/// Asserts that `p` is on the curve and in the prime-order subgroup. The ladder's hints are only
/// unique for such points: for others the accumulator can meet the doubled point, the add slope
/// becomes unconstrained and the prover picks the result. The check costs about 25 constraints,
/// so the `BabyJubJubPointInSubgroup` type is not trusted here.
///
/// Signed-digit double-and-add in Montgomery form. With `k = sum b_i 2^i` and `e_i = 2 b_i - 1`,
/// `k = (b_0 - 1) + sum_{i>=1} e_i 2^(i-1) + 2^(N-1)`, so every step adds `+-2^(i-1) p` and no
/// step needs a select. The accumulator starts at `T + (b_0 - 1) p` for the offset T and stays in
/// the coset T + <p>, while the doubled points stay in <p>: the two inputs of an addition never
/// share a u coordinate and every slope is unique. Doublings never see order-2 points. T has order
/// 8r, so the coset holds no order-2 point and the final `acc.v` is nonzero; `d` is a non-square,
/// so `acc.u != -1`. All slopes come from one unconstrained call, not predicated on any bit.
pub(crate) fn mul_in_subgroup<let N: u32>(p: BabyJubJubPoint, bits: [bool; N]) -> BabyJubJubPoint {
    std::static_assert(N >= 2, "mul_in_subgroup needs at least two bits");
    // The identity has no Montgomery image: run the ladder on the generator and select after.
    let is_identity = p.is_identity();
    let base = BabyJubJubPoint {
        x: cmux(is_identity, super::BABYJUBJUB_GENERATOR_X, p.x),
        y: cmux(is_identity, super::BABYJUBJUB_GENERATOR_Y, p.y),
    };
    assert(base.is_on_curve(), "Point is not on the BabyJubJub curve");
    assert(base.check_sub_group(), "Point is not in the correct subgroup");

    // Safety: each hint is checked below by the equation that defines it.
    let (u0, v0, add_slopes, dbl_slopes, final_slope, x, y) =
        unsafe { ladder_hints(base.x, base.y, bits) };
    assert(u0 * (1 - base.y) == 1 + base.y, "Montgomery u mapping constraint failed");
    assert(v0 * base.x == u0, "Montgomery v mapping constraint failed");

    // acc = T - p if b_0 == 0, else T.
    let t = MontgomeryPoint { u: OFFSET_U, v: OFFSET_V };
    let t_minus_p = add_checked(t, MontgomeryPoint { u: u0, v: -v0 }, add_slopes[0]);
    let mut acc = MontgomeryPoint {
        u: witness(cmux(bits[0], OFFSET_U, t_minus_p.u)),
        v: witness(cmux(bits[0], OFFSET_V, t_minus_p.v)),
    };
    let mut d = MontgomeryPoint { u: u0, v: v0 };
    for i in 1..N {
        // acc += e_i * d with d = 2^(i-1) p.
        let signed_v = witness((2 * (bits[i] as Field) - 1) * d.v);
        acc = add_checked(acc, MontgomeryPoint { u: d.u, v: signed_v }, add_slopes[i]);
        d = double_checked(d, dbl_slopes[i - 1]);
    }
    // acc += 2^(N-1) p.
    acc = add_checked(acc, d, final_slope);

    assert(x * acc.v == acc.u, "From Montgomery x constraint failed: x*v != u");
    assert(y * (acc.u + 1) == acc.u - 1, "From Montgomery y constraint failed: y*(u+1) != (u-1)");
    let result = BabyJubJubPoint { x, y }.subtract(BabyJubJubPoint { x: OFFSET_X, y: OFFSET_Y });
    BabyJubJubPoint { x: cmux(is_identity, 0, result.x), y: cmux(is_identity, 1, result.y) }
}

/// Forces `x` into its own witness, so that later products of it cost one constraint each.
fn witness(x: Field) -> Field {
    std::as_witness(x);
    x
}

/// `p + q` with the slope `l` checked; 3 constraints. Precondition: `p.u != q.u`.
fn add_checked(p: MontgomeryPoint, q: MontgomeryPoint, l: Field) -> MontgomeryPoint {
    assert(l * witness(q.u - p.u) == q.v - p.v, "Montgomery add slope constraint failed");
    let u = witness(MONT_B * l * l - MONT_A - p.u - q.u);
    let v = witness(l * witness(p.u - u) - p.v);
    MontgomeryPoint { u, v }
}

/// `2p` with the slope `l` checked; 4 constraints. Precondition: `p.v != 0`.
fn double_checked(p: MontgomeryPoint, l: Field) -> MontgomeryPoint {
    let uu = witness(p.u * p.u);
    assert(
        l * 2 * MONT_B * p.v == 3 * uu + 2 * MONT_A * p.u + 1,
        "Montgomery double slope constraint failed",
    );
    let u = witness(MONT_B * l * l - MONT_A - 2 * p.u);
    let v = witness(l * witness(p.u - u) - p.v);
    MontgomeryPoint { u, v }
}

unconstrained fn add_slope(p: MontgomeryPoint, q: MontgomeryPoint) -> Field {
    (q.v - p.v) / (q.u - p.u)
}

unconstrained fn add_unchecked(
    p: MontgomeryPoint,
    q: MontgomeryPoint,
    l: Field,
) -> MontgomeryPoint {
    let u = MONT_B * l * l - MONT_A - p.u - q.u;
    MontgomeryPoint { u, v: l * (p.u - u) - p.v }
}

/// Branch-free on `bits`: the sign of each addend is arithmetic, so the hint's control flow does
/// not depend on the (possibly secret) scalar. Field inversions still take variable time in the
/// ACVM. `add_slopes[0]` is the slope of `T - p`, `add_slopes[i]` that of digit i, `dbl_slopes[i]`
/// that of `2^i p`, and `final_slope` that of the final `+ 2^(N-1) p`.
unconstrained fn ladder_hints<let N: u32>(
    px: Field,
    py: Field,
    bits: [bool; N],
) -> (Field, Field, [Field; N], [Field; N - 1], Field, Field, Field) {
    let u0 = (1 + py) / (1 - py);
    let v0 = u0 / px;
    let mut add_slopes = [0; N];
    let mut dbl_slopes = [0; N - 1];

    let t = MontgomeryPoint { u: OFFSET_U, v: OFFSET_V };
    let neg_p = MontgomeryPoint { u: u0, v: -v0 };
    add_slopes[0] = add_slope(t, neg_p);
    let t_minus_p = add_unchecked(t, neg_p, add_slopes[0]);
    let mut acc = MontgomeryPoint {
        u: cmux(bits[0], OFFSET_U, t_minus_p.u),
        v: cmux(bits[0], OFFSET_V, t_minus_p.v),
    };
    let mut d = MontgomeryPoint { u: u0, v: v0 };
    for i in 1..N {
        let q = MontgomeryPoint { u: d.u, v: (2 * (bits[i] as Field) - 1) * d.v };
        add_slopes[i] = add_slope(acc, q);
        acc = add_unchecked(acc, q, add_slopes[i]);
        let ld = (3 * d.u * d.u + 2 * MONT_A * d.u + 1) / (2 * MONT_B * d.v);
        dbl_slopes[i - 1] = ld;
        let u = MONT_B * ld * ld - MONT_A - 2 * d.u;
        d = MontgomeryPoint { u, v: ld * (d.u - u) - d.v };
    }
    let final_slope = add_slope(acc, d);
    acc = add_unchecked(acc, d, final_slope);
    (u0, v0, add_slopes, dbl_slopes, final_slope, acc.u / acc.v, (acc.u - 1) / (acc.u + 1))
}

impl MontgomeryPoint {
    unconstrained fn add_lambda_unconstrained(self, q: MontgomeryPoint) -> Field {
        (q.v - self.v) / (q.u - self.u)
    }

    // precondition: if the points are the same, use double() because it throws divide by zero error with add
    pub(crate) fn add(self, q: MontgomeryPoint) -> MontgomeryPoint {
        // Safety: cast to unconstrained field
        let lambda = unsafe { Self::add_lambda_unconstrained(self, q) };
        assert(lambda * (q.u - self.u) == q.v - self.v, "Montgomery add slope constraint failed");
        let u3 = MONT_B * lambda * lambda - MONT_A - self.u - q.u;
        let v3 = lambda * (self.u - u3) - self.v;
        MontgomeryPoint { u: u3, v: v3 }
    }
    unconstrained fn double_lambda_unconstrained(self) -> Field {
        let u = self.u;
        let v = self.v;
        let num = 3 * u * u + 2 * MONT_A * u + 1;
        let den = 2 * v;
        num / den
    }

    // precondition: point must not have v == 0
    pub(crate) fn double(self) -> MontgomeryPoint {
        // Safety: cast to unconstrained field
        // lambda = (3*u^2 + 2*A*u + 1) / (2*v)
        let lamda = unsafe { Self::double_lambda_unconstrained(self) };
        let num = 3 * self.u * self.u + 2 * MONT_A * self.u + 1;
        let den = 2 * self.v;
        assert(lamda * den == num, "Montgomery double slope constraint failed");

        let u3 = MONT_B * lamda * lamda - MONT_A - 2 * self.u;
        let v3 = lamda * (self.u - u3) - self.v;

        MontgomeryPoint { u: u3, v: v3 }
    }
}

#[test]
fn test_edwards_to_montgomery_and_back() {
    let g = BabyJubJubPoint::generator();
    let mg = g.to_montgomery();
    let result = BabyJubJubPoint::from_montgomery(mg);

    assert_eq(result.x, g.x, "x is not equal");
    assert_eq(result.y, g.y, "y is not equal");
}

#[test]
fn test_montgomery_double() {
    let g = BabyJubJubPoint::generator();
    let g2_edwards = g.add(g);
    let mg = g.to_montgomery();
    let mg2 = mg.double();
    let g2_from_montgomery = BabyJubJubPoint::from_montgomery(mg2);

    assert_eq(g2_from_montgomery.x, g2_edwards.x, "x is not equal");
    assert_eq(g2_from_montgomery.y, g2_edwards.y, "y is not equal");
}

#[test]
fn test_montgomery_add() {
    // Generator point
    let g = BabyJubJubPoint::generator();
    // g2 = g + g
    let g2_edwards = g.add(g);

    // g3 = g + g2
    let g3_edwards = g.add(g2_edwards);

    let mg = g.to_montgomery();
    let mg2 = g2_edwards.to_montgomery();
    let mg3 = mg.add(mg2);
    let g3_from_montgomery = BabyJubJubPoint::from_montgomery(mg3);

    assert_eq(g3_from_montgomery.x, g3_edwards.x, "x is not equal");
    assert_eq(g3_from_montgomery.y, g3_edwards.y, "y is not equal");
}

#[test]
fn test_ladder_offset_constants() {
    let t = BabyJubJubPoint::new(OFFSET_X, OFFSET_Y);
    let mt = t.to_montgomery();
    assert_eq(mt.u, OFFSET_U);
    assert_eq(mt.v, OFFSET_V);
    // 4T is outside the subgroup and 8T is the generator, so T has order 8r.
    assert(!t.double().double().check_sub_group());
    assert(t.double().double().double().equals(BabyJubJubPoint::generator()));
}

#[test]
fn test_mul_in_subgroup_two_bits() {
    let g = BabyJubJubPoint::generator();
    let o = BabyJubJubPoint::identity();
    for k in 0..4 {
        let bits = [(k & 1) == 1, (k & 2) == 2];
        assert(mul_in_subgroup(g, bits).equals(g.scalar_mul_bits(bits)));
        assert(mul_in_subgroup(o, bits).equals(o));
    }
}
