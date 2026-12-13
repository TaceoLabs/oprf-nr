//! BabyJubJub curve implementation for Noir.
//! Based on EIP-2494 and the Circom implementation.
//! Curve equation: a*x^2 + y^2 = 1 + d*x^2*y^2, where a = 168700 and d = 168696.
//!
//! # Safety hazard: do not take the structs of this library as circuit inputs
//!
//! Noir fills a struct parameter of `main` directly from the witness. Noir does not run a
//! constructor, so no check runs. The same applies to a struct that an unconstrained function
//! returns, and to a struct that `std::mem::zeroed()` creates.
//!
//! A struct that skips its constructor does not have the property that its type promises:
//!
//! - A `BabyJubJubPoint` is two arbitrary field elements. The point need not be on the curve.
//! - A `BabyJubJubPointInSubgroup` is two arbitrary field elements. The point need not be on the
//!   curve or in the prime-order subgroup.
//! - A `BabyJubJubScalarFieldElement` is an arbitrary field element. The value need not be below
//!   the subgroup order.
//!
//! The functions of this library rely on these properties, and most functions do not check them
//! again. For a point that is off the curve, the results are meaningless, and `check_sub_group`
//! can accept the point. For a point that is outside the subgroup, the scalar multiplication of
//! `BabyJubJubPointInSubgroup` can be unsound. The prover can then choose the result.
//!
//! Take `Field` values as inputs and call the constructors in the circuit:
//!
//! ```
//! fn main(x: pub Field, y: pub Field, k: Field) {
//! 	let p = BabyJubJubPoint::new(x, y); // on the curve
//! 	let q = BabyJubJubPointInSubgroup::new(x, y); // on the curve and in the subgroup
//! 	let s = BabyJubJubScalarFieldElement::new(k); // below the subgroup order
//! }
//! ```
//!
//! This rule also applies to public inputs.
//!
//! You can also call the checks yourself on a `BabyJubJubPoint` or a `BabyJubJubPointInSubgroup`.
//! Assert `is_on_curve` first. Then assert `check_sub_group` if you need a point in the subgroup,
//! because `check_sub_group` is only meaningful for a point on the curve.
//! `BabyJubJubScalarFieldElement` has no check method of its own.
//!
//! Prefer the constructors. `BabyJubJubPointInSubgroup::new` runs both point checks in the correct
//! order, and you cannot forget one.

use escalar_mul_fix::generator_mul_fix;
use std::field::bn254;

mod tests;
pub mod hash_to_curve;
pub(crate) mod montgomery;
mod field;
mod tate;
pub(crate) mod window_table;
pub(crate) mod escalar_mul_fix;

// BabyJubJub curve constants
global BABYJUBJUB_A: Field = 168700;
global BABYJUBJUB_D: Field = 168696;

// Identity point (0, 1)
global BABYJUBJUB_IDENTITY_X: Field = 0;
global BABYJUBJUB_IDENTITY_Y: Field = 1;

global BABYJUBJUB_GENERATOR_X: Field =
    5299619240641551281634865583518297030282874472190772894086521144482721001553;
global BABYJUBJUB_GENERATOR_Y: Field =
    16950150798460657717958625567821834550301663161624707787222815936182638968203;

// Scalar field order (Fr) - prime order of BabyJubJub's scalar field
global BABYJUBJUB_Fr: Field =
    2736030358979909402780800718157159386076813972158567259200215660948447373041;

/// A point on the BabyJubJub curve.
///
/// `new` checks that the point is on the curve. The methods rely on this check, and most methods do
/// not repeat it. For an off-curve point the results carry no guarantees.
/// Do not take this struct as an input to `main`. See the safety hazard section at the top of this file.
///
/// The type does not guarantee that the point is in the prime-order subgroup. For operations that
/// need subgroup membership, use `BabyJubJubPointInSubgroup`.
pub struct BabyJubJubPoint {
    x: Field,
    y: Field,
}

impl BabyJubJubPoint {
    /// Creates a new BabyJubJub point, checking that it lies on the curve.
    pub fn new(x: Field, y: Field) -> Self {
        let point = BabyJubJubPoint { x, y };
        assert(point.is_on_curve(), "Point is not on the BabyJubJub curve");
        point
    }

    /// Creates a new BabyJubJub point from coordinates without checking if it's on the curve.
    ///
    /// Precondition: The caller must ensure that the provided coordinates satisfy the curve equation.
    pub(crate) fn new_unchecked(x: Field, y: Field) -> Self {
        BabyJubJubPoint { x, y }
    }

    /// Creates the identity point
    pub fn identity() -> Self {
        BabyJubJubPoint { x: BABYJUBJUB_IDENTITY_X, y: BABYJUBJUB_IDENTITY_Y }
    }

    /// Creates the generator point
    pub fn generator() -> Self {
        BabyJubJubPoint { x: BABYJUBJUB_GENERATOR_X, y: BABYJUBJUB_GENERATOR_Y }
    }

    /// Returns the x-coordinate of the point
    pub fn x(self) -> Field {
        self.x
    }

    /// Returns the y-coordinate of the point
    pub fn y(self) -> Field {
        self.y
    }

    /// Checks if the point is on the BabyJubJub curve
    ///
    /// Curve equation: a*x^2 + y^2 = 1 + d*x^2*y^2
    /// The `new` constructor runs this check.
    pub fn is_on_curve(self) -> bool {
        let lhs = BABYJUBJUB_A * self.x * self.x + self.y * self.y;
        let rhs = 1 + BABYJUBJUB_D * self.x * self.x * self.y * self.y;
        lhs == rhs
    }

    /// Checks if the point is the identity element
    pub fn is_identity(self) -> bool {
        let x_eq = self.x == BABYJUBJUB_IDENTITY_X;
        let y_eq = self.y == BABYJUBJUB_IDENTITY_Y;
        x_eq & y_eq
    }

    /// Checks if the point is not the identity element
    pub fn is_not_identity(self) -> bool {
        !self.is_identity()
    }

    /// Multiplies the point by the cofactor (8 for BabyJubJub over BN254)
    /// This ensures the resulting point is in the prime-order subgroup.
    pub fn multiply_by_cofactor(self) -> BabyJubJubPointInSubgroup {
        BabyJubJubPointInSubgroup { point: self.double().double().double() }
    }

    /// Checks two points for equality
    pub fn equals(self, other: BabyJubJubPoint) -> bool {
        (self.x == other.x) & (self.y == other.y)
    }

    unconstrained fn add_unconstrained(self, other: BabyJubJubPoint) -> (Field, Field) {
        let beta = self.x * other.y;
        let gamma = self.y * other.x;
        let delta = (-BABYJUBJUB_A * self.x + self.y) * (other.x + other.y);
        let tau = beta * gamma;

        let denominator1 = 1 + BABYJUBJUB_D * tau;
        let denominator2 = 1 - BABYJUBJUB_D * tau;

        let x = (beta + gamma) / denominator1;
        let y = (delta + BABYJUBJUB_A * beta - gamma) / denominator2;
        (x, y)
    }

    /// Point addition on BabyJubJub (twisted Edwards).
    /// Precondition: both points must lie on the BabyJubJub curve.
    pub fn add(self, other: BabyJubJubPoint) -> Self {
        let beta = self.x * other.y;
        let gamma = self.y * other.x;
        let delta = (-BABYJUBJUB_A * self.x + self.y) * (other.x + other.y);
        let tau = beta * gamma;

        let den_x = 1 + BABYJUBJUB_D * tau;
        let den_y = 1 - BABYJUBJUB_D * tau;

        // Safety: Points lie on the BabyJubJub curve and its TE addition formula is complete.
        let (x, y) = unsafe { Self::add_unconstrained(self, other) };
        assert(
            y * den_y == delta + BABYJUBJUB_A * beta - gamma,
            "Edwards add y-coordinate constraint failed",
        );
        assert(x * den_x == beta + gamma, "Edwards add x-coordinate constraint failed");

        BabyJubJubPoint { x, y }
    }

    /// Point negation
    pub fn negate(self) -> Self {
        BabyJubJubPoint { x: -self.x, y: self.y }
    }

    /// Point subtraction: self - other = self + (-other)
    pub fn subtract(self, other: BabyJubJubPoint) -> Self {
        self.add(other.negate())
    }

    /// Point doubling
    /// Precondition: the point must lie on the BabyJubJub curve.
    pub fn double(self) -> Self {
        self.add(self)
    }

    pub fn scalar_mul(self, scalar: BabyJubJubScalarFieldElement) -> Self {
        // Decompose scalar into 251 bits (BabyJubJub scalar field size)
        let bits: [bool; 251] = scalar.to_le_bits();
        self.scalar_mul_bits(bits)
    }

    /// Scalar multiplication with bit array (little-endian)
    ///
    /// This is equivalent to ec library's bit_mul but with explicit bit input.
    /// Useful when you already have the scalar decomposed to bits.
    ///
    /// # Arguments
    /// * `bits` - Scalar in bit representation (little-endian)
    ///
    /// For Variable-base: use double-and-add (N doubles, N adds).
    /// Window-w needs a per-point table (2^w) and a select each window
    /// so windowing is reserved for fixed-base (generator) where the table is precomputed.
    ///
    /// The add is computed unconditionally and selected arithmetically, so no
    /// unconstrained call is predicated on a scalar bit. A predicated call makes
    /// the ACVM skip the Brillig VM when the bit is 0, which enables cache side
    /// channel attacks during witness generation.
    pub fn scalar_mul_bits<let N: u32>(self, bits: [bool; N]) -> Self {
        assert(self.is_on_curve(), "Point must be on curve");

        let mut result = BabyJubJubPoint::identity();

        for i in 0..N {
            result = result.double();

            let added = result.add(self);
            let b = bits[N - 1 - i];
            result = BabyJubJubPoint {
                x: field::cmux(b, added.x, result.x),
                y: field::cmux(b, added.y, result.y),
            };
        }

        result
    }
    /// Base field scalar multiplication
    pub fn scalar_mul_base_field(self, scalar_fq: Field) -> Self {
        let bits = field::to_le_bits_254(scalar_fq);
        self.scalar_mul_bits(bits)
    }

    /// Returns whether the point is in the prime-order subgroup.
    ///
    /// Uses the reduced 8-Tate pairing check (see `tate.nr`).
    ///
    /// # Precondition
    /// The point must be on the curve. This method does not check that, and the result is
    /// meaningless for an off-curve point. Off-curve points with `y == 1` pass. A point built with
    /// `BabyJubJubPoint::new` is on the curve. A struct input gives no such guarantee. See the
    /// safety hazard section at the top of this file. `BabyJubJubPointInSubgroup::new` checks both
    /// properties. `from_point` relies on the type of its argument.
    pub fn check_sub_group(self) -> bool {
        self.check_sub_group_tate()
    }

    /// A more efficient method for multiplying the generator by a scalar, using a fixed window method with precomputation.
    pub fn generator_scalar_mul(scalar: BabyJubJubScalarFieldElement) -> Self {
        generator_mul_fix(scalar)
    }
}

/// A point on the BabyJubJub curve that is in the prime-order subgroup.
///
/// The constructors `new` and `from_point` check subgroup membership, and the arithmetic below
/// preserves it. Scalar multiplication relies on subgroup membership. Without it the prover can
/// choose the result.
/// Do not take this struct as an input to `main`, and do not return it from an unconstrained
/// function. See the safety hazard section at the top of this file.
pub struct BabyJubJubPointInSubgroup {
    point: BabyJubJubPoint,
}

impl BabyJubJubPointInSubgroup {
    /// Creates a new BabyJubJub point from coordinates, checking that it is on the curve and in the subgroup.
    pub fn new(x: Field, y: Field) -> Self {
        let point = BabyJubJubPoint::new(x, y);
        assert(point.check_sub_group(), "Point is not in the correct subgroup");
        BabyJubJubPointInSubgroup { point }
    }
    /// Validates and wraps a BabyJubJubPoint, checking that it is in the subgroup.
    /// The point is on the curve by its type, which the subgroup check relies on.
    pub fn from_point(point: BabyJubJubPoint) -> Self {
        assert(point.check_sub_group(), "Point is not in the correct subgroup");
        BabyJubJubPointInSubgroup { point }
    }

    /// Creates the identity point
    pub fn identity() -> Self {
        // The identity point is in the subgroup since it's the neutral element for addition.
        Self { point: BabyJubJubPoint::identity() }
    }

    /// Creates the generator point
    pub fn generator() -> Self {
        Self { point: BabyJubJubPoint { x: BABYJUBJUB_GENERATOR_X, y: BABYJUBJUB_GENERATOR_Y } }
    }

    /// Returns the x-coordinate of the point
    pub fn x(self) -> Field {
        self.point.x
    }

    /// Returns the y-coordinate of the point
    pub fn y(self) -> Field {
        self.point.y
    }

    /// Checks if the point is the identity element
    pub fn is_identity(self) -> bool {
        self.point.is_identity()
    }

    /// Checks if the point is not the identity element
    pub fn is_not_identity(self) -> bool {
        !self.is_identity()
    }

    /// Checks if the point is on the BabyJubJub curve.
    /// The constructors run this check. Use it to validate a value that skipped them.
    pub fn is_on_curve(self) -> bool {
        self.point.is_on_curve()
    }

    /// Returns whether the point is in the prime-order subgroup.
    /// The constructors run this check. Use it to validate a value that skipped them.
    ///
    /// Precondition: the point must be on the curve. See `BabyJubJubPoint::check_sub_group`.
    pub fn check_sub_group(self) -> bool {
        self.point.check_sub_group()
    }

    pub fn generator_scalar_mul(scalar: BabyJubJubScalarFieldElement) -> Self {
        // Since we multiply the generator by a scalar, the result will always be in the subgroup.
        Self { point: generator_mul_fix(scalar) }
    }

    /// Checks two points for equality
    pub fn equals(self, other: BabyJubJubPointInSubgroup) -> bool {
        self.point.equals(other.point)
    }

    pub fn negate(self) -> Self {
        // Negation of a point in the subgroup will also yield a point in the subgroup.
        Self { point: self.point.negate() }
    }

    pub fn add(self, other: BabyJubJubPointInSubgroup) -> Self {
        // The sum of two points in the subgroup is also in the subgroup.
        Self { point: self.point.add(other.point) }
    }

    pub fn double(self) -> Self {
        // Doubling a point in the subgroup will also yield a point in the subgroup.
        Self { point: self.point.double() }
    }

    pub fn subtract(self, other: BabyJubJubPointInSubgroup) -> Self {
        // The difference of two points in the subgroup is also in the subgroup.
        Self { point: self.point.subtract(other.point) }
    }

    // Scalar multiplication of a point in the subgroup yields a point in the subgroup. Subgroup
    // points use the Montgomery ladder, about half the constraints of the Edwards one. The ladder
    // does not check its input again. It relies on the subgroup guarantee of the type.
    pub fn scalar_mul(self, scalar: BabyJubJubScalarFieldElement) -> Self {
        self.scalar_mul_bits(scalar.to_le_bits())
    }

    pub fn scalar_mul_bits(self, bits: [bool; 251]) -> Self {
        Self { point: montgomery::mul_in_subgroup(self.point, bits) }
    }

    pub fn scalar_mul_base_field(self, scalar_fq: Field) -> Self {
        let bits = field::to_le_bits_254(scalar_fq);
        Self { point: montgomery::mul_in_subgroup(self.point, bits) }
    }
}

pub struct BabyJubJubScalarFieldElement {
    inner: Field,
}

impl BabyJubJubScalarFieldElement {
    /// Creates a new BabyJubJub scalar field element, checking that it is within the valid range of the scalar field.
    pub fn new(value: Field) -> Self {
        validate_babyjubjub_scalar_field(value);
        BabyJubJubScalarFieldElement { inner: value }
    }

    pub fn value(self) -> Field {
        self.inner
    }

    pub fn to_le_bits(self) -> [bool; 251] {
        self.inner.to_le_bits()
    }
}

/// Validates that a field element is in the BabyJubJub scalar field Fr
fn validate_babyjubjub_scalar_field(field_element: Field) {
    bn254::assert_lt(field_element, BABYJUBJUB_Fr);
}

#[test]
fn test_babyjubjub_in_correct_subgroup() {
    let p0 = 4597297048474520994314398800947075450541957920804155712178316083765998639288;
    let p1 = 5569132826648062501012191259106565336315721760204071234863390487921354852142;

    assert(BabyJubJubPoint::check_sub_group(BabyJubJubPoint::new(p0, p1)));
}

#[test]
fn test_two_torsion_not_correct_subgroup() {
    let p0 = 0;
    let p1 = -1;

    assert(BabyJubJubPoint::check_sub_group(BabyJubJubPoint::new(p0, p1)) == false);
}
#[test]
fn test_a_plus_two_torsion_not_correct_subgroup() {
    let p0 = 4689731437944306428780974070575571025333825310181802403039288057202868837337;
    let p1 = 14792220576807380471707687543579831579477508903129740636298855878394914021491;

    assert(BabyJubJubPoint::check_sub_group(BabyJubJubPoint::new(p0, p1)) == false);
}

#[test]
fn test_subgroup_mul_matches_edwards_mul() {
    let p = BabyJubJubPointInSubgroup::generator().scalar_mul(BabyJubJubScalarFieldElement::new(7));
    let scalars = [0, 1, 2, 123456789, BABYJUBJUB_Fr - 1];
    for i in 0..5 {
        let k = BabyJubJubScalarFieldElement::new(scalars[i]);
        let fast = p.scalar_mul(k);
        let reference = p.point.scalar_mul(k);
        assert(fast.point.equals(reference), "subgroup multiplication mismatch");
    }
}

#[test]
fn test_subgroup_mul_of_the_generator() {
    let g = BabyJubJubPointInSubgroup::generator();
    let k = BabyJubJubScalarFieldElement::new(5);
    assert(
        g.scalar_mul(k).point.equals(g.point.scalar_mul(k)),
        "generator multiplication mismatch",
    );
}

#[test]
fn test_subgroup_mul_base_field_of_the_generator_boundaries() {
    let g = BabyJubJubPointInSubgroup::generator();
    for e in [0, 1, BABYJUBJUB_Fr - 1, BABYJUBJUB_Fr, -1] {
        assert(
            g.scalar_mul_base_field(e).point.equals(g.point.scalar_mul_base_field(e)),
            "generator multiplication mismatch",
        );
    }
}

#[test(should_fail_with = "Point is not in the correct subgroup")]
fn test_from_point_rejects_order_two_r() {
    let p = BabyJubJubPoint::generator().add(BabyJubJubPoint::new(0, -1));
    let _ = BabyJubJubPointInSubgroup::from_point(p);
}

#[test]
fn test_subgroup_mul_base_field_matches_edwards_mul() {
    let p =
        BabyJubJubPointInSubgroup::generator().scalar_mul(BabyJubJubScalarFieldElement::new(11));
    let h = -1; // the largest base field element: all 254 bits matter
    assert(p.scalar_mul_base_field(h).point.equals(p.point.scalar_mul_base_field(h)));
}

#[test]
fn test_subgroup_mul_of_the_identity() {
    let id = BabyJubJubPointInSubgroup::identity();
    let k = BabyJubJubScalarFieldElement::new(123456789);
    assert(id.scalar_mul(k).is_identity(), "identity * k must be the identity");
    assert(id.scalar_mul_base_field(-1).is_identity(), "identity * h must be the identity");
}

#[test(should_fail_with = "Point is not in the correct subgroup")]
fn test_from_point_rejects_torsion() {
    let _ = BabyJubJubPointInSubgroup::from_point(BabyJubJubPoint::new(0, -1));
}

#[test]
fn test_subgroup_mul_boundary_scalars() {
    let p =
        BabyJubJubPointInSubgroup::generator().scalar_mul(BabyJubJubScalarFieldElement::new(13));
    // Base field scalars at and around r: the 254-bit ladder must agree with the Edwards one.
    let scalars = [0, 1, BABYJUBJUB_Fr, BABYJUBJUB_Fr + 1, 2 * BABYJUBJUB_Fr, -2];
    for i in 0..6 {
        let h = scalars[i];
        assert(p.scalar_mul_base_field(h).point.equals(p.point.scalar_mul_base_field(h)));
    }
    // An unreduced 251-bit pattern above r.
    let bits = [true; 251];
    assert(p.scalar_mul_bits(bits).point.equals(p.point.scalar_mul_bits(bits)));
    assert(BabyJubJubPointInSubgroup::identity().scalar_mul_base_field(0).is_identity());
}

#[test]
fn test_subgroup_mul_pseudo_random_scalars() {
    let p = BabyJubJubPointInSubgroup::generator().scalar_mul(BabyJubJubScalarFieldElement::new(3));
    let mut h = 7;
    for _ in 0..4 {
        h = std::hash::poseidon2_permutation::<4>([h, 0, 0, 0])[0];
        assert(p.scalar_mul_base_field(h).point.equals(p.point.scalar_mul_base_field(h)));
    }
}

#[test(should_fail_with = "Point is not in the correct subgroup")]
fn test_new_rejects_full_order_point() {
    // The EIP-2494 full-order generator, which would degenerate the ladder at step 0.
    let _ = BabyJubJubPointInSubgroup::new(
        995203441582195749578291179787384436505546430278305826713579947235728471134,
        5472060717959818805561601436314318772137091100104008585924551046643952123905,
    );
}

#[test(should_fail_with = "Point is not on the BabyJubJub curve")]
fn test_new_rejects_off_curve() {
    let _ = BabyJubJubPointInSubgroup::new(10, 2);
}

#[test(should_fail_with = "Point is not on the BabyJubJub curve")]
fn test_new_rejects_off_curve_with_y_one() {
    // Off-curve points with y == 1 pass the subgroup check alone.
    let _ = BabyJubJubPointInSubgroup::new(1, 1);
}

#[test]
fn test_subgroup_point_checks() {
    let g = BabyJubJubPointInSubgroup::generator();
    assert(g.is_on_curve() & g.check_sub_group());
    // Values that skipped the constructors: off the curve, and on the curve with order 2.
    let off_curve = BabyJubJubPointInSubgroup { point: BabyJubJubPoint::new_unchecked(10, 2) };
    assert(!off_curve.is_on_curve());
    let order_two = BabyJubJubPointInSubgroup { point: BabyJubJubPoint::new(0, -1) };
    assert(order_two.is_on_curve() & !order_two.check_sub_group());
}
