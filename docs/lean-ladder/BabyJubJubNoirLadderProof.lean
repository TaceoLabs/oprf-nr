import BabyJubJubNoirLadderProof.Spec.Circuit
import BabyJubJubNoirLadderProof.Spec.Group
import BabyJubJubNoirLadderProof.Spec.BabyJubJub
import BabyJubJubNoirLadderProof.Proof.Curve
import BabyJubJubNoirLadderProof.Proof.Ladder
import BabyJubJubNoirLadderProof.Proof.Edwards
import BabyJubJubNoirLadderProof.Proof.Circuit
import BabyJubJubNoirLadderProof.Proof.Constants

/-!
# `montgomery::mul_in_subgroup` is correct

The results of the development.  To trust them, read the three `Spec` files and the statements
below; the `Proof` files are checked by Lean and need not be read.

* `Spec/Circuit.lean`: the Noir code, transcribed.
* `Spec/Group.lean`: the group of the curve (from Mathlib) and which group element a point
  stands for.
* `Spec/BabyJubJub.lean`: the constants.

In the statements, `p` is the input point, `P` the group element it stands for,
`b₀ :: w.steps.map Step.bit` the scalar bits, and `w` the witness: the remaining bits and the
hints of the ladder and of the final subtraction.

Assumptions:

* `Q` is prime (`[Fact (Nat.Prime Q)]`).
* `mul_in_subgroup` requires its input to be on the curve and in the subgroup.  It does not
  assert this.  `BabyJubJubPoint::new` asserts `is_on_curve`, and the constructors of
  `BabyJubJubPointInSubgroup` assert `check_sub_group`.  These two checks are not part of the
  modeled constraints; they appear as
  the hypotheses `Corresponds p P` and `R • P = 0`.  Their own hints (the Tate check) are
  outside `w`.
* Uniqueness and completeness assume that the generator is in the subgroup (`hgen`), because
  the ladder runs on the generator when the input is the identity.
-/

namespace BabyJubJub.NoirLadderProof

variable [Fact (Nat.Prime Q)] {p e e' : EPoint Fq} {P X Y : CurveGroup} {b₀ : Bool}
  {w w' : Witness Fq}

/-! ## Main theorems -/

/-- **Soundness.**  If the input `p` is a curve point (`Corresponds p P`) of the prime-order
subgroup (`R • P = 0`), then for every witness accepted by the circuit, whatever the prover
supplied, the returned point is `k • P`, where `k` is the value of the scalar bits. -/
theorem babyjubjub_mul_in_subgroup_sound (hp : Corresponds p P) (hord : R • P = 0)
    (hc : BabyJubJubMulConstraints p b₀ w) : Corresponds (mulOutput p w) (w.scalar b₀ • P) :=
  mul_in_subgroup_sound offsetFacts R_odd hp hord hc

/-- **No prover freedom in the modeled constraints.**  Two accepted witnesses for the same input
point and scalar bits are equal, given that the generator is in the subgroup. -/
theorem babyjubjub_mul_in_subgroup_witness_unique
    (hgen : ∀ G : CurveGroup, Corresponds generatorE G → R • G = 0) (hp : Corresponds p P)
    (hord : R • P = 0) (hbits : w.steps.map Step.bit = w'.steps.map Step.bit)
    (hc : BabyJubJubMulConstraints p b₀ w) (hc' : BabyJubJubMulConstraints p b₀ w') : w = w' :=
  have ⟨G, hg, hG0⟩ := exists_generator
  mul_in_subgroup_witness_unique offsetFacts R_odd hg hG0 (hgen G hg) hp hord hbits hc hc'

/-- **Completeness of the modeled constraints.**  For every input point of the subgroup (the
identity included) and every scalar an accepted witness exists, given that the generator is in
the subgroup.  The statement is existential: it does not refer to the Noir `ladder_hints`. -/
theorem babyjubjub_mul_in_subgroup_complete
    (hgen : ∀ G : CurveGroup, Corresponds generatorE G → R • G = 0) (hp : Corresponds p P)
    (hord : R • P = 0) (b₀ : Bool) (bs : List Bool) :
    ∃ w : Witness Fq, w.steps.map Step.bit = bs ∧ BabyJubJubMulConstraints p b₀ w :=
  have ⟨G, hg, hG0⟩ := exists_generator
  mul_in_subgroup_complete offsetFacts R_odd hg hG0 (hgen G hg) hp hord b₀ bs

/-! ## The specification is meaningful

`Corresponds` is a bijection between the points of the Edwards curve, as `lib.nr` defines it, and
the group.  So for an input `p` on the curve, which is a precondition of `mul_in_subgroup`, there
is a `P` with `Corresponds p P`, and the conclusion of the soundness theorem determines the
returned point. -/

/-- `EdOnCurve montA` is `BabyJubJubPoint::is_on_curve` with the constants of `lib.nr`. -/
theorem edOnCurve_iff (e : EPoint Fq) :
    EdOnCurve montA e ↔
      168700 * e.x * e.x + e.y * e.y = 1 + 168696 * e.x * e.x * e.y * e.y := by
  rw [show (168700 : Fq) = montA + 2 by norm_num [montA],
    show (168696 : Fq) = montA - 2 by norm_num [montA]]
  rfl

/-- A point that corresponds to a group element is on the curve. -/
theorem corresponds_on_curve (h : Corresponds e X) : EdOnCurve montA e :=
  h.on_curve curveFacts

/-- Every point of the curve corresponds to a group element. -/
theorem exists_corresponds_of_on_curve (h : EdOnCurve montA e) : ∃ X, Corresponds e X :=
  exists_edRep_of_on_curve curveFacts h

/-- A point corresponds to at most one group element. -/
theorem corresponds_group_unique (hX : Corresponds e X) (hY : Corresponds e Y) : X = Y :=
  hX.group_unique curveFacts hY

/-- A group element corresponds to at most one point. -/
theorem corresponds_point_unique (he : Corresponds e X) (he' : Corresponds e' X) : e = e' :=
  he.point_unique curveFacts he'

/-- Every group element corresponds to a point. -/
theorem exists_corresponds_of_group (X : CurveGroup) : ∃ e, Corresponds e X :=
  exists_edRep_of_group curveFacts X

end BabyJubJub.NoirLadderProof
