import BabyJubJubNoirLadderProof.Spec.Circuit
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Specification, part 2: the group

What the circuit is supposed to compute.  BabyJubJub in Montgomery form is
`v^2 = u^3 + A u^2 + u` (`MONT_B = 1`), the Weierstrass curve with `a₂ = A`, `a₄ = 1` and all
other coefficients zero.  Mathlib proves that the points of a Weierstrass curve over a field form
an abelian group; that group is the reference, so the group law is not an assumption.

`Rep` and `EdRep` say which group element a Montgomery point and an Edwards point stand for.
This file contains definitions only.
-/

namespace BabyJubJub.NoirLadderProof

open WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F]

/-- The Montgomery curve `v^2 = u^3 + A u^2 + u` as a Weierstrass curve. -/
def montCurve (A : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := A, a₃ := 0, a₄ := 1, a₆ := 0 }

/-- The group of points of the Montgomery curve, with Mathlib's group law. -/
abbrev MontGroup (A : F) : Type _ := (montCurve A).Point

/-- `p` holds the affine coordinates of the group element `X`.  In particular `X ≠ 0`. -/
def Rep (A : F) (p : MPoint F) (X : MontGroup A) : Prop :=
  ∃ h : (montCurve A).Nonsingular p.u p.v, X = Affine.Point.some p.u p.v h

/-- The Edwards point `e` corresponds to the group element `X` under the birational map:
`(0, 1)` is the identity, `(0, -1)` is the two-torsion point `(0, 0)`, and every other point is
the image `x = u / v`, `y = (u - 1) / (u + 1)` of a Montgomery point with `v ≠ 0`. -/
def EdRep (A : F) (e : EPoint F) (X : MontGroup A) : Prop :=
  (e = ⟨0, 1⟩ ∧ X = 0) ∨ (e = ⟨0, -1⟩ ∧ Rep A ⟨0, 0⟩ X) ∨
    ∃ m : MPoint F, Rep A m X ∧ m.v ≠ 0 ∧ e.x * m.v = m.u ∧ e.y * (m.u + 1) = m.u - 1

end BabyJubJub.NoirLadderProof
