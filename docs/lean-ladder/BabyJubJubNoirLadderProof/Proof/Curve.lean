import BabyJubJubNoirLadderProof.Spec.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proof, step 1: the checked point operations compute the group law

* `Rep.add_checked`, `Rep.double_checked`: when their preconditions hold, the constraints of
  `add_checked` and `double_checked` compute Mathlib's group law.
* `AddConstraint.iff`, `DoubleConstraint.iff`: the slope hints are then forced, and exist.
* `Rep.ne_double`, `Rep.ne_two_torsion_add_double`: the offset argument.  A point whose `u`
  coordinate is not a square is not a double, nor a double plus `(0, 0)`.
-/

set_option linter.unusedSectionVars false

namespace BabyJubJub.NoirLadderProof

open WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F]

/-- The facts about `A` that the ladder relies on, with `a = A + 2` and `d = A - 2`:
`d` is not a square (no curve point has `u = -1`, Edwards addition is complete), `a` is a square
(Edwards addition is complete), `A^2 - 4 = a * d` is not a square (`(0, 0)` is the only point
with `v = 0`). -/
structure CurveFacts (A : F) : Prop where
  two_ne_zero : (2 : F) ≠ 0
  d_nonsquare : ¬IsSquare (A - 2)
  a_square : IsSquare (A + 2)
  disc_nonsquare : ¬IsSquare (A ^ 2 - 4)

variable {A : F} {p q : MPoint F} {X Y W₀ : MontGroup A} {l : F}

theorem nonsingular_iff (hA : CurveFacts A) (u v : F) :
    (montCurve A).Nonsingular u v ↔ v ^ 2 = u ^ 3 + A * u ^ 2 + u := by
  have hΔ : (montCurve A).Δ ≠ 0 := by
    have : (montCurve A).Δ = 2 ^ 4 * (A ^ 2 - 4) := by
      simp only [montCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hA.two_ne_zero) fun h => hA.disc_nonsquare (h ▸ IsSquare.zero)
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ]
  simp [montCurve, Affine.equation_iff]

theorem Rep.of_eq {x y : F} (h : (montCurve A).Nonsingular x y) (hu : p.u = x) (hv : p.v = y) :
    Rep A p (Affine.Point.some x y h) := by
  obtain ⟨u, v⟩ := p
  simp only at hu hv
  subst hu hv
  exact ⟨h, rfl⟩

theorem Rep.ne_zero (h : Rep A p X) : X ≠ 0 := by
  obtain ⟨hp, rfl⟩ := h
  exact Affine.Point.some_ne_zero hp

theorem Rep.on_curve (hA : CurveFacts A) (h : Rep A p X) :
    p.v ^ 2 = p.u ^ 3 + A * p.u ^ 2 + p.u :=
  (nonsingular_iff hA _ _).mp h.1

/-- Two representations of the same group element coincide. -/
theorem Rep.unique (hp : Rep A p X) (hq : Rep A q X) : p = q := by
  obtain ⟨_, rfl⟩ := hp
  obtain ⟨_, h⟩ := hq
  rw [Affine.Point.some.injEq] at h
  exact MPoint.ext h.1 h.2

theorem Rep.group_unique (hX : Rep A p X) (hY : Rep A p Y) : X = Y := by
  obtain ⟨_, rfl⟩ := hX
  obtain ⟨_, rfl⟩ := hY
  rfl

/-- A point on the curve represents some group element. -/
theorem rep_of_on_curve (hA : CurveFacts A) (p : MPoint F)
    (h : p.v ^ 2 = p.u ^ 3 + A * p.u ^ 2 + p.u) :
    Rep A p (Affine.Point.some p.u p.v ((nonsingular_iff hA _ _).mpr h)) :=
  ⟨_, rfl⟩

theorem exists_rep_of_ne_zero (h : X ≠ 0) : ∃ m : MPoint F, Rep A m X := by
  rcases X with _ | ⟨u, v, huv⟩
  · exact absurd rfl h
  · exact ⟨⟨u, v⟩, huv, rfl⟩

/-- Negation flips the sign of `v`. -/
theorem Rep.neg (h : Rep A p X) : Rep A ⟨p.u, -p.v⟩ (-X) := by
  obtain ⟨hp, rfl⟩ := h
  rw [Affine.Point.neg_some]
  exact Rep.of_eq _ rfl (by simp [montCurve])

/-- Points with the same `u` coordinate are equal or opposite. -/
theorem Rep.eq_or_eq_neg_of_u_eq (hp : Rep A p X) (hq : Rep A q Y) (hu : p.u = q.u) :
    X = Y ∨ X = -Y := by
  obtain ⟨_, rfl⟩ := hp
  obtain ⟨_, rfl⟩ := hq
  exact Affine.Point.X_eq_iff.mp hu

/-- With distinct `u` coordinates the slope hint of `add_checked` is forced, and exists. -/
theorem AddConstraint.iff (hne : p.u ≠ q.u) :
    AddConstraint p q l ↔ l = (q.v - p.v) / (q.u - p.u) :=
  (eq_div_iff (sub_ne_zero.mpr hne.symm)).symm

/-- With `v ≠ 0` the slope hint of `double_checked` is forced, and exists. -/
theorem DoubleConstraint.iff (hA : CurveFacts A) (hv : p.v ≠ 0) :
    DoubleConstraint A p l ↔ l = (3 * (p.u * p.u) + 2 * A * p.u + 1) / (2 * p.v) := by
  rw [eq_div_iff (mul_ne_zero hA.two_ne_zero hv), DoubleConstraint]
  constructor <;> intro h <;> linear_combination h

/-- `add_checked` computes the group law: if `p` and `q` represent `X` and `Y`, have distinct `u`
coordinates, and the slope constraint holds, the returned point represents `X + Y`. -/
theorem Rep.add_checked (hp : Rep A p X) (hq : Rep A q Y) (hne : p.u ≠ q.u)
    (hl : AddConstraint p q l) : Rep A (addChecked A p q l) (X + Y) := by
  obtain ⟨_, rfl⟩ := hp
  obtain ⟨_, rfl⟩ := hq
  rw [Affine.Point.add_of_X_ne hne]
  obtain rfl : (montCurve A).slope p.u q.u p.v q.v = l := by
    rw [Affine.slope_of_X_ne hne, div_eq_iff (sub_ne_zero.mpr hne)]
    unfold AddConstraint at hl
    linear_combination hl
  refine Rep.of_eq _ ?_ ?_ <;>
    simp only [addChecked, montCurve, Affine.addX, Affine.addY, Affine.negY, Affine.negAddY] <;>
    ring

/-- `double_checked` computes the group law: if `p` represents `X`, `p.v ≠ 0` and the slope
constraint holds, the returned point represents `X + X`. -/
theorem Rep.double_checked (hA : CurveFacts A) (hp : Rep A p X) (hv : p.v ≠ 0)
    (hl : DoubleConstraint A p l) : Rep A (doubleChecked A p l) (X + X) := by
  obtain ⟨_, rfl⟩ := hp
  have h2v : p.v - (-p.v - 0 * p.u - 0) ≠ 0 := by
    rw [show p.v - (-p.v - 0 * p.u - 0) = 2 * p.v by ring]
    exact mul_ne_zero hA.two_ne_zero hv
  have hy : p.v ≠ (montCurve A).negY p.u p.v := sub_ne_zero.mp h2v
  rw [Affine.Point.add_self_of_Y_ne hy]
  obtain rfl : (montCurve A).slope p.u p.u p.v p.v = l := by
    rw [Affine.slope_of_Y_ne rfl hy]
    simp only [Affine.negY, montCurve]
    rw [div_eq_iff h2v]
    unfold DoubleConstraint at hl
    linear_combination -hl
  refine Rep.of_eq _ ?_ ?_ <;>
    simp only [doubleChecked, montCurve, Affine.addX, Affine.addY, Affine.negY, Affine.negAddY] <;>
    ring

/-- A point with `v = 0` is two-torsion. -/
theorem Rep.double_eq_zero_of_v_eq_zero (hp : Rep A p X) (hv : p.v = 0) : X + X = 0 := by
  obtain ⟨_, rfl⟩ := hp
  exact Affine.Point.add_self_of_Y_eq (by simp [montCurve, hv])

/-- A two-torsion point has `v = 0`. -/
theorem Rep.v_eq_zero_of_double_eq_zero (hA : CurveFacts A) (hp : Rep A p X) (h : X + X = 0) :
    p.v = 0 := by
  by_contra hv
  exact (hp.double_checked hA hv ((DoubleConstraint.iff hA hv).mpr rfl)).ne_zero h

/-- `(0, 0)` is the only curve point with `v = 0`, because `A^2 - 4` is not a square. -/
theorem u_eq_zero_of_v_eq_zero (hA : CurveFacts A) (h : p.v ^ 2 = p.u ^ 3 + A * p.u ^ 2 + p.u)
    (hv : p.v = 0) : p.u = 0 := by
  by_contra hu
  rw [hv] at h
  have hq : p.u ^ 2 + A * p.u + 1 = 0 :=
    (mul_eq_zero.mp (show p.u * (p.u ^ 2 + A * p.u + 1) = 0 by linear_combination -h)).resolve_left hu
  exact hA.disc_nonsquare ⟨2 * p.u + A, by linear_combination -4 * hq⟩

/-- A curve point with `u = 0` has `v = 0`. -/
theorem v_eq_zero_of_u_eq_zero (h : p.v ^ 2 = p.u ^ 3 + A * p.u ^ 2 + p.u) (hu : p.u = 0) :
    p.v = 0 := by
  rw [hu] at h
  exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h)

/-- No curve point has `u = -1`, because `d = A - 2` is not a square. -/
theorem u_add_one_ne_zero (hA : CurveFacts A) (h : p.v ^ 2 = p.u ^ 3 + A * p.u ^ 2 + p.u) :
    p.u + 1 ≠ 0 := by
  intro hu
  rw [show p.u = -1 by linear_combination hu] at h
  exact hA.d_nonsquare ⟨p.v, by linear_combination -h⟩

/-- The `u` coordinate of a doubled point is a square: `u(2Y) = ((x^2 - 1) / (2 y))^2`. -/
theorem Rep.isSquare_u_of_double (hA : CurveFacts A) (hp : Rep A p (Y + Y)) : IsSquare p.u := by
  obtain ⟨m, hY⟩ := exists_rep_of_ne_zero (X := Y) fun h => hp.ne_zero (by rw [h, add_zero])
  have hv : m.v ≠ 0 := fun hv => hp.ne_zero (hY.double_eq_zero_of_v_eq_zero hv)
  have h2 := hA.two_ne_zero
  refine ⟨(m.u ^ 2 - 1) / (2 * m.v), ?_⟩
  rw [hp.unique (hY.double_checked hA hv ((DoubleConstraint.iff hA hv).mpr rfl))]
  simp only [doubleChecked]
  field_simp
  linear_combination (-4 * (A + 2 * m.u)) * hY.on_curve hA

/-- Adding the two-torsion point `(0, 0)` inverts the `u` coordinate. -/
theorem Rep.add_two_torsion (hA : CurveFacts A) (hp : Rep A p X) (hW : Rep A ⟨0, 0⟩ W₀)
    (hu : p.u ≠ 0) : ∃ r : MPoint F, Rep A r (X + W₀) ∧ r.u * p.u = 1 := by
  refine ⟨_, hp.add_checked hW hu ((AddConstraint.iff (q := ⟨0, 0⟩) hu).mpr rfl), ?_⟩
  simp only [addChecked, zero_sub, neg_div_neg_eq]
  field_simp
  linear_combination hp.on_curve hA

/-- The offset argument.  A point whose `u` coordinate is not a square is not a double, and is not
a double translated by the two-torsion point `(0, 0)`. -/
theorem Rep.ne_double (hA : CurveFacts A) {t : MPoint F} {T : MontGroup A} (hT : Rep A t T)
    (ht : ¬IsSquare t.u) (Y : MontGroup A) : T ≠ Y + Y := by
  rintro rfl
  exact ht (hT.isSquare_u_of_double hA)

theorem Rep.ne_two_torsion_add_double (hA : CurveFacts A) {t : MPoint F} {T : MontGroup A}
    (hT : Rep A t T) (ht : ¬IsSquare t.u) (hW : Rep A ⟨0, 0⟩ W₀) (Y : MontGroup A) :
    T ≠ (Y + Y) + W₀ := by
  rintro rfl
  by_cases h0 : Y + Y = 0
  · -- `T = (0, 0)`, whose `u` coordinate is the square `0`.
    rw [h0, zero_add] at hT
    exact ht (by rw [hT.unique hW]; exact IsSquare.zero)
  · obtain ⟨m, hm⟩ := exists_rep_of_ne_zero h0
    by_cases hx : m.u = 0
    · -- `Y + Y = (0, 0)`, so `T = 0`.
      obtain rfl : m = ⟨0, 0⟩ := MPoint.ext hx (v_eq_zero_of_u_eq_zero (hm.on_curve hA) hx)
      rw [hm.group_unique hW] at hT
      exact hT.ne_zero (hW.double_eq_zero_of_v_eq_zero rfl)
    · obtain ⟨r, hr, hru⟩ := hm.add_two_torsion hA hW hx
      rw [hT.unique hr, eq_inv_of_mul_eq_one_left hru] at ht
      exact ht (hm.isSquare_u_of_double hA).inv

/-- The two-torsion point `(0, 0)`. -/
def twoTorsion {A : F} (hA : CurveFacts A) : MontGroup A :=
  Affine.Point.some 0 0 ((nonsingular_iff hA 0 0).mpr (by ring))

theorem rep_twoTorsion {A : F} (hA : CurveFacts A) : Rep A ⟨0, 0⟩ (twoTorsion hA) :=
  ⟨_, rfl⟩

end BabyJubJub.NoirLadderProof
