import BabyJubJubNoirLadderProof.Proof.Curve

/-!
# Proof, step 3: the twisted Edwards side

BabyJubJub is the twisted Edwards curve `a x^2 + y^2 = 1 + d x^2 y^2` with `a = A + 2` and
`d = A - 2`.  It is birational to the Montgomery curve through `u = (1 + y) / (1 - y)`,
`v = u / x`, with inverse `x = u / v`, `y = (u - 1) / (u + 1)`.

* `ed_den_ne_zero`: the Edwards addition law is complete, so the hint of `BabyJubJubPoint::add`
  is unique and exists (`EdAddConstraints.unique`, `edAddConstraints_div`).
* Under `CurveFacts A`, `EdRep` is a bijection between the Edwards curve and the group.
* `edRep_add_chord`, `ed_add_neg`: the Edwards addition computes the group law in the two cases
  that the final subtraction of the offset needs.
-/

set_option linter.unusedSectionVars false

namespace BabyJubJub.NoirLadderProof

open WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## The chord law in Edwards coordinates -/

/-- The Montgomery chord through `(u₁, v₁)` and `(u₂, v₂ = v₁ + l (u₂ - u₁))` lands on the Edwards
sum of their images, with denominators cleared.  `h₃` is the difference of the two curve
equations divided by `u₂ - u₁`. -/
theorem chord_poly {A u₁ v₁ u₂ l : F} (h₁ : v₁ ^ 2 = u₁ ^ 3 + A * u₁ ^ 2 + u₁)
    (h₃ : 2 * v₁ * l + l ^ 2 * (u₂ - u₁) = u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + A * (u₁ + u₂) + 1) :
    (l * l - A - u₁ - u₂) * (v₁ * (v₁ + l * (u₂ - u₁)) * (u₁ + 1) * (u₂ + 1) +
          (A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)) =
        (l * (u₁ - (l * l - A - u₁ - u₂)) - v₁) *
          (u₁ * (v₁ + l * (u₂ - u₁)) * (u₂ - 1) * (u₁ + 1) + u₂ * v₁ * (u₁ - 1) * (u₂ + 1)) ∧
      (l * l - A - u₁ - u₂ - 1) * (v₁ * (v₁ + l * (u₂ - u₁)) * (u₁ + 1) * (u₂ + 1) -
          (A - 2) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)) =
        (l * l - A - u₁ - u₂ + 1) * ((u₁ - 1) * (u₂ - 1) * v₁ * (v₁ + l * (u₂ - u₁)) -
          (A + 2) * u₁ * u₂ * (u₁ + 1) * (u₂ + 1)) := by
  constructor <;> grind

/-- The same in Edwards coordinates `x = u / v`, `y = (u - 1) / (u + 1)`: the numerators and
denominators of the Edwards sum against the coordinates of the Montgomery chord sum. -/
theorem chord_ed {A u₁ v₁ u₂ v₂ l x₁ y₁ x₂ y₂ : F} (h₁ : v₁ ^ 2 = u₁ ^ 3 + A * u₁ ^ 2 + u₁)
    (h₂ : v₂ ^ 2 = u₂ ^ 3 + A * u₂ ^ 2 + u₂) (hl : l * (u₂ - u₁) = v₂ - v₁) (hne : u₁ ≠ u₂)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hu₁ : u₁ + 1 ≠ 0) (hu₂ : u₂ + 1 ≠ 0)
    (hx₁ : x₁ * v₁ = u₁) (hy₁ : y₁ * (u₁ + 1) = u₁ - 1)
    (hx₂ : x₂ * v₂ = u₂) (hy₂ : y₂ * (u₂ + 1) = u₂ - 1) :
    (l * (u₁ - (1 * l * l - A - u₁ - u₂)) - v₁) * (x₁ * y₂ + y₁ * x₂) =
        (1 * l * l - A - u₁ - u₂) * (1 + (A - 2) * ((x₁ * y₂) * (y₁ * x₂))) ∧
      (1 * l * l - A - u₁ - u₂ + 1) *
          ((-(A + 2) * x₁ + y₁) * (x₂ + y₂) + (A + 2) * (x₁ * y₂) - y₁ * x₂) =
        (1 * l * l - A - u₁ - u₂ - 1) * (1 - (A - 2) * ((x₁ * y₂) * (y₁ * x₂))) := by
  have h₃ : 2 * v₁ * l + l ^ 2 * (u₂ - u₁) = u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + A * (u₁ + u₂) + 1 := by
    grind
  obtain rfl := eq_div_of_mul_eq hv₁ hx₁
  obtain rfl := eq_div_of_mul_eq hu₁ hy₁
  obtain rfl := eq_div_of_mul_eq hv₂ hx₂
  obtain rfl := eq_div_of_mul_eq hu₂ hy₂
  obtain rfl : v₂ = v₁ + l * (u₂ - u₁) := by linear_combination -hl
  obtain ⟨hX, hY⟩ := chord_poly h₁ h₃
  constructor <;> field_simp
  · linear_combination -hX
  · linear_combination -hY

variable {A : F} {m : MPoint F} {e e' : EPoint F} {X Y : MontGroup A}

/-- The Edwards image `x = u / v`, `y = (u - 1) / (u + 1)` of a Montgomery curve point lies on
the Edwards curve. -/
theorem edOnCurve_of_mont (hA : CurveFacts A) (h : m.v ^ 2 = m.u ^ 3 + A * m.u ^ 2 + m.u)
    (hv : m.v ≠ 0) (hx : e.x * m.v = m.u) (hy : e.y * (m.u + 1) = m.u - 1) : EdOnCurve A e := by
  have hu1 := u_add_one_ne_zero hA h
  rw [EdOnCurve, eq_div_of_mul_eq hv hx, eq_div_of_mul_eq hu1 hy]
  field_simp
  linear_combination (-4 * m.u) * h

/-- The Montgomery image `u = (1 + y) / (1 - y)`, `v = u / x` of an Edwards curve point with
`x ≠ 0` lies on the Montgomery curve. -/
theorem mont_of_edOnCurve {x y u v : F} (h : EdOnCurve A ⟨x, y⟩) (hx : x ≠ 0)
    (hy1 : 1 - y ≠ 0) (hu : u * (1 - y) = 1 + y) (hv : v * x = u) :
    v ^ 2 = u ^ 3 + A * u ^ 2 + u := by
  obtain rfl := eq_div_of_mul_eq hy1 hu
  obtain rfl := eq_div_of_mul_eq hx hv
  simp only [EdOnCurve] at h
  field_simp
  linear_combination (-(1 + y)) * h

/-- On the Edwards curve, `x = 0` forces `y = ±1`. -/
theorem y_eq_of_x_eq_zero {y : F} (h : EdOnCurve A ⟨0, y⟩) : y = 1 ∨ y = -1 := by
  simp only [EdOnCurve] at h
  rcases mul_eq_zero.mp (show (y - 1) * (y + 1) = 0 by linear_combination h) with h1 | h1
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h1)

/-- On the Edwards curve, `y = ±1` forces `x = 0`. -/
theorem x_eq_zero_of_y_sq_eq_one (hA : CurveFacts A) {x y : F} (h : EdOnCurve A ⟨x, y⟩)
    (hy : y * y = 1) : x = 0 := by
  simp only [EdOnCurve] at h
  have h4 : (2 : F) ^ 2 * (x * x) = 0 := by linear_combination h + (-1 + (A - 2) * x * x) * hy
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ hA.two_ne_zero))

/-- The Edwards image of a Montgomery point with `v ≠ 0` has `x ≠ 0`. -/
theorem x_ne_zero_of_mont (h : m.v ^ 2 = m.u ^ 3 + A * m.u ^ 2 + m.u) (hv : m.v ≠ 0)
    (hx : e.x * m.v = m.u) : e.x ≠ 0 := fun h0 =>
  hv (v_eq_zero_of_u_eq_zero h (by rw [← hx, h0, zero_mul]))

/-- **Completeness of the twisted Edwards addition law.**  Since `a = A + 2` is a square and
`d = A - 2` is not, `d x₁ x₂ y₁ y₂ ≠ ±1` for curve points, so neither denominator of the
addition formula vanishes and the hint of `BabyJubJubPoint::add` is unique. -/
theorem ed_product_ne (hA : CurveFacts A) {x₁ y₁ x₂ y₂ ε : F} (hε : ε * ε = 1)
    (h₁ : EdOnCurve A ⟨x₁, y₁⟩) (h₂ : EdOnCurve A ⟨x₂, y₂⟩) :
    (A - 2) * (x₁ * x₂ * y₁ * y₂) ≠ ε := by
  intro hP
  obtain ⟨α, hα⟩ := hA.a_square
  simp only [EdOnCurve] at h₁ h₂
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have hprod : (A - 2) * (x₁ * x₂ * y₁ * y₂) ≠ 0 := hP ▸ hε0
  have hx₁ : x₁ ≠ 0 := by rintro rfl; simp at hprod
  have hy₁ : y₁ ≠ 0 := by rintro rfl; simp at hprod
  have hy₂ : y₂ ≠ 0 := by rintro rfl; simp at hprod
  have key₁ : (α * x₁ + ε * y₁) ^ 2 = (A - 2) * (x₁ * y₁ * (α * x₂ + y₂)) ^ 2 := by
    linear_combination h₁ - (A - 2) * x₁ ^ 2 * y₁ ^ 2 * h₂ + (y₁ ^ 2 - 1) * hε -
      ((A - 2) * (x₁ * x₂ * y₁ * y₂) + ε + 2 * α * x₁ * y₁) * hP +
      (-x₁ ^ 2 + (A - 2) * x₁ ^ 2 * y₁ ^ 2 * x₂ ^ 2) * hα
  have key₂ : (α * x₁ - ε * y₁) ^ 2 = (A - 2) * (x₁ * y₁ * (α * x₂ - y₂)) ^ 2 := by
    linear_combination h₁ - (A - 2) * x₁ ^ 2 * y₁ ^ 2 * h₂ + (y₁ ^ 2 - 1) * hε -
      ((A - 2) * (x₁ * x₂ * y₁ * y₂) + ε - 2 * α * x₁ * y₁) * hP +
      (-x₁ ^ 2 + (A - 2) * x₁ ^ 2 * y₁ ^ 2 * x₂ ^ 2) * hα
  have square_of : ∀ n w : F, w ≠ 0 → n ^ 2 = (A - 2) * w ^ 2 → IsSquare (A - 2) := by
    intro n w hw h
    refine ⟨n / w, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hw hw)]
    linear_combination -h
  by_cases hs : α * x₂ + y₂ = 0
  · have hd : α * x₂ - y₂ ≠ 0 := by
      intro hd
      have : (2 : F) * y₂ = 0 := by linear_combination hs - hd
      exact hy₂ ((mul_eq_zero.mp this).resolve_left hA.two_ne_zero)
    exact hA.d_nonsquare (square_of _ _ (mul_ne_zero (mul_ne_zero hx₁ hy₁) hd) key₂)
  · exact hA.d_nonsquare (square_of _ _ (mul_ne_zero (mul_ne_zero hx₁ hy₁) hs) key₁)

theorem ed_den_ne_zero (hA : CurveFacts A) {e₁ e₂ : EPoint F} (h₁ : EdOnCurve A e₁)
    (h₂ : EdOnCurve A e₂) :
    1 + (A - 2) * ((e₁.x * e₂.y) * (e₁.y * e₂.x)) ≠ 0 ∧
      1 - (A - 2) * ((e₁.x * e₂.y) * (e₁.y * e₂.x)) ≠ 0 :=
  ⟨fun h => ed_product_ne hA (ε := -1) (by ring) h₁ h₂ (by linear_combination h),
    fun h => ed_product_ne hA (ε := 1) (by ring) h₁ h₂ (by linear_combination -h)⟩

theorem EdOnCurve.neg (h : EdOnCurve A e) : EdOnCurve A ⟨-e.x, e.y⟩ := by
  simp only [EdOnCurve] at h ⊢
  linear_combination h

/-- The hint of `BabyJubJubPoint::add` is unique for curve points. -/
theorem EdAddConstraints.unique (hA : CurveFacts A) {e₁ e₂ o o' : EPoint F}
    (h₁ : EdOnCurve A e₁) (h₂ : EdOnCurve A e₂) (h : EdAddConstraints A e₁ e₂ o)
    (h' : EdAddConstraints A e₁ e₂ o') : o = o' := by
  obtain ⟨hdx, hdy⟩ := ed_den_ne_zero hA h₁ h₂
  exact EPoint.ext (mul_right_cancel₀ hdx (h.x_eq.trans h'.x_eq.symm))
    (mul_right_cancel₀ hdy (h.y_eq.trans h'.y_eq.symm))

/-- The honest hint of `BabyJubJubPoint::add` is accepted. -/
theorem edAddConstraints_div (hA : CurveFacts A) {e₁ e₂ : EPoint F} (h₁ : EdOnCurve A e₁)
    (h₂ : EdOnCurve A e₂) :
    EdAddConstraints A e₁ e₂
      ⟨(e₁.x * e₂.y + e₁.y * e₂.x) / (1 + (A - 2) * ((e₁.x * e₂.y) * (e₁.y * e₂.x))),
        ((-(A + 2) * e₁.x + e₁.y) * (e₂.x + e₂.y) + (A + 2) * (e₁.x * e₂.y) - e₁.y * e₂.x) /
          (1 - (A - 2) * ((e₁.x * e₂.y) * (e₁.y * e₂.x)))⟩ := by
  obtain ⟨hdx, hdy⟩ := ed_den_ne_zero hA h₁ h₂
  exact ⟨div_mul_cancel₀ _ hdy, div_mul_cancel₀ _ hdx⟩

/-- `e + (-e)` is the identity `(0, 1)`. -/
theorem ed_add_neg (hA : CurveFacts A) {o : EPoint F} (he : EdOnCurve A e)
    (hadd : EdAddConstraints A e ⟨-e.x, e.y⟩ o) : o = ⟨0, 1⟩ :=
  hadd.unique hA he he.neg
    ⟨by simp only [EdOnCurve] at he ⊢; linear_combination -he, by simp only; ring⟩

/-! ## Edwards points as group elements

Under `CurveFacts A`, `EdRep` is a bijection between the points of the Edwards curve and the
group: `EdRep.on_curve`,
`exists_edRep_of_on_curve`, `EdRep.group_unique`, `EdRep.point_unique`, `exists_edRep_of_group`. -/

theorem edRep_identity : EdRep A ⟨0, 1⟩ (0 : MontGroup A) :=
  Or.inl ⟨rfl, rfl⟩

theorem EdRep.on_curve (hA : CurveFacts A) (h : EdRep A e X) : EdOnCurve A e := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨m, hm, hv, hx, hy⟩
  · simp [EdOnCurve]
  · simp [EdOnCurve]
  · exact edOnCurve_of_mont hA (hm.on_curve hA) hv hx hy

/-- Every point of the Edwards curve corresponds to a group element. -/
theorem exists_edRep_of_on_curve (hA : CurveFacts A) (h : EdOnCurve A e) :
    ∃ X : MontGroup A, EdRep A e X := by
  obtain ⟨x, y⟩ := e
  by_cases hx : x = 0
  · subst hx
    rcases y_eq_of_x_eq_zero h with rfl | rfl
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨rfl, rep_twoTorsion hA⟩)⟩
  · have hy1 : 1 - y ≠ 0 := fun h1 =>
      hx (x_eq_zero_of_y_sq_eq_one hA h (by linear_combination (-1 - y) * h1))
    have hy2 : 1 + y ≠ 0 := fun h1 =>
      hx (x_eq_zero_of_y_sq_eq_one hA h (by linear_combination (y - 1) * h1))
    refine ⟨_, Or.inr (Or.inr ⟨⟨(1 + y) / (1 - y), (1 + y) / (1 - y) / x⟩,
      rep_of_on_curve hA _ (mont_of_edOnCurve h hx hy1 (div_mul_cancel₀ _ hy1)
        (div_mul_cancel₀ _ hx)), div_ne_zero (div_ne_zero hy2 hy1) hx, ?_, ?_⟩)⟩
    · simp only; field_simp
    · simp only; field_simp; ring

/-- An Edwards point corresponds to at most one group element. -/
theorem EdRep.group_unique (hA : CurveFacts A) (hX : EdRep A e X) (hY : EdRep A e Y) :
    X = Y := by
  have h2 := hA.two_ne_zero
  rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, hX0⟩ | ⟨m, hm, hv, hx, hy⟩ <;>
    rcases hY with ⟨he, rfl⟩ | ⟨he, hY0⟩ | ⟨m', hm', hv', hx', hy'⟩
  all_goals first
    | rfl
    | exact hX0.group_unique hY0
    | exact absurd (by linear_combination (congrArg EPoint.y he : (1 : F) = -1)) h2
    | exact absurd (by linear_combination -(congrArg EPoint.y he : (-1 : F) = 1)) h2
    | exact absurd rfl (x_ne_zero_of_mont (hm'.on_curve hA) hv' hx')
    | exact absurd (congrArg EPoint.x he) (x_ne_zero_of_mont (hm.on_curve hA) hv hx)
    | skip
  have hy1 : e.y - 1 ≠ 0 := fun h1 => h2 (by linear_combination hy - (m.u + 1) * h1)
  have hu : m.u = m'.u := mul_left_cancel₀ hy1 (by linear_combination hy - hy')
  obtain rfl : m = m' := MPoint.ext hu (mul_left_cancel₀
    (x_ne_zero_of_mont (hm.on_curve hA) hv hx) (by linear_combination hx - hx' + hu))
  exact hm.group_unique hm'

/-- A group element corresponds to at most one Edwards point. -/
theorem EdRep.point_unique (hA : CurveFacts A) (he : EdRep A e X) (he' : EdRep A e' X) :
    e = e' := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, h0⟩ | ⟨m, hm, hv, hx, hy⟩ <;>
    rcases he' with ⟨rfl, h⟩ | ⟨rfl, h0'⟩ | ⟨m', hm', hv', hx', hy'⟩
  all_goals first
    | rfl
    | exact absurd rfl h0'.ne_zero
    | exact absurd rfl hm'.ne_zero
    | exact absurd h h0.ne_zero
    | exact absurd h hm.ne_zero
    | exact absurd (congrArg MPoint.v (hm'.unique h0)) hv'
    | exact absurd (congrArg MPoint.v (hm.unique h0')) hv
    | skip
  obtain rfl := hm.unique hm'
  exact EPoint.ext (mul_right_cancel₀ hv (hx.trans hx'.symm))
    (mul_right_cancel₀ (u_add_one_ne_zero hA (hm.on_curve hA)) (hy.trans hy'.symm))

/-- Every group element corresponds to an Edwards point. -/
theorem exists_edRep_of_group (hA : CurveFacts A) (X : MontGroup A) :
    ∃ e : EPoint F, EdRep A e X := by
  by_cases hX : X = 0
  · exact ⟨⟨0, 1⟩, Or.inl ⟨rfl, hX⟩⟩
  · obtain ⟨m, hm⟩ := exists_rep_of_ne_zero hX
    by_cases hv : m.v = 0
    · obtain rfl : m = ⟨0, 0⟩ := MPoint.ext (u_eq_zero_of_v_eq_zero hA (hm.on_curve hA) hv) hv
      exact ⟨⟨0, -1⟩, Or.inr (Or.inl ⟨rfl, hm⟩)⟩
    · exact ⟨⟨m.u / m.v, (m.u - 1) / (m.u + 1)⟩, Or.inr (Or.inr ⟨m, hm, hv,
        div_mul_cancel₀ _ hv, div_mul_cancel₀ _ (u_add_one_ne_zero hA (hm.on_curve hA))⟩)⟩

/-- **The Edwards addition of `BabyJubJubPoint::add` computes the group law** for two points
whose Montgomery images have distinct `u` coordinates and whose sum is not two-torsion. -/
theorem edRep_add_chord (hA : CurveFacts A) {m₁ m₂ : MPoint F} {X₁ X₂ : MontGroup A}
    (h₁ : Rep A m₁ X₁) (h₂ : Rep A m₂ X₂) (hv₁ : m₁.v ≠ 0) (hv₂ : m₂.v ≠ 0)
    (hne : m₁.u ≠ m₂.u) (hsum : (X₁ + X₂) + (X₁ + X₂) ≠ 0) {e₁ e₂ o : EPoint F}
    (hx₁ : e₁.x * m₁.v = m₁.u) (hy₁ : e₁.y * (m₁.u + 1) = m₁.u - 1)
    (hx₂ : e₂.x * m₂.v = m₂.u) (hy₂ : e₂.y * (m₂.u + 1) = m₂.u - 1)
    (hadd : EdAddConstraints A e₁ e₂ o) : EdRep A o (X₁ + X₂) := by
  have hc₁ := h₁.on_curve hA
  have hc₂ := h₂.on_curve hA
  obtain ⟨hdx, hdy⟩ := ed_den_ne_zero hA (edOnCurve_of_mont hA hc₁ hv₁ hx₁ hy₁)
    (edOnCurve_of_mont hA hc₂ hv₂ hx₂ hy₂)
  have hl := (AddConstraint.iff hne).mpr rfl
  generalize (m₂.v - m₁.v) / (m₂.u - m₁.u) = l at hl
  have hz := h₁.add_checked h₂ hne hl
  obtain ⟨hX, hY⟩ := chord_ed hc₁ hc₂ hl hne hv₁ hv₂ (u_add_one_ne_zero hA hc₁)
    (u_add_one_ne_zero hA hc₂) hx₁ hy₁ hx₂ hy₂
  refine Or.inr (Or.inr ⟨_, hz, fun h => hsum (hz.double_eq_zero_of_v_eq_zero h), ?_, ?_⟩)
  · refine mul_right_cancel₀ hdx ?_
    simp only [addChecked]
    linear_combination (l * (m₁.u - (1 * l * l - A - m₁.u - m₂.u)) - m₁.v) * hadd.x_eq + hX
  · refine mul_right_cancel₀ hdy ?_
    simp only [addChecked]
    linear_combination (1 * l * l - A - m₁.u - m₂.u + 1) * hadd.y_eq + hY

end BabyJubJub.NoirLadderProof
