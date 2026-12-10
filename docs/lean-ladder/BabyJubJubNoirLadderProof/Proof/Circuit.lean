import BabyJubJubNoirLadderProof.Proof.Ladder
import BabyJubJubNoirLadderProof.Proof.Edwards

/-!
# Proof, step 4: `mul_in_subgroup`

The steps put together, over any field and for any constants satisfying `OffsetFacts`: identity
mux, mapping to Montgomery form, ladder, mapping back, Edwards subtraction of the offset.

* `mul_in_subgroup_sound`: for every witness accepted by the constraints, the returned Edwards
  point is `k • P`, where `k` is the value of the scalar bits;
* `mul_in_subgroup_witness_unique`: the accepted witness is unique;
* `mul_in_subgroup_complete`: an accepted witness exists.

Throughout, `B` is the group element of `base`, the point the ladder runs on: the input, or the
generator if the input is the identity.
-/

set_option linter.unusedSectionVars false

namespace BabyJubJub.NoirLadderProof

open WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F]

/-- What the proof needs from the offset constants: `t` is a point of the Montgomery curve whose
`u` coordinate is not a square, and `tE` is its Edwards image. -/
structure OffsetFacts (A : F) (t : MPoint F) (tE : EPoint F) : Prop where
  curve : CurveFacts A
  t_on_curve : t.v ^ 2 = t.u ^ 3 + A * t.u ^ 2 + t.u
  t_nonsquare : ¬IsSquare t.u
  tE_x : tE.x * t.v = t.u
  tE_y : tE.y * (t.u + 1) = t.u - 1

variable {A : F} {t : MPoint F} {tE base g p : EPoint F} {r : ℕ} {B G P : MontGroup A}
  {b₀ : Bool} {w w' : Witness F}

/-- The offset as a group element. -/
def OffsetFacts.T (o : OffsetFacts A t tE) : MontGroup A :=
  Affine.Point.some t.u t.v ((nonsingular_iff o.curve _ _).mpr o.t_on_curve)

theorem OffsetFacts.repT (o : OffsetFacts A t tE) : Rep A t o.T :=
  ⟨_, rfl⟩

theorem OffsetFacts.ctx (o : OffsetFacts A t tE) (hr : Odd r) (hord : r • B = 0) :
    LadderCtx A t o.T B r :=
  ⟨o.curve, o.repT, o.t_nonsquare, hr, hord⟩

/-- No point of the coset `T + ⟨P⟩` is two-torsion. -/
theorem LadderCtx.coset_double_ne_zero {T S : MontGroup A} (c : LadderCtx A t T P r)
    (hS : S ∈ AddSubgroup.zmultiples P) : (T + S) + (T + S) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := exists_rep_of_ne_zero (X := T + S) fun h0 =>
    c.offset_ne (neg_mem hS) (eq_neg_of_add_eq_zero_left h0)
  have hv := hm.v_eq_zero_of_double_eq_zero c.curve h
  obtain rfl : m = ⟨0, 0⟩ :=
    MPoint.ext (u_eq_zero_of_v_eq_zero c.curve (hm.on_curve c.curve) hv) hv
  exact c.offset_ne_add_twoTorsion (neg_mem hS)
    (by rw [← hm.group_unique (rep_twoTorsion _)]; abel)

/-- A nonzero element of odd order is neither the identity `(0, 1)` nor `(0, -1)`, so it has a
Montgomery image with `v ≠ 0`. -/
theorem exists_mont_of_edRep (o : OffsetFacts A t tE) (hr : Odd r) (hB : EdRep A base B)
    (hB0 : B ≠ 0) (hord : r • B = 0) :
    ∃ m : MPoint F, Rep A m B ∧ m.v ≠ 0 ∧ base.x * m.v = m.u ∧
      base.y * (m.u + 1) = m.u - 1 := by
  rcases hB with ⟨-, rfl⟩ | ⟨-, h0⟩ | h
  · exact absurd rfl hB0
  · exact absurd ((o.ctx hr hord).no_two_torsion (AddSubgroup.mem_zmultiples _)
      (h0.double_eq_zero_of_v_eq_zero rfl)) hB0
  · exact h

/-- The mapping constraints force `(u₀, v₀)` to be the Montgomery image of `base`. -/
theorem mont_coords_unique (o : OffsetFacts A t tE) {m : MPoint F}
    (hcurve : m.v ^ 2 = m.u ^ 3 + A * m.u ^ 2 + m.u) (hv : m.v ≠ 0)
    (hx : base.x * m.v = m.u) (hy : base.y * (m.u + 1) = m.u - 1) {u₀ v₀ : F}
    (hu₀ : u₀ * (1 - base.y) = 1 + base.y) (hv₀ : v₀ * base.x = u₀) :
    (⟨u₀, v₀⟩ : MPoint F) = m := by
  have hu : u₀ = m.u := mul_left_cancel₀ o.curve.two_ne_zero
    (by linear_combination (m.u + 1) * hu₀ + (u₀ + 1) * hy)
  exact MPoint.ext hu (mul_left_cancel₀ (x_ne_zero_of_mont hcurve hv hx)
    (by linear_combination hv₀ - hx + hu))

theorem OffsetFacts.t_v_ne_zero (o : OffsetFacts A t tE) : t.v ≠ 0 := fun hv =>
  o.t_nonsquare (u_eq_zero_of_v_eq_zero o.curve o.t_on_curve hv ▸ IsSquare.zero)

/-- The Edwards offset lies on the Edwards curve. -/
theorem OffsetFacts.tE_on_curve (o : OffsetFacts A t tE) : EdOnCurve A tE :=
  edOnCurve_of_mont o.curve o.t_on_curve o.t_v_ne_zero o.tE_x o.tE_y

/-- Facts about the final accumulator `T + Z` with `Z ∈ ⟨B⟩`. -/
theorem acc_facts (o : OffsetFacts A t tE) (c : LadderCtx A t o.T B r) {acc : MPoint F}
    {Z : MontGroup A} (hZ : Z ∈ AddSubgroup.zmultiples B) (hacc : Rep A acc (o.T + Z)) :
    acc.v ^ 2 = acc.u ^ 3 + A * acc.u ^ 2 + acc.u ∧ acc.v ≠ 0 ∧ acc.u + 1 ≠ 0 :=
  ⟨hacc.on_curve o.curve,
    fun hv => c.coset_double_ne_zero hZ (hacc.double_eq_zero_of_v_eq_zero hv),
    u_add_one_ne_zero o.curve (hacc.on_curve o.curve)⟩

/-- **Soundness on a nonzero base point.**  If `base` corresponds to a nonzero group element `B`
of odd order, every accepted witness makes the Edwards subtraction return `k • B`. -/
theorem base_sound (o : OffsetFacts A t tE) (hr : Odd r) (hB : EdRep A base B)
    (hB0 : B ≠ 0) (hord : r • B = 0) (hc : BaseConstraints A t tE base b₀ w) :
    EdRep A ⟨w.rx, w.ry⟩ (w.scalar b₀ • B) := by
  have c := o.ctx hr hord
  obtain ⟨m, hm, hmv, hmx, hmy⟩ := exists_mont_of_edRep o hr hB hB0 hord
  obtain rfl := mont_coords_unique o (hm.on_curve o.curve) hmv hmx hmy hc.map_u hc.map_v
  have hacc : Rep A (w.acc A t b₀) (o.T + w.scalar b₀ • B) := c.ladder_sound hm hc.ladder
  have hZ : w.scalar b₀ • B ∈ AddSubgroup.zmultiples B :=
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples B) _
  obtain ⟨-, haccv, -⟩ := acc_facts o c hZ hacc
  generalize w.scalar b₀ • B = Z at hacc hZ ⊢
  have hx := hc.from_x
  have hy := hc.from_y
  have hsub := hc.sub
  generalize w.acc A t b₀ = acc at hacc haccv hx hy
  by_cases hZ0 : Z = 0
  · -- The accumulator is the offset itself, and `T - T` is the identity.
    subst hZ0
    rw [add_zero] at hacc
    obtain rfl := hacc.unique o.repT
    have hxy : (⟨w.x, w.y⟩ : EPoint F) = tE :=
      EPoint.ext (mul_right_cancel₀ haccv (hx.trans o.tE_x.symm))
        (mul_right_cancel₀ (u_add_one_ne_zero o.curve o.t_on_curve) (hy.trans o.tE_y.symm))
    rw [hxy] at hsub
    rw [ed_add_neg o.curve o.tE_on_curve hsub]
    exact edRep_identity
  · -- Chord case: the accumulator and `-T` have distinct `u` coordinates.
    have hneg := o.repT.neg
    have hne : acc.u ≠ t.u := by
      intro hu
      rcases hacc.eq_or_eq_neg_of_u_eq hneg hu with h | h
      · -- `T + Z = -T`: then `T + Y` is two-torsion for `Z = Y + Y`.
        obtain ⟨Y, hY, rfl⟩ := c.exists_double hZ
        exact c.coset_double_ne_zero hY
          (by rw [show o.T + Y + (o.T + Y) = o.T + (o.T + (Y + Y)) by abel, h, add_neg_cancel])
      · exact hZ0 (add_eq_left.mp (by rwa [neg_neg] at h))
    have e : o.T + Z + -o.T = Z := by abel
    rw [← e]
    exact edRep_add_chord o.curve hacc hneg haccv (neg_ne_zero.mpr o.t_v_ne_zero) hne
      (by rw [e]; exact fun h => hZ0 (c.no_two_torsion hZ h)) (e₁ := ⟨w.x, w.y⟩)
      (e₂ := ⟨-tE.x, tE.y⟩) hx hy (by simp only; linear_combination o.tE_x) o.tE_y hsub

theorem isIdentity_eq_true_iff (p : EPoint F) : isIdentity p = true ↔ p = ⟨0, 1⟩ := by
  obtain ⟨x, y⟩ := p
  simp [isIdentity]

/-- A point other than the identity `(0, 1)` is not the zero of the group. -/
theorem ne_zero_of_not_identity (hA : CurveFacts A) (hp : EdRep A p P)
    (hid : isIdentity p = false) : P ≠ 0 := by
  rintro rfl
  exact Bool.false_ne_true (hid.symm.trans
    ((isIdentity_eq_true_iff p).mpr (hp.point_unique hA edRep_identity)))

/-- **Soundness of `mul_in_subgroup`.**

Let the Edwards input `p` correspond to the group element `P` (this is what the asserted
on-curve check establishes) with `r • P = 0` for the odd `r` (this is what the asserted subgroup
check establishes).  Then for every witness accepted by the constraints, whatever the prover
chose, the returned Edwards point corresponds to `k • P`, where `k` is the value of the scalar
bits.  By `EdRep.point_unique` this determines the returned point. -/
theorem mul_in_subgroup_sound (o : OffsetFacts A t tE) (hr : Odd r) (hp : EdRep A p P)
    (hord : r • P = 0) (hc : MulConstraints A t tE g p b₀ w) :
    EdRep A (mulOutput p w) (w.scalar b₀ • P) := by
  cases hid : isIdentity p
  · rw [MulConstraints, show baseOf g p = p by simp [baseOf, hid]] at hc
    rw [show mulOutput p w = ⟨w.rx, w.ry⟩ by simp [mulOutput, hid]]
    exact base_sound o hr hp (ne_zero_of_not_identity o.curve hp hid) hord hc
  · obtain rfl := (isIdentity_eq_true_iff p).mp hid
    rw [hp.group_unique o.curve edRep_identity, smul_zero]
    simpa [mulOutput, hid] using edRep_identity

/-! ### Uniqueness and existence of the witness -/

/-- On a nonzero base point of odd order, two accepted witnesses for the same scalar bits are
equal: no hint leaves the prover any freedom. -/
theorem base_witness_unique (o : OffsetFacts A t tE) (hr : Odd r) (hB : EdRep A base B)
    (hB0 : B ≠ 0) (hord : r • B = 0) (hbits : w.steps.map Step.bit = w'.steps.map Step.bit)
    (hc : BaseConstraints A t tE base b₀ w) (hc' : BaseConstraints A t tE base b₀ w') :
    w = w' := by
  have c := o.ctx hr hord
  obtain ⟨m, hm, hmv, hmx, hmy⟩ := exists_mont_of_edRep o hr hB hB0 hord
  have e := mont_coords_unique o (hm.on_curve o.curve) hmv hmx hmy hc.map_u hc.map_v
  have e' := mont_coords_unique o (hm.on_curve o.curve) hmv hmx hmy hc'.map_u hc'.map_v
  obtain ⟨u₀, v₀, l₀, steps, lf, x, y, rx, ry⟩ := w
  obtain ⟨u₀', v₀', l₀', steps', lf', x', y', rx', ry'⟩ := w'
  obtain ⟨-, -, hlad, hfx, hfy, hsub⟩ := hc
  obtain ⟨-, -, hlad', hfx', hfy', hsub'⟩ := hc'
  simp only [Witness.acc] at hlad hfx hfy hsub hlad' hfx' hfy' hsub' hbits e e'
  subst e
  obtain ⟨rfl, rfl⟩ : u₀' = u₀ ∧ v₀' = v₀ := by simpa using e'
  obtain ⟨rfl, rfl, rfl⟩ := c.ladder_hints_unique hm hbits hlad hlad'
  obtain ⟨hcurve, haccv, haccu⟩ := acc_facts o c
    (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples B) _) (c.ladder_sound hm hlad)
  obtain rfl : x = x' := mul_right_cancel₀ haccv (hfx.trans hfx'.symm)
  obtain rfl : y = y' := mul_right_cancel₀ haccu (hfy.trans hfy'.symm)
  have hr := EdAddConstraints.unique o.curve (edOnCurve_of_mont o.curve hcurve haccv hfx hfy)
    o.tE_on_curve.neg hsub hsub'
  simp only [EPoint.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  rfl

/-- On a nonzero base point of odd order, an accepted witness exists for every scalar. -/
theorem base_complete (o : OffsetFacts A t tE) (hr : Odd r) (hB : EdRep A base B)
    (hB0 : B ≠ 0) (hord : r • B = 0) (b₀ : Bool) (bs : List Bool) :
    ∃ w : Witness F, w.steps.map Step.bit = bs ∧ BaseConstraints A t tE base b₀ w := by
  have c := o.ctx hr hord
  obtain ⟨m, hm, hmv, hmx, hmy⟩ := exists_mont_of_edRep o hr hB hB0 hord
  obtain ⟨l₀, steps, lf, hbits, hlad⟩ := c.ladder_complete hm b₀ bs
  obtain ⟨hcurve, haccv, haccu⟩ := acc_facts o c
    (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples B) _) (c.ladder_sound hm hlad)
  have hfx := div_mul_cancel₀ (ladderAcc A t m b₀ l₀ steps lf).u haccv
  have hfy := div_mul_cancel₀ ((ladderAcc A t m b₀ l₀ steps lf).u - 1) haccu
  have hxy := edOnCurve_of_mont (e := ⟨_, _⟩) o.curve hcurve haccv hfx hfy
  exact ⟨⟨m.u, m.v, l₀, steps, lf, _, _, _, _⟩, hbits,
    { map_u := by linear_combination -hmy
      map_v := by linear_combination hmx
      ladder := hlad
      from_x := hfx
      from_y := hfy
      sub := edAddConstraints_div o.curve hxy o.tE_on_curve.neg }⟩

/-- `base` corresponds to a nonzero group element of odd order, given that the generator does. -/
theorem base_edRep (o : OffsetFacts A t tE) (hg : EdRep A g G) (hG0 : G ≠ 0)
    (hGord : r • G = 0) (hp : EdRep A p P) (hord : r • P = 0) :
    ∃ B : MontGroup A, EdRep A (baseOf g p) B ∧ B ≠ 0 ∧ r • B = 0 := by
  cases hid : isIdentity p
  · exact ⟨P, by simpa [baseOf, hid] using hp, ne_zero_of_not_identity o.curve hp hid, hord⟩
  · exact ⟨G, by simpa [baseOf, hid] using hg, hG0, hGord⟩

/-- **The prover has no freedom in `mul_in_subgroup`.**  If the generator `g` is a nonzero point
of the subgroup, two accepted witnesses for the same input point and scalar bits are equal. -/
theorem mul_in_subgroup_witness_unique (o : OffsetFacts A t tE) (hr : Odd r)
    (hg : EdRep A g G) (hG0 : G ≠ 0) (hGord : r • G = 0) (hp : EdRep A p P)
    (hord : r • P = 0) (hbits : w.steps.map Step.bit = w'.steps.map Step.bit)
    (hc : MulConstraints A t tE g p b₀ w) (hc' : MulConstraints A t tE g p b₀ w') : w = w' := by
  obtain ⟨B, hB, hB0, hBord⟩ := base_edRep o hg hG0 hGord hp hord
  exact base_witness_unique o hr hB hB0 hBord hbits hc hc'

/-- **Completeness of `mul_in_subgroup`.**  If the generator `g` is a nonzero point of the
subgroup, then for every input point of the subgroup (the identity included) and every scalar
an accepted witness exists. -/
theorem mul_in_subgroup_complete (o : OffsetFacts A t tE) (hr : Odd r)
    (hg : EdRep A g G) (hG0 : G ≠ 0) (hGord : r • G = 0) (hp : EdRep A p P)
    (hord : r • P = 0) (b₀ : Bool) (bs : List Bool) :
    ∃ w : Witness F, w.steps.map Step.bit = bs ∧ MulConstraints A t tE g p b₀ w := by
  obtain ⟨B, hB, hB0, hBord⟩ := base_edRep o hg hG0 hGord hp hord
  exact base_complete o hr hB hB0 hBord b₀ bs

end BabyJubJub.NoirLadderProof
