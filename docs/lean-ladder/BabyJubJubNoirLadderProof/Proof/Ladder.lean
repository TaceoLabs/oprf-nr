import BabyJubJubNoirLadderProof.Proof.Curve
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Proof, step 2: the signed-digit ladder

For a base point `P` in a subgroup of odd order and an offset point `T` whose `u` coordinate is
not a square:

* no addition in the ladder ever sees two points with the same `u` coordinate, and no doubling
  ever sees a point with `v = 0` (`LadderCtx.u_ne`, `LadderCtx.v_ne_zero`);
* hence every accepted set of slope hints computes `T + k • P` (`LadderCtx.ladder_sound`);
* the constraints hold exactly for the honest slope hints (`LadderCtx.ladder_iff`), so the hints
  are unique (`LadderCtx.ladder_hints_unique`) and exist (`LadderCtx.ladder_complete`).
-/

set_option linter.unusedSectionVars false

namespace BabyJubJub.NoirLadderProof

open WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F]

@[simp] theorem cmux_true (a b : F) : cmux true a b = a := by simp [cmux, bitF]

@[simp] theorem cmux_false (a b : F) : cmux false a b = b := by simp [cmux, bitF]

/-! ## Scalar recoding -/

/-- `sum e_i 2^i` with signed digits `e_i = 2 b_i - 1`, indexed from `0` over the list.  The list
is `bits[1..N)`, so in the indexing of the Noir comment this is `sum e_i 2^(i-1)`. -/
def signedSum : List Bool → ℤ
  | [] => 0
  | b :: bs => (2 * (b.toNat : ℤ) - 1) + 2 * signedSum bs

/-- The recoding identity behind the ladder: `sum e_i 2^i + 2^n = 1 + 2 * sum b_i 2^i`. -/
theorem signedSum_add_pow (bs : List Bool) :
    signedSum bs + 2 ^ bs.length = 1 + 2 * (bitsToNat bs : ℤ) := by
  induction bs with
  | nil => simp [signedSum, bitsToNat]
  | cons b bs ih =>
    simp only [signedSum, bitsToNat, List.length_cons, pow_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    linarith

/-- `k = (b_0 - 1) + sum_{i >= 1} e_i 2^(i-1) + 2^(N-1)`. -/
theorem recoding (b₀ : Bool) (bs : List Bool) :
    ((b₀.toNat : ℤ) - 1) + signedSum bs + 2 ^ bs.length = (bitsToNat (b₀ :: bs) : ℤ) := by
  have := signedSum_add_pow bs
  simp only [bitsToNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-! ## The ladder invariant -/

variable {A : F} {t p₀ : MPoint F} {T P X D S : MontGroup A} {r : ℕ} {s : MPoint F × MPoint F}
  {b₀ : Bool} {l₀ lf : F} {steps : List (Step F)}

/-- The hypotheses of the ladder: `t` is the offset point `T`, whose `u` coordinate is not a
square, and `r • P = 0` for an odd `r`.  `P` is the point the ladder runs on. -/
structure LadderCtx (A : F) (t : MPoint F) (T P : MontGroup A) (r : ℕ) : Prop where
  curve : CurveFacts A
  repT : Rep A t T
  t_nonsquare : ¬IsSquare t.u
  odd : Odd r
  order : r • P = 0

/-- The ladder invariant: `acc` represents `X` in the coset `T + ⟨P⟩` and `d` represents `D` in
`⟨P⟩`. -/
structure Inv (T P : MontGroup A) (s : MPoint F × MPoint F) (X D : MontGroup A) : Prop where
  acc : Rep A s.1 X
  coset : X - T ∈ AddSubgroup.zmultiples P
  d : Rep A s.2 D
  mem : D ∈ AddSubgroup.zmultiples P

theorem rep_signedPoint {d : MPoint F} (hd : Rep A d D) (b : Bool) :
    Rep A (signedPoint b d) ((2 * (b.toNat : ℤ) - 1) • D) := by
  cases b
  · simpa [signedPoint, bitF] using hd.neg
  · have h : Rep A ⟨d.u, d.v⟩ D := hd
    simpa [signedPoint, bitF, show (2 : F) - 1 = 1 by ring] using h

namespace LadderCtx

/-- Every element of `⟨P⟩` is `(r + 1) / 2` times its double. -/
theorem half (c : LadderCtx A t T P r) (hS : S ∈ AddSubgroup.zmultiples P) :
    S = ((r + 1) / 2) • (S + S) := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hS
  obtain ⟨m, rfl⟩ := c.odd
  have h0 : (2 * m + 1) • n • P = 0 := by rw [smul_comm, c.order, smul_zero]
  have : (m + 1) • (n • P + n • P) = (2 * m + 1) • n • P + n • P := by module
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, this, h0, zero_add]

/-- Every element of `⟨P⟩` is the double of an element of `⟨P⟩`. -/
theorem exists_double (c : LadderCtx A t T P r) (hS : S ∈ AddSubgroup.zmultiples P) :
    ∃ Y ∈ AddSubgroup.zmultiples P, S = Y + Y :=
  ⟨_, AddSubgroup.nsmul_mem _ hS _, by rw [← nsmul_add]; exact c.half hS⟩

/-- `⟨P⟩` has no two-torsion. -/
theorem no_two_torsion (c : LadderCtx A t T P r) (hS : S ∈ AddSubgroup.zmultiples P)
    (h : S + S = 0) : S = 0 := by
  rw [c.half hS, h, smul_zero]

/-- The offset is not in `⟨P⟩`. -/
theorem offset_ne (c : LadderCtx A t T P r) (hS : S ∈ AddSubgroup.zmultiples P) : T ≠ S := by
  obtain ⟨Y, -, rfl⟩ := c.exists_double hS
  exact c.repT.ne_double c.curve c.t_nonsquare Y

/-- The offset is not in `⟨P⟩ + (0, 0)`. -/
theorem offset_ne_add_twoTorsion (c : LadderCtx A t T P r) (hS : S ∈ AddSubgroup.zmultiples P) :
    T ≠ S + twoTorsion c.curve := by
  obtain ⟨Y, -, rfl⟩ := c.exists_double hS
  exact c.repT.ne_two_torsion_add_double c.curve c.t_nonsquare (rep_twoTorsion c.curve) Y

/-- A point of the coset `T + ⟨P⟩` and a point of `⟨P⟩` never share a `u` coordinate, so the
precondition of `add_checked` holds. -/
theorem u_ne (c : LadderCtx A t T P r) (h : Inv T P s X D) : s.1.u ≠ s.2.u := by
  intro hu
  have hX : X ∈ AddSubgroup.zmultiples P := by
    rcases h.acc.eq_or_eq_neg_of_u_eq h.d hu with rfl | rfl
    · exact h.mem
    · exact neg_mem h.mem
  exact c.offset_ne (sub_mem hX h.coset) (by abel)

/-- A point of `⟨P⟩` has `v ≠ 0`, so the precondition of `double_checked` holds. -/
theorem v_ne_zero (c : LadderCtx A t T P r) (h : Inv T P s X D) : s.2.v ≠ 0 := fun hv =>
  h.d.ne_zero (c.no_two_torsion h.mem (h.d.double_eq_zero_of_v_eq_zero hv))

/-- One loop iteration: the accumulator gains `±D` and stays in the coset, `D` doubles. -/
theorem step (c : LadderCtx A t T P r) (h : Inv T P s X D) {st : Step F}
    (hc : StepConstraints A s st) :
    Inv T P (stepState A s st) (X + (2 * (st.bit.toNat : ℤ) - 1) • D) (D + D) :=
  ⟨h.acc.add_checked (rep_signedPoint h.d st.bit) (c.u_ne h) hc.1,
    by rw [add_sub_right_comm]; exact add_mem h.coset (AddSubgroup.zsmul_mem _ h.mem _),
    h.d.double_checked c.curve (c.v_ne_zero h) hc.2, add_mem h.mem h.mem⟩

/-- The loop: any accepted hints lead to `acc = X + (sum e_i 2^i) • D` and `d = 2^n • D`. -/
theorem loop (c : LadderCtx A t T P r) (h : Inv T P s X D) (hc : LoopConstraints A s steps) :
    Inv T P (loopState A s steps) (X + signedSum (steps.map Step.bit) • D)
      ((2 ^ steps.length : ℤ) • D) := by
  induction steps generalizing s X D with
  | nil => simpa [loopState, signedSum] using h
  | cons st rest ih =>
    have e₁ : X + (2 * (st.bit.toNat : ℤ) - 1) • D + signedSum (rest.map Step.bit) • (D + D) =
        X + signedSum ((st :: rest).map Step.bit) • D := by
      simp only [List.map_cons, signedSum]
      module
    have e₂ : (2 ^ rest.length : ℤ) • (D + D) = (2 ^ (st :: rest).length : ℤ) • D := by
      simp only [List.length_cons, pow_succ]
      module
    rw [← e₁, ← e₂]
    exact ih (c.step h hc.1) hc.2

/-- The state `(T, -P)` of the first addition. -/
theorem inv₀ (c : LadderCtx A t T P r) (hp : Rep A p₀ P) :
    Inv T P (t, ⟨p₀.u, -p₀.v⟩) T (-P) :=
  ⟨c.repT, by simp, hp.neg, neg_mem (AddSubgroup.mem_zmultiples P)⟩

/-- The initial accumulator is `T + (b₀ - 1) • P`. -/
theorem init (c : LadderCtx A t T P r) (hp : Rep A p₀ P) (b₀ : Bool)
    (h₀ : AddConstraint t ⟨p₀.u, -p₀.v⟩ l₀) :
    Inv T P (initAcc A t p₀ b₀ l₀, p₀) (T + ((b₀.toNat : ℤ) - 1) • P) P := by
  have hP := AddSubgroup.mem_zmultiples P
  refine ⟨?_, by rw [add_sub_cancel_left]; exact AddSubgroup.zsmul_mem _ hP _, hp, hP⟩
  cases b₀
  · simpa [initAcc] using c.repT.add_checked hp.neg (c.u_ne (c.inv₀ hp)) h₀
  · simpa [initAcc] using c.repT

/-- **Soundness of the Montgomery ladder.**  If `p₀` represents `P` and all slope constraints
hold, the final accumulator represents `T + k • P`, where `k` is the value of the scalar bits. -/
theorem ladder_sound (c : LadderCtx A t T P r) (hp : Rep A p₀ P)
    (h : LadderConstraints A t p₀ b₀ l₀ steps lf) :
    Rep A (ladderAcc A t p₀ b₀ l₀ steps lf) (T + bitsToNat (b₀ :: steps.map Step.bit) • P) := by
  have hI := c.loop (c.init hp b₀ h.1) h.2.1
  have e : T + ((b₀.toNat : ℤ) - 1) • P + signedSum (steps.map Step.bit) • P +
      (2 ^ steps.length : ℤ) • P = T + bitsToNat (b₀ :: steps.map Step.bit) • P := by
    have hk := recoding b₀ (steps.map Step.bit)
    rw [List.length_map] at hk
    rw [← natCast_zsmul, ← hk]
    module
  rw [← e]
  exact hI.acc.add_checked hI.d (c.u_ne hI) h.2.2

/-! ### Uniqueness and existence of the hints -/

/-- The slopes computed by `ladder_hints` for the loop. -/
def honestSteps (A : F) : MPoint F × MPoint F → List Bool → List (Step F)
  | _, [] => []
  | s, b :: bs =>
    let st : Step F :=
      { bit := b
        addSlope := ((signedPoint b s.2).v - s.1.v) / ((signedPoint b s.2).u - s.1.u)
        dblSlope := (3 * (s.2.u * s.2.u) + 2 * A * s.2.u + 1) / (2 * s.2.v) }
    st :: honestSteps A (stepState A s st) bs

theorem honestSteps_bits (s : MPoint F × MPoint F) (bs : List Bool) :
    (honestSteps A s bs).map Step.bit = bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simp [honestSteps, ih]

/-- The loop constraints hold exactly for the honest slopes. -/
theorem loop_iff (c : LadderCtx A t T P r) (h : Inv T P s X D) :
    LoopConstraints A s steps ↔ steps = honestSteps A s (steps.map Step.bit) := by
  induction steps generalizing s X D with
  | nil => simp [LoopConstraints, honestSteps]
  | cons st rest ih =>
    have hst : StepConstraints A s st ↔ st = ⟨st.bit,
        ((signedPoint st.bit s.2).v - s.1.v) / ((signedPoint st.bit s.2).u - s.1.u),
        (3 * (s.2.u * s.2.u) + 2 * A * s.2.u + 1) / (2 * s.2.v)⟩ := by
      rw [StepConstraints, AddConstraint.iff (q := signedPoint st.bit s.2) (c.u_ne h),
        DoubleConstraint.iff c.curve (c.v_ne_zero h), Step.ext_iff]
      simp
    simp only [LoopConstraints, List.map_cons, honestSteps, List.cons.injEq]
    constructor
    · rintro ⟨h₁, h₂⟩
      have e := hst.mp h₁
      exact ⟨e, by rw [← e]; exact (ih (c.step h h₁)).mp h₂⟩
    · rintro ⟨e, h₂⟩
      rw [← e] at h₂
      exact ⟨hst.mpr e, (ih (c.step h (hst.mpr e))).mpr h₂⟩

/-- The ladder constraints hold exactly for the honest slopes. -/
theorem ladder_iff (c : LadderCtx A t T P r) (hp : Rep A p₀ P) :
    LadderConstraints A t p₀ b₀ l₀ steps lf ↔
      l₀ = (-p₀.v - t.v) / (p₀.u - t.u) ∧
      steps = honestSteps A (initAcc A t p₀ b₀ l₀, p₀) (steps.map Step.bit) ∧
      lf = ((loopState A (initAcc A t p₀ b₀ l₀, p₀) steps).2.v -
          (loopState A (initAcc A t p₀ b₀ l₀, p₀) steps).1.v) /
        ((loopState A (initAcc A t p₀ b₀ l₀, p₀) steps).2.u -
          (loopState A (initAcc A t p₀ b₀ l₀, p₀) steps).1.u) := by
  have h₀ := AddConstraint.iff (l := l₀) (p := t) (q := ⟨p₀.u, -p₀.v⟩) (c.u_ne (c.inv₀ hp))
  rw [LadderConstraints, h₀]
  refine and_congr_right fun hl => ?_
  have hI := c.init hp b₀ (h₀.mpr hl)
  rw [c.loop_iff hI]
  exact and_congr_right fun hs => AddConstraint.iff (c.u_ne (c.loop hI ((c.loop_iff hI).mpr hs)))

/-- **The prover has no freedom.**  For a given base point and scalar, any two sets of slope
hints accepted by the constraints are equal. -/
theorem ladder_hints_unique (c : LadderCtx A t T P r) (hp : Rep A p₀ P) {l₀' lf' : F}
    {steps' : List (Step F)} (hbits : steps.map Step.bit = steps'.map Step.bit)
    (h : LadderConstraints A t p₀ b₀ l₀ steps lf)
    (h' : LadderConstraints A t p₀ b₀ l₀' steps' lf') : l₀ = l₀' ∧ steps = steps' ∧ lf = lf' := by
  obtain ⟨rfl, hs, rfl⟩ := (c.ladder_iff hp).mp h
  obtain ⟨rfl, hs', rfl⟩ := (c.ladder_iff hp).mp h'
  obtain rfl : steps = steps' := hs.trans (by rw [hbits]; exact hs'.symm)
  exact ⟨rfl, rfl, rfl⟩

/-- **Completeness of the Montgomery ladder.**  For every base point in the subgroup and every
scalar, slope hints satisfying all constraints exist: the honest slopes of `honestSteps`, whose
denominators are nonzero. -/
theorem ladder_complete (c : LadderCtx A t T P r) (hp : Rep A p₀ P) (b₀ : Bool) (bs : List Bool) :
    ∃ (l₀ : F) (steps : List (Step F)) (lf : F), steps.map Step.bit = bs ∧
      LadderConstraints A t p₀ b₀ l₀ steps lf :=
  ⟨_, _, _, honestSteps_bits _ bs,
    (c.ladder_iff hp).mpr ⟨rfl, by rw [honestSteps_bits], rfl⟩⟩

end LadderCtx

end BabyJubJub.NoirLadderProof
