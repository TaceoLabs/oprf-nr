import BabyJubJubNoirLadderProof.Spec.BabyJubJub
import BabyJubJubNoirLadderProof.Proof.Circuit
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum

/-!
# Proof, step 5: the BabyJubJub constants

The constants satisfy the hypotheses of the generic development (`curveFacts`, `offsetFacts`):
`d` and `a * d` are non-residues and the offset's `u` coordinate `7` is a non-residue (Euler's
criterion, evaluated by `reduce_mod_char`), `a` has an explicit square root, the offset lies on
the Montgomery curve and `(OFFSET_X, OFFSET_Y)` is its Edwards image.

The generator is on the curve and is not the identity, so it stands for a nonzero group element
(`exists_generator`).

The only hypothesis is that `Q` is prime (`[Fact (Nat.Prime Q)]`).
-/

namespace BabyJubJub.NoirLadderProof

/-- `(Q - 1) / 2`. -/
local notation "Qhalf" =>
  (10944121435919637611123202872628637544274182200208017171849102093287904247808 : ℕ)

theorem R_odd : Odd R := by decide

variable [Fact (Nat.Prime Q)]

/-- A square root of `a = 168700`. -/
def sqrtA : Fq := 7214280148105020021932206872019688659210616427216992810330019057549499971851

theorem two_ne_zero_fq : (2 : Fq) ≠ 0 := fun h =>
  absurd ((ZMod.natCast_eq_zero_iff 2 Q).mp (by exact_mod_cast h)) (by decide)

/-- Euler's criterion: an element whose `(Q - 1) / 2`-th power is `-1` is not a square. -/
theorem not_isSquare_of_pow {a : Fq} (h : a ^ Qhalf = -1) : ¬IsSquare a := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide)] at h
    exact two_ne_zero_fq (by linear_combination (2 : Fq) * h)
  rw [ZMod.euler_criterion Q ha, show Q / 2 = Qhalf by norm_num, h]
  exact fun h1 => two_ne_zero_fq (by linear_combination -h1)

/-- `d = 168696` and `A^2 - 4 = a * d` are quadratic non-residues, `a = 168700` is a square. -/
theorem curveFacts : CurveFacts montA where
  two_ne_zero := two_ne_zero_fq
  d_nonsquare := not_isSquare_of_pow (by simp only [montA]; reduce_mod_char)
  a_square := ⟨sqrtA, by simp only [montA, sqrtA]; reduce_mod_char⟩
  disc_nonsquare := not_isSquare_of_pow (by simp only [montA]; reduce_mod_char)

/-- The offset is on the Montgomery curve, `OFFSET_U = 7` is a non-residue, and
`(OFFSET_X, OFFSET_Y)` is the offset's Edwards image. -/
theorem offsetFacts : OffsetFacts montA offsetM offsetE where
  curve := curveFacts
  t_on_curve := by simp only [montA, offsetM]; reduce_mod_char
  t_nonsquare := not_isSquare_of_pow (by simp only [offsetM]; reduce_mod_char)
  tE_x := by simp only [offsetM, offsetE]; reduce_mod_char
  tE_y := by simp only [offsetM, offsetE]; reduce_mod_char

theorem generator_on_curve : EdOnCurve montA generatorE := by
  simp only [EdOnCurve, montA, generatorE]
  reduce_mod_char

/-- The generator stands for a nonzero group element. -/
theorem exists_generator : ∃ G : MontGroup montA, EdRep montA generatorE G ∧ G ≠ 0 := by
  obtain ⟨G, hg⟩ := exists_edRep_of_on_curve curveFacts generator_on_curve
  refine ⟨G, hg, ?_⟩
  rintro rfl
  have h := congrArg EPoint.x (hg.point_unique curveFacts edRep_identity)
  exact absurd ((ZMod.natCast_eq_zero_iff _ Q).mp (by exact_mod_cast h)) (by norm_num)

end BabyJubJub.NoirLadderProof
