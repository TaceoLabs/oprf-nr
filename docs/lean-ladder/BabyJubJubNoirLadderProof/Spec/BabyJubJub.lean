import BabyJubJubNoirLadderProof.Spec.Group
import Mathlib.Algebra.Field.ZMod

/-!
# Specification, part 3: the BabyJubJub constants

The constants of `babyjubjub/src/lib.nr` and `babyjubjub/src/montgomery.nr` over `ZMod Q`, where
`Q` is the BN254 scalar field modulus.  This file contains definitions only.
-/

namespace BabyJubJub.NoirLadderProof

/-- The BN254 scalar field modulus, the modulus of the Noir `Field`.  It is a notation for the
literal, not a definition, so that `reduce_mod_char` can compute modulo it. -/
scoped notation "Q" =>
  (21888242871839275222246405745257275088548364400416034343698204186575808495617 : ℕ)

/-- The Noir `Field`. -/
scoped notation "Fq" => ZMod Q

/-- `BABYJUBJUB_Fr`, the order of the prime-order subgroup. -/
abbrev R : ℕ := 2736030358979909402780800718157159386076813972158567259200215660948447373041

/-- `MONT_A`.  `BABYJUBJUB_A = MONT_A + 2` and `BABYJUBJUB_D = MONT_A - 2`. -/
def montA : Fq := 168698

/-- `(OFFSET_U, OFFSET_V)`. -/
def offsetM : MPoint Fq :=
  ⟨7, 4258727773875940690362607550498304598101071202821725296872974770776423442226⟩

/-- `(OFFSET_X, OFFSET_Y)`. -/
def offsetE : EPoint Fq :=
  ⟨995203441582195749578291179787384436505546430278305826713579947235728471134,
    5472060717959818805561601436314318772137091100104008585924551046643952123905⟩

/-- `(BABYJUBJUB_GENERATOR_X, BABYJUBJUB_GENERATOR_Y)`. -/
def generatorE : EPoint Fq :=
  ⟨5299619240641551281634865583518297030282874472190772894086521144482721001553,
    16950150798460657717958625567821834550301663161624707787222815936182638968203⟩

variable [Fact (Nat.Prime Q)]

/-- The BabyJubJub group: the points of `v^2 = u^3 + 168698 u^2 + u` over the Noir `Field`. -/
abbrev CurveGroup : Type := MontGroup montA

/-- The Edwards point `e` corresponds to the group element `X`. -/
abbrev Corresponds (e : EPoint Fq) (X : CurveGroup) : Prop :=
  EdRep montA e X

/-- The constraints of `mul_in_subgroup(p, bits)` on BabyJubJub, except the on-curve and
subgroup checks on `base`.  `b₀` is `bits[0]`; the witness `w` holds the remaining bits and the
hints of the ladder and of the final subtraction. -/
abbrev BabyJubJubMulConstraints (p : EPoint Fq) (b₀ : Bool) (w : Witness Fq) : Prop :=
  MulConstraints montA offsetM offsetE generatorE p b₀ w

end BabyJubJub.NoirLadderProof
