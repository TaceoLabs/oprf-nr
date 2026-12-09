/-!
Proof for the 254-bit decomposition `to_le_bits_254` in
`babyjubjub/src/field.nr`, which feeds `BabyJubJubPoint::scalar_mul_base_field`.

`Field::to_le_bits` of the Noir standard library compares the 254 bits against
the modulus bit by bit.  `to_le_bits_254` instead takes the bits and one
`borrow` bit as an unconstrained hint and checks, in
`assert_canonical_le_bits_254`,

  `lo + hi * 2^128 == x`,
  `MODULUS_M1_LO - lo + borrow * 2^128` fits in 128 bits,
  `MODULUS_M1_HI - hi - borrow` fits in 128 bits,

where `lo` and `hi` are the low 128 and high 126 bits recomposed in the field.

This file transcribes that arithmetic and proves that the constraints accept a
hint exactly when the bits are the canonical binary digits of `x` and `borrow`
is the comparison `lo > MODULUS_M1_LO` (`noirAssertCanonical_iff`).  Hence

- soundness: every accepted hint carries the bits `x.testBit i`, so the bits of
  `x + Q` are rejected for either value of `borrow`;
- completeness: the hint computed by `le_bits_hint` is accepted for every `x`;
- the prover has no freedom: bits and `borrow` are determined by `x`.

Noir `Field` values are canonical representatives below `Q`, so field `+`, `-`
and `*` are modeled as arithmetic modulo `Q` on natural numbers.  `Q` is the
modulus called `p` in the comments of `field.nr`.

The file is self-contained: it imports nothing, and the theorems depend only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Closed computations are checked by the kernel with `decide`, not
`native_decide`.
-/

namespace BabyJubJub.NoirBitDecompositionProof

/-! ## Constants and field arithmetic -/

/-- The Noir field modulus, the order of the BN254 scalar field. -/
def Q : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- `MODULUS_M1_LO`. -/
def ModulusM1Lo : Nat := 53438638232309528389504892708671455232

/-- `MODULUS_M1_HI`. -/
def ModulusM1Hi : Nat := 64323764613183177041862057485226039389

/-- `TWO_POW_128`. -/
def TwoPow128 : Nat := 0x100000000000000000000000000000000

/-- Field addition on canonical representatives. -/
def fadd (a b : Nat) : Nat := (a + b) % Q

/-- Field subtraction on canonical representatives (`b ≤ Q`). -/
def fsub (a b : Nat) : Nat := (a + (Q - b)) % Q

/-- Field multiplication on canonical representatives. -/
def fmul (a b : Nat) : Nat := a * b % Q

theorem q_pos : 0 < Q := by decide

/-- Reducing a value below `2 * Q` subtracts `Q` at most once. -/
theorem mod_q_cases (a : Nat) (h : a < 2 * Q) :
    (a < Q ∧ a % Q = a) ∨ (Q ≤ a ∧ a % Q = a - Q) := by
  by_cases hlt : a < Q
  · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem twoPow128_eq : TwoPow128 = 2 ^ 128 := by decide

/-- The limbs are the exact split of `Q - 1` at bit 128, over the integers. -/
theorem modulus_limbs_recompose : ModulusM1Hi * 2 ^ 128 + ModulusM1Lo = Q - 1 := by decide

theorem modulusM1Lo_lt : ModulusM1Lo < 2 ^ 128 := by decide

theorem modulusM1Hi_lt : ModulusM1Hi < 2 ^ 126 := by decide

/-- The `static_assert` of the Noir code,
`MODULUS_M1_HI * TWO_POW_128 + MODULUS_M1_LO == -1`, holds. -/
theorem noir_static_assert_holds :
    fadd (fmul ModulusM1Hi TwoPow128) ModulusM1Lo = fsub 0 1 := by decide

/-- `Q` has exactly 254 bits, so 254 bits can encode both `x` and `x + Q` for
small `x`: the comparison against `Q - 1` is what rules the second one out. -/
theorem q_bit_length : 2 ^ 253 < Q ∧ Q < 2 ^ 254 := by decide

/-! ## Limb recomposition -/

/-- State `(acc, pow)` after `n` iterations, starting from `(0, 1)`, of the
Noir loop body

  `acc += (bits[i] as Field) * pow; pow *= 2;`

for `i = start, start + 1, ...`.  `assert_canonical_le_bits_254` runs it for
`0..128` (`lo`) and, with `pow` reset to `1`, for `128..254` (`hi`). -/
def limbLoop (bits : Nat → Bool) (start : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let state := limbLoop bits start n
    (fadd state.1 (fmul (bits (start + n)).toNat state.2), fmul state.2 2)

/-- The integer `sum_{j < n} bits[start + j] * 2^j`. -/
def bitsValue (bits : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsValue bits start n + (bits (start + n)).toNat * 2 ^ n

theorem bitsValue_lt (bits : Nat → Bool) (start n : Nat) :
    bitsValue bits start n < 2 ^ n := by
  induction n with
  | zero => simp [bitsValue]
  | succ n ih =>
    have hbit := Bool.toNat_le (bits (start + n))
    have hmul : (bits (start + n)).toNat * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hbit
    simp only [bitsValue, Nat.pow_succ]
    omega

/-- As long as `2^n` stays below the modulus, the field loop never wraps: it
computes the integer value of the bits and the integer power of two. -/
theorem limbLoop_eq (bits : Nat → Bool) (start : Nat) :
    ∀ n : Nat, 2 ^ n < Q → limbLoop bits start n = (bitsValue bits start n, 2 ^ n) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hpow
    have hpow' : 2 ^ n * 2 < Q := by rwa [Nat.pow_succ] at hpow
    have hlt := bitsValue_lt bits start n
    have hbit := Bool.toNat_le (bits (start + n))
    have hmul : (bits (start + n)).toNat * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hbit
    have ih' := ih (by omega)
    simp only [limbLoop, ih', bitsValue, fadd, fmul, Nat.pow_succ]
    rw [Nat.mod_eq_of_lt (a := (bits (start + n)).toNat * 2 ^ n) (by omega),
      Nat.mod_eq_of_lt (a := 2 ^ n * 2) hpow', Nat.mod_eq_of_lt (by omega)]

theorem bitsValue_split (bits : Nat → Bool) (start m n : Nat) :
    bitsValue bits start (m + n) =
      bitsValue bits start m + 2 ^ m * bitsValue bits (start + m) n := by
  induction n with
  | zero => simp [bitsValue]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [bitsValue, ih, Nat.pow_add, Nat.mul_add, Nat.add_assoc]
    congr 2
    rw [Nat.mul_comm (bits (start + (m + n))).toNat, Nat.mul_assoc,
      Nat.mul_comm (bits (start + (m + n))).toNat]

/-- The bits of a recomposed value are the bits it was recomposed from. -/
theorem testBit_bitsValue (bits : Nat → Bool) (n i : Nat) (hi : i < n) :
    (bitsValue bits 0 n).testBit i = bits i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := bitsValue_lt bits 0 n
    have hshape : bitsValue bits 0 (n + 1) = 2 ^ n * (bits n).toNat + bitsValue bits 0 n := by
      simp only [bitsValue, Nat.zero_add]
      rw [Nat.mul_comm, Nat.add_comm]
    rw [hshape, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hin : i < n
    · rw [if_pos hin]
      exact ih hin
    · have hieq : i = n := by omega
      subst hieq
      rw [if_neg hin, Nat.sub_self]
      cases bits i <;> rfl

/-- Recomposing the binary digits of `x` gives `x` reduced to `n` bits. -/
theorem bitsValue_testBit (x n : Nat) :
    bitsValue (fun i => x.testBit i) 0 n = x % 2 ^ n := by
  induction n with
  | zero => simp [bitsValue, Nat.mod_one]
  | succ n ih =>
    simp only [bitsValue, ih, Nat.zero_add, Nat.toNat_testBit]
    rw [Nat.mod_pow_succ, Nat.mul_comm]

/-! ## The constraints -/

/-- Transcription of the constraints of `assert_canonical_le_bits_254(x, bits,
borrow)`.  `assert_max_bit_size::<128>()` is the range check `< 2^128`.

`bits` has type `[bool; 254]` in Noir; only the entries below 254 of the
function are read.  The casts `bits[i] as Field` and `borrow as Field` are
`Bool.toNat`. -/
def noirAssertCanonical (x : Nat) (bits : Nat → Bool) (borrow : Bool) : Prop :=
  let lo := (limbLoop bits 0 128).1
  let hi := (limbLoop bits 128 126).1
  fadd lo (fmul hi TwoPow128) = x ∧
    fadd (fsub ModulusM1Lo lo) (fmul borrow.toNat TwoPow128) < 2 ^ 128 ∧
      fsub (fsub ModulusM1Hi hi) borrow.toNat < 2 ^ 128

theorem noir_lo_eq (bits : Nat → Bool) :
    (limbLoop bits 0 128).1 = bitsValue bits 0 128 := by
  rw [limbLoop_eq bits 0 128 (by decide)]

theorem noir_hi_eq (bits : Nat → Bool) :
    (limbLoop bits 128 126).1 = bitsValue bits 128 126 := by
  rw [limbLoop_eq bits 128 126 (by decide)]

/-- The recomposition constraint over the integers: `lo + hi * 2^128` is
below `2 * Q`, so it only pins the value down to `x` or `x + Q`. -/
theorem recompose_iff (x lo hi : Nat) (hlo : lo < 2 ^ 128) (hhi : hi < 2 ^ 126) :
    fadd lo (fmul hi TwoPow128) = x ↔
      x < Q ∧ (lo + hi * 2 ^ 128 = x ∨ lo + hi * 2 ^ 128 = x + Q) := by
  simp only [fadd, fmul, twoPow128_eq, Nat.add_mod_mod, Q]
  omega

/-- The two range checks over the integers.  A wrapped difference lands above
`Q - 2^128` and fails the range check, so the low check forces `borrow` to be
the comparison `lo > MODULUS_M1_LO`, and the high check then forces
`hi:lo ≤ Q - 1`. -/
theorem range_checks_iff (lo hi : Nat) (borrow : Bool)
    (hlo : lo < 2 ^ 128) (hhi : hi < 2 ^ 126) :
    (fadd (fsub ModulusM1Lo lo) (fmul borrow.toNat TwoPow128) < 2 ^ 128 ∧
        fsub (fsub ModulusM1Hi hi) borrow.toNat < 2 ^ 128) ↔
      (borrow = decide (ModulusM1Lo < lo) ∧ lo + hi * 2 ^ 128 < Q) := by
  have hborrow := Bool.toNat_le borrow
  have hmul : fmul borrow.toNat TwoPow128 = borrow.toNat * 2 ^ 128 := by
    cases borrow <;> decide
  -- Each of the four reductions is of a value below `2 * Q`.
  have h1 := mod_q_cases (ModulusM1Lo + (Q - lo)) (by simp only [ModulusM1Lo, Q]; omega)
  have h2 := mod_q_cases (ModulusM1Hi + (Q - hi)) (by simp only [ModulusM1Hi, Q]; omega)
  have h3 := mod_q_cases ((ModulusM1Lo + (Q - lo)) % Q + borrow.toNat * 2 ^ 128) (by
    have hlt := Nat.mod_lt (ModulusM1Lo + (Q - lo)) q_pos
    simp only [Q] at hlt ⊢
    omega)
  have h4 := mod_q_cases ((ModulusM1Hi + (Q - hi)) % Q + (Q - borrow.toNat)) (by
    have hlt := Nat.mod_lt (ModulusM1Hi + (Q - hi)) q_pos
    simp only [Q] at hlt ⊢
    omega)
  simp only [fadd, fsub, hmul]
  generalize (ModulusM1Lo + (Q - lo)) % Q = lowDiff at h1 h3 ⊢
  generalize (ModulusM1Hi + (Q - hi)) % Q = highDiff at h2 h4 ⊢
  generalize (lowDiff + borrow.toNat * 2 ^ 128) % Q = lowCheck at h3 ⊢
  generalize (highDiff + (Q - borrow.toNat)) % Q = highCheck at h4 ⊢
  by_cases hcmp : ModulusM1Lo < lo <;> cases borrow <;>
    simp only [hcmp, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and, iff_false] <;>
    simp only [ModulusM1Lo, ModulusM1Hi, Q, Bool.toNat_false, Bool.toNat_true] at * <;>
    omega

/-- **Exact characterization of the accepted hints.**  The constraints hold
exactly when the 254 bits recompose to `x` over the integers, without wrapping
around the modulus, and `borrow` is the comparison of the low limb against
`MODULUS_M1_LO`. -/
theorem noirAssertCanonical_iff (x : Nat) (bits : Nat → Bool) (borrow : Bool) :
    noirAssertCanonical x bits borrow ↔
      (x < Q ∧ bitsValue bits 0 254 = x ∧
        borrow = decide (ModulusM1Lo < bitsValue bits 0 128)) := by
  have hlo := bitsValue_lt bits 0 128
  have hhi := bitsValue_lt bits 128 126
  have hsplit : bitsValue bits 0 254 =
      bitsValue bits 0 128 + bitsValue bits 128 126 * 2 ^ 128 := by
    rw [show 254 = 128 + 126 from rfl, bitsValue_split, Nat.zero_add, Nat.mul_comm]
  simp only [noirAssertCanonical, noir_lo_eq, noir_hi_eq]
  rw [recompose_iff _ _ _ hlo hhi, range_checks_iff _ _ _ hlo hhi, hsplit]
  constructor
  · rintro ⟨⟨hx, hv⟩, hb, hq⟩
    exact ⟨hx, by omega, hb⟩
  · rintro ⟨hx, hv, hb⟩
    exact ⟨⟨hx, Or.inl hv⟩, hb, by omega⟩

/-! ## Main theorems -/

/-- **Soundness.**  Every hint accepted by the constraints carries the
canonical binary digits of `x`: the same bits `x.to_le_bits()` returns. -/
theorem accepted_bits_are_canonical (x : Nat) (bits : Nat → Bool) (borrow : Bool)
    (h : noirAssertCanonical x bits borrow) :
    ∀ i : Nat, i < 254 → bits i = x.testBit i := by
  intro i hi
  have hv := ((noirAssertCanonical_iff x bits borrow).mp h).2.1
  rw [← hv, testBit_bitsValue bits 254 i hi]

/-- An accepted `x` is a canonical field element and its bits recompose to it
over the integers. -/
theorem accepted_bits_recompose (x : Nat) (bits : Nat → Bool) (borrow : Bool)
    (h : noirAssertCanonical x bits borrow) :
    x < Q ∧ bitsValue bits 0 254 = x :=
  ⟨((noirAssertCanonical_iff x bits borrow).mp h).1,
    ((noirAssertCanonical_iff x bits borrow).mp h).2.1⟩

/-- The non-canonical decomposition, the bits of `x + Q`, satisfies the
recomposition constraint but is rejected for either value of `borrow`. -/
theorem non_canonical_bits_rejected (x : Nat) (bits : Nat → Bool) (borrow : Bool)
    (hbits : bitsValue bits 0 254 = x + Q) :
    ¬ noirAssertCanonical x bits borrow := by
  intro h
  have hv := ((noirAssertCanonical_iff x bits borrow).mp h).2.1
  have hq : 0 < Q := by decide
  omega

/-- A wrong `borrow` is rejected even with the canonical bits. -/
theorem wrong_borrow_rejected (x : Nat) (bits : Nat → Bool) (borrow : Bool)
    (hborrow : borrow ≠ decide (ModulusM1Lo < bitsValue bits 0 128)) :
    ¬ noirAssertCanonical x bits borrow :=
  fun h => hborrow ((noirAssertCanonical_iff x bits borrow).mp h).2.2

/-- The hint computed by `le_bits_hint`: the bits of `x` and the comparison of
its low 128 bits against `MODULUS_M1_LO`. -/
def honestBits (x : Nat) : Nat → Bool := fun i => x.testBit i

def honestBorrow (x : Nat) : Bool := decide (ModulusM1Lo < x % 2 ^ 128)

/-- **Completeness.**  For every field element the hint of `le_bits_hint` is
accepted, so `to_le_bits_254` never fails for an honest prover. -/
theorem honest_hint_accepted (x : Nat) (hx : x < Q) :
    noirAssertCanonical x (honestBits x) (honestBorrow x) := by
  have hq := q_bit_length.2
  rw [noirAssertCanonical_iff]
  refine ⟨hx, ?_, ?_⟩
  · unfold honestBits
    rw [bitsValue_testBit, Nat.mod_eq_of_lt (by omega)]
  · unfold honestBits honestBorrow
    rw [bitsValue_testBit]

/-- **The prover has no freedom.**  Two hints accepted for the same `x` agree
on every bit and on `borrow`. -/
theorem accepted_hint_unique (x : Nat) (bits bits' : Nat → Bool) (borrow borrow' : Bool)
    (h : noirAssertCanonical x bits borrow) (h' : noirAssertCanonical x bits' borrow') :
    (∀ i : Nat, i < 254 → bits i = bits' i) ∧ borrow = borrow' := by
  have hbits : ∀ i : Nat, i < 254 → bits i = bits' i := by
    intro i hi
    rw [accepted_bits_are_canonical x bits borrow h i hi,
      accepted_bits_are_canonical x bits' borrow' h' i hi]
  refine ⟨hbits, ?_⟩
  have hlo : bitsValue bits 0 128 = bitsValue bits' 0 128 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 128
    · rw [testBit_bitsValue bits 128 i hi, testBit_bitsValue bits' 128 i hi]
      exact hbits i (by omega)
    · have hle : 2 ^ 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bitsValue_lt bits 0 128) hle),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bitsValue_lt bits' 0 128) hle)]
  rw [((noirAssertCanonical_iff x bits borrow).mp h).2.2,
    ((noirAssertCanonical_iff x bits' borrow').mp h').2.2, hlo]

/-- `to_le_bits_254(x)` returns the hinted bits after asserting the
constraints.  Whatever hint the prover supplies, an accepting execution returns
exactly the canonical 254 little-endian bits of `x`, and one exists for every
field element. -/
theorem to_le_bits_254_correct (x : Nat) (hx : x < Q) :
    (∃ bits borrow, noirAssertCanonical x bits borrow) ∧
      ∀ bits borrow, noirAssertCanonical x bits borrow →
        ∀ i : Nat, i < 254 → bits i = x.testBit i :=
  ⟨⟨honestBits x, honestBorrow x, honest_hint_accepted x hx⟩,
    fun bits borrow h => accepted_bits_are_canonical x bits borrow h⟩

/-! ## Concrete cases

The boundary cases exercised by the Noir tests. -/

/-- The bits of `Q` itself, the non-canonical decomposition of `0`. -/
def bitsOfQ : Nat → Bool := fun i => Q.testBit i

theorem bitsOfQ_recompose : bitsValue bitsOfQ 0 254 = 0 + Q := by
  unfold bitsOfQ
  rw [bitsValue_testBit, Nat.zero_add, Nat.mod_eq_of_lt q_bit_length.2]

/-- `test_canonical_rejects_p_with_borrow` and
`test_canonical_rejects_p_without_borrow`. -/
theorem bits_of_q_rejected (borrow : Bool) : ¬ noirAssertCanonical 0 bitsOfQ borrow :=
  non_canonical_bits_rejected 0 bitsOfQ borrow bitsOfQ_recompose

/-- `Q - 1`, the largest field element, is accepted without a borrow. -/
theorem q_minus_one_accepted :
    noirAssertCanonical (Q - 1) (honestBits (Q - 1)) false := by
  have h := honest_hint_accepted (Q - 1) (by decide)
  have hb : honestBorrow (Q - 1) = false := by decide
  rwa [hb] at h

/-- `test_canonical_rejects_wrong_borrow_at_lo_limit`: at `lo = MODULUS_M1_LO`
the borrow must be clear. -/
theorem lo_limit_borrow : honestBorrow ModulusM1Lo = false := by decide

/-- `test_canonical_rejects_wrong_borrow_above_lo_limit`: at
`lo = MODULUS_M1_LO + 1` the borrow must be set. -/
theorem above_lo_limit_borrow : honestBorrow (ModulusM1Lo + 1) = true := by decide

end BabyJubJub.NoirBitDecompositionProof
