import Mathlib.Algebra.Field.Basic

/-!
# Specification, part 1: the circuit

A transcription, operation by operation, of `montgomery::mul_in_subgroup` and of the functions it
calls, over an arbitrary field `F` (the Noir `Field`).  One thing is left out: the two
preconditions on the input, on the curve and in the subgroup, which the constructors of
`BabyJubJubPointInSubgroup` assert.  They are hypotheses of the
theorems, not constraints of the model (`EdOnCurve` is transcribed to state the first one).  For each Noir function there is a
definition of the value it returns and a definition of the constraints it asserts.  Hints
returned by unconstrained code are plain arguments, so nothing about how they are computed is
assumed.

This file contains definitions only.  It is the part of the development that has to be compared
against the Noir source.
-/

namespace BabyJubJub.NoirLadderProof

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## `field.nr` -/

/-- `b as Field`. -/
def bitF (b : Bool) : F := if b then 1 else 0

/-- `cmux(cond, if_true, if_false) = if_false + cond * (if_true - if_false)`. -/
def cmux (c : Bool) (ifTrue ifFalse : F) : F :=
  ifFalse + bitF c * (ifTrue - ifFalse)

/-! ## `montgomery.nr`: checked point operations -/

/-- The Noir struct `MontgomeryPoint`. -/
@[ext]
structure MPoint (F : Type*) where
  u : F
  v : F

/-- The point returned by `add_checked(p, q, l)` (`MONT_B = 1`). -/
def addChecked (A : F) (p q : MPoint F) (l : F) : MPoint F :=
  let u := 1 * l * l - A - p.u - q.u
  ⟨u, l * (p.u - u) - p.v⟩

/-- The constraint asserted by `add_checked(p, q, l)`. -/
def AddConstraint (p q : MPoint F) (l : F) : Prop :=
  l * (q.u - p.u) = q.v - p.v

/-- The point returned by `double_checked(p, l)`. -/
def doubleChecked (A : F) (p : MPoint F) (l : F) : MPoint F :=
  let u := 1 * l * l - A - 2 * p.u
  ⟨u, l * (p.u - u) - p.v⟩

/-- The constraint asserted by `double_checked(p, l)`. -/
def DoubleConstraint (A : F) (p : MPoint F) (l : F) : Prop :=
  l * 2 * 1 * p.v = 3 * (p.u * p.u) + 2 * A * p.u + 1

/-! ## `lib.nr`: twisted Edwards points -/

/-- The Noir struct `BabyJubJubPoint`. -/
@[ext]
structure EPoint (F : Type*) where
  x : F
  y : F

/-- `BabyJubJubPoint::is_on_curve` with `a = A + 2` and `d = A - 2`. -/
def EdOnCurve (A : F) (e : EPoint F) : Prop :=
  (A + 2) * e.x * e.x + e.y * e.y = 1 + (A - 2) * e.x * e.x * e.y * e.y

/-- The two constraints asserted by `BabyJubJubPoint::add(e₁, e₂)` on its hint `o`. -/
structure EdAddConstraints (A : F) (e₁ e₂ o : EPoint F) : Prop where
  y_eq : o.y * (1 - (A - 2) * ((e₁.x * e₂.y) * (e₁.y * e₂.x))) =
    (-(A + 2) * e₁.x + e₁.y) * (e₂.x + e₂.y) + (A + 2) * (e₁.x * e₂.y) - e₁.y * e₂.x
  x_eq : o.x * (1 + (A - 2) * ((e₁.x * e₂.y) * (e₁.y * e₂.x))) = e₁.x * e₂.y + e₁.y * e₂.x

/-- `BabyJubJubPoint::is_identity`: `(x == 0) & (y == 1)`. -/
def isIdentity (p : EPoint F) : Bool :=
  decide (p.x = 0) && decide (p.y = 1)

/-! ## `montgomery.nr`: the signed-digit ladder

The arrays are reshaped: `bits[0]` and `add_slopes[0]` are separate arguments, and `steps[i - 1]`
holds `bits[i]`, `add_slopes[i]` and `dbl_slopes[i - 1]`. -/

/-- The data of loop iteration `i` (for `i` in `1..N`): the scalar bit `bits[i]` and the two hints
`add_slopes[i]` and `dbl_slopes[i - 1]`. -/
@[ext]
structure Step (F : Type*) where
  bit : Bool
  addSlope : F
  dblSlope : F

/-- The addend `MontgomeryPoint { u: d.u, v: (2 * bits[i] - 1) * d.v }`. -/
def signedPoint (b : Bool) (d : MPoint F) : MPoint F :=
  ⟨d.u, (2 * bitF b - 1) * d.v⟩

/-- One loop iteration on the state `(acc, d)`:
`acc = add_checked(acc, ±d, add_slopes[i]); d = double_checked(d, dbl_slopes[i - 1])`. -/
def stepState (A : F) (s : MPoint F × MPoint F) (st : Step F) : MPoint F × MPoint F :=
  (addChecked A s.1 (signedPoint st.bit s.2) st.addSlope, doubleChecked A s.2 st.dblSlope)

/-- The two constraints asserted by one loop iteration. -/
def StepConstraints (A : F) (s : MPoint F × MPoint F) (st : Step F) : Prop :=
  AddConstraint s.1 (signedPoint st.bit s.2) st.addSlope ∧ DoubleConstraint A s.2 st.dblSlope

/-- The state after the loop. -/
def loopState (A : F) : MPoint F × MPoint F → List (Step F) → MPoint F × MPoint F
  | s, [] => s
  | s, st :: rest => loopState A (stepState A s st) rest

/-- All constraints asserted by the loop. -/
def LoopConstraints (A : F) : MPoint F × MPoint F → List (Step F) → Prop
  | _, [] => True
  | s, st :: rest => StepConstraints A s st ∧ LoopConstraints A (stepState A s st) rest

/-- The accumulator before the loop: `T` if `bits[0]`, else `T - p` computed by
`add_checked(t, -p, add_slopes[0])`. -/
def initAcc (A : F) (t p₀ : MPoint F) (b₀ : Bool) (l₀ : F) : MPoint F :=
  let tMinusP := addChecked A t ⟨p₀.u, -p₀.v⟩ l₀
  ⟨cmux b₀ t.u tMinusP.u, cmux b₀ t.v tMinusP.v⟩

/-- The accumulator after the final `acc = add_checked(acc, d, final_slope)`. -/
def ladderAcc (A : F) (t p₀ : MPoint F) (b₀ : Bool) (l₀ : F) (steps : List (Step F)) (lf : F) :
    MPoint F :=
  let s := loopState A (initAcc A t p₀ b₀ l₀, p₀) steps
  addChecked A s.1 s.2 lf

/-- Every slope constraint asserted by the Montgomery part of `mul_in_subgroup`. -/
def LadderConstraints (A : F) (t p₀ : MPoint F) (b₀ : Bool) (l₀ : F) (steps : List (Step F))
    (lf : F) : Prop :=
  AddConstraint t ⟨p₀.u, -p₀.v⟩ l₀ ∧
    LoopConstraints A (initAcc A t p₀ b₀ l₀, p₀) steps ∧
    AddConstraint (loopState A (initAcc A t p₀ b₀ l₀, p₀) steps).1
      (loopState A (initAcc A t p₀ b₀ l₀, p₀) steps).2 lf

/-- The value of little-endian bits. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

/-! ## `montgomery.nr`: `mul_in_subgroup` -/

/-- `base`: the generator `g` if `p` is the identity, else `p`. -/
def baseOf (g p : EPoint F) : EPoint F :=
  ⟨cmux (isIdentity p) g.x p.x, cmux (isIdentity p) g.y p.y⟩

/-- The scalar bits `bits[1..N)` (inside `steps`) together with every value returned by the
unconstrained `ladder_hints` and by the unconstrained Edwards addition of the final `subtract`.
`bits[0]` is a separate argument.  The Noir code requires `N >= 2`; the model also allows
`N = 1` (`steps = []`). -/
@[ext]
structure Witness (F : Type*) where
  /-- Montgomery coordinates of `base`. -/
  u₀ : F
  v₀ : F
  /-- `add_slopes[0]`. -/
  l₀ : F
  steps : List (Step F)
  /-- `final_slope`. -/
  lf : F
  /-- Edwards coordinates of the final accumulator. -/
  x : F
  y : F
  /-- Result of the Edwards subtraction. -/
  rx : F
  ry : F

/-- The final Montgomery accumulator. -/
def Witness.acc (A : F) (t : MPoint F) (b₀ : Bool) (w : Witness F) : MPoint F :=
  ladderAcc A t ⟨w.u₀, w.v₀⟩ b₀ w.l₀ w.steps w.lf

/-- The scalar: little-endian value of `bits`. -/
def Witness.scalar (b₀ : Bool) (w : Witness F) : ℕ :=
  bitsToNat (b₀ :: w.steps.map Step.bit)

/-- Every constraint of `mul_in_subgroup` after the two checks on `base`, in program order:
the Montgomery mapping, the ladder slopes, the mapping back, and the Edwards subtraction of the
offset `tE = (OFFSET_X, OFFSET_Y)`.  Here `t = (OFFSET_U, OFFSET_V)`. -/
structure BaseConstraints (A : F) (t : MPoint F) (tE base : EPoint F) (b₀ : Bool)
    (w : Witness F) : Prop where
  map_u : w.u₀ * (1 - base.y) = 1 + base.y
  map_v : w.v₀ * base.x = w.u₀
  ladder : LadderConstraints A t ⟨w.u₀, w.v₀⟩ b₀ w.l₀ w.steps w.lf
  from_x : w.x * (w.acc A t b₀).v = (w.acc A t b₀).u
  from_y : w.y * ((w.acc A t b₀).u + 1) = (w.acc A t b₀).u - 1
  sub : EdAddConstraints A ⟨w.x, w.y⟩ ⟨-tE.x, tE.y⟩ ⟨w.rx, w.ry⟩

/-- The constraints of `mul_in_subgroup(p, bits)` with generator `g`, except the two checks on
`base`: `BaseConstraints` for `base = baseOf g p`. -/
def MulConstraints (A : F) (t : MPoint F) (tE g p : EPoint F) (b₀ : Bool) (w : Witness F) :
    Prop :=
  BaseConstraints A t tE (baseOf g p) b₀ w

/-- The point returned by `mul_in_subgroup`: the identity if `p` is the identity. -/
def mulOutput (p : EPoint F) (w : Witness F) : EPoint F :=
  ⟨cmux (isIdentity p) 0 w.rx, cmux (isIdentity p) 1 w.ry⟩

end BabyJubJub.NoirLadderProof
