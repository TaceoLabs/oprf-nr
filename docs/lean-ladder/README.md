# Lean proof of the signed-digit ladder on the Montgomery curve

A Lean 4 proof of `montgomery::mul_in_subgroup` in `babyjubjub/src/montgomery.nr`, the subgroup
scalar multiplication behind `BabyJubJubPointInSubgroup::scalar_mul`, `scalar_mul_bits` and
`scalar_mul_base_field`.

Unlike the Tate proof in `docs/lean`, this development depends on
[Mathlib](https://github.com/leanprover-community/mathlib4). BabyJubJub in Montgomery form,
`v^2 = u^3 + 168698 u^2 + u`, is a Weierstrass curve, and Mathlib proves that the points of a
Weierstrass curve over a field form an abelian group. The proof uses that group as the
reference, so the group law is not an assumption. This development is a separate Lake package so
that the Tate proof stays free of Mathlib.

The algorithm is not the classical two-accumulator Montgomery ladder. It is a signed-digit
double-and-add, least significant bit first, in affine Montgomery coordinates. It keeps one
accumulator `acc` and a running double `d`. The accumulator starts at an offset point `T`, or at
`T - P` when the lowest bit is 0, and is never doubled.

## What is proven

For every base point `P` of the prime-order subgroup and every scalar, written `k` for the value
of the little-endian bits:

- **Soundness** (`babyjubjub_mul_in_subgroup_sound`): for every witness accepted by the
  constraints, whatever the prover supplied, the returned point is `k • P`.
- **No prover freedom** (`babyjubjub_mul_in_subgroup_witness_unique`): two accepted witnesses
  for the same input are equal, so every hint of the ladder and of the final subtraction is
  forced.
- **Completeness** (`babyjubjub_mul_in_subgroup_complete`): an accepted witness exists.

The model contains every constraint of `mul_in_subgroup`. The two preconditions of
`mul_in_subgroup`, that the input is on the curve and in the subgroup, appear as hypotheses. `BabyJubJubPoint::new` asserts the first with `is_on_curve`, and the constructors of
`BabyJubJubPointInSubgroup` assert the second with `check_sub_group`.
The hint of the Tate check inside `check_sub_group` is not part of the witness, so uniqueness and
completeness say nothing about that hint.

Completeness is an existence statement and does not refer to the Noir `ladder_hints`. The
witness built in the proof uses the honest slopes (`honestSteps` in `Proof/Ladder.lean`), and
the proof shows that their denominators are nonzero. We compared `ladder_hints` with
`honestSteps` by hand. Lean does not check that `ladder_hints` computes the same slopes and
never divides by zero.

The statements hold for any number of bits (the Noir code requires at least two), so they cover
both the 251-bit and the 254-bit entry points, including scalars at and above the group order.

## Layout

The definitions that state the result are separate from the proof. To trust the result, read the
three `Spec` files and the theorem statements in `BabyJubJubNoirLadderProof.lean`. Lean checks
the `Proof` files.

| File | Content |
| --- | --- |
| `BabyJubJubNoirLadderProof.lean` | The assumptions, the three main theorems, and the lemmas showing that `Corresponds` is a bijection between the Edwards curve and the group. |
| `Spec/Circuit.lean` | The Noir code transcribed: for each function the value it returns and the constraints it asserts. Definitions only. |
| `Spec/Group.lean` | The reference: the Montgomery curve as a Mathlib Weierstrass curve, its group, and which group element a Montgomery point (`Rep`) or an Edwards point (`EdRep`) stands for. Definitions only. |
| `Spec/BabyJubJub.lean` | The constants of `lib.nr` and `montgomery.nr` over `ZMod Q`. Definitions only. |
| `Proof/Curve.lean` | `add_checked` and `double_checked` compute Mathlib's group law when their preconditions hold (`Rep.add_checked`, `Rep.double_checked`), and their slope hints are then forced (`AddConstraint.iff`, `DoubleConstraint.iff`). A point whose `u` is a non-residue is not a double, nor a double plus `(0, 0)` (`Rep.ne_double`, `Rep.ne_two_torsion_add_double`). |
| `Proof/Ladder.lean` | The recoding `k = (b_0 - 1) + sum e_i 2^(i-1) + 2^(N-1)` (`recoding`). Here `P` is the point the ladder runs on: the input, or the generator if the input is the identity. The accumulator stays in the coset `T + <P>` and the doubled point in `<P>`, so no addition sees equal `u` coordinates and no doubling sees `v = 0` (`LadderCtx.u_ne`, `LadderCtx.v_ne_zero`). Hence `acc = T + k • P` (`LadderCtx.ladder_sound`), and the constraints hold exactly for the honest slopes (`LadderCtx.ladder_iff`), so the slopes are unique and exist. |
| `Proof/Edwards.lean` | Completeness of the twisted Edwards addition law (`ed_den_ne_zero`), the bijection `EdRep` between Edwards curve points and the group, and the proof that the Edwards addition of `BabyJubJubPoint::add` is the group law in the two cases the ladder needs (`edRep_add_chord`, `ed_add_neg`). |
| `Proof/Circuit.lean` | The whole circuit: identity mux, mapping to Montgomery form, ladder, mapping back, subtraction of the offset (`mul_in_subgroup_sound` and companions), over any field and any constants satisfying `OffsetFacts`. |
| `Proof/Constants.lean` | The constants satisfy `OffsetFacts`: `d`, `a * d` and `OFFSET_U = 7` are quadratic non-residues, `a` is a square, the offset is on the curve and `(OFFSET_X, OFFSET_Y)` is its Edwards image. The generator stands for a nonzero group element (`exists_generator`). |

The files in the table are in `BabyJubJubNoirLadderProof/`, except the first.

The comment in `montgomery.nr` argues that the offset has order `8r`. The proof uses a weaker
fact that is cheaper to check: `OFFSET_U = 7` is a non-residue. The `u` coordinate of a doubled
point is a square, and every element of an odd-order subgroup is a double, so the offset is
outside `<P>` and outside `<P> + (0, 0)`. This gives every non-degeneracy claim of the comment:
distinct `u` coordinates in each addition, `acc.v != 0` at the end, and `acc != -T` in the final
subtraction. `acc.u != -1` holds because `d` is a non-residue.

## Running it

Run these commands from this directory with Lean `v4.32.0` (see `lean-toolchain`):

```sh
lake exe cache get   # downloads prebuilt Mathlib, from lakecache.blob.core.windows.net
lake build
```

Without the cache, `lake build` compiles the needed part of Mathlib from source, which is slow.

The development contains no `sorry` and no `native_decide`. `#print axioms` on the three main
theorems lists only `propext`, `Classical.choice` and `Quot.sound`.

## Model

`Field` is `ZMod Q` for the BN254 scalar field modulus `Q`. In `Spec/Circuit.lean` the Noir
code is transcribed operation by operation: `addChecked`/`AddConstraint`, `doubleChecked`/`DoubleConstraint`,
`cmux`, `initAcc`, `stepState`/`StepConstraints`, `ladderAcc`, `EdAddConstraints`,
`BaseConstraints`, `MulConstraints` and `mulOutput`.

A `Witness` holds everything returned by the unconstrained `ladder_hints` and by the
unconstrained Edwards addition inside the final `subtract`. The theorems quantify over all
witnesses that satisfy the constraints, so soundness and uniqueness do not depend on the
unconstrained code.

The arrays are reshaped: `bits[0]` and `add_slopes[0]` are separate, and `steps[i - 1]` holds
`bits[i]`, `add_slopes[i]` and `dbl_slopes[i - 1]`.

An Edwards point is tied to a group element by `EdRep`: `(0, 1)` is the identity, `(0, -1)` is
`(0, 0)`, and every other point is `(u / v, (u - 1) / (u + 1))`. For BabyJubJub this relation
is `Corresponds`, and it is proven to be a bijection between the Edwards curve and the group.

## Assumptions

- `Q` is prime (`[Fact (Nat.Prime Q)]`). No primality certificate is included. The Tate proof
  makes the equivalent assumption `FermatLittle`.
- The two preconditions of `mul_in_subgroup` appear as hypotheses: `Corresponds p P` (the point
  is on the curve, by `exists_corresponds_of_on_curve`) and `R • P = 0` (the point is in the
  subgroup). The ladder does not assert them. `BabyJubJubPoint::new` and the constructors of
  `BabyJubJubPointInSubgroup` establish them. The Tate proof in `docs/lean` relates
  `check_sub_group` to the order check `[R]P = 0`, under its own assumption `TateEncodingLaws`.
  This development does not prove that again. The two developments use different models and are
  not linked formally.
- Uniqueness and completeness also assume that the generator is in the subgroup (`R • G = 0`
  for the group element `G` of the generator), because the circuit runs the ladder on the
  generator when the input is the identity. This is not proven in Lean. That the generator is
  a nonzero curve point is proven (`exists_generator`). Soundness needs neither.

## Not covered

- Equality with the Edwards reference `BabyJubJubPoint::scalar_mul_bits`. The Edwards addition
  is shown to be the group law only for the final subtraction. Doubling and the exceptional
  points are missing.
- The on-curve and subgroup checks in the constructors of `BabyJubJubPointInSubgroup`, and the
  hint of the Tate check.
- That every `BabyJubJubPointInSubgroup` value that reaches the ladder went through a
  constructor.
- That the unconstrained `ladder_hints` computes the witness whose existence is proven.
- The decomposition of a scalar into bits (`to_le_bits`), and the callers in `lib.nr` and
  `oprf`.
- The compilation of Noir to constraints.
