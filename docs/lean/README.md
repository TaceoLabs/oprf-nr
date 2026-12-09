# Lean proofs

Two Lean 4 proofs about the Noir circuits:

- `BabyJubJubNoirTateProof.lean`: the hint-based Tate subgroup check;
- `BabyJubJubNoirBitDecompositionProof.lean`: the 254-bit decomposition
  `to_le_bits_254`.

Run both with:

```sh
lake build
```

from the `docs` directory. The first build fetches the pinned Solidity proof,
which only the Tate proof imports.

## Tate subgroup check

`BabyJubJubNoirTateProof.lean` is a Lean 4 proof for the witness-based reduced
8-Tate subgroup check `BabyJubJubPoint::check_sub_group_tate` in
`babyjubjub/src/tate.nr`.

It extends the Solidity development in
[TaceoLabs/babyjubjub-solidity](https://github.com/TaceoLabs/babyjubjub-solidity)
(`docs/lean`), which is pulled in as a Lake dependency pinned to a commit. That
development proves that the Solidity predicate
`isInCorrectSubgroupAssumingOnCurveTate`, which evaluates the final
exponentiation `m^((Q-1)/8)` with the ModExp precompile, accepts exactly the
prime-order subgroup.

The Noir circuit replaces the exponentiation by an unconstrained hint: the
prover supplies `r` and a coset index `k` (three bits) with `r^8 == m * 5^k`,
and the circuit returns `y == 1 || (m != 0 && k == 0)`. This file proves:

- the Noir Miller arithmetic is transcribed exactly and returns the same
  `N * D^7` value as the Solidity code, despite the different multiplication
  order (`noirTateMillerValue_eq_tateMillerValue`);
- `(1 + 4*k0) * (1 + 24*k1) * (1 + 624*k2)` equals `5^k`, and the asserted
  constraint is the field equation `r^8 = m * 5^k`;
- for nonzero `m` and any accepted hint, `k = 0` holds exactly when
  `m^((Q-1)/8) = 1` (`coset_index_eq_zero_iff_final_exponentiation_eq_one`);
- on the curve, `y == 1` identifies the identity;
- `noir_tate_check_iff_solidity_tate_accepts`: for every on-curve point and
  every hint accepted by the constraint, the returned boolean equals the
  Solidity predicate;
- `noir_tate_check_iff_prime_order_subgroup` and
  `noir_tate_check_iff_canonical_order_check`: combined with the Solidity
  theorems, the Noir check returns `true` exactly for prime-order-subgroup
  points, equivalently exactly when `[R]P = 0`;
- the prover has no freedom: the result does not depend on the hint
  (`noir_tate_check_independent_of_hint`), and for nonzero `m` the coset bits
  themselves are unique (`noir_hint_bits_unique`);
- concrete accepted hints exist for the base point (`k = 0`, result `true`) and
  the full-order generator (`k = 7`, result `false`), and the `r = 0` hint at a
  torsion point with zero Miller value is rejected.

### Assumptions

The statements are theorems about every hint that satisfies the circuit
constraint, so the unconstrained Noir code (`tate_final_exp_hint`, `pow`,
`sqrt`) is not modeled and not trusted.

Two things are theorem parameters rather than proven here:

- `FermatLittle`: `a^(Q-1) = 1 (mod Q)` for every `a` not divisible by `Q`.
  This is equivalent to `Q` being prime. The development stays
  dependency-free and carries no primality certificate for `Q`.
- `TateEncodingLaws`, inherited from the Solidity development: the standard
  bilinearity and non-degeneracy of the reduced Tate pairing, and the statement
  that an affine point represents a given discrete-log class. It is only needed
  for the last step, from the Solidity predicate to subgroup membership.

Not covered:

- completeness of the hint for arbitrary points, i.e. that an honest prover can
  always find `(r, k)`. This needs that `F_Q^*` is cyclic and that `5` generates
  `F_Q^* / (F_Q^*)^8`; only the concrete witnesses above are checked;
- the on-curve precondition, which the caller must establish;
- the compilation of Noir to constraints. The proof is about the arithmetic as
  written in `tate.nr`, with `Field` operations modeled as arithmetic modulo
  `Q` on canonical representatives.

## 254-bit decomposition

`BabyJubJubNoirBitDecompositionProof.lean` is a proof for `to_le_bits_254` in
`babyjubjub/src/field.nr`, which `BabyJubJubPoint::scalar_mul_base_field` uses
to decompose a base-field scalar.

`Field::to_le_bits` of the Noir standard library compares the 254 bits against
the modulus bit by bit. `to_le_bits_254` takes the bits and a `borrow` bit as
an unconstrained hint and checks them with one recomposition and two 128-bit
range checks against the halves of `Q - 1`. This file proves:

- the hard-coded limbs are the exact split of `Q - 1` at bit 128, and the
  `static_assert` of the Noir code holds;
- the two field loops never wrap, so `lo` and `hi` are the integer values of
  the low 128 and high 126 bits (`limbLoop_eq`);
- `noirAssertCanonical_iff`: the constraints accept `(x, bits, borrow)` exactly
  when the bits recompose to `x` over the integers and `borrow` is the
  comparison `lo > MODULUS_M1_LO`;
- soundness (`accepted_bits_are_canonical`): every accepted hint carries the
  bits `x.testBit i`, the ones `x.to_le_bits()` returns. The bits of `x + Q`
  satisfy the recomposition constraint but are rejected for either `borrow`
  (`non_canonical_bits_rejected`);
- completeness (`honest_hint_accepted`): the hint computed by `le_bits_hint`
  is accepted for every field element;
- the prover has no freedom (`accepted_hint_unique`): bits and `borrow` are
  determined by `x`;
- the boundary cases of the Noir tests: the bits of `Q` are rejected, `Q - 1`
  is accepted, and the borrow flips between `MODULUS_M1_LO` and
  `MODULUS_M1_LO + 1`.

The file imports nothing and needs neither `FermatLittle` nor the pairing
model: the statements are about integers below `2^254`. It uses `decide`
rather than `native_decide`, so the theorems depend only on Lean's three
standard axioms.

Not covered:

- that the hinted bits and `borrow` are booleans. They are modeled as `Bool`,
  which relies on the Noir compiler range-constraining the values an
  unconstrained function returns to their type, as `check_sub_group_tate` does
  for its coset bits;
- the unconstrained `le_bits_hint` itself. Completeness is stated for the hint
  it is meant to compute, soundness for every hint;
- the compilation of Noir to constraints, as above. `assert_max_bit_size::<128>`
  is modeled as the comparison `< 2^128` on canonical representatives.
