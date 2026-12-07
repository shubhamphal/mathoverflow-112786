# mathoverflow-112786

Lean 4 formalization answering MathOverflow question 112786, *Injective dimension of O_X-modules*,
posed by Olaf Schnuerer (<https://mathoverflow.net/questions/112786>, with a comment by Sandor
Kovacs), establishing finite global injective dimension and sharp flat-resolution length for the
abelian category `X.Modules` of all sheaves of `O_X`-modules (not assumed quasi-coherent) on any
finite-dimensional regular Noetherian scheme `X`.

Authors: Shubham Milind Phal and Gemini (Google DeepMind).

## Main Results

Let `X : Scheme` be a scheme, with `IsRegularScheme X` requiring every stalk `O_{X, x}` to be a
regular local ring and `HasFiniteKrullDim X` requiring `topologicalKrullDim X != top`
(`Mathoverflow112786.lean`):

- `regularLocal_isDomain`, `regularLocal_injectiveDimension_le`,
  `regularLocal_projectiveDimension_le`, `regularLocal_residueField_projectiveDimension_eq`,
  `regularLocal_residueField_injectiveDimension_eq`,
  `isRegularLocalRing_iff_residueField_homological`, `regularLocal_isRegularRing`,
  `regularRing_injectiveDimension_le`, and `regularRing_projectiveDimension_le`:
  Auslander-Buchsbaum-Serre domain and regularity theorems, local and global injective and
  projective dimension bounds `<= d` for arbitrary (not necessarily finitely generated) modules,
  exact residue-field projective and injective dimension `d`, Serre-Bass homological
  characterization of regular local rings, and Serre localization theorem.
- `grothendieck_sheafCohomology_vanishing`, `grothendieck_flasque_resolution`, and
  `skyscraperModule_injectiveDimension_eq`: Grothendieck vanishing `H^q(X, F) = 0` for `q >= d + 1`
  together with top-degree restriction surjectivity `H^d(X, F) -> H^d(U, F|_U)` and flasque
  resolutions of length at most `d` on Noetherian spaces with `topologicalKrullDim X <= d`, and
  exact injective-dimension identity `injectiveDimension (skyscraperModule X x N) =
  injectiveDimension N`.
- `injectiveDimension_le_two_mul_krullDim`, `globalInjectiveDimension_bounds`, and
  `mathoverflow_112786`: on any regular Noetherian scheme `X` with `topologicalKrullDim X <= d`,
  every `M : X.Modules` satisfies `injectiveDimension M <= 2 * d`, giving `d <= iSup M,
  injectiveDimension M <= 2 * d` when `topologicalKrullDim X = d` and `injectiveDimension M != top`
  for every `O_X`-module on any finite-dimensional regular Noetherian scheme.
- `globalInjectiveDimension_eq_zero_of_krullDim_zero`,
  `injectiveDimension_le_one_of_krullDim_le_one`,
  `globalInjectiveDimension_eq_one_of_krullDim_one`,
  `regularLocal_spec_injectiveDimension_le`,
  `regularLocal_spec_globalInjectiveDimension_eq_two`, and
  `specInt_module_vs_abelian_globalInjectiveDimension`: exact global injective dimensions `0` for
  `topologicalKrullDim X = 0` and `1` for `topologicalKrullDim X = 1`, refined bound `max d
  (2 * d - 1)` on `Spec R` for a regular local ring `R` of dimension `d` (giving exact global
  injective dimension `2` when `dim R = 2`), and strict separation `1` versus `2` between
  `(Spec Z).Modules` and abelian sheaves on `Spec Z`.
- `hasFlatResolutionLE_of_stalk_krullDim_le`, `hasFlatResolutionLE_of_krullDim_le`,
  `mathoverflow_112786_flat_resolution`, and `isRegularScheme_iff_homological`: sharp stalkwise
  flat resolutions `HasFlatResolutionLE M d` for arbitrary `O_X`-modules when every stalk has Krull
  dimension at most `d` or `topologicalKrullDim X <= d` (answering the flat-resolution question in
  MathOverflow 112786), and the three-way equivalence between `IsRegularScheme X`, finite uniform
  injective dimension on `X.Modules`, and finite uniform flat-resolution length on `X.Modules` for
  finite-dimensional Noetherian schemes.

## Repository Layout

- `Mathoverflow112786.lean`: complete self-contained formalization and exported theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_112786.tex` and `paper/mathoverflow_112786.pdf`: 24-page mathematical
  exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
