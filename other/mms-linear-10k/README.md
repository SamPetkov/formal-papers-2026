# Formalization of `mms-linear-10k`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01626v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *The Manickam-Miklos-Singhi Conjecture for All n >= 10k via Quartic SOS Moments, Johnson Down-Up Contraction, and Three-Layer Abel Double-Counting*, Hexagon `2612.01626v1` (2026), <https://hexagonmath.org/2612.01626v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/mms-linear-10k-lean/tree/b7d408f300801f907cf73f121be5cdf0a8010497> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and `#print axioms`).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Main Theorem (`Fin n`, `k >= 1`, `n >= 10k`) | `Papers.mms_linear_10k.MMS10k.manickam_miklos_singhi_ten_k` | [RationalCertsAndMain.lean](Papers/mms_linear_10k/RationalCertsAndMain.lean) |
| Main Theorem (`Fintype α`) | `Papers.mms_linear_10k.MMS10k.manickam_miklos_singhi_ten_k_fintype` | [RationalCertsAndMain.lean](Papers/mms_linear_10k/RationalCertsAndMain.lean) |
| Strip Theorem (`10k <= n <= 11k - 1`) | `Papers.mms_linear_10k.MMS10k.mms_strip_10k_11k` | [RationalCertsAndMain.lean](Papers/mms_linear_10k/RationalCertsAndMain.lean) |
| Lemma 1 (Chowdhury periodicity) | `Papers.mms_linear_10k.MMS10k.mms_periodicity` | [PeriodicityAndSetup.lean](Papers/mms_linear_10k/PeriodicityAndSetup.lean) |
| Lemma 5 (Heavy-positive reduction) | `Papers.mms_linear_10k.MMS10k.heavy_positive_or_mms` | [MomentEnvelopeAndEnergy.lean](Papers/mms_linear_10k/MomentEnvelopeAndEnergy.lean) |
| 3-Layer Abel closure | `Papers.mms_linear_10k.MMS10k.abel_three_layer_closure` | [AbelCounting.lean](Papers/mms_linear_10k/AbelCounting.lean) |

## Formalization Notes

- `QuarticMomentsAndWeakMMS.lean` was split into `QuarticMoments.lean` and `WeakMMS.lean`, `JohnsonAndAbelCounting.lean` into `JohnsonContraction.lean` and `AbelCounting.lean`, and `RationalCertsAndMain.lean` into `RationalArith.lean` and `RationalCertsAndMain.lean` to comply with the 1,500-line file limit.
- The theorem covers `n >= 10k` for every `k >= 1`; the classical conjecture interval `4k <= n < 10k` is outside the advertised theorem.
