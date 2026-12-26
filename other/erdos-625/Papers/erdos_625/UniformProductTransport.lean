module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Full-Sequence Quantitative Gap Between the Chromatic and
Cochromatic Numbers of a Random Graph", Hexagon 2611.00562v1 (2026),
https://hexagonmath.org/2611.00562v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos625-formalization
(commit e9035271c5ccffa3ee351412b0864ed7017e1904).
-/

public import Papers.erdos_625.UniformPMF
public import Papers.erdos_625.UniformEquivTransport
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

/-!
# Uniform finite product projections

The uniform PMF on a nonempty finite Cartesian product has uniform coordinate
marginals.  This is a finite counting identity used to pass from an exact
uniform product representation to one standardized residual coordinate.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- The second-coordinate marginal of the finite uniform PMF on a nonempty
product is the finite uniform PMF on that coordinate. -/
theorem uniformOfFintype_prod_map_snd
    {alpha beta : Type*}
    [Fintype alpha] [Fintype beta] [Nonempty alpha] [Nonempty beta] :
    (uniformPMF (alpha × beta)).map
        (fun p : alpha × beta => p.2) =
      uniformPMF beta := by
  classical
  ext b
  rw [PMF.map_apply, uniformPMF_apply, tsum_fintype]
  -- `rw` does not descend through the finite-sum binder, so expose the
  -- constant mass of the product uniform law explicitly before regrouping.
  simp_rw [uniformPMF_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have halpha0 : (Fintype.card alpha : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have halphatop : (Fintype.card alpha : ENNReal) ≠ (⊤ : ENNReal) :=
    ENNReal.natCast_ne_top _
  rw [Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl halpha0) (Or.inl halphatop),
    ← mul_assoc, ENNReal.mul_inv_cancel halpha0 halphatop, one_mul]


end

end Erdos625

end

end Papers.erdos_625
