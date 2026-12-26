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

public import Papers.erdos_625.GraphModel
public import Mathlib.Tactic

/-!
# Section 10: simultaneous greedy colouring

This is the deterministic recursion behind the last paragraph of Lemma 10.1.
The independent-set hypothesis is uniform over all sufficiently large vertex
sets, so the conclusion retains the required internal `∀ U`.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- Ceiling division, used below only with a positive denominator. -/
def ceilDivNat (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- If every vertex set of cardinality at least `cutoff` contains an
independent set of at least `block` vertices, then every induced subgraph is
colourable by greedily deleting such sets and colouring the final fewer-than-
`cutoff` vertices singly. -/
theorem simultaneous_induced_chromatic_bound
    {V : Type*}
    (G : SimpleGraph V)
    (cutoff block : ℕ) (hblock : 1 ≤ block)
    (hIndependent : ∀ S : Finset V, cutoff ≤ S.card →
      ∃ I : Finset V,
        I ⊆ S ∧ block ≤ I.card ∧ G.IsIndepSet (I : Set V)) :
    ∀ U : Finset V,
      chromaticNumberNat (G.induce (U : Set V)) ≤
        ceilDivNat U.card block + cutoff := by
  classical
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases hU : U.card < cutoff
  · have h_chromatic_le_card :
        ∀ H : SimpleGraph (↑U), chromaticNumberNat H ≤ U.card := by
      intro H
      have h_colorable : H.Colorable U.card := by
        convert H.colorable_of_fintype
        rw [Fintype.card_coe]
      exact Nat.cast_le.mp
        (le_trans
          (ENat.toNat_le_toNat
            (SimpleGraph.chromaticNumber_le_iff_colorable.mpr h_colorable)
            (by simp +decide))
          (by simp +decide))
    exact le_trans (h_chromatic_le_card _) (by linarith)
  · obtain ⟨I, hI₁, hI₂, hI₃⟩ :=
      hIndependent U (le_of_not_gt hU)
    dsimp only [SimpleGraph.induce] at ih ⊢
    have h_coloring :
        ∃ f : (↑U) →
            Fin (ceilDivNat (U.card - I.card) block + cutoff + 1),
          ∀ u v : ↑U, u ≠ v → G.Adj u v → f u ≠ f v := by
      have h_coloring :
          ∃ f : (↑(U \ I)) →
              Fin (ceilDivNat (U.card - I.card) block + cutoff),
            ∀ u v : ↑(U \ I), u ≠ v → G.Adj u v → f u ≠ f v := by
        have h_coloring :
            chromaticNumberNat
                (SimpleGraph.comap
                  (⇑(Function.Embedding.subtype
                    fun x => x ∈ (↑(U \ I) : Set V))) G) ≤
              ceilDivNat (U.card - I.card) block + cutoff := by
          have hI_nonempty : I.Nonempty := by
            exact Finset.card_pos.mp (by omega)
          have hdiff : U \ I ⊂ U :=
            Finset.sdiff_ssubset hI₁ hI_nonempty
          convert ih (U \ I) hdiff using 1
          rw [Finset.card_sdiff_of_subset hI₁]
        have h_coloring :
            SimpleGraph.Colorable
                (SimpleGraph.comap
                  (⇑(Function.Embedding.subtype
                    fun x => x ∈ (↑(U \ I) : Set V))) G)
              (ceilDivNat (U.card - I.card) block + cutoff) := by
          refine (SimpleGraph.chromaticNumber_le_iff_colorable.mp ?_).mono h_coloring
          rw [chromaticNumberNat, ENat.natCast_toNat]
          exact ne_of_lt
            (lt_of_le_of_lt
              (SimpleGraph.colorable_of_fintype _ |>
                SimpleGraph.Colorable.chromaticNumber_le)
              (WithTop.coe_lt_top _))
        obtain ⟨f, hf⟩ := h_coloring
        exact ⟨f, fun u v huv huv' => by simpa [huv] using hf huv'⟩
      obtain ⟨f, hf⟩ := h_coloring
      use fun u =>
        if hu : u.val ∈ I then Fin.last _
        else Fin.castSucc (f ⟨u.val, by aesop⟩)
      intro ⟨a, ha⟩ ⟨b, hb⟩ hne h
      dsimp only
      by_cases haI : a ∈ I <;> by_cases hbI : b ∈ I <;>
        simp only [haI, hbI, ↓reduceDIte]
      · exact (hI₃ haI hbI (fun hab => hne (Subtype.ext hab)) h).elim
      · exact (Fin.castSucc_lt_last _).ne'
      · exact (Fin.castSucc_lt_last _).ne
      · intro heq
        exact hf ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI⟩⟩
          ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbI⟩⟩
          (fun h' => hne (Subtype.ext
            (congrArg (Subtype.val : ↑(U \ I) → V) h'))) h
          (Fin.castSucc_injective _ heq)
    have h_coloring :
        SimpleGraph.Colorable
            (SimpleGraph.comap
              (⇑(Function.Embedding.subtype fun x => x ∈ (↑U : Set V))) G)
          (ceilDivNat (U.card - I.card) block + cutoff + 1) := by
      obtain ⟨f, hf⟩ := h_coloring
      use fun u => f u
      aesop
    have h_coloring :
        chromaticNumberNat
            (SimpleGraph.comap
              (⇑(Function.Embedding.subtype fun x => x ∈ (↑U : Set V))) G) ≤
          ceilDivNat (U.card - I.card) block + cutoff + 1 := by
      convert h_coloring.chromaticNumber_le using 1
      rw [← ENat.natCast_le_natCast, chromaticNumberNat, ENat.natCast_toNat]
      exact ne_of_lt
        (lt_of_le_of_lt
          (SimpleGraph.chromaticNumber_le_iff_colorable.mpr h_coloring)
          (WithTop.coe_lt_top _))
    refine h_coloring.trans ?_
    unfold ceilDivNat
    have h1 : (U.card - I.card + block - 1) / block <
        (U.card + block - 1) / block := by
      rw [Nat.div_lt_iff_lt_mul hblock]
      have hdm := Nat.div_add_mod (U.card + block - 1) block
      have hmod := Nat.mod_lt (U.card + block - 1) hblock
      have hcard := Finset.card_le_card hI₁
      have hsub1 : 1 ≤ U.card + block := by omega
      have hsub2 : 1 ≤ U.card - I.card + block := by omega
      linarith [Nat.sub_add_cancel hsub1, Nat.sub_add_cancel hsub2,
        Nat.sub_add_cancel hcard]
    omega


end

end Erdos625

end

end Papers.erdos_625
