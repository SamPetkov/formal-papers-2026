module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Papers.adaptive_minimax_testing.Part04

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 5)

Part 5 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section MeasureAndIntegral

/-- Lift a `Fin N`-cylinder to `Fin M` (`N ≤ M`), multiplying cardinality by `2^(M - N)`. -/
def liftCyl {N M : ℕ} (hNM : N ≤ M) (S : Finset (Fin N → Bool)) : Finset (Fin M → Bool) :=
  Finset.univ.filter (fun v => (fun i : Fin N => v ⟨i.val, by omega⟩) ∈ S)

lemma coinCyl_liftCyl {N M : ℕ} (hNM : N ≤ M) (S : Finset (Fin N → Bool)) :
    coinCyl M (liftCyl hNM S) = coinCyl N S := by
  ext b; simp [coinCyl, liftCyl]

lemma card_liftCyl {N M : ℕ} (hNM : N ≤ M) (S : Finset (Fin N → Bool)) :
    (liftCyl hNM S).card = S.card * 2 ^ (M - N) := by
  -- Bijection between `liftCyl hNM S` and `S × (Fin (M - N) → Bool)`
  let e : (Fin M → Bool) ≃ (Fin N → Bool) × (Fin (M - N) → Bool) :=
    { toFun := fun v => (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨N + j.val, by omega⟩)
      invFun := fun p k => if hk : k.val < N then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - N, by omega⟩
      left_inv := fun v => by
        ext k; by_cases hk : k.val < N
        · simp [hk]
        · simp only [dite_eq_right hk]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨v₁, v₂⟩ => by
        apply Prod.ext
        · ext i; simp [i.isLt]
        · ext j
          have hnot : ¬ (N + j.val < N) := by omega
          simp only [dite_eq_right hnot]; congr 1; apply Fin.ext; dsimp only; omega }
  have himg : (liftCyl hNM S).image e = S ×ˢ (Finset.univ : Finset (Fin (M - N) → Bool)) := by
    ext ⟨v₁, v₂⟩
    simp only [Finset.mem_image, liftCyl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true]
    constructor
    · rintro ⟨v, hv, hEq⟩
      have h1 : (e v).1 = v₁ := congr_arg Prod.fst hEq
      rwa [← h1]
    · intro hv₁
      refine ⟨e.symm (v₁, v₂), ?_, e.apply_symm_apply _⟩
      have : (fun i : Fin N => e.symm (v₁, v₂) ⟨i.val, by omega⟩) = v₁ := by
        ext i; simp [e, i.isLt]
      rwa [this]
  have hcard := Finset.card_image_of_injective (liftCyl hNM S) e.injective
  rw [himg, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hcard
  exact hcard.symm

lemma coinPre_liftCyl {N M : ℕ} (hNM : N ≤ M) (S : Finset (Fin N → Bool)) :
    coinPre M (liftCyl hNM S) = coinPre N S := by
  unfold coinPre
  rw [card_liftCyl hNM S, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hM : M = N + (M - N) := by omega
  have hpow : (2 : ℝ≥0∞) ^ M = (2 : ℝ≥0∞) ^ N * (2 : ℝ≥0∞) ^ (M - N) := by
    rw [← pow_add, ← hM]
  rw [hpow]
  exact ENNReal.mul_div_mul_right _ _
    (pow_ne_zero (M - N) (by norm_num : (2 : ℝ≥0∞) ≠ 0))
    (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))

/-- Cylinder outer measure on `ℕ → Bool`. -/
noncomputable def coinOuter (A : Set (ℕ → Bool)) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Σ N : ℕ, Finset (Fin N → Bool)) (_ : A ⊆ ⋃ k, coinCyl (c k).1 (c k).2),
    ∑' k, coinPre (c k).1 (c k).2

lemma coinOuter_mono {A B : Set (ℕ → Bool)} (h : A ⊆ B) : coinOuter A ≤ coinOuter B :=
  iInf₂_mono' fun c hc => ⟨c, h.trans hc, le_rfl⟩

lemma coinOuter_le_cyl (N : ℕ) (S : Finset (Fin N → Bool)) : coinOuter (coinCyl N S) ≤
  coinPre N S := by
  let c : ℕ → Σ M : ℕ, Finset (Fin M → Bool) := fun k => if k = 0 then ⟨N, S⟩ else ⟨0, ∅⟩
  refine iInf₂_le_of_le c (fun b hb => Set.mem_iUnion.mpr ⟨0, hb⟩) ?_
  rw [tsum_eq_single 0]
  · simp [c]
  · intro k hk; dsimp only [c]; rw [ite_eq_right hk]; simp [coinPre]

lemma coinOuter_empty : coinOuter ∅ = 0 := by
  have h := coinOuter_le_cyl 0 ∅
  have hemp : coinCyl 0 ∅ = ∅ := by ext b; simp [coinCyl]
  rw [hemp] at h
  simpa [coinPre] using h

lemma coinOuter_iUnion_le (A : ℕ → Set (ℕ → Bool)) :
    coinOuter (⋃ n, A n) ≤ ∑' n, coinOuter (A n) := by
  by_cases htop : (∑' n, coinOuter (A n)) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hfin : ∀ n, coinOuter (A n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top htop (le_tsum (fun k => coinOuter (A k)) n)
  have hex : ∀ n : ℕ, ∃ c : ℕ → Σ N, Finset (Fin N → Bool),
      A n ⊆ ⋃ k, coinCyl (c k).1 (c k).2 ∧
      (∑' k, coinPre (c k).1 (c k).2) ≤ coinOuter (A n) + (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    have hlt : coinOuter (A n) < coinOuter (A n) + (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) := by
      refine ENNReal.lt_add_right (hfin n) ?_
      exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hε.ne', ENNReal.pow_ne_top (by norm_num)⟩
    unfold coinOuter at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨c, hlt'⟩ := hlt
    rw [iInf_lt_iff] at hlt'
    obtain ⟨hcov, hsum⟩ := hlt'
    exact ⟨c, hcov, hsum.le⟩
  choose c hc_cov hc_sum using hex
  let d : ℕ → Σ N, Finset (Fin N → Bool) := fun m => c (Nat.unpair m).1 (Nat.unpair m).2
  have hcov : (⋃ n, A n) ⊆ ⋃ m, coinCyl (d m).1 (d m).2 := by
    intro b hb
    rcases Set.mem_iUnion.mp hb with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp (hc_cov n hn) with ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ⟨Nat.pair n k, ?_⟩
    dsimp only [d]; rw [Nat.unpair_pair]; exact hk
  have htsum_eq : (∑' m, coinPre (d m).1 (d m).2) = ∑' n, ∑' k, coinPre (c n k).1 (c n k).2 := by
    rw [← Equiv.tsum_eq Nat.pairEquiv (fun m => coinPre (d m).1 (d m).2)]
    have hsimp : (fun p : ℕ × ℕ => coinPre (d (Nat.pairEquiv p)).1 (d (Nat.pairEquiv p)).2) =
        fun p : ℕ × ℕ => coinPre (c p.1 p.2).1 (c p.1 p.2).2 := by
      ext ⟨n, k⟩
      have hu : Nat.unpair (Nat.pairEquiv (n, k)) = (n, k) := Nat.pairEquiv.symm_apply_apply (n, k)
      dsimp only [d]
      rw [hu]
    rw [hsimp]
    exact tsum_prod' (f := fun p : ℕ × ℕ => coinPre (c p.1 p.2).1 (c p.1 p.2).2)
  have hgeom : (∑' n : ℕ, (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) = (ε : ℝ≥0∞) := by
    have h1 : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) = 1 := by
      have hreal : HasSum (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1))) 1 := by
        have hg :=
          (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
          norm_num)).mul_left (1 / 2 : ℝ)
        convert hg using 1
        · ext n; rw [pow_succ']
        · norm_num
      have heq := ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hreal.summable
      rw [hreal.tsum_eq, ENNReal.ofReal_one] at heq
      rw [heq]
      refine tsum_congr fun n => ?_
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]
      simp
    have hrew : (fun n : ℕ => (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) =
        fun n => (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
      ext n; rw [div_eq_mul_inv, ENNReal.inv_pow]
    rw [hrew, ENNReal.tsum_mul_left, h1, mul_one]
  calc coinOuter (⋃ n, A n)
      ≤ ∑' m, coinPre (d m).1 (d m).2 := iInf₂_le d hcov
    _ = ∑' n, ∑' k, coinPre (c n k).1 (c n k).2 := htsum_eq
    _ ≤ ∑' n, (coinOuter (A n) + (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) := tsum_le_tsum hc_sum
    _ = (∑' n, coinOuter (A n)) + (ε : ℝ≥0∞) := by rw [tsum_add, hgeom]

/-- Exact agreement `coinOuter (coinCyl N S) = coinPre N S` via compactness of Cantor space `ℕ →
Bool`. -/
lemma coinOuter_cyl (N : ℕ) (S : Finset (Fin N → Bool)) : coinOuter (coinCyl N S) = coinPre N S :=
  by
  refine le_antisymm (coinOuter_le_cyl N S) ?_
  refine le_iInf₂ fun c hcov => ?_
  have hopen : ∀ k, IsOpen (coinCyl (c k).1 (c k).2) := fun k => isOpen_coinCyl _ _
  obtain ⟨F, hFcov⟩ := (isCompact_coinCyl N S).elim_finite_subcover _ hopen hcov
  -- Lift `S` and all `k ∈ F` to common horizon `M = max N (sup F (c k).1)`
  let M := max N (F.sup fun k => (c k).1)
  have hNM : N ≤ M := le_max_left _ _
  have hkM : ∀ k ∈ F, (c k).1 ≤ M := fun k hk =>
    le_trans (Finset.le_sup (f := fun k => (c k).1) hk) (le_max_right _ _)
  have hsub :
    liftCyl hNM S ⊆ F.biUnion (fun k => if hk : k ∈ F then liftCyl (hkM k hk) (c k).2 else ∅) := by
    intro v hv
    let b : ℕ → Bool := fun n => if hn : n < M then v ⟨n, hn⟩ else false
    have hbS : b ∈ coinCyl N S := by
      rw [← coinCyl_liftCyl hNM S]
      have hres : (fun i : Fin M => b i) = v := by ext i; simp [b, i.isLt]
      simpa [coinCyl, hres] using hv
    obtain ⟨k, hkF, hbk⟩ := Set.mem_iUnion₂.mp (hFcov hbS)
    refine Finset.mem_biUnion.mpr ⟨k, hkF, ?_⟩
    rw [dite_eq_left hkF]
    rw [← coinCyl_liftCyl (hkM k hkF) (c k).2] at hbk
    have hres : (fun i : Fin M => b i) = v := by ext i; simp [b, i.isLt]
    simpa [coinCyl, hres] using hbk
  have hcard : (liftCyl hNM S).card ≤ ∑ k ∈ F,
    (if hk : k ∈ F then (liftCyl (hkM k hk) (c k).2).card else 0) := by
    calc (liftCyl hNM S).card
        ≤ (F.biUnion (fun k => if hk : k ∈ F then liftCyl (hkM k hk) (c k).2 else ∅)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ F, (if hk : k ∈ F then liftCyl (hkM k hk) (c k).2 else ∅).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ F, (if hk : k ∈ F then (liftCyl (hkM k hk) (c k).2).card else 0) :=
          Finset.sum_congr rfl fun k hk => by simp [hk]
  calc coinPre N S = coinPre M (liftCyl hNM S) := (coinPre_liftCyl hNM S).symm
    _ = ((liftCyl hNM S).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ M := rfl
    _ ≤ (∑ k ∈ F, (if hk : k ∈ F then ((liftCyl (hkM k hk) (c k).2).card : ℝ≥0∞) else 0)) /
      (2 : ℝ≥0∞) ^ M := by
        gcongr
        have hcast : ((liftCyl hNM S).card : ℝ≥0∞) ≤
            ((∑ k ∈ F, (if hk : k ∈ F then (liftCyl (hkM k hk) (c k).2).card else 0) : ℕ) :
              ℝ≥0∞) := by
          exact_mod_cast hcard
        refine hcast.trans_eq ?_
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k hk => by simp [hk]
    _ = ∑ k ∈ F, coinPre (c k).1 (c k).2 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [dite_eq_left hk, ← div_eq_mul_inv]
        exact coinPre_liftCyl (hkM k hk) (c k).2
    _ ≤ ∑' k, coinPre (c k).1 (c k).2 := sum_le_tsum F

/-- Carathéodory-measurability predicate for `coinOuter`. -/
def IsCoinMeas (E : Set (ℕ → Bool)) : Prop :=
  ∀ T : Set (ℕ → Bool), coinOuter T = coinOuter (T ∩ E) + coinOuter (T \ E)

lemma isCoinMeas_cyl (N : ℕ) (S : Finset (Fin N → Bool)) : IsCoinMeas (coinCyl N S) := by
  intro T
  refine le_antisymm ?_ ?_
  · calc coinOuter T = coinOuter ((T ∩ coinCyl N S) ∪ (T \ coinCyl N S)) := by
            rw [Set.inter_union_sdiff]
      _ ≤ coinOuter (T ∩ coinCyl N S) + coinOuter (T \ coinCyl N S) := by
            let f : ℕ → Set (ℕ → Bool) :=
              fun n => match n with | 0 => T ∩ coinCyl N S | 1 => T \ coinCyl N S | _ + 2 => ∅
            have hu : (⋃ n, f n) = (T ∩ coinCyl N S) ∪ (T \ coinCyl N S) := by
              ext b; simp only [Set.mem_iUnion, Set.mem_union]
              constructor
              · rintro ⟨_ | _ | n, hb⟩ <;> simp [f] at hb ⊢ <;> tauto
              · rintro (hb | hb)
                · exact ⟨0, hb⟩
                · exact ⟨1, hb⟩
            rw [← hu]
            refine (coinOuter_iUnion_le f).trans ?_
            rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
            · simp [f]
            · intro b hb; rcases b with _ | _ | b <;> simp [f, coinOuter_empty] at hb ⊢
  · refine le_iInf₂ fun c hcov => ?_
    let c1 : ℕ → Σ M, Finset (Fin M → Bool) := fun k =>
      let M := max N (c k).1
      ⟨M, liftCyl (le_max_left N (c k).1) S ∩ liftCyl (le_max_right N (c k).1) (c k).2⟩
    let c2 : ℕ → Σ M, Finset (Fin M → Bool) := fun k =>
      let M := max N (c k).1
      ⟨M, liftCyl (le_max_right N (c k).1) (c k).2 \ liftCyl (le_max_left N (c k).1) S⟩
    have hcov1 : T ∩ coinCyl N S ⊆ ⋃ k, coinCyl (c1 k).1 (c1 k).2 := by
      intro b ⟨hbT, hbS⟩
      obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp (hcov hbT)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [← coinCyl_liftCyl (le_max_left N (c k).1) S] at hbS
      rw [← coinCyl_liftCyl (le_max_right N (c k).1) (c k).2] at hbk
      exact Finset.mem_inter.mpr ⟨hbS, hbk⟩
    have hcov2 : T \ coinCyl N S ⊆ ⋃ k, coinCyl (c2 k).1 (c2 k).2 := by
      intro b ⟨hbT, hbS⟩
      obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp (hcov hbT)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [← coinCyl_liftCyl (le_max_left N (c k).1) S] at hbS
      rw [← coinCyl_liftCyl (le_max_right N (c k).1) (c k).2] at hbk
      exact Finset.mem_sdiff.mpr ⟨hbk, hbS⟩
    have hadd_k : ∀ k,
      coinPre (c1 k).1 (c1 k).2 + coinPre (c2 k).1 (c2 k).2 = coinPre (c k).1 (c k).2 := by
      intro k
      let M := max N (c k).1
      let A := liftCyl (le_max_left N (c k).1) S
      let B := liftCyl (le_max_right N (c k).1) (c k).2
      have hcard : (A ∩ B).card + (B \ A).card = B.card := by
        rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
      change (((A ∩ B).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ M) + (((B \ A).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ M) =
        coinPre (c k).1 (c k).2
      rw [← ENNReal.add_div, ← Nat.cast_add, hcard]
      exact coinPre_liftCyl (le_max_right N (c k).1) (c k).2
    calc coinOuter (T ∩ coinCyl N S) + coinOuter (T \ coinCyl N S)
        ≤ (∑' k, coinPre (c1 k).1 (c1 k).2) + (∑' k, coinPre (c2 k).1 (c2 k).2) :=
          add_le_add (iInf₂_le c1 hcov1) (iInf₂_le c2 hcov2)
      _ = ∑' k, (coinPre (c1 k).1 (c1 k).2 + coinPre (c2 k).1 (c2 k).2) := (tsum_add).symm
      _ = ∑' k, coinPre (c k).1 (c k).2 := tsum_congr hadd_k

lemma isCoinMeas_compl {E : Set (ℕ → Bool)} (hE : IsCoinMeas E) : IsCoinMeas Eᶜ := by
  intro T; rw [Set.sdiff_compl, ← Set.sdiff_eq, add_comm]; exact hE T

lemma isCoinMeas_union {E₁ E₂ : Set (ℕ → Bool)} (h₁ : IsCoinMeas E₁) (h₂ : IsCoinMeas E₂) :
    IsCoinMeas (E₁ ∪ E₂) := by
  intro T
  have hT1 := h₁ T
  have hT2 := h₂ (T \ E₁)
  have hT3 := h₁ (T ∩ (E₁ ∪ E₂))
  have ha : T ∩ (E₁ ∪ E₂) ∩ E₁ = T ∩ E₁ := by ext x; simp; tauto
  have hb : (T ∩ (E₁ ∪ E₂)) \ E₁ = (T \ E₁) ∩ E₂ := by ext x; simp; tauto
  have hc : (T \ E₁) \ E₂ = T \ (E₁ ∪ E₂) := by ext x; simp; tauto
  rw [ha, hb] at hT3
  rw [hc] at hT2
  rw [hT1, hT2, ← add_assoc, ← hT3]

lemma isCoinMeas_iUnion_disjoint {E : ℕ → Set (ℕ → Bool)} (hE : ∀ n, IsCoinMeas (E n))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    IsCoinMeas (⋃ n, E n) ∧ ∀ T, coinOuter (T ∩ ⋃ n, E n) = ∑' n, coinOuter (T ∩ E n) := by
  have hpart : ∀ (T : Set (ℕ → Bool)) (N : ℕ),
      IsCoinMeas (⋃ n ∈ Finset.range N, E n) ∧
      coinOuter (T ∩ ⋃ n ∈ Finset.range N, E n) = ∑ n ∈ Finset.range N, coinOuter (T ∩ E n) := by
    intro T N
    induction N with
    | zero =>
      refine ⟨fun U => by simp [coinOuter_empty], by simp [coinOuter_empty]⟩
    | succ N ih =>
      have hu : (⋃ n ∈ Finset.range (N + 1), E n) = (⋃ n ∈ Finset.range N, E n) ∪ E N := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨n, hn, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact Or.inl ⟨n, hlt, hx⟩
          · exact Or.inr hx
        · rintro (⟨n, hn, hx⟩ | hx)
          · exact ⟨n, Nat.lt_succ_of_lt hn, hx⟩
          · exact ⟨N, Nat.lt_succ_self N, hx⟩
      have hmeas := isCoinMeas_union ih.1 (hE N)
      rw [← hu] at hmeas
      refine ⟨hmeas, ?_⟩
      rw [hu, Finset.sum_range_succ, ← ih.2]
      have hsplit := hE N (T ∩ ((⋃ n ∈ Finset.range N, E n) ∪ E N))
      have h1 : T ∩ ((⋃ n ∈ Finset.range N, E n) ∪ E N) ∩ E N = T ∩ E N := by
        ext x; simp; tauto
      have h2 : (T ∩ ((⋃ n ∈ Finset.range N, E n) ∪ E N)) \ E N = T ∩ ⋃ n ∈ Finset.range N, E n :=
        by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion,
          Finset.mem_range]
        constructor
        · rintro ⟨⟨hxT, ⟨n, hn, hxn⟩ | hxN⟩, hnot⟩
          · exact ⟨hxT, n, hn, hxn⟩
          · exact absurd hxN hnot
        · rintro ⟨hxT, n, hn, hxn⟩
          refine ⟨⟨hxT, Or.inl ⟨n, hn, hxn⟩⟩, fun hxN => ?_⟩
          exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt hn)) hxn hxN
      rw [h1, h2, add_comm] at hsplit
      exact hsplit
  have hmain : ∀ T : Set (ℕ → Bool),
      coinOuter T = (∑' n, coinOuter (T ∩ E n)) + coinOuter (T \ ⋃ n, E n) := by
    intro T
    have hge : (∑' n, coinOuter (T ∩ E n)) + coinOuter (T \ ⋃ n, E n) ≤ coinOuter T := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
      refine iSup_le fun N => ?_
      have h1 := (hpart T N).1 T
      rw [(hpart T N).2] at h1
      rw [h1]
      gcongr
      exact coinOuter_mono (Set.sdiff_subset_sdiff_right fun x hx => by
        rcases Set.mem_iUnion₂.mp hx with ⟨n, _, hxn⟩
        exact Set.mem_iUnion.mpr ⟨n, hxn⟩)
    have hle : coinOuter T ≤ coinOuter (T ∩ ⋃ n, E n) + coinOuter (T \ ⋃ n, E n) := by
      calc coinOuter T = coinOuter ((T ∩ ⋃ n, E n) ∪ (T \ ⋃ n, E n)) := by
            rw [Set.inter_union_sdiff]
        _ ≤ coinOuter (T ∩ ⋃ n, E n) + coinOuter (T \ ⋃ n, E n) := by
            let f : ℕ → Set (ℕ → Bool) :=
              fun n => match n with | 0 => T ∩ ⋃ k, E k | 1 => T \ ⋃ k, E k | _ + 2 => ∅
            have hu : (⋃ n, f n) = (T ∩ ⋃ k, E k) ∪ (T \ ⋃ k, E k) := by
              ext b; simp only [Set.mem_iUnion, Set.mem_union]
              constructor
              · rintro ⟨_ | _ | n, hb⟩ <;> simp [f] at hb ⊢ <;> tauto
              · rintro (hb | hb)
                · exact ⟨0, hb⟩
                · exact ⟨1, hb⟩
            rw [← hu]
            refine (coinOuter_iUnion_le f).trans ?_
            rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
            · simp [f]
            · intro b hb; rcases b with _ | _ | b <;> simp [f, coinOuter_empty] at hb ⊢
    have hsub : coinOuter (T ∩ ⋃ n, E n) ≤ ∑' n, coinOuter (T ∩ E n) := by
      rw [Set.inter_iUnion]; exact coinOuter_iUnion_le _
    exact le_antisymm (hle.trans (add_le_add hsub le_rfl)) hge
  refine ⟨fun T => ?_, fun T => ?_⟩
  · have hm := hmain T
    have hsub : coinOuter (T ∩ ⋃ n, E n) ≤ ∑' n, coinOuter (T ∩ E n) := by
      rw [Set.inter_iUnion]; exact coinOuter_iUnion_le _
    have hge : coinOuter T ≤ coinOuter (T ∩ ⋃ n, E n) + coinOuter (T \ ⋃ n, E n) := by
      calc coinOuter T = coinOuter ((T ∩ ⋃ n, E n) ∪ (T \ ⋃ n, E n)) := by
            rw [Set.inter_union_sdiff]
        _ ≤ coinOuter (T ∩ ⋃ n, E n) + coinOuter (T \ ⋃ n, E n) := by
            let f : ℕ → Set (ℕ → Bool) :=
              fun n => match n with | 0 => T ∩ ⋃ k, E k | 1 => T \ ⋃ k, E k | _ + 2 => ∅
            have hu : (⋃ n, f n) = (T ∩ ⋃ k, E k) ∪ (T \ ⋃ k, E k) := by
              ext b; simp only [Set.mem_iUnion, Set.mem_union]
              constructor
              · rintro ⟨_ | _ | n, hb⟩ <;> simp [f] at hb ⊢ <;> tauto
              · rintro (hb | hb)
                · exact ⟨0, hb⟩
                · exact ⟨1, hb⟩
            rw [← hu]
            refine (coinOuter_iUnion_le f).trans ?_
            rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
            · simp [f]
            · intro b hb; rcases b with _ | _ | b <;> simp [f, coinOuter_empty] at hb ⊢
    exact le_antisymm hge ((add_le_add hsub le_rfl).trans hm.symm.le)
  · have h1 := hmain (T ∩ ⋃ n, E n)
    have hdiff : (T ∩ ⋃ n, E n) \ ⋃ n, E n = ∅ := Set.sdiff_eq_empty.mpr Set.inter_subset_right
    have hinter : ∀ n, T ∩ (⋃ k, E k) ∩ E n = T ∩ E n := fun n => by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨⟨hxT, _⟩, hxn⟩ => ⟨hxT, hxn⟩, fun ⟨hxT, hxn⟩ => ⟨⟨hxT, n, hxn⟩, hxn⟩⟩
    rw [hdiff, coinOuter_empty, add_zero] at h1
    simpa [hinter] using h1

lemma isCoinMeas_of_measurableSet {E : Set (ℕ → Bool)} (hE : MeasurableSet E) : IsCoinMeas E := by
  -- The σ-algebra on `ℕ → Bool` is `MeasurableSpace.pi`, generated by single-coordinate cylinders
  have hpi : (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) ≤
      { MeasurableSet' := IsCoinMeas
        measurableSet_empty := fun T => by simp [coinOuter_empty]
        measurableSet_compl := fun _ h => isCoinMeas_compl h
        measurableSet_iUnion := fun s hs => by
          let d : ℕ → Set (ℕ → Bool) := fun n => s n \ ⋃ k < n, s k
          have hdm : ∀ n, IsCoinMeas (d n) := by
            intro n
            have hu : IsCoinMeas (⋃ k < n, s k) := by
              have hfin : (⋃ k < n, s k) = ⋃ k ∈ Finset.range n, s k := by
                ext x; simp [Finset.mem_range]
              rw [hfin]
              clear hfin
              induction n with
              | zero => intro T; simp [coinOuter_empty]
              | succ n ih =>
                have hu' : (⋃ k ∈ Finset.range (n + 1), s k) = (⋃ k ∈ Finset.range n, s k) ∪ s n :=
                  by
                  ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
                  constructor
                  · rintro ⟨k, hk, hx⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                    · exact Or.inl ⟨k, hlt, hx⟩
                    · exact Or.inr hx
                  · rintro (⟨k, hk, hx⟩ | hx)
                    · exact ⟨k, Nat.lt_succ_of_lt hk, hx⟩
                    · exact ⟨n, Nat.lt_succ_self n, hx⟩
                rw [hu']; exact isCoinMeas_union ih (hs n)
            have hdiff : d n = ( (s n)ᶜ ∪ (⋃ k < n, s k) )ᶜ := by
              ext x; simp [d]
            rw [hdiff]
            exact isCoinMeas_compl (isCoinMeas_union (isCoinMeas_compl (hs n)) hu)
          have hdd : Pairwise (Function.onFun Disjoint d) := by
            intro i j hij
            dsimp only [Function.onFun]
            wlog hlt : i < j generalizing i j
            · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
            rw [Set.disjoint_left]
            intro x hxi hxj
            exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
          have heq : (⋃ n, s n) = ⋃ n, d n := by
            ext x; simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨n, hn⟩
              classical
              have hex : ∃ m, x ∈ s m := ⟨n, hn⟩
              let k := Nat.find hex
              exact ⟨k, Nat.find_spec hex, fun hx => by
                rcases Set.mem_iUnion₂.mp hx with ⟨j, hjk, hxj⟩
                exact Nat.find_min hex hjk hxj⟩
            · rintro ⟨n, hn, _⟩; exact ⟨n, hn⟩
          rw [heq]
          exact (isCoinMeas_iUnion_disjoint hdm hdd).1 } := by
    rw [MeasurableSpace.pi, iSup_le_iff]
    rintro i _ ⟨t, _, rfl⟩
    -- Every subset `t ⊆ Bool` pulls back along `eval i` to a cylinder of horizon `i + 1`!
    classical
    let S : Finset (Fin (i + 1) → Bool) :=
      Finset.univ.filter (fun v => v ⟨i, Nat.lt_succ_self i⟩ ∈ t)
    have hcyl : (fun b : ℕ → Bool => b i) ⁻¹' t = coinCyl (i + 1) S := by
      ext b; simp [coinCyl, S]
    rw [hcyl]
    exact isCoinMeas_cyl (i + 1) S
  exact hpi E hE

/-- Genuine fair-coin probability measure on compact Cantor space `(ℕ → Bool,
MeasurableSpace.pi)`. -/
noncomputable def coinProb : ProbMeasure (ℕ → Bool) where
  toFun := coinOuter
  empty' := coinOuter_empty
  univ' := by
    have hu : (Set.univ : Set (ℕ → Bool)) = coinCyl 0 Finset.univ := by
      ext b; simpa [coinCyl] using Subsingleton.elim _ _
    rw [hu, coinOuter_cyl]
    simp [coinPre]
  mono' _ _ h := coinOuter_mono h
  iUnion_le' := coinOuter_iUnion_le
  iUnion_disjoint' s hm hd := by
    have h :=
      (isCoinMeas_iUnion_disjoint (fun n => isCoinMeas_of_measurableSet (hm n)) hd).2 Set.univ
    simpa [Set.univ_inter] using h

@[simp] lemma coinProb_cyl (N : ℕ) (S : Finset (Fin N → Bool)) :
    coinProb (coinCyl N S) = coinPre N S := coinOuter_cyl N S

end MeasureAndIntegral

/-! ## Section 3: Gaussian Sequence Measure `seqMeasure`, Independence, 1D `gaussInt` Bridge &
Likelihood Ratio -/

section GaussianSequenceModel

/-! ### 3.1 Binary Expansion `bitsToUnit` and 1D Standard Gaussian `stdGauss1D` -/

/-- Auxiliary definition `bitsTerm`. -/
noncomputable def bitsTerm (b : ℕ → Bool) (k : ℕ) : ℝ :=
  if b k then ((2 : ℝ) ^ (k + 1))⁻¹ else 0

lemma bitsTerm_nonneg (b : ℕ → Bool) (k : ℕ) : 0 ≤ bitsTerm b k := by
  unfold bitsTerm; split_ifs <;> positivity

lemma bitsTerm_le (b : ℕ → Bool) (k : ℕ) : bitsTerm b k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold bitsTerm; split_ifs
  · rw [one_div, inv_pow]
  · positivity

lemma hasSum_half_pow_succ : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have hg :=
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
  convert hg using 1
  · ext n; rw [pow_succ']
  · norm_num

lemma summable_bitsTerm (b : ℕ → Bool) : Summable (bitsTerm b) :=
  Summable.of_nonneg_of_le (bitsTerm_nonneg b) (bitsTerm_le b) hasSum_half_pow_succ.summable

/-- Binary expansion `ℕ → Bool → [0, 1]`. -/
noncomputable def bitsToUnit (b : ℕ → Bool) : ℝ := ∑' k : ℕ, bitsTerm b k

lemma bitsToUnit_nonneg (b : ℕ → Bool) : 0 ≤ bitsToUnit b :=
  tsum_nonneg (bitsTerm_nonneg b)

lemma bitsToUnit_le_one (b : ℕ → Bool) : bitsToUnit b ≤ 1 := by
  rw [← hasSum_half_pow_succ.tsum_eq]
  exact (summable_bitsTerm b).tsum_le_tsum (bitsTerm_le b) hasSum_half_pow_succ.summable

/-- Integer value of the first `N` bits in big-endian binary. -/
def prefixVal (N : ℕ) (v : Fin N → Bool) : ℕ :=
  ∑ k : Fin N, if v k then 2 ^ (N - 1 - k.val) else 0

lemma prefixVal_succ (N : ℕ) (v : Fin (N + 1) → Bool) :
    prefixVal (N + 1) v = (if v 0 then 2 ^ N else 0) + prefixVal N (fun i => v i.succ) := by
  unfold prefixVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.val_succ]
  rw [show N - (i.val + 1) = N - 1 - i.val by omega]

lemma prefixVal_lt (N : ℕ) (v : Fin N → Bool) : prefixVal N v < 2 ^ N := by
  induction N with
  | zero => simp [prefixVal]
  | succ N ih =>
    rw [prefixVal_succ, pow_succ]
    have := ih (fun i => v i.succ)
    split_ifs <;> omega

lemma prefixVal_injective (N : ℕ) : Function.Injective (prefixVal N) := by
  induction N with
  | zero => intro v w _; exact Subsingleton.elim v w
  | succ N ih =>
    intro v w h
    rw [prefixVal_succ, prefixVal_succ] at h
    have hv := prefixVal_lt N (fun i => v i.succ)
    have hw := prefixVal_lt N (fun i => w i.succ)
    have h0 : v 0 = w 0 := by
      cases hv0 : v 0 <;> cases hw0 : w 0 <;> simp [hv0, hw0] at h ⊢ <;> omega
    have htail : prefixVal N (fun i => v i.succ) = prefixVal N (fun i => w i.succ) := by
      rw [h0] at h; omega
    have hsucc := ih htail
    ext i
    refine Fin.cases h0 (fun j => congr_fun hsucc j) i

lemma card_filter_prefixVal_lt (N m : ℕ) (hm : m ≤ 2 ^ N) :
    ((Finset.univ : Finset (Fin N → Bool)).filter (fun v => prefixVal N v < m)).card = m := by
  have himg_univ : (Finset.univ : Finset (Fin N → Bool)).image (prefixVal N) =
    Finset.range (2 ^ N) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, _, rfl⟩
      exact Finset.mem_range.mpr (prefixVal_lt N v)
    · rw [Finset.card_range, Finset.card_image_of_injective _ (prefixVal_injective N),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let S := (Finset.univ : Finset (Fin N → Bool)).filter (fun v => prefixVal N v < m)
  have himg : S.image (prefixVal N) = Finset.range m := by
    ext k
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hkm
      have hk2 : k ∈ (Finset.univ : Finset (Fin N → Bool)).image (prefixVal N) := by
        rw [himg_univ]; exact Finset.mem_range.mpr (lt_of_lt_of_le hkm hm)
      rcases Finset.mem_image.mp hk2 with ⟨v, _, rfl⟩
      exact ⟨v, hkm, rfl⟩
  rw [← Finset.card_image_of_injective S (prefixVal_injective N), himg, Finset.card_range]

lemma bitsToUnit_bounds (N : ℕ) (b : ℕ → Bool) :
    (prefixVal N (fun i => b i) : ℝ) / (2 : ℝ) ^ N ≤ bitsToUnit b ∧
    bitsToUnit b ≤ ((prefixVal N (fun i => b i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by
  have hsplit := (summable_bitsTerm b).sum_add_tsum_nat_add N
  have hhead : ∑ k ∈ Finset.range N,
    bitsTerm b k = (prefixVal N (fun i => b i) : ℝ) / (2 : ℝ) ^ N := by
    rw [eq_div_iff (by positivity : (2 : ℝ) ^ N ≠ 0), Finset.sum_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun k => bitsTerm b k * (2 : ℝ) ^ N) N]
    unfold prefixVal
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bitsTerm
    split_ifs
    · have hk : k.val + 1 + (N - 1 - k.val) = N := by omega
      have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (k.val + 1) * (2 : ℝ) ^ (N - 1 - k.val) := by
        rw [← pow_add, hk]
      rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    · simp
  have htail_nn : 0 ≤ ∑' k : ℕ, bitsTerm b (k + N) :=
    tsum_nonneg fun k => bitsTerm_nonneg b (k + N)
  have htail_le : (∑' k : ℕ, bitsTerm b (k + N)) ≤ ((2 : ℝ) ^ N)⁻¹ := by
    have hgeom : HasSum (fun k : ℕ => ((2 : ℝ) ^ N)⁻¹ * (1 / 2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ N)⁻¹ := by
      simpa [mul_one] using hasSum_half_pow_succ.mul_left ((2 : ℝ) ^ N)⁻¹
    rw [← hgeom.tsum_eq]
    have hsum_shift : Summable (fun k : ℕ => bitsTerm b (k + N)) :=
      (summable_nat_add_iff N).mpr (summable_bitsTerm b)
    refine hsum_shift.tsum_le_tsum (fun k => ?_) hgeom.summable
    have hle := bitsTerm_le b (k + N)
    refine hle.trans_eq ?_
    rw [show k + N + 1 = N + (k + 1) by omega, pow_add, one_div, inv_pow]
  have htot : bitsToUnit b = (prefixVal N (fun i => b i) : ℝ) / (2 : ℝ) ^ N + ∑' k : ℕ,
    bitsTerm b (k + N) := by
    unfold bitsToUnit; rw [← hsplit, hhead]
  constructor
  · linarith
  · push_cast; rw [add_div, one_div]; linarith

lemma measurableSet_coinCyl (N : ℕ) (S : Finset (Fin N → Bool)) : MeasurableSet (coinCyl N S) := by
  have heq : coinCyl N S = ⋃ v ∈ S, ⋂ i : Fin N, (fun b : ℕ → Bool => b i.val) ⁻¹' {v i} := by
    ext b
    simp only [coinCyl, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨fun i => b i.val, h, fun _ => rfl⟩
    · rintro ⟨v, hv, hEq⟩
      have : (fun i : Fin N => b i.val) = v := funext hEq
      rwa [this]
  rw [heq]
  exact Finset.measurableSet_biUnion S fun v _ =>
    MeasurableSet.iInter fun i =>
      measurable_pi_apply (i.val : ℕ) (show MeasurableSet ({v i} : Set Bool) from trivial)

lemma measurable_bitsToUnit : Measurable bitsToUnit := by
  rw [measurable_iff_Ioi_real]
  intro a
  have heq : {b : ℕ → Bool | a < bitsToUnit b} =
      ⋃ N : ℕ,
        coinCyl N (Finset.univ.filter (fun v : Fin N → Bool =>
        a < (prefixVal N v : ℝ) / (2 : ℝ) ^ N)) := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, coinCyl, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hlt
      have htend : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by
          norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (bitsToUnit b - a) (sub_pos.mpr hlt)
      have hN_lt : ((2 : ℝ) ^ N)⁻¹ < bitsToUnit b - a := by
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
      have hb := (bitsToUnit_bounds N b).2
      push_cast at hb
      rw [add_div, one_div] at hb
      exact ⟨N, by linarith⟩
    · rintro ⟨N, hN⟩
      exact lt_of_lt_of_le hN (bitsToUnit_bounds N b).1
  rw [heq]
  exact MeasurableSet.iUnion fun N => measurableSet_coinCyl N _

lemma coinProb_bitsToUnit_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    coinProb {b : ℕ → Bool | bitsToUnit b ≤ u} = ENNReal.ofReal u := by
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · have : {b : ℕ → Bool | bitsToUnit b ≤ 1} = Set.univ := by
      ext b; simp [bitsToUnit_le_one b]
    rw [this, coinProb.univ, ENNReal.ofReal_one]
  · refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have htend : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by
          norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε : ℝ) hε_pos
      have hN_lt : ((2 : ℝ) ^ N)⁻¹ < (ε : ℝ) := by
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
      let m := Nat.floor (u * (2 : ℝ) ^ N)
      have hm_lt : m < 2 ^ N := by
        have h1 : (m : ℝ) ≤ u * (2 : ℝ) ^ N := Nat.floor_le (mul_nonneg hu0 (by positivity))
        have h2 : u * (2 : ℝ) ^ N < (2 : ℝ) ^ N := by
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        have h3 : (m : ℝ) < ((2 ^ N : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      let S := (Finset.univ : Finset (Fin N → Bool)).filter (fun v => prefixVal N v < m + 1)
      have hsub : {b : ℕ → Bool | bitsToUnit b ≤ u} ⊆ coinCyl N S := by
        intro b hb
        simp only [coinCyl, S, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (prefixVal N (fun i => b i) : ℝ) / (2 : ℝ) ^ N ≤ u :=
          (bitsToUnit_bounds N b).1.trans hb
        have h2 : (prefixVal N (fun i => b i) : ℝ) ≤ u * (2 : ℝ) ^ N := by
          rwa [div_le_iff₀ (by positivity)] at h1
        have h3 : prefixVal N (fun i => b i) ≤ m := Nat.le_floor h2
        exact Nat.lt_succ_of_le h3
      have hcard : S.card = m + 1 := card_filter_prefixVal_lt N (m + 1) (by omega)
      have hreal : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ u + (ε : ℝ) := by
        have h1 : (m : ℝ) ≤ u * (2 : ℝ) ^ N := Nat.floor_le (mul_nonneg hu0 (by positivity))
        have h2 : (1 : ℝ) < (ε : ℝ) * (2 : ℝ) ^ N := by
          have := mul_lt_mul_of_pos_right hN_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)
          rwa [inv_mul_cancel₀ (by positivity)] at this
        rw [div_le_iff₀ (by positivity)]
        push_cast; linarith
      calc coinProb {b | bitsToUnit b ≤ u}
          ≤ coinProb (coinCyl N S) := coinProb.mono hsub
        _ = ((m + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ N := by rw [coinProb_cyl, coinPre, hcard]
        _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) := by
            rw [ENNReal.ofReal_div_of_pos (by
              positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
            simp
        _ ≤ ENNReal.ofReal (u + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal u + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hu0 hε_pos.le, ENNReal.ofReal_coe_nnreal]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have htend : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by
          norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε : ℝ) hε_pos
      have hN_lt : ((2 : ℝ) ^ N)⁻¹ < (ε : ℝ) := by
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
      let m := Nat.floor (u * (2 : ℝ) ^ N)
      have hm_le : m ≤ 2 ^ N := by
        have h1 : (m : ℝ) ≤ u * (2 : ℝ) ^ N := Nat.floor_le (mul_nonneg hu0 (by positivity))
        have h2 : (m : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        exact_mod_cast h2
      let S := (Finset.univ : Finset (Fin N → Bool)).filter (fun v => prefixVal N v < m)
      have hsub : coinCyl N S ⊆ {b : ℕ → Bool | bitsToUnit b ≤ u} := by
        intro b hb
        simp only [coinCyl, S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have h1 : ((prefixVal N (fun i => b i) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hb
        have h2 : (m : ℝ) ≤ u * (2 : ℝ) ^ N := Nat.floor_le (mul_nonneg hu0 (by positivity))
        have h3 : ((prefixVal N (fun i => b i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ u := by
          rw [div_le_iff₀ (by positivity)]; linarith
        exact (bitsToUnit_bounds N b).2.trans h3
      have hcard : S.card = m := card_filter_prefixVal_lt N m hm_le
      have hreal : u ≤ (m : ℝ) / (2 : ℝ) ^ N + (ε : ℝ) := by
        have h1 : u * (2 : ℝ) ^ N < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (1 : ℝ) < (ε : ℝ) * (2 : ℝ) ^ N := by
          have := mul_lt_mul_of_pos_right hN_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)
          rwa [inv_mul_cancel₀ (by positivity)] at this
        have h3 : u * (2 : ℝ) ^ N ≤ (m : ℝ) + (ε : ℝ) * (2 : ℝ) ^ N := by linarith
        have h4 : u ≤ ((m : ℝ) + (ε : ℝ) * (2 : ℝ) ^ N) / (2 : ℝ) ^ N :=
          (le_div_iff₀ (by positivity)).mpr h3
        rw [add_div, mul_div_cancel_right₀ _ (by positivity)] at h4
        exact h4
      calc ENNReal.ofReal u
          ≤ ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ N + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ N) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (by positivity) hε_pos.le, ENNReal.ofReal_coe_nnreal]
        _ = coinProb (coinCyl N S) + (ε : ℝ≥0∞) := by
            rw [coinProb_cyl, coinPre, hcard, ENNReal.ofReal_div_of_pos (by positivity),
              ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]; simp
        _ ≤ coinProb {b | bitsToUnit b ≤ u} + (ε : ℝ≥0∞) := add_le_add (coinProb.mono hsub) le_rfl

lemma coinProb_bitsToUnit_eq_zero : coinProb {b : ℕ → Bool | bitsToUnit b = 0} = 0 := by
  have hsub : {b : ℕ → Bool | bitsToUnit b = 0} ⊆ {b | bitsToUnit b ≤ 0} := fun _ h => h.le
  exact le_antisymm ((coinProb.mono hsub).trans (by
    rw [coinProb_bitsToUnit_le le_rfl zero_le_one]; simp)) (zero_le)

lemma coinProb_bitsToUnit_eq_one : coinProb {b : ℕ → Bool | bitsToUnit b = 1} = 0 := by
  have hlt : coinProb {b : ℕ → Bool | bitsToUnit b < 1} = 1 := by
    have heq : {b : ℕ → Bool | bitsToUnit b < 1} = ⋃ n : ℕ,
      {b | bitsToUnit b ≤ 1 - ((n + 1 : ℕ) : ℝ)⁻¹} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h1
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
        exact ⟨n, by rw [one_div] at hn; push_cast; linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    rw [heq, coinProb.iUnion_monotone]
    · refine le_antisymm (iSup_le fun n => coinProb.le_one _) ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε_pos
      have h1 : (1 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      have h0 : 0 ≤ (1 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
          exact_mod_cast (by omega : 1 ≤ n + 1))
        linarith
      have hle : (1 : ℝ) ≤ (1 - ((n + 1 : ℕ) : ℝ)⁻¹) + (ε : ℝ) := by
        rw [one_div] at hn; push_cast; linarith
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ((1 - ((n + 1 : ℕ) : ℝ)⁻¹) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (1 - ((n + 1 : ℕ) : ℝ)⁻¹) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add h0 hε_pos.le, ENNReal.ofReal_coe_nnreal]
        _ = coinProb {b | bitsToUnit b ≤ 1 - ((n + 1 : ℕ) : ℝ)⁻¹} + (ε : ℝ≥0∞) := by
            rw [coinProb_bitsToUnit_le h0 h1]
        _ ≤ (⨆ k : ℕ, coinProb {b | bitsToUnit b ≤ 1 - ((k + 1 : ℕ) : ℝ)⁻¹}) + (ε : ℝ≥0∞) :=
            add_le_add (le_iSup (fun k : ℕ =>
              coinProb {b | bitsToUnit b ≤ 1 - ((k + 1 : ℕ) : ℝ)⁻¹}) n) le_rfl
    · intro n; exact measurable_bitsToUnit (measurableSet_Iic_real _)
    · intro n₁ n₂ hle b hb
      dsimp only [Set.mem_ofPred_eq] at hb ⊢
      have hinv : ((n₂ + 1 : ℕ) : ℝ)⁻¹ ≤ ((n₁ + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast (by omega : n₁ + 1 ≤ n₂ + 1))
      linarith
  have hcompl : {b : ℕ → Bool | bitsToUnit b = 1} = {b | bitsToUnit b < 1}ᶜ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm (bitsToUnit_le_one b) h⟩
  have hmeas_lt : MeasurableSet {b : ℕ → Bool | bitsToUnit b < 1} :=
    measurable_bitsToUnit (measurableSet_Iio_real 1)
  rw [hcompl, coinProb.compl hmeas_lt, hlt, tsub_self]

/-- Standard 1D Gaussian variable `Φ⁻¹(U)` on Cantor space `ℕ → Bool`. -/
noncomputable def stdGauss1D (b : ℕ → Bool) : ℝ := gaussQuantile (bitsToUnit b)

lemma measurable_gaussQuantile : Measurable gaussQuantile := by
  rw [measurable_iff_Ioi_real]
  intro a
  have heq : {u : ℝ | a < gaussQuantile u} =
      (Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (gaussCDF a)) ∪ (if a < 0 then (Set.Ioo (0 : ℝ) 1)ᶜ else ∅) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    by_cases hu : 0 < u ∧ u < 1
    · rw [lt_gaussQuantile_iff hu.1 hu.2]
      split_ifs <;> simp [hu]
    · have h0 : gaussQuantile u = 0 := by unfold gaussQuantile; rw [dite_eq_right hu]
      rw [h0]
      split_ifs with ha
      · simp [hu, ha]
      · simp [hu, ha]
  rw [heq]
  refine ((measurableSet_Ioo_real 0 1).inter (measurableSet_Ioi_real _)).union ?_
  split_ifs
  · exact (measurableSet_Ioo_real 0 1).compl
  · exact MeasurableSet.empty

lemma measurable_stdGauss1D : Measurable stdGauss1D :=
  measurable_gaussQuantile.comp measurable_bitsToUnit

lemma coinProb_stdGauss1D_le (x : ℝ) :
    coinProb {b : ℕ → Bool | stdGauss1D b ≤ x} = ENNReal.ofReal (gaussCDF x) := by
  let Z := {b : ℕ → Bool | bitsToUnit b = 0} ∪ {b : ℕ → Bool | bitsToUnit b = 1}
  have hZ0 : coinProb Z = 0 :=
    le_antisymm ((coinProb.union_le _ _).trans (by
      rw [coinProb_bitsToUnit_eq_zero, coinProb_bitsToUnit_eq_one, add_zero])) (zero_le)
  have hsub1 : {b | stdGauss1D b ≤ x} ⊆ {b | bitsToUnit b ≤ gaussCDF x} ∪ Z := by
    intro b hb
    by_cases h0 : bitsToUnit b = 0
    · exact Or.inr (Or.inl h0)
    by_cases h1 : bitsToUnit b = 1
    · exact Or.inr (Or.inr h1)
    have hgt : 0 < bitsToUnit b := lt_of_le_of_ne (bitsToUnit_nonneg b) (Ne.symm h0)
    have hlt : bitsToUnit b < 1 := lt_of_le_of_ne (bitsToUnit_le_one b) h1
    exact Or.inl ((gaussQuantile_le_iff hgt hlt).mp hb)
  have hsub2 : {b | bitsToUnit b ≤ gaussCDF x} ⊆ {b | stdGauss1D b ≤ x} ∪ Z := by
    intro b hb
    by_cases h0 : bitsToUnit b = 0
    · exact Or.inr (Or.inl h0)
    by_cases h1 : bitsToUnit b = 1
    · exact Or.inr (Or.inr h1)
    have hgt : 0 < bitsToUnit b := lt_of_le_of_ne (bitsToUnit_nonneg b) (Ne.symm h0)
    have hlt : bitsToUnit b < 1 := lt_of_le_of_ne (bitsToUnit_le_one b) h1
    exact Or.inl ((gaussQuantile_le_iff hgt hlt).mpr hb)
  have h1 : coinProb {b | stdGauss1D b ≤ x} ≤ ENNReal.ofReal (gaussCDF x) := by
    calc coinProb {b | stdGauss1D b ≤ x}
        ≤ coinProb ({b | bitsToUnit b ≤ gaussCDF x} ∪ Z) := coinProb.mono hsub1
      _ ≤ coinProb {b | bitsToUnit b ≤ gaussCDF x} + coinProb Z := coinProb.union_le _ _
      _ = ENNReal.ofReal (gaussCDF x) := by
          rw [hZ0, add_zero, coinProb_bitsToUnit_le (gaussCDF_pos x).le (gaussCDF_lt_one x).le]
  have h2 : ENNReal.ofReal (gaussCDF x) ≤ coinProb {b | stdGauss1D b ≤ x} := by
    calc ENNReal.ofReal (gaussCDF x)
        = coinProb {b | bitsToUnit b ≤ gaussCDF x} :=
          (coinProb_bitsToUnit_le (gaussCDF_pos x).le (gaussCDF_lt_one x).le).symm
      _ ≤ coinProb ({b | stdGauss1D b ≤ x} ∪ Z) := coinProb.mono hsub2
      _ ≤ coinProb {b | stdGauss1D b ≤ x} + coinProb Z := coinProb.union_le _ _
      _ = coinProb {b | stdGauss1D b ≤ x} := by rw [hZ0, add_zero]
  exact le_antisymm h1 h2

lemma coinProb_stdGauss1D_Ioc {a c : ℝ} (hac : a ≤ c) :
    coinProb {b : ℕ → Bool | stdGauss1D b ∈ Ioc a c} = ENNReal.ofReal (gaussCDF c - gaussCDF a) :=
      by
  have hdiff : {b : ℕ → Bool | stdGauss1D b ∈ Ioc a c} =
      {b | stdGauss1D b ≤ c} \ {b | stdGauss1D b ≤ a} := by
    ext b; simp [Set.mem_Ioc, Set.mem_sdiff, not_le, and_comm]
  have hsub : {b : ℕ → Bool | stdGauss1D b ≤ a} ⊆ {b | stdGauss1D b ≤ c} :=
    fun _ h => le_trans h hac
  have hmc : MeasurableSet {b : ℕ → Bool | stdGauss1D b ≤ c} :=
    measurable_stdGauss1D (measurableSet_Iic_real c)
  have hma : MeasurableSet {b : ℕ → Bool | stdGauss1D b ≤ a} :=
    measurable_stdGauss1D (measurableSet_Iic_real a)
  rw [hdiff, coinProb.diff_subset hmc hma hsub,
    coinProb_stdGauss1D_le c, coinProb_stdGauss1D_le a,
    ENNReal.ofReal_sub _ (gaussCDF_pos a).le]

/-! ### 3.2 Generalized Cylinders, Coordinate Relabeling & Disjoint-Coordinate Independence -/

/-- Generalized cylinder set on an arbitrary finite coordinate set `F : Finset ℕ`. -/
def genCyl (F : Finset ℕ) (S : Finset (F → Bool)) : Set (ℕ → Bool) :=
  {b | (fun k : F => b k.val) ∈ S}

lemma measurableSet_genCyl (F : Finset ℕ) (S : Finset (F → Bool)) : MeasurableSet (genCyl F S) := by
  have heq : genCyl F S = ⋃ v ∈ S, ⋂ k : F, (fun b : ℕ → Bool => b k.val) ⁻¹' {v k} := by
    ext b
    simp only [genCyl, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨fun k => b k.val, h, fun _ => rfl⟩
    · rintro ⟨v, hv, hEq⟩
      have : (fun k : F => b k.val) = v := funext hEq
      rwa [this]
  rw [heq]
  exact Finset.measurableSet_biUnion S fun v _ =>
    MeasurableSet.iInter fun k =>
      measurable_pi_apply k.val (show MeasurableSet ({v k} : Set Bool) from trivial)

lemma coinProb_genCyl (F : Finset ℕ) (S : Finset (F → Bool)) :
    coinProb (genCyl F S) = (S.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ F.card := by
  classical
  let N := F.sup id + 1
  have hlt : ∀ k ∈ F, k < N := fun k hk => Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let T : Finset (Fin N → Bool) :=
    Finset.univ.filter (fun v => (fun k : F => v ⟨k.val, hlt k.val k.property⟩) ∈ S)
  have hcyl : genCyl F S = coinCyl N T := by
    ext b; simp [genCyl, coinCyl, T]
  -- Bijection `(Fin N → Bool) ≃ (F → Bool) × ({i : Fin N // i.val ∉ F} → Bool)`
  let e : (Fin N → Bool) ≃ (F → Bool) × ({i : Fin N // i.val ∉ F} → Bool) :=
    { toFun := fun v => (fun k => v ⟨k.val, hlt k.val k.property⟩, fun j => v j.val)
      invFun := fun p i => if hi : i.val ∈ F then p.1 ⟨i.val, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun v => by
        ext i; by_cases hi : i.val ∈ F <;> simp [hi]
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext
        · ext k; simp [k.property]
        · ext j; simp [j.property] }
  have himg : T.image e = S ×ˢ (Finset.univ : Finset ({i : Fin N // i.val ∉ F} → Bool)) := by
    ext ⟨p₁, p₂⟩
    simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true]
    constructor
    · rintro ⟨v, hv, hEq⟩
      have h1 : (e v).1 = p₁ := congr_arg Prod.fst hEq
      rwa [← h1]
    · intro hp₁
      refine ⟨e.symm (p₁, p₂), ?_, e.apply_symm_apply _⟩
      have : (fun k : F => e.symm (p₁, p₂) ⟨k.val, hlt k.val k.property⟩) = p₁ := by
        ext k; simp [e, k.property]
      rwa [this]
  have hcard_T : T.card = S.card * 2 ^ (Fintype.card {i : Fin N // i.val ∉ F}) := by
    have h := Finset.card_image_of_injective T e.injective
    rw [himg, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at h
    exact h.symm
  have hcard_sum : F.card + Fintype.card {i : Fin N // i.val ∉ F} = N := by
    let Ffin : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val ∈ F)
    have hFcard : Ffin.card = F.card := by
      have himgF : Ffin.image Fin.val = F := by
        ext n
        simp only [Ffin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hn => ⟨⟨n, hlt n hn⟩, hn, rfl⟩⟩
      rw [← himgF, Finset.card_image_of_injective _ Fin.val_injective]
    have hcompl : Fintype.card {i : Fin N // i.val ∉ F} = (Finset.univ \ Ffin).card := by
      rw [Fintype.card_subtype]
      congr 1; ext i; simp [Ffin]
    rw [hcompl, ← hFcard, Finset.card_sdiff, Finset.inter_univ]
    have hle : Ffin.card ≤ (Finset.univ : Finset (Fin N)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle ⊢
    omega
  rw [hcyl, coinProb_cyl, coinPre, hcard_T, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ≥0∞) ^ N =
    (2 : ℝ≥0∞) ^ F.card * (2 : ℝ≥0∞) ^ Fintype.card {i : Fin N // i.val ∉ F} := by
    rw [← pow_add, hcard_sum]
  rw [hpow]
  exact ENNReal.mul_div_mul_right _ _
    (pow_ne_zero _ (by norm_num : (2 : ℝ≥0∞) ≠ 0))
    (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))

lemma coinProb_genCyl_inter_disjoint {F₁ F₂ : Finset ℕ} (hd : Disjoint F₁ F₂)
    (S₁ : Finset (F₁ → Bool)) (S₂ : Finset (F₂ → Bool)) :
    coinProb (genCyl F₁ S₁ ∩ genCyl F₂ S₂) = coinProb (genCyl F₁ S₁) * coinProb (genCyl F₂ S₂) := by
  classical
  let e : ((F₁ ∪ F₂ : Finset ℕ) → Bool) ≃ (F₁ → Bool) × (F₂ → Bool) :=
    { toFun := fun v => (fun k => v ⟨k.val, Finset.mem_union_left F₂ k.property⟩,
                         fun k => v ⟨k.val, Finset.mem_union_right F₁ k.property⟩)
      invFun := fun p k =>
        if h1 : k.val ∈ F₁ then p.1 ⟨k.val, h1⟩
        else p.2 ⟨k.val, (Finset.mem_union.mp k.property).resolve_left h1⟩
      left_inv := fun v => by
        ext k; by_cases h1 : k.val ∈ F₁ <;> simp [h1]
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext
        · ext k; simp [k.property]
        · ext k
          have hnot : k.val ∉ F₁ := Finset.disjoint_right.mp hd k.property
          simp [hnot] }
  let S₁₂ : Finset ((F₁ ∪ F₂ : Finset ℕ) → Bool) := (S₁ ×ˢ S₂).image e.symm
  have hinter : genCyl F₁ S₁ ∩ genCyl F₂ S₂ = genCyl (F₁ ∪ F₂) S₁₂ := by
    ext b
    simp only [Set.mem_inter_iff, genCyl, Set.mem_ofPred_eq, S₁₂, Finset.mem_image,
      Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(fun k => b k.val, fun k => b k.val), ⟨h1, h2⟩, ?_⟩
      ext k; by_cases hk : k.val ∈ F₁ <;> simp [e, hk]
    · rintro ⟨⟨p₁, p₂⟩, ⟨hp1, hp2⟩, hEq⟩
      have h1 : (fun k : F₁ => b k.val) = p₁ := by
        ext k
        have := congr_fun hEq ⟨k.val, Finset.mem_union_left F₂ k.property⟩
        simpa [e, k.property] using this.symm
      have h2 : (fun k : F₂ => b k.val) = p₂ := by
        ext k
        have hnot : k.val ∉ F₁ := Finset.disjoint_right.mp hd k.property
        have := congr_fun hEq ⟨k.val, Finset.mem_union_right F₁ k.property⟩
        simpa [e, hnot] using this.symm
      rw [h1, h2]; exact ⟨hp1, hp2⟩
  rw [hinter, coinProb_genCyl, coinProb_genCyl, coinProb_genCyl,
    Finset.card_image_of_injective _ e.symm.injective, Finset.card_product,
    Finset.card_union_of_disjoint hd, Nat.cast_mul, pow_add,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num))) (Or.inl (ENNReal.pow_ne_top (by
      norm_num)))]
  ring

/-- Sub-σ-algebra on `ℕ → Bool` generated by coordinates in `I : Set ℕ`. -/
@[instance_reducible]
def coordSigma (I : Set ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun b (k : I) => b k.val) MeasurableSpace.pi

lemma coordSigma_le_pi (I : Set ℕ) : coordSigma I ≤ MeasurableSpace.pi :=
  measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun k : I => measurable_pi_apply k.val)

/-- Auxiliary definition `genCylSystem`. -/
def genCylSystem (I : Set ℕ) : Set (Set (ℕ → Bool)) :=
  {E | ∃ (F : Finset ℕ) (_ : ∀ k ∈ F, k ∈ I) (S : Finset (F → Bool)), E = genCyl F S}

lemma isPiSystem_genCylSystem (I : Set ℕ) : IsPiSystem (genCylSystem I) := by
  classical
  rintro _ ⟨F₁, hF₁, S₁, rfl⟩ _ ⟨F₂, hF₂, S₂, rfl⟩ _
  refine ⟨F₁ ∪ F₂, fun k hk => (Finset.mem_union.mp hk).elim (hF₁ k) (hF₂ k),
    Finset.univ.filter (fun v =>
      (fun k : F₁ => v ⟨k.val, Finset.mem_union_left F₂ k.property⟩) ∈ S₁ ∧
      (fun k : F₂ => v ⟨k.val, Finset.mem_union_right F₁ k.property⟩) ∈ S₂), ?_⟩
  ext b; simp [genCyl]

lemma coordSigma_eq_generateFrom_genCylSystem (I : Set ℕ) :
    coordSigma I = MeasurableSpace.generateFrom (genCylSystem I) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [coordSigma, MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.pi, iSup_le_iff]
    rintro k _ ⟨t, _, rfl⟩
    let S : Finset (({k.val} : Finset ℕ) → Bool) :=
      Finset.univ.filter (fun v => v ⟨k.val, Finset.mem_singleton_self _⟩ ∈ t)
    have heq : (fun b : ℕ → Bool => b k.val) ⁻¹' t = genCyl {k.val} S := by
      ext b; simp [genCyl, S]
    change @MeasurableSet (ℕ → Bool) (MeasurableSpace.generateFrom (genCylSystem I))
      ((fun b : ℕ → Bool => b k.val) ⁻¹' t)
    rw [heq]
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨{k.val}, fun n hn => (Finset.mem_singleton.mp hn) ▸ k.property, S, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨F, hF, S, rfl⟩
    let S' : Set (I → Bool) := {w | (fun k : F => w ⟨k.val, hF k.val k.property⟩) ∈ S}
    have hmeas : @MeasurableSet (I → Bool) MeasurableSpace.pi S' := by
      have heq : S' = ⋃ v ∈ S, ⋂ k : F,
        (fun w : I → Bool => w ⟨k.val, hF k.val k.property⟩) ⁻¹' {v k} := by
        ext w
        simp only [S', Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun h => ⟨fun k => w ⟨k.val, hF k.val k.property⟩, h, fun _ => rfl⟩,
          fun ⟨v, hv, hEq⟩ => (by
            have : (fun k : F => w ⟨k.val, hF k.val k.property⟩) = v := funext hEq
            rwa [this])⟩
      rw [heq]
      exact Finset.measurableSet_biUnion S fun v _ =>
        MeasurableSet.iInter fun k => measurable_pi_apply (⟨k.val, hF k.val k.property⟩ : I)
          (show MeasurableSet ({v k} : Set Bool) from trivial)
    exact show ∃ s, @MeasurableSet (I → Bool) MeasurableSpace.pi s ∧
      (fun b (k : I) => b k.val) ⁻¹' s = genCyl F S from
      ⟨S', hmeas, by ext b; simp [genCyl, S']⟩

/-- Exact independence of arbitrary disjoint coordinate sets under `coinProb`. -/
theorem coinProb_inter_indep {I J : Set ℕ} (hd : Disjoint I J)
    {E₁ E₂ : Set (ℕ → Bool)}
    (h₁ : @MeasurableSet (ℕ → Bool) (coordSigma I) E₁)
    (h₂ : @MeasurableSet (ℕ → Bool) (coordSigma J) E₂) :
    coinProb (E₁ ∩ E₂) = coinProb E₁ * coinProb E₂ := by
  have hstep1 : ∀ C₁ ∈ genCylSystem I, ∀ E₂, @MeasurableSet _ (coordSigma J) E₂ →
      coinProb (C₁ ∩ E₂) = coinProb C₁ * coinProb E₂ := by
    rintro C₁ ⟨F₁, hF₁, S₁, rfl⟩ E₂ hE₂
    by_cases h0 : coinProb (genCyl F₁ S₁) = 0
    · rw [h0, zero_mul]
      exact le_antisymm ((coinProb.mono Set.inter_subset_left).trans h0.le) (zero_le)
    · have hne : coinProb (genCyl F₁ S₁) ≠ ⊤ := coinProb.ne_top _
      let μ₁ : @ProbMeasure (ℕ → Bool) (coordSigma J) :=
        @ProbMeasure.mk (ℕ → Bool) (coordSigma J)
          (fun E => (coinProb (genCyl F₁ S₁))⁻¹ * coinProb (genCyl F₁ S₁ ∩ E))
          (by simp)
          (by simp [ENNReal.inv_mul_cancel h0 hne])
          (fun _ _ h =>
            mul_le_mul_of_nonneg_left (coinProb.mono (Set.inter_subset_inter_right _ h))
            (zero_le))
          (fun s => by
            rw [Set.inter_iUnion, ENNReal.tsum_mul_left]
            exact mul_le_mul_of_nonneg_left (coinProb.iUnion_le _) (zero_le))
          (fun s hm hdj => by
            rw [Set.inter_iUnion, coinProb.iUnion_disjoint _
              (fun n => (measurableSet_genCyl F₁ S₁).inter (coordSigma_le_pi J _ (hm n)))
              (fun i j hij => (hdj hij).mono Set.inter_subset_right Set.inter_subset_right),
              ENNReal.tsum_mul_left])
      let μ₂ : @ProbMeasure (ℕ → Bool) (coordSigma J) :=
        @ProbMeasure.mk (ℕ → Bool) (coordSigma J)
          coinProb coinProb.empty coinProb.univ (fun _ _ h => coinProb.mono h)
          (fun s => coinProb.iUnion_le s)
          (fun s hm hdj => coinProb.iUnion_disjoint s (fun n => coordSigma_le_pi J _ (hm n)) hdj)
      have heq_pi : ∀ C₂ ∈ genCylSystem J, μ₁ C₂ = μ₂ C₂ := by
        rintro _ ⟨F₂, hF₂, S₂, rfl⟩
        have hFdisj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun k hk1 hk2 =>
          Set.disjoint_left.mp hd (hF₁ k hk1) (hF₂ k hk2)
        change (coinProb (genCyl F₁ S₁))⁻¹ * coinProb (genCyl F₁ S₁ ∩ genCyl F₂ S₂) =
          coinProb (genCyl F₂ S₂)
        rw [coinProb_genCyl_inter_disjoint hFdisj S₁ S₂, ← mul_assoc,
          ENNReal.inv_mul_cancel h0 hne, one_mul]
      have hagree := ProbMeasure.ext_of_piSystem μ₁ μ₂ (isPiSystem_genCylSystem J)
        (coordSigma_eq_generateFrom_genCylSystem J) heq_pi E₂ hE₂
      have hmul := congr_arg (coinProb (genCyl F₁ S₁) * ·) hagree
      dsimp only [μ₁, μ₂] at hmul
      rwa [← mul_assoc, ENNReal.mul_inv_cancel h0 hne, one_mul] at hmul
  -- Now fix `E₂` and apply π-λ in `E₁`!
  by_cases h0 : coinProb E₂ = 0
  · rw [h0, mul_zero]
    exact le_antisymm ((coinProb.mono Set.inter_subset_right).trans h0.le) (zero_le)
  · have hne : coinProb E₂ ≠ ⊤ := coinProb.ne_top _
    let ν₁ : @ProbMeasure (ℕ → Bool) (coordSigma I) :=
      @ProbMeasure.mk (ℕ → Bool) (coordSigma I)
        (fun E => (coinProb E₂)⁻¹ * coinProb (E ∩ E₂))
        (by simp)
        (by simp [ENNReal.inv_mul_cancel h0 hne])
        (fun _ _ h =>
          mul_le_mul_of_nonneg_left (coinProb.mono (Set.inter_subset_inter_left _ h)) (zero_le))
        (fun s => by
          rw [Set.iUnion_inter, ENNReal.tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (coinProb.iUnion_le _) (zero_le))
        (fun s hm hdj => by
          rw [Set.iUnion_inter, coinProb.iUnion_disjoint _
            (fun n => (coordSigma_le_pi I _ (hm n)).inter (coordSigma_le_pi J _ h₂))
            (fun i j hij => (hdj hij).mono Set.inter_subset_left Set.inter_subset_left),
            ENNReal.tsum_mul_left])
    let ν₂ : @ProbMeasure (ℕ → Bool) (coordSigma I) :=
      @ProbMeasure.mk (ℕ → Bool) (coordSigma I)
        coinProb coinProb.empty coinProb.univ (fun _ _ h => coinProb.mono h)
        (fun s => coinProb.iUnion_le s)
        (fun s hm hdj => coinProb.iUnion_disjoint s (fun n => coordSigma_le_pi I _ (hm n)) hdj)
    have heq_pi : ∀ C₁ ∈ genCylSystem I, ν₁ C₁ = ν₂ C₁ := by
      intro C₁ hC₁
      change (coinProb E₂)⁻¹ * coinProb (C₁ ∩ E₂) = coinProb C₁
      rw [hstep1 C₁ hC₁ E₂ h₂, mul_comm (coinProb C₁), ← mul_assoc, ENNReal.inv_mul_cancel h0 hne,
        one_mul]
    have hagree := ProbMeasure.ext_of_piSystem ν₁ ν₂ (isPiSystem_genCylSystem I)
      (coordSigma_eq_generateFrom_genCylSystem I) heq_pi E₁ h₁
    have hmul := congr_arg (coinProb E₂ * ·) hagree
    dsimp only [ν₁, ν₂] at hmul
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hne, one_mul, mul_comm] at hmul
    exact hmul


end GaussianSequenceModel
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
