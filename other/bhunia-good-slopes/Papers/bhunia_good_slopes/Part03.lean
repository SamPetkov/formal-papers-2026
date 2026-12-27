module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join
Classifications and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q",
Hexagon 2612.01054v1 (9 December 2026), https://hexagonmath.org/2612.01054v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/bhunia-good-slopes-lean/tree/2da45f83e8fbb7cee53b56520a127a8d45643c07
-/

public import Papers.bhunia_good_slopes.Part02

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 3)

Part 3 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-- Theorem 2.3(3): Fibre-Join holds at `(m, q) = (9, 5)` (`n = 45`). -/
theorem fibreJoin_boundary_9_5
    (g₁ : ZMod 9 × ZMod 5 → ZMod 9) (g₂ : ZMod 9 × ZMod 5 → ZMod 5)
    (hg : IsLemma61 (9 * 5) (ofCRT (by decide : Nat.Coprime 9 5) g₁ g₂)) :
    SatisfiesFibreJoin g₁ g₂ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcop : Nat.Coprime 9 5 := by decide
  rw [satisfiesFibreJoin_iff_no_vertical hcop g₁ g₂ hg]
  intro v₀ r₀ ⟨t₀, ht₀⟩
  set S : Finset (ZMod 9) := Finset.univ.filter (fun s => g₁ (s, t₀) + (v₀ : ZMod 9) * s = r₀)
  have hS_card : S.card = 5 := by
    set Φ := Finset.univ.filter (fun st : ZMod 9 × ZMod 5 => g₁ st + (v₀ : ZMod 9) * st.1 = r₀)
    have heq : Φ = S.image (fun s => (s, t₀)) := by
      ext ⟨s, t'⟩
      simp only [Φ, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        have ht' : t' = t₀ := ht₀ (s, t') h
        exact ⟨s, ht' ▸ h, Prod.ext rfl ht'.symm⟩
      · rintro ⟨s', hs', he⟩
        have h1 : s' = s := congr_arg Prod.fst he
        have h2 : t₀ = t' := congr_arg Prod.snd he
        rw [← h1, ← h2]; exact hs'
    have hc : Φ.card = S.card := by
      rw [heq, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h)]
    exact hc.symm.trans (fibre_dichotomy hcop g₁ g₂ hg v₀ r₀).1
  let v₁ : (ZMod 9)ˣ := (zmod9_unit_add_three v₀).unit
  have hv1 : (v₁ : ZMod 9) = (v₀ : ZMod 9) + 3 := (zmod9_unit_add_three v₀).unit_spec
  let v₂ : (ZMod 9)ˣ := (zmod9_unit_add_three v₁).unit
  have hv2 : (v₂ : ZMod 9) = (v₀ : ZMod 9) + 6 := by
    have h : (v₂ : ZMod 9) = (v₁ : ZMod 9) + 3 := (zmod9_unit_add_three v₁).unit_spec
    rw [hv1] at h; linear_combination h
  have hat_most_one : ∀ (v : (ZMod 9)ˣ) (a b : ZMod 9), a ≠ b →
      2 ≤ (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = a)).card →
      2 ≤ (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = b)).card →
        False := by
    intro v a b hab ha hb
    have ha5 : (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = a)).card =
      5 := by
      rcases slice_fibre_card_mem hcop g₁ g₂ hg v t₀ a with h | h | h <;> omega
    have hb5 : (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = b)).card =
      5 := by
      rcases slice_fibre_card_mem hcop g₁ g₂ hg v t₀ b with h | h | h <;> omega
    have hdisj : Disjoint (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = a))
        (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = b)) := by
      rw [Finset.disjoint_left]
      intro s hsa hsb
      exact hab ((Finset.mem_filter.mp hsa).2.symm.trans (Finset.mem_filter.mp hsb).2)
    have hle : (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = a) ∪
        Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v : ZMod 9) * s = b)).card ≤ 9 := by
      calc _ ≤ (Finset.univ : Finset (ZMod 9)).card := Finset.card_le_univ _
        _ = 9 := by simp [ZMod.card 9]
    rw [Finset.card_union_of_disjoint hdisj, ha5, hb5] at hle
    omega
  let C : Fin 3 → Finset (ZMod 9) := fun i => S.filter (fun s => s.val % 3 = i.val)
  have hC_le : ∀ i : Fin 3, (C i).card ≤ 3 := by
    intro i
    have hsub : C i ⊆ Finset.univ.filter (fun s : ZMod 9 => s.val % 3 = i.val) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard3 : (Finset.univ.filter (fun s : ZMod 9 => s.val % 3 = i.val)).card = 3 := by
      fin_cases i <;> decide
    exact (Finset.card_le_card hsub).trans hcard3.le
  have hC_sum : (C 0).card + (C 1).card + (C 2).card = 5 := by
    have hpart : S = C 0 ∪ (C 1 ∪ C 2) := by
      ext s
      simp only [C, Finset.mem_union, Finset.mem_filter, Fin.val_zero, Fin.val_one, Fin.val_two]
      constructor
      · intro hs
        have hlt : s.val % 3 < 3 := Nat.mod_lt _ (by omega)
        interval_cases s.val % 3
        · exact Or.inl ⟨hs, rfl⟩
        · exact Or.inr (Or.inl ⟨hs, rfl⟩)
        · exact Or.inr (Or.inr ⟨hs, rfl⟩)
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    have hd12 : Disjoint (C 1) (C 2) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [C, Finset.mem_filter] at h1 h2; omega
    have hd012 : Disjoint (C 0) (C 1 ∪ C 2) := by
      rw [Finset.disjoint_left]; intro s h0 h12
      simp only [C, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
    have hc := congr_arg Finset.card hpart
    rw [hS_card, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd12] at hc
    omega
  have hC_sub1 : ∀ i : Fin 3, C i ⊆
      Finset.univ.filter (fun s : ZMod 9 =>
        g₁ (s, t₀) + (v₁ : ZMod 9) * s = r₀ + 3 * (i.val : ZMod 9)) := by
    intro i s hs
    simp only [C, S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [hv1]
    have h3s := zmod9_mul_three_eq hs.2
    linear_combination hs.1 + h3s
  have hC_sub2 : ∀ i : Fin 3, C i ⊆
      Finset.univ.filter (fun s : ZMod 9 =>
        g₁ (s, t₀) + (v₂ : ZMod 9) * s = r₀ + 6 * (i.val : ZMod 9)) := by
    intro i s hs
    simp only [C, S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [hv2]
    have h3s := zmod9_mul_three_eq hs.2
    linear_combination hs.1 + 2 * h3s
  have hge2_1 : ∀ i j : Fin 3, i ≠ j → 2 ≤ (C i).card → 2 ≤ (C j).card → False := by
    intro i j hij hi hj
    exact hat_most_one v₁ _ _ (fun h => zmod9_three_mul_ne hij (add_left_cancel h))
      (hi.trans (Finset.card_le_card (hC_sub1 i)))
      (hj.trans (Finset.card_le_card (hC_sub1 j)))
  have hex_a : ∃ a : Fin 3, (C a).card = 3 ∧ ∀ b : Fin 3, b ≠ a → (C b).card = 1 := by
    have hc0 := hC_le 0; have hc1 := hC_le 1; have hc2 := hC_le 2
    by_cases h0 : 2 ≤ (C 0).card
    · have h1 : (C 1).card ≤ 1 := by by_contra h; exact hge2_1 0 1 (by decide) h0 (by omega)
      have h2 : (C 2).card ≤ 1 := by by_contra h; exact hge2_1 0 2 (by decide) h0 (by omega)
      refine ⟨0, by omega, fun b hb => ?_⟩
      fin_cases b
      · exact absurd rfl hb
      · change (C 1).card = 1; omega
      · change (C 2).card = 1; omega
    · by_cases h1 : 2 ≤ (C 1).card
      · have h2 : (C 2).card ≤ 1 := by by_contra h; exact hge2_1 1 2 (by decide) h1 (by omega)
        refine ⟨1, by omega, fun b hb => ?_⟩
        fin_cases b
        · change (C 0).card = 1; omega
        · exact absurd rfl hb
        · change (C 2).card = 1; omega
      · refine ⟨2, by omega, fun b hb => ?_⟩
        fin_cases b
        · change (C 0).card = 1; omega
        · change (C 1).card = 1; omega
        · exact absurd rfl hb
  obtain ⟨a, ha3, hb1⟩ := hex_a
  have hv2_card5 : (Finset.univ.filter
      (fun s : ZMod 9 => g₁ (s, t₀) + (v₂ : ZMod 9) * s = r₀ + 6 * (a.val : ZMod 9))).card = 5 := by
    have hge3 : 3 ≤ (Finset.univ.filter
        (fun s : ZMod 9 => g₁ (s, t₀) + (v₂ : ZMod 9) * s = r₀ + 6 * (a.val : ZMod 9))).card := by
      calc 3 = (C a).card := ha3.symm
        _ ≤ _ := Finset.card_le_card (hC_sub2 a)
    rcases slice_fibre_card_mem hcop g₁ g₂ hg v₂ t₀ (r₀ +
      6 * (a.val : ZMod 9)) with h | h | h <;> omega
  have hex_out : ∃ s : ZMod 9, s ∉ S ∧
    g₁ (s, t₀) + (v₂ : ZMod 9) * s = r₀ + 6 * (a.val : ZMod 9) := by
    by_contra hno
    push Not at hno
    have hsub : Finset.univ.filter
        (fun s : ZMod 9 => g₁ (s, t₀) + (v₂ : ZMod 9) * s = r₀ + 6 * (a.val : ZMod 9)) ⊆ C a := by
      intro s hs
      have hval := (Finset.mem_filter.mp hs).2
      have hsS : s ∈ S := by by_contra hns; exact hno s hns hval
      rw [Finset.mem_filter]
      refine ⟨hsS, ?_⟩
      let j : Fin 3 := ⟨s.val % 3, Nat.mod_lt _ (by omega)⟩
      have hsj : s ∈ C j := Finset.mem_filter.mpr ⟨hsS, rfl⟩
      have hvalj := (Finset.mem_filter.mp (hC_sub2 j hsj)).2
      have heq6 : (6 : ZMod 9) * (j.val : ZMod 9) = 6 * (a.val : ZMod 9) :=
        add_left_cancel (hvalj.symm.trans hval)
      have hja : j = a := zmod9_six_mul_inj heq6
      exact congr_arg Fin.val hja
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨sOut, hsOut_notS, hsOut_v2⟩ := hex_out
  have hsOut_mod_ne : sOut.val % 3 ≠ a.val := by
    intro hmod
    have hfull : C a = Finset.univ.filter (fun s : ZMod 9 => s.val % 3 = a.val) := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.subset_univ _))
        ?_
      have hc3 : (Finset.univ.filter (fun s : ZMod 9 => s.val % 3 = a.val)).card = 3 := by
        fin_cases a <;> decide
      omega
    have hmem : sOut ∈ C a := by
      rw [hfull, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hmod⟩
    exact hsOut_notS (Finset.mem_filter.mp hmem).1
  let b : Fin 3 := ⟨(2 * a.val + 3 - sOut.val % 3) % 3, Nat.mod_lt _ (by omega)⟩
  have hba : b ≠ a := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp [b] at hv
    have ha_lt := a.isLt
    have hs_lt : sOut.val % 3 < 3 := Nat.mod_lt _ (by omega)
    omega
  have hsOut_v1 : g₁ (sOut, t₀) + (v₁ : ZMod 9) * sOut = r₀ + 3 * (b.val : ZMod 9) := by
    have hstep : g₁ (sOut, t₀) + (v₁ : ZMod 9) * sOut =
      (g₁ (sOut, t₀) + (v₂ : ZMod 9) * sOut) - 3 * sOut := by
      rw [hv1, hv2]; ring
    rw [hstep, hsOut_v2]
    let j : Fin 3 := ⟨sOut.val % 3, Nat.mod_lt _ (by omega)⟩
    have h3s := zmod9_mul_three_eq (s := sOut) (i := j) rfl
    rw [h3s]
    have heq : (6 : ZMod 9) * (a.val : ZMod 9) - 3 * (j.val : ZMod 9) = 3 * (b.val : ZMod 9) := by
      have hlt_a := a.isLt
      have hlt_j : sOut.val % 3 < 3 := Nat.mod_lt _ (by omega)
      have hb_def : b.val = (2 * a.val + 3 - sOut.val % 3) % 3 := rfl
      have hj_def : j.val = sOut.val % 3 := rfl
      rw [hb_def, hj_def]
      revert hlt_a hlt_j
      generalize a.val = av
      generalize sOut.val % 3 = jv
      intro hav hjv
      interval_cases av <;> interval_cases jv <;> decide
    linear_combination heq
  have hge2_b : 2 ≤ (Finset.univ.filter
      (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = r₀ + 3 * (b.val : ZMod 9))).card := by
    have hnotmem : sOut ∉ C b := fun h => hsOut_notS (Finset.mem_filter.mp h).1
    have hsub : insert sOut (C b) ⊆
        Finset.univ.filter (fun s : ZMod 9 =>
          g₁ (s, t₀) + (v₁ : ZMod 9) * s = r₀ + 3 * (b.val : ZMod 9)) := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hcb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsOut_v1⟩
      · exact hC_sub1 b hcb
    calc 2 = (C b).card + 1 := by rw [hb1 b hba]
      _ = (insert sOut (C b)).card := (Finset.card_insert_of_notMem hnotmem).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hge2_a : 2 ≤ (Finset.univ.filter
      (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = r₀ + 3 * (a.val : ZMod 9))).card := by
    calc 2 ≤ 3 := by omega
      _ = (C a).card := ha3.symm
      _ ≤ _ := Finset.card_le_card (hC_sub1 a)
  exact hat_most_one v₁ _ _ (fun h => zmod9_three_mul_ne hba.symm (add_left_cancel h)) hge2_a hge2_b

/-! ## Lemma 2.4: Prime-Square Lemma-6.1 Classification on `ZMod (p ^ 2)` -/

/-- Canonical digit decomposition `ZMod (p^2) ≃ ZMod p × ZMod p` via `s ↦ (s % p, s / p)`. -/
def splitPrimeSq (p : ℕ) (hp : p.Prime) : ZMod (p ^ 2) ≃ ZMod p × ZMod p :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  { toFun := fun s => ((s.val % p : ℕ), (s.val / p : ℕ))
    invFun := fun rk => ((rk.1.val + p * rk.2.val : ℕ) : ZMod (p ^ 2))
    left_inv := fun s => by
      dsimp only
      have hr : ((s.val % p : ℕ) : ZMod p).val = s.val % p := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)]
      have hk : ((s.val / p : ℕ) : ZMod p).val = s.val / p := by
        have hlt : s.val / p < p := by
          rw [Nat.div_lt_iff_lt_mul hp.pos, ← sq]
          exact ZMod.val_lt s
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hr, hk, Nat.mod_add_div, ZMod.natCast_zmod_val]
    right_inv := fun ⟨r, k⟩ => by
      dsimp only
      have hlt : r.val + p * k.val < p ^ 2 := by
        have hr := ZMod.val_lt r
        have hk := ZMod.val_lt k
        calc r.val + p * k.val < p + p * k.val := by omega
          _ = p * (k.val + 1) := by ring
          _ ≤ p * p := Nat.mul_le_mul_left p hk
          _ = p ^ 2 := (sq p).symm
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      ext
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt r), ZMod.natCast_zmod_val]
      · rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (ZMod.val_lt r), zero_add,
          ZMod.natCast_zmod_val] }

lemma gcd_sub_prime_sq_eq_one_iff {p : ℕ} (hp : p.Prime) (x y : ZMod (p ^ 2)) :
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    Nat.gcd (x - y).val (p ^ 2) = 1 ↔ (splitPrimeSq p hp x).1 ≠ (splitPrimeSq p hp y).1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcast : ∀ z : ZMod (p ^ 2),
      (splitPrimeSq p hp z).1 = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z := by
    intro z
    change ((z.val % p : ℕ) : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z
    conv_rhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_modEq z.val p
  rw [hcast x, hcast y]
  have hrhs : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x ≠
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y ↔ ¬ p ∣ (x - y).val := by
    rw [ne_eq, ← sub_eq_zero, ← map_sub]
    conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [hrhs, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_pow_right_iff (by decide : 0 < 2),
    Nat.coprime_comm, hp.coprime_iff_not_dvd]

lemma gcd_sub_prime_sq_eq_sq_iff {p : ℕ} (hp : p.Prime) (x y : ZMod (p ^ 2)) :
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    Nat.gcd (x - y).val (p ^ 2) = p ^ 2 ↔ x = y := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  constructor
  · intro hg
    have hdiv : p ^ 2 ∣ (x - y).val := by
      have h' := Nat.gcd_dvd_left (x - y).val (p ^ 2)
      rwa [hg] at h'
    have h0 : (x - y).val = 0 := by
      have hlt := ZMod.val_lt (x - y)
      rcases Nat.eq_zero_or_pos (x - y).val with hz | hpos
      · exact hz
      · exact absurd (Nat.le_of_dvd hpos hdiv) (by omega)
    exact sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (x - y), h0, Nat.cast_zero])
  · rintro rfl; simp

lemma gcd_sub_prime_sq_eq_p_iff {p : ℕ} (hp : p.Prime) (x y : ZMod (p ^ 2)) :
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    Nat.gcd (x - y).val (p ^ 2) = p ↔
      (splitPrimeSq p hp x).1 = (splitPrimeSq p hp y).1 ∧
      (splitPrimeSq p hp x).2 ≠ (splitPrimeSq p hp y).2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1 := gcd_sub_prime_sq_eq_one_iff hp x y
  have hsq := gcd_sub_prime_sq_eq_sq_iff hp x y
  have hdvd : Nat.gcd (x - y).val (p ^ 2) ∣ p ^ 2 := Nat.gcd_dvd_right _ _
  have hcases : Nat.gcd (x - y).val (p ^ 2) = 1 ∨ Nat.gcd (x - y).val (p ^ 2) = p ∨
      Nat.gcd (x - y).val (p ^ 2) = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hdvd
    rcases hdvd with ⟨k, hk, hkeq⟩
    interval_cases k
    · left; simpa using hkeq
    · right; left; simpa using hkeq
    · right; right; exact hkeq
  have hne1 : p ≠ 1 := hp.ne_one
  have hne2 : p ≠ p ^ 2 := by have := hp.two_le; nlinarith
  constructor
  · intro hg
    have hr : (splitPrimeSq p hp x).1 = (splitPrimeSq p hp y).1 := by
      by_contra hne; exact hne1 (hg.symm.trans (h1.mpr hne))
    have hxy : x ≠ y := fun h => hne2 (hg.symm.trans (hsq.mpr h))
    refine ⟨hr, fun hk => hxy ?_⟩
    exact (splitPrimeSq p hp).injective (Prod.ext hr hk)
  · rintro ⟨hr, hk⟩
    have hne1' : Nat.gcd (x - y).val (p ^ 2) ≠ 1 := fun h => h1.mp h hr
    have hne2' : Nat.gcd (x - y).val (p ^ 2) ≠ p ^ 2 := fun h =>
      hk (congr_arg (fun z => (splitPrimeSq p hp z).2) (hsq.mp h))
    rcases hcases with h | h | h
    · exact absurd h hne1'
    · exact h
    · exact absurd h hne2'

/-- Lemma 2.4: Complete classification of `IsLemma61 (p ^ 2) h`. -/
theorem isLemma61_prime_sq_iff {p : ℕ} (hp : p.Prime) (h : ZMod (p ^ 2) → ZMod (p ^ 2)) :
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    IsLemma61 (p ^ 2) h ↔
      ∃ (c : ZMod p) (α : ZMod p → ZMod p),
        ∀ s : ZMod (p ^ 2), h s = (splitPrimeSq p hp).symm (c, α (splitPrimeSq p hp s).1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  constructor
  · intro hh
    have hconst : ∀ s₁ s₂ : ZMod (p ^ 2),
      (splitPrimeSq p hp (h s₁)).1 = (splitPrimeSq p hp (h s₂)).1 := by
      have hdiff : ∀ x y : ZMod (p ^ 2), (splitPrimeSq p hp x).1 ≠ (splitPrimeSq p hp y).1 →
          (splitPrimeSq p hp (h x)).1 = (splitPrimeSq p hp (h y)).1 := by
        intro x y hne
        have hxy : x ≠ y := fun he => hne (by rw [he])
        have hg1 : Nat.gcd (x - y).val (p ^ 2) = 1 := (gcd_sub_prime_sq_eq_one_iff hp x y).mpr hne
        have hne1 : Nat.gcd (h x - h y).val (p ^ 2) ≠ 1 := fun h1 => hh x y hxy (h1.trans hg1.symm)
        by_contra hne'
        exact hne1 ((gcd_sub_prime_sq_eq_one_iff hp (h x) (h y)).mpr hne')
      intro s₁ s₂
      by_cases hne : (splitPrimeSq p hp s₁).1 ≠ (splitPrimeSq p hp s₂).1
      · exact hdiff s₁ s₂ hne
      · push Not at hne
        let s₃ := (splitPrimeSq p hp).symm ((splitPrimeSq p hp s₁).1 + 1, 0)
        have h13 : (splitPrimeSq p hp s₁).1 ≠ (splitPrimeSq p hp s₃).1 := by
          simp only [s₃, Equiv.apply_symm_apply]
          intro heq
          have h10 : (1 : ZMod p) = 0 := by linear_combination -heq
          have hv := congr_arg ZMod.val h10
          rw [ZMod.val_zero, ZMod.val_one] at hv
          exact Nat.one_ne_zero hv
        have h23 : (splitPrimeSq p hp s₂).1 ≠ (splitPrimeSq p hp s₃).1 := by rw [← hne]; exact h13
        exact (hdiff s₁ s₃ h13).trans (hdiff s₂ s₃ h23).symm
    have hdep : ∀ s₁ s₂ : ZMod (p ^ 2), (splitPrimeSq p hp s₁).1 = (splitPrimeSq p hp s₂).1 →
        h s₁ = h s₂ := by
      intro s₁ s₂ hr
      by_cases hxy : s₁ = s₂
      · rw [hxy]
      · have hk : (splitPrimeSq p hp s₁).2 ≠ (splitPrimeSq p hp s₂).2 := fun hk =>
          hxy ((splitPrimeSq p hp).injective (Prod.ext hr hk))
        have hgp : Nat.gcd (s₁ - s₂).val (p ^ 2) = p :=
          (gcd_sub_prime_sq_eq_p_iff hp s₁ s₂).mpr ⟨hr, hk⟩
        have hnep : Nat.gcd (h s₁ - h s₂).val (p ^ 2) ≠ p :=
          fun hp' => hh s₁ s₂ hxy (hp'.trans hgp.symm)
        have hhr : (splitPrimeSq p hp (h s₁)).1 = (splitPrimeSq p hp (h s₂)).1 := hconst s₁ s₂
        have hhk : (splitPrimeSq p hp (h s₁)).2 = (splitPrimeSq p hp (h s₂)).2 := by
          by_contra hne
          exact hnep ((gcd_sub_prime_sq_eq_p_iff hp (h s₁) (h s₂)).mpr ⟨hhr, hne⟩)
        exact (splitPrimeSq p hp).injective (Prod.ext hhr hhk)
    refine ⟨(splitPrimeSq p hp (h 0)).1,
      fun r => (splitPrimeSq p hp (h ((splitPrimeSq p hp).symm (r, 0)))).2, ?_⟩
    intro s
    have hs_eq : h s = h ((splitPrimeSq p hp).symm ((splitPrimeSq p hp s).1, 0)) :=
      hdep s _ (by simp)
    rw [hs_eq]
    apply (splitPrimeSq p hp).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext (hconst _ 0) rfl
  · rintro ⟨c, α, hform⟩ x y hxy
    by_cases hr : (splitPrimeSq p hp x).1 ≠ (splitPrimeSq p hp y).1
    · have h1 : Nat.gcd (x - y).val (p ^ 2) = 1 := (gcd_sub_prime_sq_eq_one_iff hp x y).mpr hr
      rw [h1]
      intro hg1
      have hne := (gcd_sub_prime_sq_eq_one_iff hp (h x) (h y)).mp hg1
      rw [hform x, hform y] at hne
      simp at hne
    · push Not at hr
      have hk : (splitPrimeSq p hp x).2 ≠ (splitPrimeSq p hp y).2 := fun hk =>
        hxy ((splitPrimeSq p hp).injective (Prod.ext hr hk))
      have hgp : Nat.gcd (x - y).val (p ^ 2) = p :=
        (gcd_sub_prime_sq_eq_p_iff hp x y).mpr ⟨hr, hk⟩
      have hheq : h x = h y := by rw [hform x, hform y, hr]
      rw [hheq, sub_self, ZMod.val_zero, Nat.gcd_zero_left, hgp]
      have := hp.two_le; nlinarith

/-! ## Theorem 2.5: Exact Closed-Form Extremal Counts -/

lemma zmod2_unit_eq_one (u : (ZMod 2)ˣ) : (u : ZMod 2) = 1 := by
  have hv := ZMod.val_coe_unit_coprime u
  have hlt := ZMod.val_lt (u : ZMod 2)
  have h1 : (u : ZMod 2).val = 1 := by
    interval_cases h : (u : ZMod 2).val
    · exfalso; exact (by decide : ¬ Nat.Coprime 0 2) hv
    · rfl
  rw [← ZMod.natCast_zmod_val (u : ZMod 2), h1]; rfl

lemma zmod2_add_one_eq_of_ne {a b : ZMod 2} (h : a ≠ b) : a + 1 * 0 = b + 1 * 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide

/-- Theorem 2.5(1): For every odd prime `q ≥ 3`, `|Ext(2*q)| = 2^q * q^2 * (q - 1)`. -/
theorem card_extremal_two_mul_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    haveI : NeZero (2 * q) := ⟨by omega⟩
    (ExtremalPerms (2 * q)).card = 2 ^ q * q ^ 2 * (q - 1) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (2 * q) := ⟨by omega⟩
  have hcop : Nat.Coprime 2 q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hrad : rad (2 * q) = 2 * q := by
    rw [rad_mul_of_coprime (by omega) hq.ne_zero hcop, rad_prime (by decide), rad_prime hq]
  have hphi : totient (2 * q) = q - 1 := by
    rw [totient_mul hcop, totient_prime (by decide : Nat.Prime 2), totient_prime hq]
    omega
  have hmult := card_extremal_mul_div_rad (n := 2 * q) (by omega)
  rw [hrad, Nat.div_self (by omega), one_mul, hphi] at hmult
  have hLcard : (Lemma61Set (2 * q)).card = 2 ^ q * q ^ 2 := by
    have hL2 : ∀ h : ZMod 2 → ZMod 2, IsLemma61 2 h ↔ h 0 = h 1 := by
      intro h
      rw [isLemma61_iff_forall_unit_bijective]
      constructor
      · intro hb
        have hinj := (hb 1).1
        by_contra hne
        have heq : h 0 + ((1 : (ZMod 2)ˣ) : ZMod 2) * 0 = h 1 + ((1 : (ZMod 2)ˣ) : ZMod 2) * 1 :=
          zmod2_add_one_eq_of_ne hne
        exact (by decide : (0 : ZMod 2) ≠ 1) (hinj heq)
      · intro h01 u
        have hu1 := zmod2_unit_eq_one u
        rw [← Finite.injective_iff_bijective]
        intro x y hxy
        dsimp only at hxy
        rw [hu1, one_mul, one_mul] at hxy
        have hh : h x = h y := by
          fin_cases x <;> fin_cases y <;> first | rfl | exact h01 | exact h01.symm
        rw [hh] at hxy
        exact add_left_cancel hxy
    let e : { g // g ∈ Lemma61Set (2 * q) } ≃ (ZMod q → ZMod 2) × (ZMod 2 → ZMod q) :=
      { toFun := fun ⟨g, _⟩ =>
          (fun t => toCRT₁ hcop g (0, t),
           fun u => toCRT₂ hcop g (u - toCRT₁ hcop g (0, 0), 0))
        invFun := fun ⟨θ, ψ⟩ =>
          ⟨ofCRT hcop (fun st => θ st.2) (fun st => ψ (θ st.2 + st.1)), by
            rw [mem_Lemma61Set, fibreJoin_iff_of_lt (by omega : 2 ≤ 2) hq (by omega : 2 < q) hcop]
            refine ⟨fun t => (hL2 _).mpr rfl, ?_⟩
            intro x y ⟨v, hv⟩
            dsimp only at hv ⊢
            rw [zmod2_unit_eq_one v, one_mul, one_mul] at hv
            rw [hv]⟩
        left_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext
          dsimp only
          have hFJ : SatisfiesFibreJoin (toCRT₁ hcop g) (toCRT₂ hcop g) := by
            have hg' : IsLemma61 (2 * q) (ofCRT hcop (toCRT₁ hcop g) (toCRT₂ hcop g)) := by
              rw [ofCRT_toCRT]; exact mem_Lemma61Set.mp hg
            exact (fibreJoin_iff_of_lt (by omega : 2 ≤ 2) hq (by omega : 2 < q) hcop _ _).mp hg'
          have hg1 : ∀ st : ZMod 2 × ZMod q, toCRT₁ hcop g st = toCRT₁ hcop g (0, st.2) := by
            intro ⟨s, t⟩
            have hconst := (hL2 _).mp (hFJ.1 t)
            fin_cases s
            · rfl
            · exact hconst.symm
          have hg2 : ∀ st : ZMod 2 × ZMod q,
              toCRT₂ hcop g st =
                toCRT₂ hcop g (toCRT₁ hcop g (0, st.2) + st.1 - toCRT₁ hcop g (0, 0), 0) := by
            intro st
            apply hFJ.2
            refine ⟨1, ?_⟩
            rw [hg1 st, hg1 (toCRT₁ hcop g (0, st.2) + st.1 - toCRT₁ hcop g (0, 0), 0)]
            simp only [Units.val_one, one_mul]
            ring
          conv_rhs => rw [← ofCRT_toCRT hcop g]
          congr 1
          · ext st; exact (hg1 st).symm
          · ext st; exact (hg2 st).symm
        right_inv := fun ⟨θ, ψ⟩ => by
          ext t
          · simp [toCRT₁_ofCRT]
          · simp [toCRT₁_ofCRT, toCRT₂_ofCRT] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun,
      ZMod.card 2, ZMod.card q]
  rw [hmult, hLcard]
  ring

/-- Edge characterization of `FibreJoinRel` on `ZMod (p^2) × ZMod q` for prime-square slices. -/
lemma fibreJoinRel_prime_sq_iff {p q : ℕ} (hp : p.Prime)
    (θ : ZMod q → ZMod p) (α : ZMod p → ZMod q → ZMod p)
    (x y : ZMod (p ^ 2) × ZMod q) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    FibreJoinRel (fun st : ZMod (p ^ 2) × ZMod q =>
        (splitPrimeSq p hp).symm (θ st.2, α (splitPrimeSq p hp st.1).1 st.2)) x y ↔
      ((splitPrimeSq p hp x.1).1 ≠ (splitPrimeSq p hp y.1).1 ∧ θ x.2 ≠ θ y.2) ∨
      ((splitPrimeSq p hp x.1).1 = (splitPrimeSq p hp y.1).1 ∧
       (splitPrimeSq p hp x.1).2 ≠ (splitPrimeSq p hp y.1).2 ∧
       θ x.2 = θ y.2 ∧ α (splitPrimeSq p hp x.1).1 x.2 ≠ α (splitPrimeSq p hp x.1).1 y.2) ∨
      ((splitPrimeSq p hp x.1).1 = (splitPrimeSq p hp y.1).1 ∧
       (splitPrimeSq p hp x.1).2 = (splitPrimeSq p hp y.1).2 ∧
       θ x.2 = θ y.2 ∧ α (splitPrimeSq p hp x.1).1 x.2 = α (splitPrimeSq p hp x.1).1 y.2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [fibreJoinRel_iff_gcd]
  set rx := (splitPrimeSq p hp x.1).1
  set kx := (splitPrimeSq p hp x.1).2
  set ry := (splitPrimeSq p hp y.1).1
  set ky := (splitPrimeSq p hp y.1).2
  set gx := (splitPrimeSq p hp).symm (θ x.2, α rx x.2)
  set gy := (splitPrimeSq p hp).symm (θ y.2, α ry y.2)
  by_cases hrx : rx ≠ ry
  · have hxy1 : Nat.gcd (x.1 - y.1).val (p ^ 2) = 1 :=
      (gcd_sub_prime_sq_eq_one_iff hp x.1 y.1).mpr hrx
    rw [hxy1, gcd_sub_prime_sq_eq_one_iff hp gx gy]
    have hg1 : (splitPrimeSq p hp gx).1 = θ x.2 := by simp [gx]
    have hg2 : (splitPrimeSq p hp gy).1 = θ y.2 := by simp [gy]
    rw [hg1, hg2]
    tauto
  · push Not at hrx
    by_cases hkx : kx ≠ ky
    · have hxyp : Nat.gcd (x.1 - y.1).val (p ^ 2) = p :=
        (gcd_sub_prime_sq_eq_p_iff hp x.1 y.1).mpr ⟨hrx, hkx⟩
      rw [hxyp, gcd_sub_prime_sq_eq_p_iff hp gx gy]
      have hg1 : (splitPrimeSq p hp gx).1 = θ x.2 := by simp [gx]
      have hg2 : (splitPrimeSq p hp gy).1 = θ y.2 := by simp [gy]
      have hk1 : (splitPrimeSq p hp gx).2 = α rx x.2 := by simp [gx]
      have hk2 : (splitPrimeSq p hp gy).2 = α ry y.2 := by simp [gy]
      rw [hg1, hg2, hk1, hk2, hrx]
      tauto
    · push Not at hkx
      have hxy : x.1 = y.1 := (splitPrimeSq p hp).injective (Prod.ext hrx hkx)
      have hxysq : Nat.gcd (x.1 - y.1).val (p ^ 2) = p ^ 2 :=
        (gcd_sub_prime_sq_eq_sq_iff hp x.1 y.1).mpr hxy
      rw [hxysq, gcd_sub_prime_sq_eq_sq_iff hp gx gy]
      have hgx : gx = gy ↔ θ x.2 = θ y.2 ∧ α rx x.2 = α ry y.2 := by
        constructor
        · intro h
          have h' := congr_arg (splitPrimeSq p hp) h
          simp only [gx, gy, Equiv.apply_symm_apply] at h'
          exact ⟨congr_arg Prod.fst h', congr_arg Prod.snd h'⟩
        · rintro ⟨h1, h2⟩; dsimp [gx, gy]; rw [h1, h2]
      rw [hgx, hrx, hkx]
      tauto

lemma zmod2_sum_eq_of_ne_ne {a b c1 c2 : ZMod 2} (h1 : a ≠ b) (h2 : c1 ≠ c2) :
    a + c1 = b + c2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c1 <;> fin_cases c2 <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | decide

/-- Theorem 2.5(2): For every odd prime `q ≥ 3` (including `n = 12`),
    `|Ext(4*q)| = 2^(2*q + 1) * q^2 * (q - 1) * (q^2 + 2^(q - 1) - 1)`. -/
theorem card_extremal_four_mul_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    haveI : NeZero (4 * q) := ⟨by omega⟩
    (ExtremalPerms (4 * q)).card = 2 ^ (2 * q + 1) * q ^ 2 * (q - 1) * (q ^ 2 + 2 ^ (q - 1) - 1) :=
      by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (4 * q) := ⟨by omega⟩
  have h2p : Nat.Prime 2 := by decide
  have hcop : Nat.Coprime 4 q := by
    have h2q : Nat.Coprime 2 q :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    simpa using h2q.pow_left 2
  have hrad : rad (4 * q) = 2 * q := by
    rw [rad_mul_of_coprime (by omega) hq.ne_zero hcop, show (4 : ℕ) = 2 ^ 2 by rfl,
      rad_prime_pow h2p (by omega), rad_prime hq]
  have hphi : totient (4 * q) = 2 * (q - 1) := by
    rw [totient_mul hcop, show (4 : ℕ) = 2 ^ 2 by rfl, totient_prime_pow h2p (by
      omega), totient_prime hq]
    norm_num
  have hmult := card_extremal_mul_div_rad (n := 4 * q) (by omega)
  have hdiv : 4 * q / rad (4 * q) = 2 := by
    rw [hrad, show 4 * q = 2 * (2 * q) by ring, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv, hphi] at hmult
  have hFJ_iff : ∀ g₁ g₂, IsLemma61 (4 * q) (ofCRT hcop g₁ g₂) ↔ SatisfiesFibreJoin g₁ g₂ := by
    intro g₁ g₂
    rcases eq_or_ne q 3 with rfl | hqne3
    · exact ⟨fibreJoin_boundary_4_3 g₁ g₂, fibreJoin_suff hcop g₁ g₂⟩
    · have hq5 : 4 < q := by
        have h4 : q ≠ 4 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 4) hq
        omega
      exact fibreJoin_iff_of_lt (by omega : 2 ≤ 4) hq hq5 hcop g₁ g₂
  let mkG1 : (ZMod q → ZMod 2) → (ZMod 2 → ZMod q → ZMod 2) → (ZMod 4 × ZMod q → ZMod 4) :=
    fun θ α st => (splitPrimeSq 2 h2p).symm (θ st.2, α (splitPrimeSq 2 h2p st.1).1 st.2)
  let IsConst : (ZMod q → ZMod 2) → Prop := fun θ => ∀ t : ZMod q, θ t = θ 0
  let : DecidablePred IsConst := fun θ => inferInstance
  let TConst := ZMod 2 × (ZMod 2 → ZMod q → ZMod 2) × (ZMod 2 × ZMod 2 → ZMod q)
  let TNonConst :=
    { θ : ZMod q → ZMod 2 // ¬ IsConst θ } × (ZMod 2 → ZMod q → ZMod 2) × (ZMod 2 → ZMod q)
  have hLcard : (Lemma61Set (4 * q)).card = Fintype.card (TConst ⊕ TNonConst) := by
    let getθ : { g // g ∈ Lemma61Set (4 * q) } → (ZMod q → ZMod 2) :=
      fun ⟨g, _⟩ t => (splitPrimeSq 2 h2p (toCRT₁ hcop g (0, t))).1
    let getα : { g // g ∈ Lemma61Set (4 * q) } → (ZMod 2 → ZMod q → ZMod 2) :=
      fun ⟨g, _⟩ r t => (splitPrimeSq 2 h2p (toCRT₁ hcop g ((splitPrimeSq 2 h2p).symm (r, 0), t))).2
    have hdecomp : ∀ x : { g // g ∈ Lemma61Set (4 * q) },
        toCRT₁ hcop x.val = mkG1 (getθ x) (getα x) ∧
        SatisfiesFibreJoin (mkG1 (getθ x) (getα x)) (toCRT₂ hcop x.val) := by
      intro x
      have hFJ : SatisfiesFibreJoin (toCRT₁ hcop x.val) (toCRT₂ hcop x.val) := by
        rw [← hFJ_iff, ofCRT_toCRT]; exact mem_Lemma61Set.mp x.property
      have hg1 : toCRT₁ hcop x.val = mkG1 (getθ x) (getα x) := by
        ext ⟨s, t⟩
        obtain ⟨c, α, hform⟩ := (isLemma61_prime_sq_iff h2p _).mp (hFJ.1 t)
        have hc : getθ x t = c := by
          change (splitPrimeSq 2 h2p (toCRT₁ hcop x.val (0, t))).1 = c
          rw [hform 0]
          exact congr_arg Prod.fst ((splitPrimeSq 2 h2p).apply_symm_apply _)
        have hα : ∀ r, getα x r t = α r := by
          intro r
          change (splitPrimeSq 2 h2p (toCRT₁ hcop x.val ((splitPrimeSq 2 h2p).symm (r, 0), t))).2 =
            α r
          rw [hform ((splitPrimeSq 2 h2p).symm (r, 0))]
          have h1 := (splitPrimeSq 2 h2p).apply_symm_apply (r, 0)
          have h2 :=
            (splitPrimeSq 2 h2p).apply_symm_apply (c,
            α ((splitPrimeSq 2 h2p) ((splitPrimeSq 2 h2p).symm (r, 0))).1)
          rw [h2, h1]
        change toCRT₁ hcop x.val (s, t) =
          (splitPrimeSq 2 h2p).symm (getθ x t, getα x (splitPrimeSq 2 h2p s).1 t)
        rw [hc, hα, hform s]
      exact ⟨hg1, hg1 ▸ hFJ⟩
    let toF : { g // g ∈ Lemma61Set (4 * q) } → TConst ⊕ TNonConst := fun x =>
      if hC : IsConst (getθ x) then
        Sum.inl (getθ x 0, getα x, fun rk =>
          toCRT₂ hcop x.val ((splitPrimeSq 2 h2p).symm (rk.1, rk.2 - getα x rk.1 0), 0))
      else
        Sum.inr (⟨getθ x, hC⟩, getα x, fun u =>
          toCRT₂ hcop x.val ((splitPrimeSq 2 h2p).symm (u - getθ x 0, 0), 0))
    let invF : TConst ⊕ TNonConst → { g // g ∈ Lemma61Set (4 * q) }
      | Sum.inl (c, α, ψ) =>
          ⟨ofCRT hcop (mkG1 (fun _ => c) α)
            (fun st => ψ ((splitPrimeSq 2 h2p st.1).1,
                          (splitPrimeSq 2 h2p st.1).2 + α (splitPrimeSq 2 h2p st.1).1 st.2)), by
            rw [mem_Lemma61Set, hFJ_iff]
            refine ⟨fun t =>
              (isLemma61_prime_sq_iff h2p _).mpr ⟨c, fun r => α r t, fun _ => rfl⟩, ?_⟩
            intro x y hrel
            have hrel' := (fibreJoinRel_prime_sq_iff h2p (fun _ => c) α x y).mp hrel
            dsimp only
            rcases hrel' with ⟨_, hne⟩ | ⟨hr, hk, _, hα⟩ | ⟨hr, hk, _, hα⟩
            · exact absurd rfl hne
            · have hsum := zmod2_sum_eq_of_ne_ne hk (hr ▸ hα)
              rw [hr]
              rw [hsum]
            · rw [hr] at hα
              rw [hr, hk, hα]⟩
      | Sum.inr (⟨θ, _⟩, α, ψ) =>
          ⟨ofCRT hcop (mkG1 θ α) (fun st => ψ ((splitPrimeSq 2 h2p st.1).1 + θ st.2)), by
            rw [mem_Lemma61Set, hFJ_iff]
            refine ⟨fun t =>
              (isLemma61_prime_sq_iff h2p _).mpr ⟨θ t, fun r => α r t, fun _ => rfl⟩, ?_⟩
            intro x y hrel
            have hrel' := (fibreJoinRel_prime_sq_iff h2p θ α x y).mp hrel
            dsimp only
            rcases hrel' with ⟨hr, hθ⟩ | ⟨hr, _, hθ, _⟩ | ⟨hr, _, hθ, _⟩
            · rw [zmod2_sum_eq_of_ne_ne hr hθ]
            · rw [hr, hθ]
            · rw [hr, hθ]⟩
    let e : { g // g ∈ Lemma61Set (4 * q) } ≃ TConst ⊕ TNonConst :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => by
          apply Subtype.ext
          obtain ⟨hg1, hFJ⟩ := hdecomp x
          dsimp only [toF]
          by_cases hC : IsConst (getθ x)
          · rw [dite_eq_left hC]
            dsimp only [invF]
            conv_rhs => rw [← ofCRT_toCRT hcop x.val]
            congr 1
            · rw [hg1]; ext ⟨s, t⟩; dsimp [mkG1]; rw [hC t]
            · ext ⟨s, t⟩
              have hrel : FibreJoinRel (mkG1 (getθ x) (getα x))
                  ((splitPrimeSq 2 h2p).symm ((splitPrimeSq 2 h2p s).1,
                    (splitPrimeSq 2 h2p s).2 + getα x (splitPrimeSq 2 h2p s).1 t -
                      getα x (splitPrimeSq 2 h2p s).1 0), 0)
                  (s, t) := by
                refine (fibreJoinRel_prime_sq_iff h2p (getθ x) (getα x) _ _).mpr ?_
                simp only [Equiv.apply_symm_apply, hC t]
                by_cases hαeq : getα x (splitPrimeSq 2 h2p s).1 0 =
                  getα x (splitPrimeSq 2 h2p s).1 t
                · right; right
                  refine ⟨trivial, ?_, trivial, hαeq⟩
                  rw [hαeq]; ring
                · right; left
                  refine ⟨trivial, ?_, trivial, hαeq⟩
                  intro heq
                  apply hαeq
                  linear_combination -heq
              exact hFJ.2 _ _ hrel
          · rw [dite_eq_right hC]
            dsimp only [invF]
            conv_rhs => rw [← ofCRT_toCRT hcop x.val]
            congr 1
            · exact hg1.symm
            · ext ⟨s, t⟩
              set r := (splitPrimeSq 2 h2p s).1
              set r' := r + getθ x t - getθ x 0
              by_cases hθeq : getθ x t = getθ x 0
              · have hex1 : ∃ t₁ : ZMod q, getθ x t₁ ≠ getθ x 0 := by
                  by_contra hall; push Not at hall; exact hC hall
                obtain ⟨t₁, ht₁⟩ := hex1
                have hr' : r' = r := by dsimp [r']; rw [hθeq]; ring
                have hne_r : r ≠ r + 1 := by
                  intro h; have : (1 : ZMod 2) = 0 := by linear_combination -h
                  revert this; decide
                have hstep1 : FibreJoinRel (mkG1 (getθ x) (getα x))
                    ((splitPrimeSq 2 h2p).symm (r', 0), 0)
                    ((splitPrimeSq 2 h2p).symm (r + 1, 0), t₁) := by
                  refine (fibreJoinRel_prime_sq_iff h2p (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  simp [hr', hne_r, ht₁.symm]
                have hstep2 : FibreJoinRel (mkG1 (getθ x) (getα x))
                    ((splitPrimeSq 2 h2p).symm (r + 1, 0), t₁) (s, t) := by
                  refine (fibreJoinRel_prime_sq_iff h2p (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  simp [r, hθeq, ht₁]
                exact (hFJ.2 _ _ hstep1).trans (hFJ.2 _ _ hstep2)
              · have hrne : r' ≠ r := by
                  intro h
                  apply hθeq
                  have : getθ x t - getθ x 0 = 0 := by dsimp [r'] at h; linear_combination h
                  exact sub_eq_zero.mp this
                have hstep : FibreJoinRel (mkG1 (getθ x) (getα x))
                    ((splitPrimeSq 2 h2p).symm (r', 0), 0) (s, t) := by
                  refine (fibreJoinRel_prime_sq_iff h2p (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  exact ⟨by simpa [r] using hrne, Ne.symm hθeq⟩
                exact hFJ.2 _ _ hstep
        right_inv := fun
          | Sum.inl (c, α, ψ) => by
              set y := invF (Sum.inl (c, α, ψ))
              have hgetθ : getθ y = fun _ => c := by
                ext t; change (splitPrimeSq 2 h2p (toCRT₁ hcop y.val (0, t))).1 = c
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hgetα : getα y = α := by
                ext r t;
                  change (splitPrimeSq 2 h2p (toCRT₁ hcop y.val ((splitPrimeSq 2 h2p).symm (r, 0),
                  t))).2 = α r t
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hC : IsConst (getθ y) := by rw [hgetθ]; exact fun _ => rfl
              change toF y = Sum.inl (c, α, ψ)
              dsimp only [toF]
              rw [dite_eq_left hC]
              congr 1
              refine Prod.ext (by rw [hgetθ]) (Prod.ext hgetα ?_)
              ext ⟨r, k⟩
              dsimp only
              rw [hgetα]
              dsimp [y, invF]
              rw [toCRT₂_ofCRT]
              simp
          | Sum.inr (⟨θ, hθ⟩, α, ψ) => by
              set y := invF (Sum.inr (⟨θ, hθ⟩, α, ψ))
              have hgetθ : getθ y = θ := by
                ext t; change (splitPrimeSq 2 h2p (toCRT₁ hcop y.val (0, t))).1 = θ t
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hgetα : getα y = α := by
                ext r t;
                  change (splitPrimeSq 2 h2p (toCRT₁ hcop y.val ((splitPrimeSq 2 h2p).symm (r, 0),
                  t))).2 = α r t
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hC : ¬ IsConst (getθ y) := by rw [hgetθ]; exact hθ
              change toF y = Sum.inr (⟨θ, hθ⟩, α, ψ)
              dsimp only [toF]
              rw [dite_eq_right hC]
              congr 1
              refine Prod.ext (Subtype.ext hgetθ) (Prod.ext hgetα ?_)
              ext u
              dsimp only
              rw [hgetθ]
              dsimp [y, invF]
              rw [toCRT₂_ofCRT]
              simp }
    rw [← Fintype.card_coe, Fintype.card_congr e]
  have hconst_card : Fintype.card { θ : ZMod q → ZMod 2 // IsConst θ } = 2 := by
    let e : { θ : ZMod q → ZMod 2 // IsConst θ } ≃ ZMod 2 :=
      { toFun := fun θ => θ.val 0
        invFun := fun c => ⟨fun _ => c, fun _ => rfl⟩
        left_inv := fun ⟨θ, hθ⟩ => Subtype.ext (funext (fun t => (hθ t).symm))
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, ZMod.card 2]
  have hnonconst_card : Fintype.card { θ : ZMod q → ZMod 2 // ¬ IsConst θ } = 2 ^ q - 2 := by
    have hsum := Fintype.card_subtype_compl IsConst
    rw [Fintype.card_fun, ZMod.card 2, ZMod.card q, hconst_card] at hsum
    exact hsum
  have hTcard : Fintype.card (TConst ⊕ TNonConst) =
      2 * 2 ^ (2 * q) * q ^ 4 + (2 ^ q - 2) * 2 ^ (2 * q) * q ^ 2 := by
    rw [Fintype.card_sum]
    dsimp only [TConst, TNonConst]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      hnonconst_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_prod, ZMod.card 2, ZMod.card q]
    have hpow : (2 ^ q) ^ 2 = 2 ^ (2 * q) := by rw [← pow_mul, mul_comm]
    rw [hpow]
    ring
  rw [hTcard] at hLcard
  have h2le : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
  have h1le : 1 ≤ q ^ 2 + 2 ^ (q - 1) := by
    have : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hpow_split : 2 ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ, mul_comm]
  have hLsimp : (Lemma61Set (4 * q)).card = 2 ^ (2 * q + 1) * q ^ 2 * (q ^ 2 + 2 ^ (q - 1) - 1) :=
    by
    rw [hLcard]
    zify [h2le, h1le]
    have hpow_z : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by exact_mod_cast hpow_split
    rw [hpow_z]
    ring
  rw [hLsimp] at hmult
  have hfinal : 2 * (ExtremalPerms (4 * q)).card =
      2 * (2 ^ (2 * q + 1) * q ^ 2 * (q - 1) * (q ^ 2 + 2 ^ (q - 1) - 1)) := by
    rw [hmult]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hfinal

lemma prime_ge5_le9_eq (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hq9 : q ≤ 9) :
    q = 5 ∨ q = 7 := by
  interval_cases q
  · left; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 6) hq
  · right; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 8) hq
  · exfalso; exact (by decide : ¬ Nat.Prime 9) hq


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
