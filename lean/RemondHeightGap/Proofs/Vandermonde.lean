-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.LinearAlgebra.Vandermonde
import RemondHeightGap.Proofs.Section8

/-!
# A Vandermonde estimate for logarithmic height

We use the permutation expansion and N! ≤ N^N at infinity. Bounding each
entry by the same power also doubles the height coefficient. Dividing
through by two therefore gives the required estimate with κ = log(p)/2.
-/

noncomputable section
namespace RemondHeightGap.Proofs

open NumberField Matrix Finset Real Function

variable {K : Type} [Field K] [NumberField K] {N p : ℕ}

private def vd (N : ℕ) (a : K) := (vandermonde (fun i : Fin N => a ^ i.val)).det

omit [NumberField K] in
private theorem vd_ne {a : K} (ha : a ≠ 0) (ht : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    vd N a ≠ 0 := by
  apply det_vandermonde_ne_zero_iff.mpr
  have h (i j : ℕ) (hij : i < j) (he : a ^ i = a ^ j) : False := by
    apply ht (j - i) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero i ha)
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, he]
  intro i j he
  exact Fin.ext (le_antisymm (le_of_not_gt (fun hji => h j i hji he.symm))
    (le_of_not_gt (fun hij => h i j hij he)))

private theorem inf_bound (v : InfinitePlace K) (a : K) (hn : 2 ≤ N) (hne : vd N a ≠ 0) :
    log (v (vd N a)) ≤ (N : ℝ) * log N + N * ((N : ℝ) - 1) ^ 2 * log⁺ (v a) := by
  let B := max 1 (v a)
  have hB : 1 ≤ B := le_max_left _ _
  have bpos : 0 < B := zero_lt_one.trans_le hB
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hentry (i j : Fin N) : v ((a ^ i.val) ^ j.val) ≤ B ^ ((N - 1) ^ 2) := by
    rw [← pow_mul, map_pow]
    refine (pow_le_pow_left₀ (apply_nonneg _ _) (le_max_right 1 _) _).trans ?_
    rw [pow_two]
    exact pow_right_mono₀ hB (Nat.mul_le_mul (by omega) (by omega))
  have hdet : v (vd N a) ≤ (N : ℝ) ^ N * (B ^ ((N - 1) ^ 2)) ^ N := by
    unfold vd
    rw [det_apply']
    refine (v.val.sum_le _ _).trans ?_
    change ∑ σ : Equiv.Perm (Fin N), v (((Equiv.Perm.sign σ : ℤ) : K) *
      ∏ i, vandermonde (fun j : Fin N => a ^ j.val) (σ i) i) ≤ _
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin N), (B ^ ((N - 1) ^ 2)) ^ N := by
        refine sum_le_sum fun σ _ => ?_
        have hsign : v (((Equiv.Perm.sign σ : ℤ) : K)) = 1 := by
          rw [← v.norm_embedding_eq]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [map_mul, hsign, one_mul, map_prod]
        simpa only [prod_const, card_univ, Fintype.card_fin, vandermonde_apply] using
          (prod_le_prod₀ (s := univ) (fun i _ => apply_nonneg v ((a ^ (σ i).val) ^ i.val))
            (fun i _ => hentry (σ i) i))
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (by positivity)
  refine (log_le_log (InfinitePlace.pos_iff.mpr hne) hdet).trans ?_
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    posLog_eq_log_max_one (apply_nonneg _ _), Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  unfold B
  exact le_of_eq (by ring)

private theorem fin_nat (w : FinitePlace K) (n : ℕ) : w (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.add_le _ _).trans (max_le ih (map_one w).le)

private theorem fin_disc (w : FinitePlace K) (a : K) (h : w (a - 1) ≤ w (p : K))
    (i j : ℕ) : w (a ^ j - a ^ i) ≤ w (p : K) := by
  have ha : w a ≤ 1 := by
    have hh := w.add_le (a - 1) 1
    rw [sub_add_cancel, map_one] at hh
    exact hh.trans (max_le (h.trans (fin_nat w p)) le_rfl)
  have step (n : ℕ) : w (a ^ n - 1) ≤ w (p : K) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, show a ^ n * a - 1 = (a ^ n - 1) * a + (a - 1) by ring]
      refine (w.add_le _ _).trans (max_le ?_ h)
      rw [map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg _ _) ha).trans ih
  rw [show a ^ j - a ^ i = (a ^ j - 1) + -(a ^ i - 1) by ring]
  exact (w.add_le _ _).trans (max_le (step j) (by rw [map_neg_eq_map]; exact step i))

private theorem pairs (hn : 2 ≤ N) :
    (∑ i : Fin N, ((Ioi i).card : ℝ)) = (N : ℝ) * (N - 1) / 2 := by
  have he : (∑ i : Fin N, (i.val : ℝ)) * 2 = (N : ℝ) * (N - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
    have hcast := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two N)
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
    exact hcast
  simp only [Fin.card_Ioi]
  have h (i : Fin N) : ((N - 1 - i.val : ℕ) : ℝ) = (N : ℝ) - 1 - i.val := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [h]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private theorem fin_bound (w : FinitePlace K) (a : K) (hn : 2 ≤ N) (hne : vd N a ≠ 0)
    (c : ℝ) (hc : 0 < c)
    (h : ∀ i j : Fin N, w (a ^ j.val - a ^ i.val) ≤ max 1 (w a) ^ (N - 1) * c) :
    log (w (vd N a)) ≤ (N : ℝ) * (N - 1) ^ 2 * log⁺ (w a) + N * (N - 1) / 2 * log c := by
  let B := max 1 (w a) ^ (N - 1) * c
  have hmax : 0 < max 1 (w a) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : 0 < B := mul_pos (pow_pos hmax _) hc
  have hdet : w (vd N a) ≤ ∏ i : Fin N, B ^ (Ioi i).card := by
    unfold vd
    rw [det_vandermonde, map_prod]
    refine prod_le_prod₀ (fun _ _ => apply_nonneg _ _) fun i _ => ?_
    rw [map_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => apply_nonneg _ _) fun j _ => h i j
  refine (log_le_log (FinitePlace.pos_iff.mpr hne) hdet).trans ?_
  rw [log_prod (fun _ _ => (pow_pos hb _).ne')]
  simp_rw [log_pow]
  rw [← sum_mul, pairs hn]
  unfold B
  rw [log_mul (by positivity) hc.ne', log_pow, ← posLog_eq_log_max_one (apply_nonneg _ _),
    Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
    (sq_nonneg ((N : ℝ) - 1))) (posLog_nonneg (x := w a))]

private theorem outside_bound (w : FinitePlace K) (a : K) (hn : 2 ≤ N) (hne : vd N a ≠ 0) :
    log (w (vd N a)) ≤ (N : ℝ) * (N - 1) ^ 2 * log⁺ (w a) := by
  have h (i : Fin N) : w (a ^ i.val) ≤ max 1 (w a) ^ (N - 1) := by
    rw [map_pow]
    exact (pow_le_pow_left₀ (apply_nonneg _ _) (le_max_right 1 _) _).trans
      (pow_right_mono₀ (le_max_left _ _) (by omega))
  have h' (i j : Fin N) : w (a ^ j.val - a ^ i.val) ≤ max 1 (w a) ^ (N - 1) * 1 := by
    rw [mul_one, sub_eq_add_neg]
    exact (w.add_le _ _).trans (max_le (h j) (by rw [map_neg_eq_map]; exact h i))
  simpa using fin_bound w a hn hne 1 zero_lt_one h'

private theorem log_formula {x : K} (hx : x ≠ 0) (S : Finset (FinitePlace K))
    (hs : ∀ w : FinitePlace K, w ∉ S → w x = 1) :
    (∑ v : InfinitePlace K, (v.mult : ℝ) * log (v x)) + ∑ w ∈ S, log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
    intro w hw
    exact by_contra fun hnot => hw (hs w hnot))] at h
  have h1 (v : InfinitePlace K) : 0 < v x := InfinitePlace.pos_iff.mpr hx
  have h2 (w : FinitePlace K) : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hl := congrArg log h
  rw [log_mul (prod_pos (fun i _ => pow_pos (h1 i) _)).ne'
        (prod_pos (fun i _ => h2 i)).ne',
      log_prod (fun i _ => (pow_pos (h1 i) _).ne'), log_prod (fun i _ => (h2 i).ne'),
      log_one] at hl
  simpa only [log_pow] using hl

private theorem support_set {x : K} (hx : x ≠ 0) :
    ∃ S : Finset (FinitePlace K), ∀ w : FinitePlace K, w ∉ S → w x = 1 := by
  classical
  have h : (mulSupport fun w : FinitePlace K => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  exact ⟨h.toFinset, fun w hw => by
    by_contra hn
    exact hw (h.mem_toFinset.mpr hn)⟩

private theorem mass_bound (hp : p.Prime) (W : Finset (FinitePlace K)) :
    (∑ w ∈ W, -log (w (p : K))) ≤ (Module.finrank ℚ K : ℝ) * log p := by
  classical
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨S, hs⟩ := support_set hp'
  have he := log_formula hp' (W ∪ S) fun w hw => hs w (fun h => hw (mem_union_right W h))
  simp only [InfinitePlace.map_natCast, ← sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at he
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := S)) ?_).trans ?_
  · intro w _ _
    exact neg_nonneg.mpr (log_nonpos (apply_nonneg _ _) (fin_nat w _))
  · rw [sum_neg_distrib]
    linarith

private theorem vd_global (hp : p.Prime) (a : K) (ha : a ≠ 0)
    (ht : ∀ n : ℕ, 0 < n → a ^ n ≠ 1)
    (W : Finset (FinitePlace K)) (hw : ∀ w ∈ W, w (a - 1) ≤ w (p : K)) (hn : 2 ≤ N) :
    (∑ w ∈ W, -log (w (p : K))) * ((N : ℝ) * (N - 1) / 2) ≤
    (Module.finrank ℚ K : ℝ) * (N * log N) + N * (N - 1) ^ 2 * Height.logHeight₁ a := by
  classical
  let A := (N : ℝ) * (N - 1) ^ 2
  let L := (N : ℝ) * (N - 1) / 2
  have hne : vd N a ≠ 0 := vd_ne ha ht
  obtain ⟨S₁, hs₁⟩ := support_set ha
  obtain ⟨S₂, hs₂⟩ := support_set hne
  let S := W ∪ (S₁ ∪ S₂)
  have hW : W ⊆ S := subset_union_left
  have hf := log_formula hne S fun w h => hs₂ w (by simp [S] at h; tauto)
  have hh : Height.logHeight₁ a = (∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v a)) +
      ∑ w ∈ S, log⁺ (w a) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w h
    by_contra hnw
    have h1 := hs₁ w (by simp [S] at hnw; tauto)
    exact h (by simp [h1])
  have hi : (∑ v : InfinitePlace K, (v.mult : ℝ) * log (v (vd N a))) ≤
      (Module.finrank ℚ K : ℝ) * (N * log N) +
      A * ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v a) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    exact (mul_le_mul_of_nonneg_left (inf_bound v a hn hne) (Nat.cast_nonneg v.mult)).trans
      (le_of_eq (by unfold A; ring))
  have hl : (∑ w ∈ S, log (w (vd N a))) ≤
      A * (∑ w ∈ S, log⁺ (w a)) - (∑ w ∈ W, -log (w (p : K))) * L := by
    have hs : ∑ w ∈ S, (if w ∈ W then -log (w (p : K)) else 0) = ∑ w ∈ W, -log (w (p : K)) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hW]
    rw [← hs, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun w _ => ?_
    by_cases hx : w ∈ W
    · rw [ite_eq_left hx, neg_mul, sub_neg_eq_add, mul_comm (log _)]
      apply fin_bound w a hn hne _ (FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
      intro i j
      exact (fin_disc w a (hw w hx) i j).trans
        (le_mul_of_one_le_left (apply_nonneg _ _) (one_le_pow₀ (le_max_left ..)))
    · rw [ite_eq_right hx, zero_mul, sub_zero]
      exact outside_bound w a hn hne
  rw [hh]
  unfold A at hi hl
  unfold L at hl
  linarith only [hi, hl, hf]

/-- The Vandermonde height estimate at a set of finite places, with
constant depending only on the prime. -/
public theorem sec8_3_vandermonde_bound_proved (p : ℕ) (hp : p.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (α : K), α ≠ 0 →
      (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
      ∀ W : Finset (NumberField.FinitePlace K), (∀ w ∈ W, w (α - 1) ≤ w (p : K)) →
      0 < (∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p) →
      c * ((∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p)) ^ 2 /
          Real.log (2 / ((∑ w ∈ W, -Real.log (w (p : K))) /
            ((Module.finrank ℚ K : ℝ) * Real.log p))) ≤
        Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨c, hc, hchoice⟩ := sec8_3_choice_of_N_proved (log p / 2) (by positivity)
  refine ⟨c, hc, ?_⟩
  intro K _ _ a ha ht W hw hδ
  have hm : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  apply hchoice _ _ hδ ((div_le_one (by positivity)).mpr (mass_bound hp W))
  intro N hn
  have he := vd_global hp a ha ht W hw hn
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) by exact_mod_cast (show 0 < N by omega))
  linarith only [he]

end RemondHeightGap.Proofs
end
