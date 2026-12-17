-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# Section 8: elementary estimates (proofs)

Proofs of the five elementary statements of Sections 8.2 and 8.3, stated with signatures
identical to those in the targets file, under the names `*_proved`.
-/

@[expose] public section
noncomputable section
namespace RemondHeightGap.Proofs

/-- The valuation of a natural-number cast is nonnegative. -/
theorem addVal_natCast_nonneg {R : Type*} [CommRing R] (w : AddValuation R (WithTop ℝ))
    (n : ℕ) : (0 : WithTop ℝ) ≤ w (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact AddValuation.map_le_add w ih (by rw [AddValuation.map_one])

/-- `n • a ≥ n * t` in `WithTop ℝ` when `a ≥ t`. -/
theorem withTop_nsmul_ge (n : ℕ) (t : ℝ) (a : WithTop ℝ) (h : (t : WithTop ℝ) ≤ a) :
    (((n : ℝ) * t : ℝ) : WithTop ℝ) ≤ n • a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]
    exact add_le_add ih h

/-- Binomial expansion of `(y + 1)^p - 1` with the constant term removed. -/
theorem binom_sub_one {R : Type*} [CommRing R] (y : R) (p : ℕ) :
    (y + 1) ^ p - 1 = ∑ i ∈ Finset.range p, y ^ (i + 1) * (p.choose (i + 1) : R) := by
  rw [add_pow, Finset.sum_range_succ']
  simp

theorem sec8_2_binomial_step_proved {R : Type*} [CommRing R] (w : AddValuation R (WithTop ℝ))
    (p : ℕ) (hp : p.Prime) (hwp : w (p : R) = 1) (u : R) (s : ℝ) (hs : 0 < s)
    (hu : ((s : ℝ) : WithTop ℝ) ≤ w (u - 1)) :
    ((min ((p : ℝ) * s) (s + 1) : ℝ) : WithTop ℝ) ≤ w (u ^ p - 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, u = y + 1 := ⟨u - 1, by ring⟩
  rw [add_sub_cancel_right] at hu
  rw [binom_sub_one]
  apply AddValuation.map_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [AddValuation.map_mul, AddValuation.map_pow]
  have hpow := withTop_nsmul_ge (i + 1) s (w y) hu
  rcases Nat.lt_or_ge (i + 1) p with hlt | hge
  · -- middle terms: `p ∣ C(p, i+1)`
    obtain ⟨k, hk⟩ := hp.dvd_choose_self (Nat.succ_ne_zero i) hlt
    rw [hk, Nat.cast_mul, AddValuation.map_mul, hwp]
    have hk0 := addVal_natCast_nonneg w k
    have h1 : ((s + 1 : ℝ) : WithTop ℝ) ≤ (i + 1) • w y + (1 + w (k : R)) := by
      have hs1 : s ≤ ((i + 1 : ℕ) : ℝ) * s := by
        have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
        nlinarith
      rw [WithTop.coe_add]
      refine add_le_add (le_trans (WithTop.coe_le_coe.mpr hs1) hpow) ?_
      calc ((1 : ℝ) : WithTop ℝ) = 1 + 0 := by simp
        _ ≤ 1 + w (k : R) := add_le_add le_rfl hk0
    exact le_trans (WithTop.coe_le_coe.mpr (min_le_right _ _)) h1
  · -- last term: `i + 1 = p`
    have hip : i + 1 = p := by omega
    rw [hip, Nat.choose_self, Nat.cast_one, AddValuation.map_one, add_zero]
    rw [hip] at hpow
    exact le_trans (WithTop.coe_le_coe.mpr (min_le_left _ _)) hpow

theorem sec8_2_depth_one_proved {R : Type*} [CommRing R] (w : AddValuation R (WithTop ℝ))
    (p : ℕ) (hp : p.Prime) (hwp : w (p : R) = 1) (b D : ℕ) (hD : 1 ≤ D) (u : R)
    (hu : ((((p : ℝ) ^ (2 * b) * D)⁻¹ : ℝ) : WithTop ℝ) ≤ w (u - 1)) :
    (1 : WithTop ℝ) ≤ w (u ^ (p ^ ⌈Real.logb p (D * (p : ℝ) ^ (2 * b))⌉₊) - 1) ∧
      (p : ℝ) ^ ⌈Real.logb p (D * (p : ℝ) ^ (2 * b))⌉₊ ≤ (p : ℝ) ^ (2 * b + 1) * D := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hpb : (1 : ℝ) ≤ (p : ℝ) ^ (2 * b) := one_le_pow₀ hp1.le
  set x : ℝ := D * (p : ℝ) ^ (2 * b) with hx
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  set j : ℕ := ⌈Real.logb p x⌉₊ with hj
  set s0 : ℝ := ((p : ℝ) ^ (2 * b) * D)⁻¹ with hs0
  have hs0pos : 0 < s0 := by positivity
  -- `p^j ≥ x`
  have hpj_ge : x ≤ (p : ℝ) ^ j := by
    have h1 : Real.logb p x ≤ (j : ℝ) := Nat.le_ceil _
    calc x = (p : ℝ) ^ (Real.logb p x) := (Real.rpow_logb hp0 hp1.ne' hx0).symm
      _ ≤ (p : ℝ) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le h1
      _ = (p : ℝ) ^ j := Real.rpow_natCast _ _
  -- iterate the binomial step
  have key : ∀ k : ℕ, ((min ((p : ℝ) ^ k * s0) 1 : ℝ) : WithTop ℝ) ≤ w (u ^ (p ^ k) - 1) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, pow_one]
      exact le_trans (WithTop.coe_le_coe.mpr (min_le_left _ _)) hu
    | succ k ih =>
      set t : ℝ := min ((p : ℝ) ^ k * s0) 1 with ht
      have htpos : 0 < t := lt_min (by positivity) one_pos
      have hstep := sec8_2_binomial_step_proved w p hp hwp (u ^ (p ^ k)) t htpos ih
      rw [← pow_mul, ← pow_succ] at hstep
      refine le_trans (WithTop.coe_le_coe.mpr ?_) hstep
      refine le_min ?_ (le_trans (min_le_right _ _) (by linarith))
      rcases min_cases ((p : ℝ) ^ k * s0) 1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [ht, h1, pow_succ]
        exact le_trans (min_le_left _ _) (le_of_eq (by ring))
      · rw [ht, h1, mul_one]
        exact le_trans (min_le_right _ _) hp1.le
  refine ⟨?_, ?_⟩
  · have hk := key j
    have hge1 : 1 ≤ (p : ℝ) ^ j * s0 := by
      rw [hs0, ← div_eq_mul_inv, one_le_div (by positivity)]
      calc (p : ℝ) ^ (2 * b) * D = x := by rw [hx]; ring
        _ ≤ (p : ℝ) ^ j := hpj_ge
    rw [min_eq_right hge1, WithTop.coe_one] at hk
    exact hk
  · have hlog0 : 0 ≤ Real.logb p x := Real.logb_nonneg hp1 hx1
    have hlt : (j : ℝ) < Real.logb p x + 1 := Nat.ceil_lt_add_one hlog0
    calc (p : ℝ) ^ j = (p : ℝ) ^ (j : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (p : ℝ) ^ (Real.logb p x + 1) := Real.rpow_le_rpow_of_exponent_le hp1.le hlt.le
      _ = x * p := by rw [Real.rpow_add hp0, Real.rpow_logb hp0 hp1.ne' hx0, Real.rpow_one]
      _ = (p : ℝ) ^ (2 * b + 1) * D := by rw [hx, pow_succ]; ring

theorem sec8_3_choice_of_N_proved (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ h : ℝ, 0 < δ → δ ≤ 1 →
      (∀ N : ℕ, 2 ≤ N →
        δ * κ * ((N : ℝ) * ((N : ℝ) - 1) / 2) - (N : ℝ) / 2 * Real.log N ≤
          ((N : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * h) →
      c * δ ^ 2 / Real.log (2 / δ) ≤ h := by
  set A : ℝ := 4 / κ * (1 + 4 / κ) with hA
  have hApos : 0 < A := by positivity
  refine ⟨κ / (2 * (4 + A)), by positivity, ?_⟩
  intro δ h hδ hδ1 hyp
  set L := Real.log (2 / δ) with hL
  have hL2 : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  have hLhalf : 1 / 2 ≤ L := le_trans (by have := Real.log_two_gt_d9; linarith) hL2
  have hLpos : 0 < L := by linarith
  have hALδ : 0 < A * L / δ := by positivity
  set N : ℕ := ⌈2 + A * L / δ⌉₊ with hN
  have hNge : 2 + A * L / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hNlt : (N : ℝ) < 2 + A * L / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNreal : (2 : ℝ) ≤ N := by linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hNreal
  have hNpos : (0 : ℝ) < N := by linarith
  -- the logarithmic estimate `log N ≤ (δκ/2)(N - 1)`
  have hlog : Real.log N ≤ δ * κ / 2 * ((N : ℝ) - 1) := by
    have hM : Real.log (4 / (δ * κ)) = L + Real.log (2 / κ) := by
      rw [hL, ← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    have hk : Real.log (2 / κ) ≤ 2 / κ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log N = Real.log (4 / (δ * κ)) + Real.log (N * (δ * κ / 4)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hNM : Real.log (N * (δ * κ / 4)) ≤ N * (δ * κ / 4) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hkey1 : (2 + A * L / δ) * (δ * κ / 4) = δ * κ / 2 + L + 4 * L / κ := by
      rw [hA]
      field_simp
      ring
    have hkey2 : (2 + A * L / δ) * (δ * κ / 4) ≤ N * (δ * κ / 4) :=
      mul_le_mul_of_nonneg_right hNge (by positivity)
    have h4L : 2 / κ ≤ 4 * L / κ := by
      gcongr
      linarith
    nlinarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hP : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) / 2 := by positivity
  have hyN := hyp N hN2
  have h1 : (N : ℝ) / 2 * Real.log N ≤ (N : ℝ) / 2 * (δ * κ / 2 * ((N : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have e1 : (N : ℝ) / 2 * (δ * κ / 2 * ((N : ℝ) - 1)) =
      δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by ring
  have e2 : ((N : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * h =
      (((N : ℝ) - 1) * h) * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by ring
  have h2 : δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) ≤
      (((N : ℝ) - 1) * h) * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
    rw [← e2]
    have e3 : δ * κ * ((N : ℝ) * ((N : ℝ) - 1) / 2) =
        δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) +
          δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by ring
    linarith
  have h3 : δ * κ / 2 ≤ ((N : ℝ) - 1) * h := le_of_mul_le_mul_right h2 hP
  have hh : 0 < h := by
    have : 0 < ((N : ℝ) - 1) * h := lt_of_lt_of_le (by positivity) h3
    exact pos_of_mul_pos_right this hN1.le
  have hNub : (N : ℝ) - 1 ≤ (4 + A) * L / δ := by
    have h4 : 4 * L ≤ 4 * L / δ := le_div_self (by positivity) hδ hδ1
    have e4 : (4 + A) * L / δ = 4 * L / δ + A * L / δ := by ring
    rw [e4]
    linarith
  have h4 : δ * κ / 2 ≤ (4 + A) * L / δ * h :=
    le_trans h3 (mul_le_mul_of_nonneg_right hNub hh.le)
  have h5 : δ ^ 2 * κ / 2 ≤ (4 + A) * L * h := by
    have := mul_le_mul_of_nonneg_left h4 hδ.le
    have e5 : δ * ((4 + A) * L / δ * h) = (4 + A) * L * h := by field_simp
    have e6 : δ * (δ * κ / 2) = δ ^ 2 * κ / 2 := by ring
    linarith
  rw [div_le_iff₀ hLpos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem sec8_3_moving_case_proved (c₀ C c₁ : ℝ) (hc₀ : 0 < c₀) (hC : 0 < C) (hc₁ : 0 < c₁)
    (hc₁' : c₁ ≤ 1) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (D : ℕ) (d hα : ℝ), 1 ≤ D →
      hα ≤ C * (D : ℝ) ^ 2 * d →
      c₀ * (c₁ / D) ^ 2 / Real.log (2 / (c₁ / D)) ≤ hα →
      c' / ((D : ℝ) ^ 4 * Real.log (2 * D)) ≤ d := by
  set K : ℝ := 1 + 2 / c₁ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨c₀ * c₁ ^ 2 / (C * K), by positivity, ?_⟩
  intro D d hα hD hup hlow
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  set L := Real.log (2 * D) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hLhalf : 1 / 2 ≤ L := le_trans (by have := Real.log_two_gt_d9; linarith) hL2
  have hLpos : 0 < L := by linarith
  set G := Real.log (1 / c₁) with hG
  have hG0 : 0 ≤ G := Real.log_nonneg (by rw [le_div_iff₀ hc₁]; linarith)
  have hG1 : G ≤ 1 / c₁ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log (2 / (c₁ / D)) = L + G := by
    rw [hL, hG, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hLG : L + G ≤ K * L := by
    have h2 : 1 / c₁ ≤ 2 * L / c₁ := by
      gcongr
      linarith
    have e : K * L = L + 2 * L / c₁ := by rw [hK]; ring
    linarith
  have h1 : c₀ * (c₁ / D) ^ 2 / (K * L) ≤ C * (D : ℝ) ^ 2 * d := by
    refine le_trans ?_ (le_trans hlow hup)
    rw [hsplit]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hLG
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : c₀ * c₁ ^ 2 ≤ C * K * (d * ((D : ℝ) ^ 4 * L)) := by
    have e : c₀ * (c₁ / D) ^ 2 * (D : ℝ) ^ 2 = c₀ * c₁ ^ 2 := by field_simp
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (D : ℝ))
    calc c₀ * c₁ ^ 2 = c₀ * (c₁ / D) ^ 2 * (D : ℝ) ^ 2 := e.symm
      _ ≤ C * (D : ℝ) ^ 2 * d * (K * L) * (D : ℝ) ^ 2 := this
      _ = C * K * (d * ((D : ℝ) ^ 4 * L)) := by ring
  rw [div_div, div_le_iff₀ (by positivity)]
  calc c₀ * c₁ ^ 2 ≤ C * K * (d * ((D : ℝ) ^ 4 * L)) := h2
    _ = d * (C * K * ((D : ℝ) ^ 4 * L)) := by ring

theorem sec8_3_combine_proved (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℕ) (d : ℝ), 1 ≤ D →
      (c₁ / D ≤ d ∨ c₂ / (D : ℝ) ^ 3 ≤ d ∨ c₃ / ((D : ℝ) ^ 4 * Real.log (2 * D)) ≤ d) →
      c / ((D : ℝ) ^ 4 * Real.log (2 * D)) ≤ d := by
  set c : ℝ := min (min c₁ c₂) c₃ / 2 with hc
  have hcpos : 0 < c := by positivity
  have hc1 : c ≤ c₁ / 2 := by
    rw [hc]; have := min_le_left (min c₁ c₂) c₃; have := min_le_left c₁ c₂; linarith
  have hc2 : c ≤ c₂ / 2 := by
    rw [hc]; have := min_le_left (min c₁ c₂) c₃; have := min_le_right c₁ c₂; linarith
  have hc3 : c ≤ c₃ := by
    rw [hc]; have := min_le_right (min c₁ c₂) c₃; linarith
  refine ⟨c, hcpos, ?_⟩
  intro D d hD hcases
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  set L := Real.log (2 * D) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hLhalf : 1 / 2 ≤ L := le_trans (by have := Real.log_two_gt_d9; linarith) hL2
  have hLpos : 0 < L := by linarith
  have hD4pos : (0 : ℝ) < (D : ℝ) ^ 4 := by positivity
  have hDen : 0 < (D : ℝ) ^ 4 * L := by positivity
  have hD14 : (D : ℝ) ≤ (D : ℝ) ^ 4 := le_self_pow₀ hD1 (by norm_num)
  have hD34 : (D : ℝ) ^ 3 ≤ (D : ℝ) ^ 4 := pow_le_pow_right₀ hD1 (by norm_num)
  have hhalf : (D : ℝ) ^ 4 / 2 ≤ (D : ℝ) ^ 4 * L := by nlinarith
  rcases hcases with h | h | h
  · refine le_trans ?_ h
    rw [div_le_div_iff₀ hDen hDpos]
    nlinarith
  · refine le_trans ?_ h
    rw [div_le_div_iff₀ hDen (by positivity)]
    nlinarith
  · refine le_trans ?_ h
    exact div_le_div_of_nonneg_right hc3 hDen.le

end RemondHeightGap.Proofs
