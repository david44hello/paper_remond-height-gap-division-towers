-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-! Annihilation for an endomorphism of prime-power order. -/

namespace RemondHeightGap.Annihilation

variable {H : Type*} [AddCommGroup H] {p : ℕ}

private theorem sum_difference (g : AddMonoid.End H) (x : H)
    (hfix : g (g x - x) = g x - x) (n : ℕ) :
    (g ^ n) x - x = n • (g x - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', succ_nsmul]
    change g ((g ^ n) x) - x = _
    calc
      _ = g ((g ^ n) x - x) + (g x - x) := by rw [map_sub]; abel
      _ = _ := by rw [ih, map_nsmul, hfix]

private theorem one_step (g : AddMonoid.End H) (hg : ∀ y, p ^ 2 • y = 0 → g y = y)
    (x : H) (k : ℕ) (hk : p ^ k • x = 0) (hp : (g ^ p) x = x) :
    p • (g x - x) = 0 := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at hk
    simp [hk]
  | succ k ih =>
    have h := ih (p • x) (by rwa [← mul_smul, ← pow_succ]) (by rw [map_nsmul, hp])
    rw [map_nsmul, ← smul_sub, ← mul_smul, ← pow_two] at h
    rw [← sum_difference g x (hg _ h), hp, sub_self]

private theorem many_steps (hprim : ∀ x : H, ∃ k : ℕ, p ^ k • x = 0)
    (j : ℕ) (g : AddMonoid.End H) (hg : ∀ y, p ^ 2 • y = 0 → g y = y)
    (x : H) (hp : (g ^ (p ^ j)) x = x) : p ^ j • (g x - x) = 0 := by
  induction j generalizing g with
  | zero =>
    rw [pow_zero, pow_one] at hp
    simp [hp]
  | succ j ih =>
    rw [pow_succ', pow_mul] at hp
    have hgp (y : H) (hy : p ^ 2 • y = 0) : (g ^ p) y = y := by
      suffices ∀ n : ℕ, (g ^ n) y = y from this p
      intro n
      induction n with
      | zero => rfl
      | succ n hn =>
        rw [pow_succ']
        change g ((g ^ n) y) = y
        rw [hn, hg _ hy]
    have h := ih (g ^ p) hgp hp
    rw [smul_sub, sub_eq_zero, ← map_nsmul] at h
    obtain ⟨k, hk⟩ := hprim (p ^ j • x)
    rw [pow_succ', mul_smul, smul_sub (p ^ j), ← map_nsmul]
    exact one_step g hg _ k hk h

/-- The argument first reduces the order to p, and then inducts on the
exponent of the individual point. In particular it works at p = 2. -/
public theorem annihilate (j : ℕ) (X : AddMonoid.End H)
    (hprim : ∀ x : H, ∃ k : ℕ, p ^ k • x = 0)
    (hsmall : ∀ y, p ^ 2 • y = 0 → X y = 0)
    (hpow : (1 + X) ^ (p ^ j) = 1) (x : H) :
    p ^ j • X x = 0 := by
  have hs (y : H) (hy : p ^ 2 • y = 0) : (1 + X) y = y := by
    change y + X y = y
    rw [hsmall y hy, add_zero]
  have h := many_steps hprim j (1 + X) hs x (by rw [hpow]; rfl)
  change p ^ j • (x + X x - x) = 0 at h
  simpa only [add_sub_cancel_left] using h

end RemondHeightGap.Annihilation

namespace RemondHeightGap

public theorem sec3_annihilation_proved (p j : ℕ) (_hp : p.Prime) {H : Type*} [AddCommGroup H]
    (X : AddMonoid.End H)
    (htors : ∀ x : H, ∃ k : ℕ, p ^ k • x = 0)
    (hX : ∀ x : H, p ^ 2 • x = 0 → X x = 0)
    (hpow : (1 + X) ^ (p ^ j) = 1) :
    ∀ x : H, p ^ j • X x = 0 := by
  exact Annihilation.annihilate j X htors hX hpow

end RemondHeightGap
