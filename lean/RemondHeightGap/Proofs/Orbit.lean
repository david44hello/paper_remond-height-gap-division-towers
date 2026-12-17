-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import RemondHeightGap.Defs
import RemondHeightGap.Proofs.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.Abel

/-!
# The short-relation lemma

It suffices to represent each multiple of one difference with a common
list of d subtrahends. Consecutive representations then compare in only
d + 1 slots. All precision choices below depend on the point, whereas
the exponent depends only on the set of primes and the rank bound.
-/

noncomputable section
namespace RemondHeightGap.Orbit

open Matrix

section
variable {p r : ℕ} [Fact p.Prime]

private def lattice (p r : ℕ) [Fact p.Prime] : AddSubgroup (Fin r → ℚ_[p]) where
  carrier := {x | IsIntegralVec x}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    exact (Padic.nonarchimedean _ _).trans (max_le (hx i) (hy i))
  neg_mem' := by
    intro x hx i
    simpa only [Pi.neg_apply, norm_neg] using hx i

private abbrev ClassVec (p r : ℕ) [Fact p.Prime] :=
  (Fin r → ℚ_[p]) ⧸ lattice p r

private def project (p r : ℕ) [Fact p.Prime] : (Fin r → ℚ_[p]) →+ ClassVec p r :=
  QuotientAddGroup.mk' (lattice p r)

private theorem project_zero (x : Fin r → ℚ_[p]) :
    project p r x = 0 ↔ IsIntegralVec x :=
  QuotientAddGroup.eq_zero_iff (N := lattice p r) x

private def evalAt (x : Fin r → ℚ_[p]) : Matrix (Fin r) (Fin r) ℤ_[p] →+ ClassVec p r :=
  (project p r).comp ((Matrix.mulVec.addMonoidHomLeft x).comp
    (PadicInt.Coe.ringHom.mapMatrix).toAddMonoidHom)

private theorem precision (x : Fin r → ℚ_[p]) :
    ∃ k : ℕ, ∀ D : Matrix (Fin r) (Fin r) ℤ_[p], p ^ k • evalAt x D = 0 := by
  have hpos : 0 < ‖x‖ + 1 := by positivity
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (inv_pos.mpr hpos)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← one_div] at hk
  have hi : IsIntegralVec (p ^ k • x) := by
    intro i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, norm_mul, Padic.norm_p_pow]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans
      (le_add_of_nonneg_right zero_le_one)) (zpow_pos hp (-(k : ℤ))).le).trans
      ((lt_div_iff₀ hpos).mp hk).le
  let y (i : Fin r) : ℤ_[p] := ⟨(p ^ k • x) i, hi i⟩
  refine ⟨k, fun D => ?_⟩
  change p ^ k • project p r ((D.map PadicInt.Coe.ringHom).mulVec x) = 0
  rw [← map_nsmul, project_zero, ← Matrix.mulVec_smul]
  intro i
  change ‖(D.map PadicInt.Coe.ringHom *ᵥ (PadicInt.Coe.ringHom ∘ y)) i‖ ≤ 1
  rw [← RingHom.map_mulVec]
  exact ((D.mulVec y) i).property

private theorem evalAt_pow {P : Type} [Group P] (ρ : P →* GL (Fin r) ℤ_[p])
    (x : Fin r → ℚ_[p]) (g : P) (n : ℕ) :
    evalAt x ((ρ g : Matrix (Fin r) (Fin r) ℤ_[p]) ^ n) =
      project p r (glAct (ρ (g ^ n)) x) := by
  rw [map_pow ρ, ← Units.val_pow_eq_pow_val]
  rfl

private theorem evalAt_one {P : Type} [Group P] (ρ : P →* GL (Fin r) ℤ_[p])
    (x : Fin r → ℚ_[p]) : evalAt x 1 = project p r (glAct (ρ 1) x) := by
  rw [map_one ρ]
  rfl

end

private theorem consecutive {P W A : Type*} [AddCommGroup W] [AddCommGroup A]
    [IsAddTorsionFree A] {d : ℕ} (w : P → W) (v : P → A)
    (hrel : ∀ a b : Fin (d + 1) → P, (∑ i, (w (a i) - w (b i))) = 0 →
      (∑ i, (v (a i) - v (b i))) = 0)
    (x y : P) (base : Fin d → P)
    (rep : ∀ n : ℕ, ∃ a : Fin d → P,
      n • (w x - w y) = ∑ i, (w (a i) - w (base i)))
    (N : ℕ) (hN : N ≠ 0) (hk : N • (w x - w y) = 0) : v x = v y := by
  have link (a b : Fin d → P) (u t : P)
      (h : (∑ i, w (a i)) - (∑ i, w (b i)) = w u - w t) :
      (∑ i, v (a i)) - (∑ i, v (b i)) = v u - v t := by
    have hh := hrel (Fin.cons t a) (Fin.cons u b)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hh
    simp only [Finset.sum_sub_distrib] at hh
    have key := hh (by rw [h]; abel)
    exact (eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact key)).trans (neg_sub _ _)
  choose a ha using rep
  simp only [Finset.sum_sub_distrib] at ha
  have step (n : ℕ) : (∑ i, v (a (n+1) i)) - (∑ i, v (a n i)) = v x - v y := by
    apply link
    have diff := congrArg₂ (· - ·) (ha (n+1)).symm (ha n).symm
    rwa [sub_sub_sub_cancel_right, succ_nsmul, add_sub_cancel_left] at diff
  have many (n : ℕ) : (∑ i, v (a n i)) - (∑ i, v (a 0 i)) = n • (v x - v y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← ih, ← step n]
      abel
  have h := link (a N) (a 0) x x (by
    have eq := congrArg₂ (· - ·) (ha N).symm (ha 0).symm
    simpa only [sub_sub_sub_cancel_right, hk, zero_smul, sub_self] using eq)
  rw [many, sub_self] at h
  exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right hN).mp h)

private theorem simultaneous (S : Finset ℕ) [hS : ∀ p : S, Fact (p : ℕ).Prime]
    {d : ℕ} (k : S → ℕ) (t : S → Fin d → ℕ) :
    ∃ s : Fin d → ℕ, ∀ (p : S) (i : Fin d), s i ≡ t p i [MOD (p : ℕ) ^ k p] := by
  let m (p : S) := (p : ℕ) ^ k p
  have hn (p : S) (_ : p ∈ Finset.univ) : m p ≠ 0 := pow_ne_zero _ (hS p).out.ne_zero
  have hcop : (↑(Finset.univ : Finset S) : Set S).Pairwise (Function.onFun Nat.Coprime m) := by
    intro p _ q _ h
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hS p).out (hS q).out).mpr
      (fun he => h (Subtype.ext he)))
  let c (i : Fin d) := Nat.chineseRemainderOfFinset (fun p => t p i) m Finset.univ hn hcop
  exact ⟨fun i => (c i).val, fun p i => (c i).property p (Finset.mem_univ p)⟩

end RemondHeightGap.Orbit

namespace RemondHeightGap

open Orbit

/-- The uniform orbit bound. A factorial exponent at each prime suffices,
and comparisons actually use at most d + 1 slots. -/
public theorem sec6_1_lemma_proved (S : Finset ℕ) [hS : ∀ p : S, Fact (p : ℕ).Prime] (d : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧
      ∀ (P : Type) [Group P] (r : S → ℕ) (_hr : ∀ p, r p ≤ d)
        (ρ : (p : S) → P →* GL (Fin (r p)) ℤ_[p]) (ξ : (p : S) → Fin (r p) → ℚ_[p])
        (A : Type) [AddCommGroup A] [IsAddTorsionFree A] (v : P → A)
        (_h9 : ∀ m : ℕ, 1 ≤ m → m ≤ 3 * d + 3 → ∀ gs hs : Fin m → P,
          (∀ p : S, IsIntegralVec (∑ i, (glAct (ρ p (gs i)) (ξ p) - glAct (ρ p (hs i)) (ξ p)))) →
            ∑ i, (v (gs i) - v (hs i)) = 0),
        (∀ g : P, v (g ^ q) = v 1) ∧
        (∀ g h : P, (∀ p : S, IsIntegralVec (glAct (ρ p g) (ξ p) - glAct (ρ p h) (ξ p))) →
          v g = v h) := by
  let m (p : S) := (((p : ℕ) ^ 2) ^ d).factorial
  let q := ∏ p : S, m p
  have hq (p : S) : m p ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hpos : 0 < q := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  refine ⟨q, hpos, ?_⟩
  intro P _ r hr ρ ξ A _ _ v h9
  constructor
  · intro g
    let M (p : S) : Matrix (Fin (r p)) (Fin (r p)) ℤ_[p] := ρ p g
    let w (a : P) : (p : S) → ClassVec p (r p) :=
      fun p => project p (r p) (glAct (ρ p a) (ξ p))
    have rel (a b : Fin (d + 1) → P) (he : (∑ i, (w (a i) - w (b i))) = 0) :
        (∑ i, (v (a i) - v (b i))) = 0 := by
      apply h9 (d + 1) (by omega) (by omega) a b
      intro p
      have hh := congrFun he p
      rw [← project_zero, map_sum]
      simpa only [w, Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, map_sub] using hh
    choose k hk using fun p : S => precision (ξ p)
    let N := ∏ p : S, (p : ℕ) ^ k p
    have hN : N ≠ 0 := (Finset.prod_pos fun p _ => pow_pos (hS p).out.pos (k p)).ne'
    have hw (p : S) (a : ℕ) : evalAt (ξ p) (M p ^ a) = w (g ^ a) p :=
      evalAt_pow (ρ p) (ξ p) g a
    have hw1 (p : S) : evalAt (ξ p) 1 = w 1 p := evalAt_one (ρ p) (ξ p)
    refine consecutive w v rel (g ^ q) 1 (fun i : Fin d => g ^ i.val) ?_ N hN ?_
    · intro n
      choose t ht using fun p : S =>
        matrix_approx (M p) (ρ p g).isUnit (hr p) q (hq p) n (k p)
      obtain ⟨s, hs⟩ := simultaneous S k t
      refine ⟨fun i => g ^ (i.val + q * s i), ?_⟩
      funext p
      obtain ⟨D, hD⟩ := ht p s (hs p)
      have he := congrArg (evalAt (ξ p)) hD
      simp only [map_sub, map_sum, map_nsmul, hw, hw1, hk] at he
      simpa only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply] using sub_eq_zero.mp he
    · funext p
      have hdiv : (p : ℕ) ^ k p ∣ N :=
        Finset.dvd_prod_of_mem (fun u : S => (u : ℕ) ^ k u) (Finset.mem_univ p)
      obtain ⟨t, ht⟩ := hdiv
      have he := hk p (M p ^ q - 1)
      rw [map_sub, hw, hw1] at he
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, ht, mul_nsmul, he, smul_zero]
  · intro g h he
    have h := h9 1 (by omega) (by omega) (fun _ => g) (fun _ => h)
      (fun p => by simpa using he p)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, sub_eq_zero] using h

end RemondHeightGap
end
