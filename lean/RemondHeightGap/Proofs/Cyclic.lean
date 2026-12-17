-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import RemondHeightGap.Proofs.Congruence
public import RemondHeightGap.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A uniform exponent on the cyclic lattice

Use the quotient by the characteristic polynomial. This integral algebra
has a power basis even when the cyclic lattice of the point is not
saturated. Pigeonholing the first powers modulo p² gives a period dividing
a fixed factorial. Cayley–Hamilton transfers the resulting congruences to
the matrix without dividing by any function of the point.
-/

namespace RemondHeightGap.Orbit

noncomputable section
open Polynomial

variable {p d r : ℕ} [Fact p.Prime]

section
variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R]

private theorem digit (k : ℕ) (a : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ a - ((PadicInt.toZModPow k a).val : ℤ_[p]) := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_natCast, ZMod.natCast_zmod_val, sub_self]

private theorem coordinates (b : PowerBasis ℤ_[p] R) (hd : b.dim ≤ d) (k : ℕ) (y : R) :
    ∃ c : Fin d → ZMod (p ^ k), (p : R) ^ k ∣ y - ∑ i, b.gen ^ i.val * ((c i).val : R) := by
  let a := b.basis.repr y
  let t (i : Fin b.dim) := PadicInt.toZModPow k (a i)
  let c (i : Fin d) := if h : i.val < b.dim then t ⟨i.val, h⟩ else 0
  refine ⟨c, ?_⟩
  have he : (∑ i : Fin b.dim, b.gen ^ i.val * ((t i).val : R)) =
      ∑ i : Fin d, b.gen ^ i.val * ((c i).val : R) := by
    apply Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd)
    · intro i hi
      have hn : ¬i.val < b.dim := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
      simp [c, hn]
    · intro i
      simp [c, i.isLt]
  rw [← he]
  conv_rhs => lhs; rw [← b.basis.sum_repr y]
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have h := map_dvd (algebraMap ℤ_[p] R) (digit k (a i))
  rw [map_pow, map_natCast, map_sub, map_natCast] at h
  rw [b.basis_eq_pow, Algebra.smul_def, mul_comm (b.gen ^ i.val), ← sub_mul]
  exact dvd_mul_of_dvd_left h _

private theorem uniform (b : PowerBasis ℤ_[p] R) (hd : b.dim ≤ d) (hu : IsUnit b.gen)
    (q : ℕ) (hq : ((p ^ 2) ^ d).factorial ∣ q) :
    (p : R) ^ 2 ∣ b.gen ^ q - 1 := by
  let N := (p ^ 2) ^ d
  choose c hc using fun i : Fin (N + 1) => coordinates b hd 2 (b.gen ^ i.val)
  have hcard : Fintype.card (Fin d → ZMod (p ^ 2)) < Fintype.card (Fin (N + 1)) := by
    simp [ZMod.card, N]
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c hcard
  suffices ∀ i j : Fin (N + 1), i < j → c i = c j → (p : R) ^ 2 ∣ b.gen ^ q - 1 by
    rcases lt_or_gt_of_ne hne with h | h
    · exact this i j h he
    · exact this j i h he.symm
  intro i j hlt heq
  have h := hc i
  rw [heq] at h
  have hsub := dvd_sub (hc j) h
  rw [sub_sub_sub_cancel_right] at hsub
  have hgap : j.val - i.val ∣ q :=
    (Nat.dvd_factorial (by omega) (show j.val - i.val ≤ N by omega)).trans hq
  refine dvd_trans ?_ (dvd_pow_sub_one_of_dvd hgap)
  apply (hu.pow i.val).dvd_mul_left.mp
  rwa [mul_sub, ← pow_add, Nat.add_sub_of_le hlt.le, mul_one]

private theorem basis_approx (b : PowerBasis ℤ_[p] R) (hd : b.dim ≤ d) (hu : IsUnit b.gen)
    (q : ℕ) (hq : ((p ^ 2) ^ d).factorial ∣ q) (n k : ℕ) :
    ∃ t : Fin d → ℕ, ∀ s : Fin d → ℕ, (∀ i, s i ≡ t i [MOD p ^ k]) →
      (p : R) ^ k ∣ (n : R) * (b.gen ^ q - 1) -
        ∑ i, (b.gen ^ (i.val + q * s i) - b.gen ^ i.val) := by
  have hB := uniform b hd hu q hq
  have hdigit (y : R) : ∃ c : Fin d → ℕ, (p : R) ∣ y - ∑ i, b.gen ^ i.val * (c i : R) := by
    obtain ⟨c, hc⟩ := coordinates b hd 1 y
    rw [pow_one] at hc
    exact ⟨fun i => (c i).val, hc⟩
  obtain ⟨t, ht⟩ := approximate hB hdigit n k
  refine ⟨t, fun s hs => ?_⟩
  have aux : (p : R) ^ k ∣ (∑ i, (b.gen ^ (i.val + q * s i) - b.gen ^ i.val)) -
      ∑ i, (b.gen ^ (i.val + q * t i) - b.gen ^ i.val) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [sub_sub_sub_cancel_right, pow_add, pow_add, pow_mul, pow_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (replace_parameter hB (hs i)) _
  simpa only [sub_sub_sub_cancel_right] using dvd_sub ht aux

end

private theorem root_unit (A : Matrix (Fin r) (Fin r) ℤ_[p]) (ha : IsUnit A) :
    IsUnit (AdjoinRoot.root A.charpoly) := by
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp ha
  rw [A.det_eq_sign_charpoly_coeff, IsUnit.mul_iff, coeff_zero_eq_eval_zero] at hd
  have h := map_dvd (AdjoinRoot.mk A.charpoly)
    (X_sub_C_dvd_sub_C_eval (p := A.charpoly) (a := 0))
  rw [map_zero, sub_zero, AdjoinRoot.mk_X, map_sub, AdjoinRoot.mk_self, zero_sub,
    AdjoinRoot.mk_C] at h
  exact isUnit_of_dvd_one (h.trans (hd.2.map (AdjoinRoot.of A.charpoly)).neg.dvd)

/-- Evaluation at A via Cayley–Hamilton. The matrix ring need not commute. -/
private def specialize (A : Matrix (Fin r) (Fin r) ℤ_[p]) :
    AdjoinRoot A.charpoly →+* Matrix (Fin r) (Fin r) ℤ_[p] :=
  Ideal.Quotient.lift (Ideal.span {A.charpoly}) (aeval A).toRingHom
    (by
      intro a ha
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change aeval A _ = 0
      rw [map_mul, Matrix.aeval_self_charpoly, zero_mul])

private theorem specialize_root (A : Matrix (Fin r) (Fin r) ℤ_[p]) :
    specialize A (AdjoinRoot.root A.charpoly) = A := by
  change aeval A X = A
  exact aeval_X A

/-- A common multiple of the indicated factorial works for every matrix
of size at most d. The final exponents may be chosen by simultaneous CRT. -/
public theorem matrix_approx (A : Matrix (Fin r) (Fin r) ℤ_[p]) (ha : IsUnit A)
    (hr : r ≤ d) (q : ℕ) (hq : ((p ^ 2) ^ d).factorial ∣ q) (n k : ℕ) :
    ∃ t : Fin d → ℕ, ∀ s : Fin d → ℕ, (∀ i, s i ≡ t i [MOD p ^ k]) →
      ∃ D : Matrix (Fin r) (Fin r) ℤ_[p],
        n • (A ^ q - 1) - ∑ i, (A ^ (i.val + q * s i) - A ^ i.val) = p ^ k • D := by
  let b := AdjoinRoot.powerBasis' A.charpoly_monic
  have hd : b.dim ≤ d := by simpa [b, Matrix.charpoly_natDegree_eq_dim] using hr
  have hu : IsUnit b.gen := root_unit A ha
  obtain ⟨t, ht⟩ := basis_approx b hd hu q hq n k
  refine ⟨t, fun s hs => ?_⟩
  obtain ⟨w, hw⟩ := ht s hs
  refine ⟨specialize A w, ?_⟩
  have he := congrArg (specialize A) hw
  have hgen : specialize A b.gen = A := specialize_root A
  simp only [map_sub, map_mul, map_pow, map_sum, map_one, map_natCast, hgen] at he
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
  exact he

end
end RemondHeightGap.Orbit
