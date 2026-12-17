-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import RemondHeightGap.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-! Extension across one normal step by a bounded multiple.
We work with actual functions and keep the coboundaries throughout. -/

namespace RemondHeightGap.Transfer

noncomputable section

variable {V T : Type*} [Group V] [AddCommGroup T] [DistribMulAction V T]
variable {U : Subgroup V} [U.Normal]

private def twist (g : V) (u : U) : U :=
  ⟨g⁻¹ * (u : V) * g, by
    simpa using (inferInstance : U.Normal).conj_mem (u : V) u.property g⁻¹⟩

private def tr (g : V) : (U → T) →+ (U → T) where
  toFun f u := g • f (twist g u)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]

private theorem tr_mul (g h : V) (f : U → T) :
    tr (g * h) f = tr g (tr h f) := by
  funext u
  change (g * h) • f _ = g • h • f _
  rw [mul_smul]
  have : twist (g * h) u = twist h (twist g u) := by
    apply Subtype.ext
    simp [twist, mul_assoc]
  rw [this]

private theorem tr_one (f : U → T) : tr (1 : V) f = f := by
  funext u
  change (1 : V) • f _ = f u
  have : twist (1 : V) u = u := by apply Subtype.ext; simp [twist]
  rw [this, one_smul]

private def bd (U : Subgroup V) : T →+ (U → T) where
  toFun z u := (u : V) • z - z
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]; abel

private theorem tr_bd (g : V) (z : T) :
    tr g (bd U z) = bd U (g • z) := by
  funext u
  change g • ((g⁻¹ * (u : V) * g) • z - z) = (u : V) • g • z - g • z
  rw [smul_sub, ← mul_smul, ← mul_assoc, mul_inv_cancel_left, mul_smul]

private def Coc (f : U → T) : Prop :=
  ∀ u v, f (u * v) = f u + (u : V) • f v

private theorem coc_tr_sub {f : U → T} (hf : Coc f) (g : V) :
    Coc (tr g f - f) := by
  intro u v
  have ht : twist g (u * v) = twist g u * twist g v := by
    apply Subtype.ext
    simp [twist, mul_assoc]
  change g • f (twist g (u * v)) - f (u * v) =
    (g • f (twist g u) - f u) + (u : V) • (g • f (twist g v) - f v)
  rw [ht, hf, hf, smul_add, smul_sub]
  have hs (x : T) : g • (twist g u : V) • x = (u : V) • g • x := by
    simp [twist, ← mul_smul, mul_assoc]
  rw [hs]
  abel

omit [U.Normal] in
private theorem coc_mul {f : U → T} (hf : Coc f) (m : ℕ) :
    Coc (m • f) := by
  intro u v
  simp only [Pi.smul_apply, hf u v, smul_add]
  rw [smul_comm (u : V) m]

private theorem tr_inner {f : U → T} (hf : Coc f) (g : V) (hg : g ∈ U) :
    tr g f - f = bd U (f ⟨g, hg⟩) := by
  let w : U := ⟨g, hg⟩
  funext u
  have he : w * twist g u = u * w := by
    apply Subtype.ext
    simp [w, twist, mul_assoc]
  have heq := congrArg f he
  rw [hf, hf] at heq
  change f w + g • f (twist g u) = _ at heq
  change g • f (twist g u) - f u = (u : V) • f w - f w
  rw [eq_sub_iff_add_eq'.mpr heq]
  abel

variable [TopologicalSpace V] [IsTopologicalGroup V]
variable [TopologicalSpace T] [IsTopologicalAddGroup T] [T2Space T] [ContinuousSMul V T]

omit [IsTopologicalAddGroup T] [T2Space T] in
private theorem cont_tr (g : V) {f : U → T} (hc : Continuous f) :
    Continuous (tr g f) := by
  have ht : Continuous (twist g : U → U) :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  exact (hc.comp ht).const_smul g

omit [U.Normal] [ContinuousSMul V T] [DistribMulAction V T] [IsTopologicalAddGroup T] in
private theorem kills_closure {a : U → T} (hac : Continuous a)
    (ha : ∀ u v : U, a (u * v) = a u + a v)
    {m : ℕ} (hm : ∀ u, m • a u = 0) {w : U}
    (hw : w ∈ (Subgroup.closure (Set.range fun z : U => z ^ m)).topologicalClosure) :
    a w = 0 := by
  have hzero : a 1 = 0 := by simpa using (ha 1 1).symm
  have hpow (z : U) (n : ℕ) : a (z ^ n) = n • a z := by
    induction n with
    | zero => simp [hzero]
    | succ n ih => rw [pow_succ, ha, ih, succ_nsmul]
  refine closure_minimal (t := {z | a z = 0}) ?_ (isClosed_eq hac continuous_const) hw
  intro x hx
  change a x = 0
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨y, rfl⟩ := hz
    rw [hpow, hm]
  | one => exact hzero
  | mul x y _ _ hx hy => rw [ha, hx, hy, add_zero]
  | inv x _ hx => simpa [hx, hzero] using (ha x x⁻¹).symm

/-- Adjust the representative by dividing the coefficient of a coboundary.
The adjusted map is additive and factors through the quotient by the closed
power subgroup. -/
private theorem fixed_small {m : ℕ}
    (hdiv : ∀ z : T, ∃ w, m • w = z)
    (hact : ∀ (g : V) (z : T), m • z = 0 → g • z = z)
    (hcomm : ∀ (g : V) (u : U), twist g u * u⁻¹ ∈
      (Subgroup.closure (Set.range fun z : U => z ^ m)).topologicalClosure)
    (g : V) {f : U → T} (hc : Continuous f) (hf : Coc f)
    (h : m • f ∈ (bd U).range) : tr g f - f ∈ (bd U).range := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, rfl⟩ := hdiv z
  let a := f - bd U w
  have hac : Continuous a :=
    hc.sub ((continuous_subtype_val.smul continuous_const).sub continuous_const)
  have hma : m • a = 0 := by
    rw [map_nsmul] at hz
    rw [show a = f - bd U w from rfl, smul_sub, hz, sub_self]
  have hk (u : U) : m • a u = 0 := congrFun hma u
  have ha (u v : U) : a (u * v) = a u + a v := by
    rw [← hact (u : V) (a v) (hk v)]
    change f (u * v) - (((u : V) * (v : V)) • w - w) =
      (f u - ((u : V) • w - w)) + (u : V) • (f v - ((v : V) • w - w))
    rw [hf, mul_smul, smul_sub, smul_sub]
    abel
  have he : tr g a = a := by
    funext u
    change g • a (twist g u) = a u
    have h0 := kills_closure hac ha hk (hcomm g u)
    have hm := ha (twist g u * u⁻¹) u
    rw [mul_assoc, inv_mul_cancel, mul_one, h0, zero_add] at hm
    rw [hm, hact _ _ (hk u)]
  change tr g (f - bd U w) = f - bd U w at he
  rw [map_sub, tr_bd, sub_eq_sub_iff_sub_eq_sub] at he
  exact ⟨g • w - w, by rw [map_sub, ← he]⟩

section
omit [TopologicalSpace V] [IsTopologicalGroup V] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [T2Space T] [ContinuousSMul V T]

private theorem tr_range (g : V) {f : U → T} (h : f ∈ (bd U).range) :
    tr g f ∈ (bd U).range := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨g • w, (tr_bd g w).symm⟩

/-- If a first difference is invariant modulo coboundaries, the difference
for the nth power is n times the first difference modulo coboundaries. -/
private theorem telescope (g : V) (f : U → T)
    (h : tr g (tr g f - f) - (tr g f - f) ∈ (bd U).range) (n : ℕ) :
    tr (g ^ n) f - f - n • (tr g f - f) ∈ (bd U).range := by
  induction n with
  | zero => simp [tr_one]
  | succ n ih =>
    let B : AddSubgroup (U → T) := (bd U).range
    have key := B.add_mem (tr_range g ih) (B.nsmul_mem h n)
    rw [map_sub, map_sub, map_nsmul, smul_sub n (tr g (tr g f - f))] at key
    rw [pow_succ', tr_mul, succ_nsmul]
    convert key using 1
    abel

end

section
omit [TopologicalSpace V] [IsTopologicalGroup V] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [T2Space T] [ContinuousSMul V T]

private def liftIdx (g : V) (i : V ⧸ U) : U :=
  ⟨((QuotientGroup.mk' U g * i).out)⁻¹ * (g * i.out), by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rfl⟩

private def term (f : U → T) (g : V) (i : V ⧸ U) : T :=
  (QuotientGroup.mk' U g * i).out • f (liftIdx g i)

private theorem term_mul {f : U → T} (hf : Coc f) (g h : V) (i : V ⧸ U) :
    term f (g * h) i = term f g (QuotientGroup.mk' U h * i) + g • term f h i := by
  have he : liftIdx (g * h) i =
      liftIdx g (QuotientGroup.mk' U h * i) * liftIdx h i := by
    apply Subtype.ext
    simp only [liftIdx, Subgroup.coe_mul, map_mul, mul_assoc]
    group
  unfold term
  rw [he, hf, smul_add, map_mul, mul_assoc]
  congr 1
  rw [← mul_smul, ← mul_smul]
  simp [liftIdx]

variable [Fintype (V ⧸ U)]

private def cor (f : U → T) (g : V) : T :=
  ∑ i : V ⧸ U, term f g i

private theorem cor_mul {f : U → T} (hf : Coc f) (g h : V) :
    cor f (g * h) = cor f g + g • cor f h := by
  simp only [cor, term_mul hf, Finset.sum_add_distrib, Finset.smul_sum]
  exact congrArg (· + ∑ i, g • term f h i)
    (Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk' U h)) (term f g))

private theorem cor_res (f : U → T) (u : U) :
    cor f (u : V) = ∑ i : V ⧸ U, tr i.out f u := by
  have hu : QuotientGroup.mk' U (u : V) = 1 :=
    (QuotientGroup.eq_one_iff (u : V)).mpr u.property
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : liftIdx (u : V) i = twist i.out u := by
    apply Subtype.ext
    simp only [liftIdx, hu, one_mul, twist, mul_assoc]
  unfold term
  rw [he, hu, one_mul]
  rfl

private theorem cor_scale (f : U → T) {n : ℕ} (hn : Fintype.card (V ⧸ U) = n)
    (h : ∀ g : V, n • (tr g f - f) ∈ (bd U).range) :
    ∃ z : T, ∀ u : U, n • cor f (u : V) - ((u : V) • z - z) = n • n • f u := by
  choose w hw using h
  refine ⟨∑ i : V ⧸ U, w i.out, fun u => ?_⟩
  have hw' (g : V) : (u : V) • w g - w g = n • (tr g f u - f u) := congrFun (hw g) u
  rw [cor_res, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp only [hw', smul_sub, sub_sub_cancel, Finset.sum_const, Finset.card_univ, hn]

end

omit [T2Space T] in
private theorem cor_cont [Fintype (V ⧸ U)] (ho : IsOpen (U : Set V))
    {f : U → T} (hc : Continuous f) : Continuous (cor f) := by
  let _ := QuotientGroup.discreteTopology ho
  apply continuous_finsetSum
  intro i _
  have hq : Continuous (QuotientGroup.mk' U) := QuotientGroup.continuous_mk
  have ht : Continuous (fun g : V => (QuotientGroup.mk' U g * i).out) :=
    continuous_of_discreteTopology.comp (hq.mul continuous_const)
  have hl : Continuous (fun g : V => liftIdx g i) :=
    Continuous.subtype_mk (ht.inv.mul (continuous_id.mul continuous_const)) _
  exact ht.smul (hc.comp hl)

section
omit [T2Space T]

/-- Descend the exponent of the first difference by induction. If the pth
power fixes the class, then p times the difference vanishes. In the successor
step we know that p² kills the difference, so the difference is fixed. -/
private theorem one_step {p : ℕ} (g : V)
    (small : ∀ d : U → T, Continuous d → Coc d → p ^ 2 • d ∈ (bd U).range →
      tr g d - d ∈ (bd U).range)
    (k : ℕ) (f : U → T) (hc : Continuous f) (hf : Coc f)
    (hk : p ^ k • f = 0)
    (hp : tr (g ^ p) f - f ∈ (bd U).range) :
    p • (tr g f - f) ∈ (bd U).range := by
  let B : AddSubgroup (U → T) := (bd U).range
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, one_smul] at hk
    simp [hk]
  | succ k ih =>
    have hk' : p ^ k • (p • f) = 0 := by rwa [← mul_smul, ← pow_succ]
    have hp' : tr (g ^ p) (p • f) - p • f ∈ B := by
      rw [map_nsmul, ← smul_sub]
      exact B.nsmul_mem hp p
    have h2 := ih (p • f) (hc.const_smul p) (coc_mul hf p) hk' hp'
    rw [map_nsmul, ← smul_sub, ← mul_smul, ← pow_two] at h2
    have hs := small _ ((cont_tr g hc).sub hc) (coc_tr_sub hf g) h2
    have hsum := telescope g f hs p
    simpa only [sub_sub_cancel] using B.sub_mem hp hsum

private theorem many_steps {p : ℕ}
    (small : ∀ (g : V) (d : U → T), Continuous d → Coc d → p ^ 2 • d ∈ (bd U).range →
      tr g d - d ∈ (bd U).range)
    (k : ℕ) (f : U → T) (hc : Continuous f) (hf : Coc f) (hk : p ^ k • f = 0)
    (j : ℕ) (g : V) (hg : g ^ (p ^ j) ∈ U) :
    p ^ j • (tr g f - f) ∈ (bd U).range := by
  induction j generalizing g with
  | zero =>
    rw [pow_zero, pow_one] at hg
    rw [pow_zero, one_smul, tr_inner hf _ hg]
    exact ⟨_, rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_mul] at hg
    have hp := ih (g ^ p) hg
    rw [smul_sub, ← map_nsmul] at hp
    have hk' : p ^ k • (p ^ j • f) = 0 := by rw [smul_comm, hk, smul_zero]
    have h := one_step g (small g) k (p ^ j • f) (hc.const_smul _) (coc_mul hf _) hk' hp
    rwa [pow_succ', mul_smul, smul_sub (p ^ j) (tr g f), ← map_nsmul]

end

omit [TopologicalSpace V] [IsTopologicalGroup V] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [T2Space T] [ContinuousSMul V T] [U.Normal] [DistribMulAction V T] in
private theorem common_exponent {p : ℕ} (hp : ∀ z : T, ∃ k : ℕ, p ^ k • z = 0)
    (f : U → T) (hfin : (Set.range f).Finite) : ∃ k : ℕ, p ^ k • f = 0 := by
  choose e he using hp
  obtain ⟨k, hk⟩ := (hfin.image e).bddAbove
  refine ⟨k, funext fun u => ?_⟩
  have hle : e (f u) ≤ k := hk (Set.mem_image_of_mem e (Set.mem_range_self u))
  show p ^ k • f u = 0
  rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, he, smul_zero]

/-- Extension of a finite-image continuous translation cocycle to the larger
group with a literal restriction formula. The commutators lie in the closed
subgroup of U generated by its p²-th powers. -/
private theorem extend {p j b : ℕ} (hp : 0 < p) (hj : j ≤ b) (hi : U.index = p ^ j)
    (ho : IsOpen (U : Set V))
    (hprim : ∀ z : T, ∃ k : ℕ, p ^ k • z = 0)
    (hdiv : ∀ z : T, ∃ w, p ^ 2 • w = z)
    (hact : ∀ (g : V) (z : T), p ^ 2 • z = 0 → g • z = z)
    (hcomm : ∀ (g : V) (u : U), g * (u : V) * g⁻¹ * (u : V)⁻¹ ∈
      (Subgroup.closure (Set.range fun z : U => z ^ (p ^ 2))).topologicalClosure.map U.subtype)
    (f : U → T) (hf : ∀ u v, f (u * v) = f u + (u : V) • f v)
    (hc : Continuous f) (hfin : (Set.range f).Finite) :
    ∃ F : V → T, Continuous F ∧ (∀ g h, F (g * h) = F g + g • F h) ∧
      ∀ u : U, F u = p ^ (2 * b) • f u := by
  let _ := U.fintypeOfIndexNeZero (by rw [hi]; exact (pow_pos hp j).ne')
  have hcard : Fintype.card (V ⧸ U) = p ^ j := by
    rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hi
  obtain ⟨k, hk⟩ := common_exponent hprim f hfin
  have hpow (g : V) : g ^ (p ^ j) ∈ U := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' U _ = 1
    rw [map_pow, ← hcard]
    exact pow_card_eq_one
  have hcom (g : V) (u : U) : twist g u * u⁻¹ ∈
      (Subgroup.closure (Set.range fun z : U => z ^ (p ^ 2))).topologicalClosure := by
    obtain ⟨w, hw, he⟩ := hcomm g⁻¹ u
    have he' : w = twist g u * u⁻¹ := by
      apply Subtype.ext
      simpa [twist] using he
    exact he' ▸ hw
  have h (g : V) := many_steps (p := p) (fun t _ => fixed_small hdiv hact hcom t)
    k f hc hf hk j g (hpow g)
  obtain ⟨z, hz⟩ := cor_scale f hcard h
  refine ⟨fun g => p ^ (2 * (b - j)) • (p ^ j • cor f g - (g • z - z)), ?_, ?_, ?_⟩
  · have hs : Continuous (fun g : V => g • z - z) :=
      (continuous_id.smul continuous_const).sub continuous_const
    exact (((cor_cont ho hc).const_smul (p ^ j)).sub hs).const_smul (p ^ (2 * (b - j)))
  · intro g h
    dsimp only
    rw [cor_mul hf, mul_smul, smul_add, smul_comm g (p ^ (2 * (b - j))), smul_sub g,
      smul_comm g (p ^ j), smul_sub g, ← smul_add (p ^ (2 * (b - j)))]
    congr 1
    abel
  · intro u
    dsimp only
    rw [hz, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add,
      show 2 * (b - j) + j + j = 2 * b by omega]


end
end RemondHeightGap.Transfer

namespace RemondHeightGap

public theorem sec3_lemma_proved (p b j : ℕ) (hp : p.Prime) (hjb : j ≤ b)
    {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (U : Subgroup V) [U.Normal] (hUopen : IsOpen (U : Set V)) (hidx : U.index = p ^ j)
    (hcomm : ∀ g : V, ∀ u ∈ U, g * u * g⁻¹ * u⁻¹ ∈ (powSubgroup U (p ^ 2)).topologicalClosure)
    {T : Type*} [AddCommGroup T] [DistribMulAction V T]
    [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul V T]
    (htors : ∀ t : T, ∃ k : ℕ, p ^ k • t = 0)
    (hdiv : ∀ t : T, ∃ s : T, p ^ 2 • s = t)
    (htriv : ∀ (g : V) (t : T), p ^ 2 • t = 0 → g • t = t)
    (f : U → T) (hf : IsCocycleOn U f) (hfc : Continuous f) (hfin : (Set.range f).Finite) :
    ∃ fstar : V → T, IsCocycle fstar ∧ Continuous fstar ∧
      ∀ u : U, fstar u = p ^ (2 * b) • f u := by
  have hc (g : V) (u : U) : g * (u : V) * g⁻¹ * (u : V)⁻¹ ∈
      (Subgroup.closure (Set.range fun z : U => z ^ (p ^ 2))).topologicalClosure.map U.subtype := by
    let w : U := ⟨g * (u : V) * g⁻¹ * (u : V)⁻¹,
      U.mul_mem ((inferInstance : U.Normal).conj_mem _ u.property g) (U.inv_mem u.property)⟩
    let D := Subgroup.closure (Set.range fun z : U => z ^ (p ^ 2))
    have he : D.map U.subtype = powSubgroup U (p ^ 2) := by
      unfold D
      rw [MonoidHom.map_closure, ← Set.range_comp]
      rfl
    refine ⟨w, ?_, rfl⟩
    change w ∈ closure (D : Set U)
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change (w : V) ∈ closure ((D.map U.subtype : Subgroup V) : Set V)
    rw [he]
    exact hcomm g u u.property
  obtain ⟨F, hct, hmul, hres⟩ := Transfer.extend hp.pos hjb hidx hUopen htors hdiv htriv
    hc f hf hfc hfin
  exact ⟨F, hmul, hct, hres⟩

end RemondHeightGap
