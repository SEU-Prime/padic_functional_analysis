import PadicFunctionalAnalysis.AdicSeries
import PadicFunctionalAnalysis.AmiceEquiv
import PadicFunctionalAnalysis.ColmezTrans
import PadicFunctionalAnalysis.AdicSummable
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Tactic.Cases



variable  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

open Finset Filter Polynomial ValuativeRel
open scoped PowerSeries LaurentSeries

namespace AdicSeries

lemma dist_self (x : AdicSeries 𝒪[K]) :  ‖x - x‖ = 0 := by simp
lemma dist_neg (x : AdicSeries 𝒪[K]) :  ‖x‖ = ‖- x‖ := by
  simp
  have : norm_mk K (-x) = - norm_mk K x := by
    simp[norm_mk]
    ext n
    simp
  rw[this]
  exact Eq.symm (norm_neg (norm_mk K x))
lemma dist_comm (x y : AdicSeries 𝒪[K]) :  ‖x - y‖ = ‖y - x‖ := by
  simpa using dist_neg (x - y)
lemma dist_triangle (x y z : AdicSeries 𝒪[K]) :  ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  nth_rw 1 [AdicSeries.AdicSeries_norm_eq]
  refine (BoundedContinuousFunction.norm_le ?_).mpr fun t => ?_
  refine Left.add_nonneg (Metric.nonneg_of_mem_sphere rfl) (Metric.nonneg_of_mem_sphere rfl)
  simp only [AdicSeries.AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      AdicSeries.AdicSeries_norm_mk]
  have := norm_add_le ((x - y).coeff t) ((y - z).coeff t)
  nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
  nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
  simp only [sub_add_sub_cancel] at this
  refine Std.IsPreorder.le_trans _ _ _ this (add_le_add (AdicSeries_norm_le _ _ _) (AdicSeries_norm_le _ _ _))

noncomputable instance : NormedAddCommGroup (AdicSeries 𝒪[K]) where
  dist x y:= ‖x - y‖
  dist_self := dist_self
  dist_comm := dist_comm
  dist_triangle := dist_triangle
  edist x y := ‖x - y‖.toNNReal
  edist_dist _ _ := ENNReal.ofNNReal_toNNReal _
  toUniformSpace := .ofDist (fun x y => ‖x - y‖ ) dist_self dist_comm dist_triangle
  uniformity_dist := rfl
  toBornology := Bornology.ofDist (fun x y => ‖x - y‖ ) dist_comm dist_triangle
  cobounded_sets := rfl
  eq_of_dist_eq_zero {x y} xy := by
    calc
    _ = (x - y) + y := by simp
    _ = 0 + y :=by rw[(AdicSeries_norm_eq_zero _).mp xy]
    _ = _ := by simp
  dist_eq x y := by
    simpa [sub_eq_add_neg, add_comm] using AdicSeries.dist_comm x y



instance : IsUltrametricDist (AdicSeries 𝒪[K]) where
  dist_triangle_max x y z := by
    nth_rw 1 [dist_eq_norm, AdicSeries.AdicSeries_norm_eq]
    refine (BoundedContinuousFunction.norm_le ?_).mpr fun t => ?_
    simp only [le_sup_iff, dist_nonneg, or_self]
    simp only [AdicSeries.AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      AdicSeries.AdicSeries_norm_mk]
    have := IsUltrametricDist.norm_add_le_max ((x - y).coeff t) ((y - z).coeff t)
    nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
    nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
    simp only [sub_add_sub_cancel, le_sup_iff] at this
    simp only[le_sup_iff]
    rcases this with j1 |j2
    have : ‖x.coeff t - z.coeff t‖ ≤ ‖x - y‖ := by
      exact Std.IsPreorder.le_trans _ _ _ j1 (AdicSeries.AdicSeries_norm_le K t (x - y))
    exact Or.symm (Or.inr this)
    have : ‖x.coeff t - z.coeff t‖ ≤ ‖y - z‖ := by
      exact Std.IsPreorder.le_trans _ _ _ j2 (AdicSeries.AdicSeries_norm_le K t _)
    exact Or.inr this

instance : NonarchimedeanAddGroup (AdicSeries 𝒪[K]) := IsUltrametricDist.nonarchimedeanAddGroup


set_option backward.isDefEq.respectTransparency false
variable[CompleteSpace K]

lemma CauSeq_sub (f : CauSeq 𝒪[K] norm) (n : ℕ): ∑' (t : ℕ), (f.1 (t + 1) - f.1 t) - (∑ x ∈ Finset.range n, (f.1 (x + 1) - f.1 x))
  = ∑' (t : ℕ), (f.1 (t + 1 + n) - f.1 (t + n)) := by
  induction' n with n ih
  simp
  simp only[sum_range_succ, sub_add_eq_sub_sub, ih]
  nth_rw 1 [Summable.tsum_eq_zero_add]
  simp
  ring_nf
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, NormedAddCommGroup.tendsto_atTop]
  refine fun s hs => ?_
  obtain ⟨m, hm⟩ := f.2 s hs
  refine ⟨m , fun t hn => ?_⟩
  have : ‖(f (t + 1 + n) - f m) +  (- (f (t + n) - f m))‖ ≤ max ‖(f (t + 1 + n) - f m)‖ ‖(- (f (t + n) - f m))‖
    := IsUltrametricDist.norm_add_le_max _ _
  simp only [neg_sub, sub_add_sub_cancel, le_sup_iff] at this
  simp only [sub_zero, gt_iff_lt]
  rcases this with j1 | j2
  refine Std.lt_of_le_of_lt j1 (hm _ (Nat.le_add_right_of_le (Nat.le_add_right_of_le hn)))
  refine Std.lt_of_le_of_lt j2 ?_
  rw[← norm_neg]
  simpa using (hm _ (Nat.le_add_right_of_le hn))

lemma tsum_equiv_lim (f : CauSeq 𝒪[K] norm):  f ≈ CauSeq.const norm ((f.1 0) +  ∑' (i : ℕ) , (f.1 (i + 1) - f.1 i)):= by
  have := f.2
  simp only [IsCauSeq, gt_iff_lt, ge_iff_le] at this
  have : Summable (fun n : ℕ => (f.1 (n + 1) - f.1 n)) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop, NormedAddCommGroup.tendsto_atTop]
    refine fun s hs => ?_
    obtain ⟨m, hm⟩ := f.2 s hs
    refine ⟨m , fun n hn => ?_⟩
    have : ‖(f (n + 1) - f m) +  (- (f n - f m))‖ ≤ max ‖(f (n + 1) - f m)‖ ‖(- (f n - f m))‖
      := IsUltrametricDist.norm_add_le_max _ _
    simp only [neg_sub, sub_add_sub_cancel, le_sup_iff] at this
    simp only [sub_zero, gt_iff_lt]
    rcases this with j1 | j2
    refine Std.lt_of_le_of_lt j1 (hm _ (Nat.le_add_right_of_le hn))
    refine Std.lt_of_le_of_lt j2 ?_
    rw[← norm_neg]
    simpa using (hm _ hn)
  intro s hs
  obtain ⟨m, hm⟩ := f.2 (s/2) (half_pos hs)
  refine ⟨m , fun n hn => ?_⟩
  simp only [CauSeq.sub_apply, CauSeq.const_apply, sub_add_eq_sub_sub, ← (sum_range_sub f.1 n)]
  rw[← norm_neg]
  simp only [neg_sub]
  rw[CauSeq_sub]
  refine Std.lt_of_le_of_lt ?_ (div_two_lt_of_pos hs)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  have : ‖(f (i + 1 + n) - f m) +  (- (f (i + n) - f m))‖ ≤ max ‖(f (i + 1 + n) - f m)‖ ‖(- (f (i + n) - f m))‖
    := IsUltrametricDist.norm_add_le_max _ _
  simp only [neg_sub, sub_add_sub_cancel, le_sup_iff] at this
  rcases this with j1 | j2
  refine le_trans j1 (le_of_lt (hm _ (Nat.le_add_left_of_le hn)))
  refine le_trans j2 (le_of_lt ?_)
  rw[← norm_neg]
  simpa using (hm _ (Nat.le_add_left_of_le hn))


instance : CauSeq.IsComplete 𝒪[K] norm where
  isComplete {f} := ⟨ _ , tsum_equiv_lim f⟩


def Coeff_lim (c : CauSeq (AdicSeries 𝒪[K]) norm) (m : ℤ) :  CauSeq 𝒪[K] norm where
  val n := (c.1 n).coeff m
  property := by
    have := c.2
    refine fun ε hε => ?_
    obtain ⟨l1, hl1⟩:= c.2 ε hε
    refine ⟨l1, fun j hj => Std.lt_of_le_of_lt (by simpa using AdicSeries_norm_le K m (c j - c l1))
    (hl1 j hj)⟩

def CauSeq_const (c : AdicSeries 𝒪[K])  :  CauSeq (AdicSeries 𝒪[K]) norm  where
  val n := c
  property := fun ε hε => ⟨0 , fun j hj => by simpa using hε⟩


lemma Coeff_Zero_AtBot (c : CauSeq (AdicSeries 𝒪[K]) norm)
: Tendsto (fun n ↦ (Coeff_lim c n).lim) atBot (nhds 0) := by
  refine NormedAddCommGroup.tendsto_atBot.mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := c.2 (ε/2) (half_pos hε)
  obtain ⟨t, ht⟩ := NormedAddCommGroup.tendsto_atBot.mp (c.1 m).2 (ε/2) (half_pos hε)
  refine ⟨min m t , fun k hmt => ?_⟩
  simp at hmt
  simp only [sub_zero, CauSeq.lim_eq_of_equiv_const (tsum_equiv_lim (Coeff_lim c k)),
  Eq.symm (add_eq_of_eq_sub' (id (Eq.symm (CauSeq_sub (Coeff_lim c k) m)))),
  sum_range_sub]
  simp only[Coeff_lim]
  ring_nf
  refine Std.lt_of_le_of_lt ?_ (div_two_lt_of_pos hε)
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _)
    (sup_le_iff.mpr ⟨(by simpa using le_of_lt (ht _ (hmt.2))), ?_⟩)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  refine le_trans (by simpa only [← coeff_sub] using (AdicSeries_norm_le _ k (c (1 + i + m) - c (i + m)))) ?_
  have : ‖(c (1 + i + m) - c m) +  (- (c (i + m) - c m))‖ ≤
     max ‖(c (1 + i + m) - c m)‖ ‖(- (c (i + m) - c m))‖
    := IsUltrametricDist.norm_add_le_max _ _
  simp only [neg_sub, sub_add_sub_cancel, le_sup_iff] at this
  rcases this with j1 | j2
  refine le_trans j1 (le_of_lt (hm _ (Nat.le_add_left_of_le (by simp))))
  refine le_trans j2 (le_of_lt ?_)
  rw[← norm_neg]
  simpa using (hm _ (Nat.le_add_left_of_le (by simp)))

noncomputable def AdicLim (c : CauSeq (AdicSeries 𝒪[K]) norm) :  AdicSeries 𝒪[K] where
  coeff n := (Coeff_lim c n).lim
  Zero_AtBot' := Coeff_Zero_AtBot _

lemma AdicLim_coeff (c : CauSeq (AdicSeries 𝒪[K]) norm) {n} : (AdicLim c).coeff n =
(Coeff_lim c n).lim := rfl

lemma Tendsto_lim (f : CauSeq (AdicSeries 𝒪[K]) norm) :
    Tendsto f.1 atTop (nhds (AdicLim f)) := by
  refine NormedAddCommGroup.tendsto_atTop.mpr fun s hs => ?_
  obtain ⟨m, hm⟩ := f.2 (s/2) (half_pos hs)
  use m
  intro n hn
  rw[← norm_neg]
  simp only [neg_sub]
  refine Std.lt_of_le_of_lt ?_ (div_two_lt_of_pos hs)
  simp only [AdicSeries_norm_eq]
  refine (BoundedContinuousFunction.norm_le (Std.le_of_lt (half_pos hs))).mpr fun t => ?_
  simp only [AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    AdicSeries_norm_mk, AdicLim_coeff]
  have : (Coeff_lim f t).lim - (f.1 n).coeff t = ∑' j , (f.1 (n + j + 1) - f.1 (n + j)).coeff t:= by
    simp only[CauSeq.lim_eq_of_equiv_const (tsum_equiv_lim (Coeff_lim f t)),
    Eq.symm (add_eq_of_eq_sub' (id (Eq.symm (CauSeq_sub (Coeff_lim f t) n)))),
    sum_range_sub]
    simp only[Coeff_lim, coeff_sub]
    ring_nf
    refine tsum_congr fun b => by ring_nf
  rw[this]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  refine le_trans (AdicSeries_norm_le _ _ _) ?_
  have : ‖(f (n + i + 1) - f m) +  (- (f (n + i) - f m))‖ ≤
     max ‖(f (n + i + 1) - f m)‖ ‖(- (f (n + i) - f m))‖
    := IsUltrametricDist.norm_add_le_max _ _
  simp only [neg_sub, sub_add_sub_cancel, le_sup_iff] at this
  rcases this with j1 | j2
  refine le_trans j1 (le_of_lt (hm _ (Nat.le_add_right_of_le (Nat.le_add_right_of_le hn))))
  refine le_trans j2 (le_of_lt ?_)
  rw[← norm_neg]
  simpa using (hm _ (Nat.le_add_right_of_le hn))

--NormedAddCommGroup.tendsto_atTop.mpr fun s hs =>
instance : CompleteSpace (AdicSeries 𝒪[K])  := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  refine ⟨AdicLim ⟨u, Metric.cauchySeq_iff'.mp hu⟩,
   Tendsto_lim ⟨u, Metric.cauchySeq_iff'.mp hu⟩⟩


omit [CompleteSpace K]
theorem continuous_coeff (d : ℤ) : Continuous (coeff.addMonoidHom (K := 𝒪[K]) d) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff.mpr fun s hs =>
   ⟨s ,⟨hs, fun {x} ht => ?_⟩⟩
  simp only [coeff.addMonoidHom_apply, dist_eq_norm, ← coeff_sub]
  refine  Std.lt_of_le_of_lt (AdicSeries_norm_le _ _ _) (by simpa[dist_eq_norm] using ht)



theorem coeff_Summable_tsum {ι : Type*} [AddCommMonoid ι] [TopologicalSpace ι] [T2Space ι]
{f : ι → AdicSeries 𝒪[K]} (hf : Summable f) (n)  :
 (∑' i , f i).coeff n =  ∑' i , (f i).coeff n := by
  simpa[coeff.addMonoidHom] using (Summable.map_tsum hf (coeff.addMonoidHom
  (K := 𝒪[K]) n) (continuous_coeff _))


variable [CompleteSpace K]

instance : IsTopologicalSemiring (AdicSeries 𝒪[K]) where
    continuous_mul := by
      -- Submultiplicative norm bound for `AdicSeries`.
      have hmul : ∀ a b : AdicSeries 𝒪[K], ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
        exact fun a b ↦ norm_mul_le K a b
      refine continuous_iff_continuousAt.2 ?_
      intro x
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have hbound :
          ∀ e : AdicSeries 𝒪[K] × AdicSeries 𝒪[K],
            ‖e.1 * e.2 - x.1 * x.2‖ ≤ ‖e.1‖ * ‖e.2 - x.2‖ + ‖e.1 - x.1‖ * ‖x.2‖ := by
        intro e
        calc
          ‖e.1 * e.2 - x.1 * x.2‖ = ‖e.1 * (e.2 - x.2) + (e.1 - x.1) * x.2‖ := by
            ring_nf
          _ ≤ ‖e.1‖ * ‖e.2 - x.2‖ + ‖e.1 - x.1‖ * ‖x.2‖ := by
            exact norm_add_le_of_le (norm_mul_le K _ _) (norm_mul_le K _ _)
      refine squeeze_zero (fun e => norm_nonneg _) hbound ?_
      convert
        ((continuous_fst.tendsto x).norm.mul
              ((continuous_snd.tendsto x).sub tendsto_const_nhds).norm).add
          (((continuous_fst.tendsto x).sub tendsto_const_nhds).norm.mul tendsto_const_nhds)
      simp
    toContinuousAdd :=
      instNonarchimedeanAddGroupSubtypeMemSubringIntegerValueGroupWithZeroValuation.toContinuousAdd

instance : T2Space (AdicSeries 𝒪[K]) := by
  infer_instance

end AdicSeries
