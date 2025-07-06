/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu  Jiang
-/
import PadicFunctionalAnalysis.AdicSeries
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Binomial

open Finset Function Filter Metric KaehlerDifferential
open scoped fwdDiff ZeroAtInfty Topology  LaurentSeries PowerSeries
noncomputable section

set_option maxHeartbeats 0


/-section AdicComplete
lemma Adicseries_equiv(m:ℕ)(s :ℤ)(f g :(AdicSeries ℤ_[p]))
   (hs:f ≡ g [SMOD  ((Ideal.span {(p:(AdicSeries ℤ_[p]))}) ^ m • ⊤ : Submodule (AdicSeries ℤ_[p]) (AdicSeries ℤ_[p]))]):
f.coeff s - g.coeff s ∈ Ideal.span {↑p} ^ m:=by
    simp only [SModEq.sub_mem,zero_sub, neg_mem_iff,
     maximalIdeal_eq_span_p,Ideal.span_singleton_pow]
    simp only [SModEq.sub_mem,zero_sub, neg_mem_iff ,
     maximalIdeal_eq_span_p,Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]
      at hs
    rw[← Submodule.singleton_set_smul,Submodule.mem_singleton_set_smul ] at hs
    choose u se1 se2 using hs
    rw[←(AdicSeries.coeff_sub (x:=f) (y:=g)),Ideal.mem_span_singleton']
    rw[se2]
    have:(p^ m:(AdicSeries ℤ_[p]))  • u =
      (p)^m•  u:=by
       simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
    rw[this]
    use u.coeff s
    simp only [nsmul_eq_mul]
    have: ((p^m:ℕ):(AdicSeries ℤ_[p]))=AdicSeries.single 0 ((p^m:ℕ): ℤ_[p]) :=by
      simp only [Nat.cast_pow, AdicSeries.Algbra_map_equiv, map_pow, map_natCast]
    rw[this,AdicSeries.coeff_single_zero_mul,Nat.cast_pow]
    ring

lemma Adicseries_equiv'(m:ℕ)(f g :(AdicSeries ℤ_[p]))
   (res :∀ s:ℤ ,f.coeff s - g.coeff s∈ Ideal.span {↑p} ^ m):
f ≡ g [SMOD  ((Ideal.span {(p:(AdicSeries ℤ_[p]))}) ^ m • ⊤ : Submodule (AdicSeries ℤ_[p]) (AdicSeries ℤ_[p]))]:=by
    simp only [SModEq.sub_mem,zero_sub, neg_mem_iff,
     maximalIdeal_eq_span_p,Ideal.span_singleton_pow]
    simp only [SModEq.sub_mem,zero_sub, neg_mem_iff ,
     maximalIdeal_eq_span_p,Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]
      at res
    have(s:ℤ):∃ r ,  f.coeff s - g.coeff s= (p:ℤ_[p])^m • r :=by
       have:=res s
       rw[←Ideal.mul_top  (Ideal.span {(p:ℤ_[p]) ^ m}),← smul_eq_mul ,
       Submodule.ideal_span_singleton_smul,← Submodule.singleton_set_smul,
       Submodule.mem_singleton_set_smul ] at this
       choose r er1 er2 using this
       use r
    choose ds1 ds2 using this
    rw[Submodule.ideal_span_singleton_smul,← Submodule.singleton_set_smul,
       Submodule.mem_singleton_set_smul ]
    use (⟨ds1,?_⟩ :(AdicSeries ℤ_[p]))
    constructor
    · simp only [Submodule.mem_top]
    · ext n
      have: (p^m:(AdicSeries ℤ_[p]))=AdicSeries.single 0 ((p^m:ℕ): ℤ_[p]) :=by
        simp only [AdicSeries.Algbra_map_equiv, map_pow, map_natCast,← Nat.cast_pow]
      simp only [AdicSeries.coeff_sub', Pi.sub_apply, smul_eq_mul]
      rw[this,AdicSeries.coeff_single_zero_mul,Nat.cast_pow,ds2 n,smul_eq_mul]
      rw[NormedAddCommGroup.tendsto_atBot]
      intro s hs
      choose w1 hw1 using (by simpa[NormedAddCommGroup.tendsto_atBot] using f.2)
      choose w2 hw2 using (by simpa[NormedAddCommGroup.tendsto_atBot] using g.2)
      have d1: (s/p^m)>0 :=by
       simp only [gt_iff_lt]
       refine div_pos hs (pow_pos ?_ m)
       simp only [Nat.cast_pos]
       exact Nat.pos_of_neZero p
      use min (w1 _ d1) (w2 _ d1)
      intro q sp
      simp only [sub_zero]
      by_contra hg
      simp only [not_lt] at hg
      have o1:‖f.coeff q-g.coeff q‖ ≥ (s/p^m) :=by
        simp only [ds2,smul_eq_mul, norm_mul, norm_pow, norm_p, inv_pow, ge_iff_le]
        refine (le_inv_mul_iff₀' ( (div_pos_iff_of_pos_left hs).mp d1)).mpr (by
         simpa[mul_div_cancel₀ s  (Ne.symm (NeZero.ne' (_)))] using hg)
      have o2:¬ ‖f.coeff q-g.coeff q‖ ≥ (s/p^m) :=by
       simp only [ge_iff_le, not_le,Lean.Grind.CommRing.sub_eq_add_neg]
       refine lt_of_le_of_lt (nonarchimedean _ _) ?_
       simp only [norm_neg, sup_lt_iff]
       constructor
       · refine hw1 (s/p^m) d1 q (Preorder.le_trans _ _ _ sp (Int.min_le_left _ _))
       · refine hw2 (s/p^m) d1 q (Preorder.le_trans _ _ _ sp (Int.min_le_right _ _))
      exact o2 o1






lemma CauchyL (b:ℝ)(a:CauSeq ℤ_[p] norm)(hs:∃ m ,∀ n≥ m , ‖a.val n‖≤ b):‖a.lim‖≤b:=by
   by_contra sr
   simp at sr
   obtain ⟨m,hm⟩:=hs
   obtain ⟨i,sh⟩:=CauSeq.equiv_def₃ (CauSeq.equiv_lim a) (sub_pos.mpr sr)
   have:=sh  (max m i) ( Nat.le_max_right m i) (max m i) (Nat.le_refl (max m i))
   simp at this
   have:¬ ‖(a.val (max m i))-a.lim‖ < ‖a.lim‖ - b :=by
       simp
       have: ‖a.lim‖≤ ‖(a.val (max m i))-a.lim‖+‖(a.val (max m i))‖:=by
        rw[Eq.symm (norm_neg a.lim),Eq.symm (norm_neg (a.val (max m i)))]
        have:-a.lim=(a.val (max m i))-a.lim +(- (a.val (max m i))) :=by ring_nf
        rw[this]
        exact norm_add_le (a.val (max m i) - a.lim) (-a.val (max m i))
       exact le_add_of_le_add_left this (hm (max m i)  ( Nat.le_max_left m i))
   (expose_names; exact this this_1)


instance : IsAdicComplete (Ideal.span {(p:(AdicSeries ℤ_[p]))}) (AdicSeries ℤ_[p]) where
  prec' x hx := by
    have{m n s}(hn :m≤ n):‖(x m).coeff s - (x n).coeff s‖ ≤ ↑p ^ (-m:ℤ) :=by
       simp only [ ←Ideal.span_singleton_pow, norm_le_pow_iff_mem_span_pow]
       exact Adicseries_equiv (p:=p) m s _ _ (hx hn)
    let x' (s:ℤ): CauSeq ℤ_[p] norm := ⟨fun n => (x n).coeff s, ?_⟩; swap
    · intro ε hε
      obtain ⟨m, hm⟩ := exists_pow_neg_lt p hε
      refine ⟨m, fun n hn => lt_of_le_of_lt ?_ hm⟩
      rw [← neg_sub, norm_neg]
      simp only
      simp only[← Ideal.span_singleton_pow, norm_le_pow_iff_mem_span_pow]
      exact Adicseries_equiv _ _ _ _ (hx hn)
    have l1 {n t}: ‖(x n).coeff t - (x' t).lim‖ ≤ ↑p ^ (-n:ℤ) :=by
      have: (x n).coeff t- (x' t).lim=CauSeq.lim (CauSeq.const norm ((x n).coeff t)
        -(x' t)) :=by
        nth_rw  2 [← Mathlib.Tactic.RingNF.add_neg]
        rw[← CauSeq.lim_add,CauSeq.lim_neg,CauSeq.lim_const ]
        ring
      rw[this]
      refine CauchyL _ _ ?_
      use n
      intro n_1 s1
      unfold x'
      simp only [CauSeq.sub_apply, CauSeq.const_apply, ← Ideal.span_singleton_pow, norm_le_pow_iff_mem_span_pow]
      exact Adicseries_equiv _ _ _ _ (hx s1)
    use ⟨fun s =>  (x' s).lim,?_⟩
    intro n
    refine Adicseries_equiv' _ _ _ ?_
    intro t
    simp only[Ideal.span_singleton_pow, ← norm_le_pow_iff_mem_span_pow]
    exact l1
    rw[NormedAddCommGroup.tendsto_atBot]
    intro s hs
    simp only [sub_zero]
    by_contra hse
    simp only [ge_iff_le, not_exists, not_forall, Classical.not_imp, not_lt] at hse
    choose z b qw  using hse
    obtain ⟨m, hm⟩ := exists_pow_neg_lt p hs
    have: s-(p:ℝ)^(-m:ℤ ) >0 :=by exact sub_pos.mpr hm
    choose hle hle2 using (by simpa[NormedAddCommGroup.tendsto_atBot] using (x m).2)
    have:¬ ‖(x' (z (hle _ (sub_pos.mpr hm)))).lim‖ ≥ s :=by
     simp only [ge_iff_le, not_le]
     have c1:=hle2 _ (sub_pos.mpr hm) (z (hle _ (sub_pos.mpr hm))) (b _)
     have c2:=l1 (n:=m) (t:=z (hle _ (sub_pos.mpr hm)))
     have:(x' (z (hle _ (sub_pos.mpr hm)))).lim= (x m).coeff (z (hle _ (sub_pos.mpr hm))) +
       -((x m).coeff (z (hle _ (sub_pos.mpr hm)))-(x' (z (hle _ (sub_pos.mpr hm)))).lim)
       :=by ring
     rw[this]
     refine lt_of_le_of_lt (norm_add_le _ _) ?_
     simp only [norm_neg]
     exact(by simpa only [zpow_neg, zpow_natCast, sub_add_cancel] using add_lt_add_of_lt_of_le c1 c2)
    exact this (qw _)


  haus' x sx:=by
    ext n
    simp only [AdicSeries.coeff_zero]
    have (m:ℕ):=Adicseries_equiv m n _ _ (sx m)
    simp only [AdicSeries.coeff_zero, sub_zero, Ideal.span_singleton_pow,
      ←norm_le_pow_iff_mem_span_pow] at this
    refine norm_eq_zero.mp ?_
    by_contra sa
    rcases (Or.symm (LE.le.gt_or_eq (norm_nonneg (x.coeff n)))) with l1|l2
    exact sa l1
    obtain ⟨m, hm⟩ := exists_pow_neg_lt p l2
    have:¬ ↑p ^ (-m:ℤ) < ‖x.coeff n‖ :=by
      simp only [not_lt]
      exact this _
    exact this hm



end AdicComplete
end PadicInt
-/

namespace AdicSeries
section hasseDeriv
variable{p:ℕ }[hp : Fact p.Prime]{E : Type*} [NormedCommRing E] [Module ℤ_[p] E][SMulCommClass ℤ_[p] E E]
[IsBoundedSMul ℤ_[p] E]

lemma TendstoZero (f: (AdicSeries E)): Tendsto  (fun (n :ℕ) ↦ f.coeff (-(n + 1) :ℤ))  (atTop) (nhds 0):=by
  rw[NormedAddCommGroup.tendsto_atTop]
  choose usi sue using (by simpa[NormedAddCommGroup.tendsto_atBot] using f.2)
  intro j sj
  use (usi j sj).natAbs
  intro  k sl
  simp only [sub_zero]
  have:(-(k + 1) :ℤ) ≤ usi j sj :=by
    simp only [neg_add_rev, Int.reduceNeg, add_neg_le_iff_le_add]
    refine le_trans'  (add_le_add_left (Int.ofNat_le.mpr sl) (usi j sj))
      (le_trans'  (by simpa[Int.reduceNeg, Int.natCast_natAbs] using (add_abs_nonneg (usi j sj)))
     (Int.neg_ofNat_le_ofNat 1 0))
  exact (sue j sj (-(k + 1) :ℤ) this)


/-- The Hasse derivative of Laurent series, as a linear map. -/
def hasseDeriv(p:ℕ )[hp : Fact p.Prime]{E : Type*} [NormedCommRing E] [Module ℤ_[p] E][NormMulClass E]
[IsBoundedSMul ℤ_[p] E][SMulCommClass ℤ_[p] E E][IsScalarTower ℤ ℤ_[p] E][NormOneClass E]
 (k : ℕ):  (AdicSeries E) →ₗ[E] (AdicSeries E) where
  toFun f := {
    coeff n := (Ring.choose (n + k) k) • f.coeff (n + k)
    Zero_AtBot' :=by
      rw[NormedAddCommGroup.tendsto_atBot]
      intro s hs
      choose sh hs1 using (by simpa[NormedAddCommGroup.tendsto_atBot] using f.2)
      use ((sh s hs)-k)
      intro w sw
      simp only [zsmul_eq_mul, sub_zero, norm_mul]
      have: ‖((Ring.choose (w + k) k :ℤ ) :E)‖≤ 1  :=by
        have :((Ring.choose (w + k) k :ℤ ) :E) =((Ring.choose (w + k) k :ℤ ):ℤ_[p])•1:=by
          rw[←zsmul_one,←zsmul_one,smul_assoc]
          simp only [zsmul_eq_mul, mul_one, one_smul]
        rw[this]
        have:‖((Ring.choose (w + k) k :ℤ ):ℤ_[p])•(1:E)‖≤ ‖((Ring.choose (w + k) k :ℤ ):ℤ_[p])‖  :=by

          simpa [smul_zero ,NormedAddGroup.dist_eq,sub_zero,norm_one,mul_one]
           using (dist_smul_pair ((Ring.choose (w + k) k :ℤ ):ℤ_[p]) (1:E) 0)
        refine le_trans'  (PadicInt.norm_le_one (p:=p) _) this

      refine  (by simpa[one_mul] using (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (this)
        (hs1 s hs _ (Int.add_le_of_le_sub_right sw)) (norm_nonneg _) (Real.zero_lt_one)))
    map_bounded' :=by
      use ‖f‖+‖f‖
      intro x y
      simp only  [NormedAddGroup.dist_eq,sub_eq_add_neg]
      refine le_trans' ?_ (norm_add_le _ _ )
      have(x:ℤ): ‖Ring.choose (x + k) k • f.coeff (x + k)‖ ≤ ‖f‖ :=by
        have :((Ring.choose (x + k) k :ℤ )• f.coeff (x + k)) =((Ring.choose (x + k) k :ℤ ):ℤ_[p])• f.coeff (x + k):=by
          rw[←zsmul_one,smul_assoc]
          simp only [zsmul_eq_mul, one_smul]
        rw[this]
        have:= (dist_smul_pair ((Ring.choose (x + k) k :ℤ ):ℤ_[p]) (f.coeff (x + k)) 0)
        simp only [smul_zero, NormedAddGroup.dist_eq, sub_zero] at this
        refine le_trans'  ?_ this
        rw[←one_mul ‖f‖]
        refine mul_le_mul_of_nonneg (PadicInt.norm_le_one (p:=p) _) (AdicSeries_norm_le _ _)
         (norm_nonneg _) (nonneg_of_mem_sphere rfl)
      simpa only [norm_neg,zsmul_eq_mul, norm_mul, AdicSeries_norm_eq, ge_iff_le]
       using (add_le_add (this x) (this y))

  }
  map_add' f g := by ext n ; simp only [AdicSeries.coeff_add, smul_add, zsmul_eq_mul]
  map_smul' r f :=by
    ext n
    simp only [AdicSeries.coeff_smul, zsmul_eq_mul, RingHom.id_apply]
    refine mul_smul_comm _ _ _

variable[NormOneClass E][NormMulClass E]

@[simp]
theorem hasseDeriv_coeff (k : ℕ) (f : AdicSeries E) (n : ℤ) :
    (hasseDeriv p k f).coeff n = Ring.choose (n + k) k • f.coeff (n + k) :=
  rfl

@[simp]
theorem hasseDeriv_zero : hasseDeriv p 0 = LinearMap.id (M := AdicSeries E) := by
  ext f n
  simp

theorem hasseDeriv_single_add (k : ℕ) (n : ℤ) (x : E) :
    hasseDeriv p k (single (n + k) x) = single n ((Ring.choose (n + k) k) • x) := by
  ext m
  dsimp only [hasseDeriv_coeff]
  by_cases h : m = n
  · simp [h]
  · simp [h, show m + k ≠ n + k by omega]

@[simp]
theorem hasseDeriv_single (k : ℕ) (n : ℤ) (x : E) :
    hasseDeriv p k (single n x) = single (n - k) ((Ring.choose n k) • x) := by
  rw [← Int.sub_add_cancel n k, hasseDeriv_single_add, Int.sub_add_cancel n k]

theorem hasseDeriv_comp_coeff (k l : ℕ) (f : AdicSeries E) (n : ℤ) :
    (hasseDeriv p k (hasseDeriv p l f)).coeff n =
      ((Nat.choose (k + l) k) • hasseDeriv p (k + l) f).coeff n := by
  rw [coeff_nsmul]
  simp only [hasseDeriv_coeff, Pi.smul_apply, Nat.cast_add]
  rw [smul_smul, mul_comm, ← Ring.choose_add_smul_choose (n + k), add_assoc, Nat.choose_symm_add,
    smul_assoc]

@[simp]
theorem hasseDeriv_comp (k l : ℕ) (f : AdicSeries E) :
    hasseDeriv p k (hasseDeriv p l f) = (k + l).choose k • hasseDeriv p (k + l) f := by
  ext n
  simp [hasseDeriv_comp_coeff k l f n]

/-- The derivative of a Laurent series. -/
def derivative (p:ℕ )[hp : Fact p.Prime]{E : Type*} [NormedCommRing E] [Module ℤ_[p] E][NormMulClass E]
[IsBoundedSMul ℤ_[p] E][SMulCommClass ℤ_[p] E E][  NormOneClass E]:
    AdicSeries E →ₗ[E] AdicSeries E :=
  hasseDeriv p 1

@[simp]
theorem derivative_apply (f : AdicSeries E) : derivative p f = hasseDeriv p 1 f := by
  exact rfl

theorem derivative_iterate (k : ℕ) (f : AdicSeries E) :
    (derivative p)^[k] f = k.factorial • (hasseDeriv p k f) := by
  ext n
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, Function.comp_apply, ih, derivative_apply, hasseDeriv_comp,
      Nat.choose_symm_add, Nat.choose_one_right, Nat.factorial, mul_nsmul]



theorem derivative_iterate_coeff (k : ℕ) (f : AdicSeries E) (n : ℤ) :
    ((derivative p)^[k] f).coeff n = (descPochhammer ℤ k).smeval (n + k) • f.coeff (n + k) := by
  rw [derivative_iterate, coeff_nsmul, Pi.smul_apply, hasseDeriv_coeff,
    Ring.descPochhammer_eq_factorial_smul_choose, smul_assoc]

end  hasseDeriv



section derivative
variable{p:ℕ }[hp : Fact p.Prime]{E : Type*}[NormedCommRing E][NormMulClass E][Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E]  [NormOneClass E]


theorem derivative_map_single_eq_one :derivative p (single 1 (1:E))=1:=by
  ext n
  simp only [derivative_apply, hasseDeriv_single, Nat.cast_one, sub_self, Ring.choose_one_right',
    pow_one, one_smul, single_zero_one, coeff_one]


variable[IsUltrametricDist E][CompleteSpace E]
theorem derivative_mul {f g : AdicSeries E} :
    derivative p (f * g) = f • (derivative p g) + g • (derivative p f)  :=by
    simp only [smul_eq_mul,mul_comm f _]
    have l1:∀ (g : AdicSeries E), Tendsto (fun n ↦ n*( g.coeff n)) atBot (nhds 0) :=by
     intro g
     rw[NormedAddCommGroup.tendsto_atBot ]
     have:=by simpa[NormedAddCommGroup.tendsto_atBot ] using g.2
     intro e se
     choose N hn using (this e se)
     use N
     intro m hm
     simp only [sub_zero, norm_mul]
     rw[← one_mul e]
     refine mul_lt_mul_of_nonneg_of_pos' (?_)
      (hn m hm) ( norm_nonneg _ ) (Real.zero_lt_one)
     have l:=(dist_smul_pair (m:ℤ_[p]) (1:E) 0)
     simp only [smul_zero, dist_zero_right, norm_one, mul_one,←zsmul_one,smul_assoc] at l
     rw [one_smul, zsmul_eq_mul, mul_one] at l
     refine le_trans'  (PadicInt.norm_le_one _ ) l
    ext n
    simp only [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right', pow_one,
      coeff_mul, coeff_add]
    have:  ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
   (a.1.1 + 1) • g.coeff (a.1.1+1) * f.coeff a.1.2
    = ∑' (a : (Set.addAntidiagonal ⊤ ⊤ (n+1))), a.1.1•
    g.coeff a.1.1 * f.coeff a.1.2 :=by
     refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
     refine Set.BijOn.equiv (fun x => (⟨(x.1.1+1, x.1.2),by
      simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
      calc
       _=(x.1.1+x.1.2)+1:=by ring
       _= _ :=by rw[x.2.2.2]
       ⟩
      :(Set.univ.addAntidiagonal Set.univ (n+1)) )) ?_
     constructor
     · intro s hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq] at hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq]
       exact hs
     · constructor
       · intro s hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         intro x hx hxy
         simp at hxy
         refine Set.AddAntidiagonal.eq_of_snd_eq_snd hxy.2

       · intro s hs
         simp only [zsmul_eq_mul, Function.support_mul, Set.mem_inter_iff, Function.mem_support,
           ne_eq] at hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_image,
           Set.mem_inter_iff, Function.mem_support, ne_eq, Subtype.exists, Prod.exists]
         use (s.1.1-1)
         use s.1.2
         have :((s.1.1-1),s.1.2) ∈ (Set.addAntidiagonal ⊤ ⊤ n) :=by
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
          calc
           _=(s.1.1+s.1.2)-1:=by ring_nf
           _=_:=by
            rw[s.2.2.2]
            simp
         use this
         simp at this
         constructor
         · constructor
           · constructor
             · simp
               have:=hs.1.1
               simp at this
               exact this
             simp only [ sub_add_cancel]
             exact hs.1.2
           exact hs.2
         simp
     simp only [
       zsmul_eq_mul, Int.cast_add, Int.cast_one]
     unfold Set.BijOn.equiv
     simp only [Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, Int.cast_add, Int.cast_one]
    rw[this]
    have:  ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
    g.coeff a.1.1 * (a.1.2 + 1) •f.coeff (a.1.2+1)
    = ∑' (a : (Set.addAntidiagonal ⊤ ⊤ (n+1))), a.1.2•
    g.coeff a.1.1 * f.coeff a.1.2 :=by
     refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
     refine Set.BijOn.equiv (fun x => (⟨(x.1.1, x.1.2+1),by
      simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
      calc
       _=(x.1.1+x.1.2)+1:=by ring
       _= _ :=by rw[x.2.2.2]
       ⟩
      :(Set.univ.addAntidiagonal Set.univ (n+1)) )) ?_
     constructor
     · intro s hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq] at hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq]
       exact and_right_comm.mp (id (And.symm hs))
     · constructor
       · intro s hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         intro x hx hxy
         simp at hxy
         refine Set.AddAntidiagonal.eq_of_snd_eq_snd hxy.2

       · intro s hs
         simp only [zsmul_eq_mul, Function.support_mul, Set.mem_inter_iff, Function.mem_support,
           ne_eq] at hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_image,
           Set.mem_inter_iff, Function.mem_support, ne_eq, Subtype.exists, Prod.exists]
         use (s.1.1)
         use (s.1.2-1)
         have :((s.1.1),(s.1.2-1)) ∈ (Set.addAntidiagonal ⊤ ⊤ n) :=by
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
          calc
           _=(s.1.1+s.1.2)-1:=by ring_nf
           _=_:=by
            rw[s.2.2.2]
            simp
         use this
         simp at this
         constructor
         · constructor
           · exact hs.1.2
           constructor
           · simp only [Set.top_eq_univ, Int.cast_sub, Int.cast_one, sub_add_cancel]
             have:= hs.1.1
             simp at this
             exact this
           · simp only [sub_add_cancel]
             exact hs.2
         simp only [Set.top_eq_univ, sub_add_cancel, Prod.mk.eta, Subtype.coe_eta]
     simp only [
       zsmul_eq_mul, Int.cast_add, Int.cast_one]
     unfold Set.BijOn.equiv
     simp only [Set.top_eq_univ, Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply,
       Int.cast_add, Int.cast_one]
     ring
    rw[this]
    rw[← Summable.tsum_add,zsmul_eq_mul,← Summable.tsum_mul_left]
    refine tsum_congr  ?_
    intro b
    have:= b.2.2.2
    simp only[← b.2.2.2, ← zsmul_eq_mul,add_zsmul,← smul_mul_assoc]
    ring
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _ (g.2) (f.2)
    exact (this)
    simp only[zsmul_eq_mul]
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _ (l1 g) (f.2)
    exact this
    have(a b c :E) : a *b* c= b* (a* c) :=by ring
    simp only[zsmul_eq_mul,this]
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _ (g.2) (l1 f)
    exact this




noncomputable def derivative' (p)[hp : Fact p.Prime]{E : Type*}[NormedCommRing E][IsUltrametricDist E]
[CompleteSpace E][NormMulClass E][Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E]
 : Derivation E (AdicSeries E) (AdicSeries E) where
   toFun :=derivative p
   map_add' _ _ :=by simp only [derivative_apply, map_add]
   map_smul' x y :=by simp only [map_smul, derivative_apply, RingHom.id_apply]
   map_one_eq_zero' :=by
     ext n
     simp only [LinearMap.coe_mk, AddHom.coe_mk, derivative_apply, hasseDeriv_coeff, Nat.cast_one,
       Ring.choose_one_right', pow_one, coeff_one, smul_ite, zsmul_eq_mul, Int.cast_add,
       Int.cast_one, mul_one, smul_zero, coeff_zero, ite_eq_right_iff]
     intro s
     have: n=-1 :=by exact (Int.add_left_inj 1).mp s
     rw[this]
     simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_add_cancel]
   leibniz' _ _:=by
     simp only [LinearMap.coe_mk, AddHom.coe_mk,derivative_mul]



theorem derivative_map_one_eq_zero':derivative' p (1:(AdicSeries E))=0 :=by
exact Derivation.map_one_eq_zero (derivative' p)


theorem derivative_unfold {f :(AdicSeries E)}:derivative' p f=derivative p f :=rfl


theorem KaehlerDifferential_AS_D_apply {P : (AdicSeries E)} :
(D E _ P) =(derivative' p P) • (D E _ (single 1 1)) :=by
  sorry

noncomputable def KaehlerDifferential_equiv :  Ω[(AdicSeries E) ⁄E]
≃ₗ[(AdicSeries E)] (AdicSeries E)  where
   __ := (derivative' p).liftKaehlerDifferential
   invFun :=(Algebra.lsmul E E _).toLinearMap.flip (D E (AdicSeries E) (single 1 1))
   left_inv :=by
    intro x
    obtain ⟨x, rfl⟩ := linearCombination_surjective _ _ x
    induction' x using Finsupp.induction_linear with x y hx hy x y
    · simp only [map_zero, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.flip_apply,
      AlgHom.toLinearMap_apply, LinearMap.zero_apply]
    · simp only [map_add, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply, Algebra.lsmul_coe] at *; simp only [*]
    ·  rw[KaehlerDifferential_AS_D_apply (p:=p)]
       simp only [Finsupp.linearCombination_single, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
         map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, LinearMap.flip_apply,
         AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply, Algebra.lsmul_coe,derivative_unfold]
       rw[derivative_map_single_eq_one,KaehlerDifferential_AS_D_apply (p:=p) ,KaehlerDifferential_AS_D_apply  (p:=p) (P:=x),
        derivative_unfold,derivative_unfold,derivative_map_single_eq_one]
       simp only [derivative_apply, one_smul]
   right_inv :=by
    intro x
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_coe,
      AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    rw[derivative_unfold,derivative_map_single_eq_one]
    simp only [mul_one]


noncomputable def Residue :
Ω[(AdicSeries E) ⁄E] →ₗ[E] E where
  toFun a :=(KaehlerDifferential_equiv (p:=p) a).coeff (-1)
  map_add' a b:=by
   simp only [map_add, Int.reduceNeg, coeff_add]

  map_smul' r a:=by
    unfold KaehlerDifferential_equiv
    simp only [LinearEquiv.coe_mk, LinearMap.map_smul_of_tower, Int.reduceNeg, coeff_smul,
      smul_eq_mul, RingHom.id_apply]


lemma equiv_to_derivative :
 (KaehlerDifferential_equiv (p:=p) ).compDer (D E (AdicSeries E)) = derivative' p :=by
  unfold   KaehlerDifferential_equiv
  simp
  exact Derivation.liftKaehlerDifferential_comp _


/-

variable
{p:ℕ}[hp: Fact p.Prime][Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E]

instance :SMul E⟦X⟧ (Ω[AdicSeries E⁄E]) where
  smul a b := (algebraMap _ (AdicSeries E) (a :E⸨X⸩)) •b

instance :SMul R⟦X⟧ (Ω[AdicSeries E⁄E]) where
  smul a b := (algebraMap _ (AdicSeries E) (algebraMap _ _ a :E⸨X⸩)) •b

instance :SMul R⟦X⟧ (AdicSeries E) where
  smul a b := (algebraMap _ (AdicSeries E) (algebraMap _ _ a :E⸨X⸩))*b

instance:IsScalarTower ℤ⟦X⟧ ℤ_[p]⟦X⟧ E⸨X⸩ where
  smul_assoc a b c:=by sorry



lemma Coeff_equiv(f:E⸨X⸩)(n:ℤ):  (algebraMap _ (AdicSeries E) f).coeff n= f.coeff n :=by
  unfold algebraMap  Algebra.algebraMap instAlgebraHahnSeriesInt
  simp only
  exact rfl


noncomputable def DerBasis :=(PowerSeries.binomialSeries ℤ (-1))•
(D E (AdicSeries E) (single 1 1))


example ( a b c :R)(d:E): a•b • c• d=(a*b*c)• d :=by
  simp only[smul_smul]
  ring_nf



theorem Differential_trans (x:ℤ_[p])(f:(AdicSeries E)): (derivative' E).liftKaehlerDifferential
   ((PowerSeries.binomialSeries ℤ_[p] x) • f • (PowerSeries.binomialSeries ℤ (-1))•
   (D E (AdicSeries E) (single 1 1)))=(algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] (x-1))))* f  :=by
      calc
      _=(derivative' E).liftKaehlerDifferential  ((algebraMap _ (AdicSeries E)
       (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] x))) • f •
        ((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ (((PowerSeries.binomialSeries ℤ (-1))))))•
        (D E (AdicSeries E) (single 1 1)))):=rfl
      _=(derivative' E).liftKaehlerDifferential  (((algebraMap _ (AdicSeries E)
       (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] x))) * f *
        ((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ (((PowerSeries.binomialSeries ℤ (-1)))))))) •
        (D E (AdicSeries E) (single 1 1))):=by
          refine DFunLike.congr rfl ?_
          simp only[smul_smul]
          ring_nf
      _=((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] x))) *
      ((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ (((PowerSeries.binomialSeries ℤ (-1)))))))*
       f)•(derivative' E).liftKaehlerDifferential  ((D E (AdicSeries E) (single 1 1))) :=by
        simp only [map_smul]
        ring_nf
      _=((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] (x-1))))*
       f)•(derivative' E).liftKaehlerDifferential  ((D E (AdicSeries E) (single 1 1))):=by
        have:(algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] x))) *
      ((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ (((PowerSeries.binomialSeries ℤ (-1)))))))=
         (algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] (x-1)))):=by
         calc
          _=algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ ((PowerSeries.binomialSeries ℤ_[p] x)*
          (algebraMap _ ℤ_[p]⟦X⟧ (PowerSeries.binomialSeries ℤ (-1))))) :=by
            simp only[map_mul,←IsScalarTower.algebraMap_apply]
          _=algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ ((PowerSeries.binomialSeries ℤ_[p] x)*
          (PowerSeries.binomialSeries ℤ_[p] (-1)))) :=by
            have:(algebraMap _ ℤ_[p]⟦X⟧ (PowerSeries.binomialSeries ℤ (-1)))=
             (PowerSeries.binomialSeries ℤ_[p] (-1)) :=by
               unfold  algebraMap Algebra.algebraMap PowerSeries.algebraPowerSeries
               ext n
               simp only [Int.reduceNeg, PowerSeries.binomialSeries_coeff, zsmul_eq_mul, mul_one,
                algebraMap_int_eq, Int.reduceNeg, PowerSeries.coeff_map,
                 PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, eq_intCast]
            rw[this]
          _=algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ ((PowerSeries.binomialSeries ℤ_[p] x)*
          (PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p])))) :=by
            have:(PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p]))=(PowerSeries.binomialSeries ℤ_[p] (-1)) :=by
                ext n
                simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Int.reduceNeg,
                  zsmul_eq_mul]
                sorry
            rw[this]
          _=algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩ ((PowerSeries.binomialSeries ℤ_[p] (x-1)))):=by
            simp only[←PowerSeries.binomialSeries_add]
            ring_nf
        rw[this]
      _=((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] (x-1))))*
       f)•1:=by
          have :(derivative' E).liftKaehlerDifferential  ((D E (AdicSeries E) (single 1 1)))=1 :=by
                calc
                _=(KaehlerDifferential_equiv.compDer (D E (AdicSeries E))) (single 1 1) :=rfl
                _= derivative' E (single  1 (1:E)) :=by rw[equiv_to_derivative]
                _=_:=by  simp only [derivative_unfold, derivative_apply, hasseDeriv_single,
                  Nat.cast_one, sub_self, Ring.choose_one_right', pow_one, one_smul,
                  Algbra_map_equiv, map_one]
          rw[this]
      _=((algebraMap _ (AdicSeries E) (algebraMap _ E⸨X⸩  (PowerSeries.binomialSeries ℤ_[p] (x-1))))*
       f) :=by simp only [smul_eq_mul, mul_one]

theorem Continuous_of_Residue (f:(AdicSeries E))
:(fun (x:ℤ_[p]) ↦ Residue ((PowerSeries.binomialSeries ℤ_[p] x) • f • (DerBasis)))
=(PadicInt.mahlerEquiv E).symm (⟨⟨(fun n:ℕ ↦  f.coeff (-(n+1):ℤ ) ),continuous_of_discreteTopology⟩,
cocompact_eq_atTop (α := ℕ) ▸ TendstoZero _  ⟩)∘(fun x:ℤ_[p]=> (x-1)) :=by
  ext x
  unfold PadicInt.mahlerEquiv PadicInt.mahlerSeries  Residue KaehlerDifferential_equiv DerBasis
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,comp_apply]

  rw[Differential_trans _ _]
  have(F:ℤ_[p]⟦X⟧): (algebraMap ℤ_[p]⟦X⟧ E⸨X⸩) F=(((algebraMap ℤ_[p]⟦X⟧ E⟦X⟧) F):E⸨X⸩):=by
    exact rfl
  simp only [coeff_mul,Coeff_equiv,this,PowerSeries.coeff_coe]
  unfold  algebraMap Algebra.algebraMap PowerSeries.algebraPowerSeries
   LinearIsometryEquiv.symm
  rw[eq_comm]
  simp only[LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk,
  Eq.symm (ContinuousMap.tsum_apply (PadicInt.hasSum_mahlerSeries (TendstoZero f)).summable (x-1))]
  refine Equiv.tsum_eq_tsum_of_support ?_ fun y ↦ ?_
  refine (Set.BijOn.equiv (fun n =>⟨⟨n,-1+-(n:ℤ)⟩,by simp only [Set.top_eq_univ,
     Int.reduceNeg, Set.mem_addAntidiagonal, Set.mem_univ, add_neg_cancel_comm_assoc, and_self]⟩) ?_)
  constructor
  · intro s hs
    simp only [Set.top_eq_univ, Int.reduceNeg, smul_eq_mul, mul_one, Function.mem_support, Int.natAbs_natCast, ne_eq,
       ite_eq_left_iff, not_lt, Nat.cast_nonneg, mul_eq_zero, forall_const, not_or]
    simp only [neg_add_rev, Int.reduceNeg,Function.mem_support, ne_eq] at hs
    unfold PadicInt.mahlerTerm  mahler at hs
    simp only [Int.reduceNeg, ContinuousMap.coe_smul', ContinuousMap.coe_mk,
      ContinuousMap.coe_const, Pi.smul_apply', const_apply] at hs
    sorry
  sorry
  sorry





noncomputable def Colmez_transform :
(AdicSeries E) →ₗ[ℤ_[p]] C(ℤ_[p] ,E)where
  toFun f:= {
    toFun x:=Residue ((PowerSeries.binomialSeries ℤ_[p] x) • f • (DerBasis))
    continuous_toFun := by
     rw[Continuous_of_Residue]
     refine Continuous.comp ((PadicInt.mahlerEquiv E).symm _).2 (continuous_sub_right _)
  }
  map_add' a b:=by
    ext x
    simp only [smul_add, ContinuousMap.coe_mk, ContinuousMap.add_apply]
    sorry
  map_smul' a b:=by
    sorry

theorem Colmez_exact_sequence : Function.Exact ((Amice_Trans_PowerSeries (p:=p)) ∘
(Amice_iso_2 (p:=p)).toLinearMap)
  (AdicCompletion_to_Continuousfun (p:=p)) :=by
   have gs (n:(C(ℤ_[p], ℤ_[p]) →L[ℤ_[p]] ℤ_[p]) ):(Amice_Trans_PowerSeries (Amice_iso_2 n)) =(algebraMap E⸨X⸩ (AdicCompletion
     (Ideal.span {(p:E⸨X⸩)}) (E⸨X⸩)) (Amice_iso_2 n)) :=by
      rfl
   refine Function.Exact.of_comp_of_mem_range ?_ ?_
   ext n h
   simp only [Function.comp_apply, AlgEquiv.toLinearMap_apply, Pi.zero_apply,
     ContinuousMap.zero_apply]
   unfold AdicCompletion_to_Continuousfun
   simp only [ LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
   have:=Continuous_of_Residue (p:=p) (Amice_Trans_PowerSeries (Amice_iso_2 n))
   rw[congrFun (Continuous_of_Residue (p:=p) (Amice_Trans_PowerSeries (Amice_iso_2 n)) ) h]
   unfold mahlerEquiv mahlerSeries LinearIsometryEquiv.symm
   simp only [ Int.reduceNeg,Function.comp_apply,Int.reduceNeg,Int.reduceNeg,
     LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk,
     Eq.symm (ContinuousMap.tsum_apply (hasSum_mahlerSeries (Tends_to_Zero_1 _)).summable (h-1)),
   ]
   rw[gs]
   simp only[Coeff_equiv,PowerSeries.coeff_coe]
   have(i:ℕ): -((i:ℤ )+1)<0 :=by exact Int.sign_eq_neg_one_iff_neg.mp rfl
   simp only[this,↓reduceIte]
   unfold mahlerTerm mahler
   simp only [smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
     mul_zero, tsum_zero]
   intro x hx
   unfold AdicCompletion_to_Continuousfun at hx
   simp only [smul_assoc, LinearMap.coe_mk, AddHom.coe_mk] at hx
   have g2(a:C(ℤ_[p],ℤ_[p]))( ha:a=0) :  a.1=0 :=by
    exact
     (AddSemiconjBy.eq_zero_iff (ContinuousMap.toFun 0)
           (congrFun (congrArg HAdd.hAdd (congrArg ContinuousMap.toFun (id (Eq.symm ha))))
             (ContinuousMap.toFun 0))).mp
       rfl
   have:=g2 _ hx
   simp at this
   have l2:=Continuous_of_Residue (p:=p) x
   simp only [smul_assoc] at l2
   simp only[l2] at this
   simp only [Set.mem_range, Function.comp_apply, AlgEquiv.toLinearMap_apply]
   use Amice_iso_2.symm (PowerSeries.mk (fun (n:ℕ)=> coeff n x))
   have:(mahlerEquiv (p:=p) ℤ_[p]).symm (⟨⟨(fun n:ℕ ↦  (coeff (-(n+1):ℤ ) x)),
continuous_of_discreteTopology⟩, cocompact_eq_atTop (α := ℕ) ▸ Tends_to_Zero_1 _ ⟩) =0 :=by
     ext r
     simp only [ContinuousMap.zero_apply]
     have:=congrFun this (r+1)
     simp only [Int.reduceNeg,add_sub_cancel_right,
      Pi.zero_apply,Function.comp_apply] at this
     exact this
   rw[LinearIsometryEquiv.map_eq_zero_iff] at this
   have g1(a:C₀(ℕ,ℤ_[p]))( ha:a=0) :  a.1.1=0 :=by
     exact
       (AddSemiconjBy.eq_zero_iff a.toFun
             (congrArg (HAdd.hAdd a.toFun)
               (congrArg ContinuousMap.toFun
                 (congrArg ZeroAtInftyContinuousMap.toContinuousMap (id (Eq.symm ha)))))).mp
         rfl
   have sd:=(g1 _ this)
   simp only  at sd
   rw[gs _,help17]
   simp only [AlgEquiv.apply_symm_apply]
   ext n
   unfold Adic_Complection_equiv
   simp only [ help13, AlgEquiv.coe_mk,
     Equiv.coe_fn_mk, Coeff_equiv,PowerSeries.coeff_coe]
   rcases (Decidable.em (n < 0)) with l1|l2
   simp only[l1,↓reduceIte]
   have f1:=congrFun sd (n+1).natAbs
   have:(-(((n + 1).natAbs:ℤ) + 1))= n :=by
    simp only [neg_add_rev, Int.reduceNeg]
    calc
     _=-1 +((n+1)) :=by
       simp only [add_right_inj]
       exact Eq.symm (Int.eq_neg_natAbs_of_nonpos l1)
     _=_:=by ring
   simp only [this, Pi.zero_apply] at f1
   exact id (Eq.symm f1)
   simp only[l2,↓reduceIte]
   simp only [PowerSeries.coeff_mk]
   rw[Int.natAbs_of_nonneg (Int.not_lt.mp l2)]

end derivative
end AdicSeries
-/
