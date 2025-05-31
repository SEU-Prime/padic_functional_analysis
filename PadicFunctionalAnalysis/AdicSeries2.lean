/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu  Jiang
-/
import PadicFunctionalAnalysis.AdicSeries

open Finset Function Filter Metric
noncomputable section


namespace PadicInt


variable{p:ℕ }[hp : Fact p.Prime]

#check ℤ_[p]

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




end PadicInt
