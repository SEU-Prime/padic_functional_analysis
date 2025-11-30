/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang, Hanliu Jiang
-/

import PadicFunctionalAnalysis.PSAC2
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import PadicFunctionalAnalysis.PadicLim

set_option maxHeartbeats 10000000000000
set_option synthInstance.maxHeartbeats 10000000000000


open Finset IsUltrametricDist NNReal Filter  CauSeq  KaehlerDifferential
open scoped fwdDiff ZeroAtInfty Topology  LaurentSeries PowerSeries
variable {p : ℕ} [hp : Fact p.Prime]

namespace PadicInt

@[simp]
theorem  help13 {f}:
     ((AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) f)=
     ((AdicCompletion.mkₐ (Ideal.span {(p:ℤ_[p]⸨X⸩)})) f) :=by rfl

@[simp]
theorem coeff_mul (n:ℤ)
(f g:ℤ_[p]⦃X⦄_[p]):
coeff n (f*g) =∑' a :(Set.addAntidiagonal ⊤ ⊤ n) ,
(coeff a.1.1 f* coeff a.1.2 g ):=by
  have:=by
      exact AdicCompletion.mk_surjective (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩
  unfold Function.Surjective at this
  rcases (this (f)) with ⟨f1,f2⟩
  rcases (this (g)) with ⟨g1,g2⟩
  have le:
  ((AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) (f1*g1))=f*g :=by
    rw[help13,map_mul,← help13,← help13,f2,g2]
  have( a : (Set.addAntidiagonal ⊤ ⊤ n) ):
coeff a.1.1 f* coeff a.1.2 g = coeff' a.1.1 f1* coeff' a.1.2 g1 :=by
     rw[adic_lift a.1.1 f f1 f2,adic_lift a.1.2 g g1 g2]
  rw[tsum_congr this,adic_lift _ _  _ le,Set.top_eq_univ,cauchy_equiv]
  simp only [AdicCompletion.mul_apply,HahnSeries.coeff_mul]
  refine helper3 _  _ ?_
  unfold CauSeq.LimZero
  simp only [gt_iff_lt, ge_iff_le, sub_apply, const_apply]
  intro ε hε
  choose s1 hs1 using help11 f1 (ε/2) (half_pos hε)
  choose s2 hs2 using help11 g1 (ε/2) (half_pos hε)
  have(a :ℤ× ℤ ): Decidable  (a∈ (Set.addAntidiagonal ⊤ ⊤ n)) :=Classical.propDecidable (a ∈ (Set.addAntidiagonal ⊤ ⊤ n))
  have l1 (m:ℕ):   ∑' ( a : (Set.addAntidiagonal ⊤ ⊤ n) ),  (f1 m).coeff a.1.1 * (g1 m).coeff a.1.2 =
     ∑' ( a : ℤ× ℤ ), if a∈ (Set.addAntidiagonal ⊤ ⊤ n)  then
      (f1 m).coeff a.1 * (g1 m).coeff a.2  else 0 :=by
        refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
        refine Set.BijOn.equiv (fun x => x.1) ?_
        · constructor
          · intro a fa
            simp only [Set.top_eq_univ, Function.support_mul, Set.mem_inter_iff, Function.mem_support,
             ne_eq] at fa
            simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
              Function.mem_support, ne_eq, ite_eq_right_iff, mul_eq_zero, Classical.not_imp, not_or]
            constructor
            · exact a.2.2.2
            · exact fa
          · constructor
            · exact Set.injOn_subtype_val
            · intro a ha
              simp only [Set.top_eq_univ, Function.support_mul, Set.image_val_inter,
                Set.mem_inter_iff, Set.mem_image, Function.mem_support, ne_eq, Subtype.exists,
                Set.mem_addAntidiagonal, Set.mem_univ, true_and, exists_and_left, exists_prop,
                exists_eq_right_right]
              simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
                Function.mem_support, ne_eq, ite_eq_right_iff, mul_eq_zero, Classical.not_imp,
                not_or] at ha
              rcases ha with ⟨l1,l2,l3⟩
              constructor
              · constructor
                · exact l2
                · exact l1
              · constructor
                · exact l3
                · exact l1
        · unfold Set.BijOn.equiv
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
            Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, Subtype.coe_prop, ↓reduceIte]
  have (m :ℕ):∑' ( a : (Set.addAntidiagonal ⊤ ⊤ n) ),  (f1 m).coeff a.1.1 * (g1 m).coeff a.1.2 =(∑ ij ∈ addAntidiagonal
  (f1 m).isPWO_support (g1 m).isPWO_support n, (f1 m).coeff ij.1 * (g1 m).coeff ij.2 ) :=by
    rw[l1 _]
    have: ∑ ij ∈ addAntidiagonal (f1 m).isPWO_support  (g1 m).isPWO_support n, (f1 m).coeff ij.1 * (g1 m).coeff ij.2
     =∑ ij ∈ addAntidiagonal (f1 m).isPWO_support (g1 m).isPWO_support n, (if ij∈ (Set.addAntidiagonal ⊤ ⊤ n)  then
       (f1 m).coeff ij.1 * (g1 m).coeff ij.2 else 0 ) :=by
         refine sum_congr rfl ?_
         intro x hx
         simp at hx
         simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,hx.2,↓reduceIte]
    rw[this]
    refine tsum_eq_sum' ?_
    intro s sg
    simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
      Function.mem_support, ne_eq, ite_eq_right_iff, mul_eq_zero, Classical.not_imp, not_or] at sg
    simp only [mem_coe, mem_addAntidiagonal, HahnSeries.mem_support, ne_eq]
    exact and_assoc.mp (id (And.symm sg))
  simp only [Set.top_eq_univ] at this
  simp only[← this]
  use (max s1 s2)
  intro j sj
  rw[← Summable.tsum_sub]
  refine lt_of_le_of_lt ?_ (div_two_lt_of_pos hε)
  have: Nonempty ↑(Set.univ.addAntidiagonal Set.univ n) :=by
   have:(0, n) ∈ Set.univ.addAntidiagonal Set.univ n :=by
    simp only [Set.mem_addAntidiagonal, Set.mem_univ, zero_add, and_self]
   refine exists_true_iff_nonempty.mp ?_
   use ⟨⟨0,n⟩,this⟩
  refine IsUltrametricDist.norm_tsum_le_of_forall_le ?_
  intro i
  have :(f1 j).coeff i.1.1 * (g1 j).coeff i.1.2 - CauSeq.lim ⟨fun n_1 ↦ (f1 n_1).coeff i.1.1 , help10 f1 _ ⟩ *
    CauSeq.lim  ⟨ fun n_1 ↦ (g1 n_1).coeff i.1.2,  help10 g1 _ ⟩=
     ( (f1 j).coeff i.1.1 - CauSeq.lim ⟨fun n_1 ↦ (f1 n_1).coeff i.1.1 , help10 f1 _ ⟩)* (g1 j).coeff i.1.2
     +CauSeq.lim ⟨fun n_1 ↦ (f1 n_1).coeff i.1.1 , help10 f1 _ ⟩  *((g1 j).coeff i.1.2 -
      CauSeq.lim  ⟨ fun n_1 ↦ (g1 n_1).coeff i.1.2,  help10 g1 _ ⟩):=by ring
  simp only[cauchy_equiv,this]
  refine Preorder.le_trans _ _ _ (nonarchimedean _ _) ?_
  simp only [norm_mul, sup_le_iff]
  constructor
  · rw[← mul_one (ε/2)]
    refine mul_le_mul_of_nonneg (le_of_lt (hs1 _ (le_of_max_le_left sj) i.1.1)) (
      norm_le_one ((g1 j).coeff (i.1).2)
    ) (norm_nonneg _) (zero_le_one' ℝ)
  · rw[← one_mul (ε/2)]
    refine mul_le_mul_of_nonneg  ( norm_le_one _ ) ( (le_of_lt (hs2 _ (le_of_max_le_right sj) _)))
     (norm_nonneg _) (le_of_lt ((half_pos hε)))
  refine AdicSeries.Summable_of_addAntidiagonal  _ _ _  ?_ ?_
  rw[NormedAddCommGroup.tendsto_atBot]
  intro s hs
  use ((f1 j).order-1)
  intro n sn
  rw[HahnSeries.coeff_eq_zero_of_lt_order (Int.lt_of_le_sub_one sn)]
  simp
  exact hs
  rw[NormedAddCommGroup.tendsto_atBot]
  intro s hs
  use ((g1 j).order-1)
  intro n sn
  rw[HahnSeries.coeff_eq_zero_of_lt_order (Int.lt_of_le_sub_one sn)]
  simp
  exact hs
  have (x y :ℤ):
    CauSeq.lim ⟨fun n_1 ↦ (f1 n_1).coeff x, help10 _ _⟩ * CauSeq.lim ⟨fun n_1 ↦ (g1 n_1).coeff y, help10 _ _ ⟩=
     (coeff' x) f1 * (coeff' y) g1 :=by rfl
  simp only [cauchy_equiv,this]
  have:=AdicSeries.Summable_of_addAntidiagonal n _ _
   (coeff'_tends_to_zero' f1) (coeff'_tends_to_zero' g1)
  exact this


lemma ds4(a:(AdicSeries ℤ_[p]))(r:ℤ) :coeff r
 (AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)})
 ℤ_[p]⸨X⸩ (Adic_Complection_tofun a))= a.1 r:=by
  have:=adic_lift (p:=p) r (AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)})
 ℤ_[p]⸨X⸩ (Adic_Complection_tofun a)) (Adic_Complection_tofun a) rfl
  rw[this,cauchy_equiv]
  simp only [cauchy_equiv] at this
  refine helper3 _ _ ?_
  unfold CauSeq.LimZero
  intro s hs
  rcases (LE.le.eq_or_gt (norm_nonneg (a.1 r))) with r1|r2
  · use 0
    intro e sr
    simp only [sub_apply, const_apply]
    unfold Adic_Complection_tofun
    simp only [zpow_neg, zpow_natCast, HahnSeries.ofSuppBddBelow_coeff,r1,inv_nonneg,
     Nat.cast_nonneg, pow_nonneg, ↓reduceIte, zero_sub, norm_neg]
    exact hs
  · obtain ⟨m, hm⟩ := exists_pow_neg_lt p r2
    use m
    intro t tm
    simp only [ sub_apply, const_apply]
    have:¬  ‖a.1 r‖ ≤ (p:ℝ) ^ (-t:ℤ):=by
      by_contra se
      have:¬ (p:ℝ) ^ (-t:ℤ) > (p:ℝ) ^ (-m:ℤ) :=by
        simp only [ gt_iff_lt, not_lt]
        refine (zpow_le_zpow_iff_right₀ ?_).mpr ?_
        simp
        refine Nat.Prime.one_lt (hp.1)
        simp
        exact tm
      exact this (gt_of_ge_of_gt se hm)
    unfold Adic_Complection_tofun
    simp only [HahnSeries.ofSuppBddBelow_coeff, gt_iff_lt,this,↓reduceIte, sub_self, norm_zero]
    exact hs

noncomputable def single (a:ℤ)(i :ℤ_[p]) := algebraMap _ ℤ_[p]⦃X⦄_[p] ((HahnSeries.single a i) :(ℤ_[p]⸨X⸩))

@[simp]
theorem single_equiv_algmap (r:ℤ_[p]):  (single (p:=p) 0 r)=algebraMap _ _ r :=rfl

@[simp]
theorem coeff_of_single (n:ℤ)(a:ℤ)(r :ℤ_[p]):
 coeff n (single (p:=p) a r) = if n =a then r else 0 :=by
  have: (AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) (algebraMap _  _ (HahnSeries.single a r))
    =(single (p:=p) a r) :=by
      unfold single
      exact rfl
  simp only [adic_lift _ _ _ this,cauchy_equiv]
  have(n_1:ℕ ):((algebraMap (HahnSeries ℤ ℤ_[p]) (AdicCompletion.AdicCauchySequence (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩))
                  ((HahnSeries.single a) r))  n_1 = (HahnSeries.single a) r:=by rfl
  simp only [this]
  calc
   _= CauSeq.lim (const  norm (((HahnSeries.single a) r).coeff n)) :=by rfl
   _=((HahnSeries.single a) r).coeff n :=by exact lim_const _
   _=_ :=by
     rcases (eq_or_ne n a) with l1|l2
     simp only[l1]
     exact HahnSeries.coeff_single_same a r
     simp only[l2,↓reduceIte]
     exact HahnSeries.coeff_single_of_ne l2

noncomputable def Adic_Complection_equiv: ℤ_[p]⦃X⦄_[p]  ≃ₐ[ℤ_[p]]
 (AdicSeries ℤ_[p]) where
   toFun a:= ⟨fun n ↦  coeff n a,
    Tends_to_Zero' a⟩
   map_add' a b:=by
     ext s
     simp
   map_mul' a b:=by ext n ; simp only [coeff_mul, Set.top_eq_univ, LinearMap.coe_comp,
     LinearEquiv.coe_coe, Function.comp_apply, AdicSeries.coeff_mul]
   invFun a :=AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩
    (Adic_Complection_tofun a)
   left_inv r:=by exact ds3 r
   right_inv m:= by
    ext n
    exact ds4  m n
   commutes' r:=by
    ext n
    simp only[← single_equiv_algmap,coeff_of_single,←AdicSeries.Algbra_map_equiv (e:=r)]
    unfold AdicSeries.single Pi.single  Function.update
    simp only [eq_rec_constant, Pi.zero_apply, dite_eq_ite, ZeroHom.coe_mk]



lemma p_sequence_one_coeff_zero' :coeff (p:=p) 0 1 =1 :=by
 have:  ((AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) 1)=1 :=by
   rfl
 rw[adic_lift _ _ _ this]
 simp only[cauchy_equiv,LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
   AdicCompletion.one_apply, HahnSeries.coeff_one,↓ reduceIte]
 calc
  _=CauSeq.lim (const norm (1:ℤ_[p])) :=by
    refine lim_eq_lim_of_equiv (Completion.mk_eq.mp rfl)
  _=_ :=by exact lim_const 1







lemma p_sequence_one_coeff_zero (n:ℤ)(hn :¬ n=0 ) :coeff (p:=p) n 1 =0 :=by
 have:  ((AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) 1)=1 :=by
   rfl
 rw[adic_lift _ _ _ this]
 simp only[cauchy_equiv,LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
   AdicCompletion.one_apply, HahnSeries.coeff_one]
 simp only[hn,↓reduceIte]
 rw[lim_eq_zero_iff]
 exact Completion.mk_eq_zero.mp rfl



lemma derivative_is_good : ∀ (n : ℕ),
  ((Ideal.span {(p:ℤ_[p]⸨X⸩)}) ^ n • ⊤ :Submodule ℤ_[p]⸨X⸩ ℤ_[p]⸨X⸩).toAddSubmonoid ≤
((Ideal.span {(p:ℤ_[p]⸨X⸩)}) ^ n • ⊤ :Submodule ℤ_[p]⸨X⸩ ℤ_[p]⸨X⸩ ).toAddSubmonoid.comap
 (LaurentSeries.derivative ℤ_[p] (V:=ℤ_[p])):=by
  intro a hs hns
  simp only [ Submodule.mem_toAddSubmonoid,Ideal.span_singleton_pow] at hns
  rw[Submodule.ideal_span_singleton_smul,← Submodule.singleton_set_smul,Submodule.mem_singleton_set_smul ] at hns
  choose m hm hwm using hns
  simp only [ Submodule.mem_toAddSubmonoid,Ideal.span_singleton_pow]
  simp only [AddSubmonoid.mem_comap,  Submodule.mem_toAddSubmonoid]
  rw[Submodule.ideal_span_singleton_smul,← Submodule.singleton_set_smul,Submodule.mem_singleton_set_smul ]
  use (LaurentSeries.derivative ℤ_[p]) m
  constructor
  · simp
  rw[hwm]
  have(n:ℤ_[p]⸨X⸩):(p^ a:ℤ_[p]⸨X⸩)  • n =
    (p)^a• n:=by
       simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
  simp only[this]
  exact LinearMap.CompatibleSMul.map_smul (LaurentSeries.derivative ℤ_[p]) (p ^ a) m



lemma help17(a b :ℤ_[p]⦃X⦄_[p] ) : a=b ↔  (Adic_Complection_equiv (p:=p)) a=(Adic_Complection_equiv (p:=p)) b :=by
  exact Iff.symm (EmbeddingLike.apply_eq_iff_eq Adic_Complection_equiv)

noncomputable def derivativefun :ℤ_[p]⦃X⦄_[p] →ₗ[ℤ_[p]] ℤ_[p]⦃X⦄_[p] :=
  AdicCompletion.adicCompletionAux (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (Ideal.span {(p:ℤ_[p]⸨X⸩)})
   (LaurentSeries.derivative ℤ_[p] (V:=ℤ_[p])) derivative_is_good


lemma help20 (f  : ℤ_[p]⦃X⦄_[p])(n:ℤ):coeff n
 (derivativefun (p:=p) f )
= (n+1)•(coeff (n+1) (f)) :=by
  have:=by exact AdicCompletion.mk_surjective (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩
  unfold Function.Surjective at this
  rcases (this (f)) with ⟨f1,f2⟩
  have :AdicCompletion.mk  _ _ (AdicCompletion.mapAlg  _ _ _ (derivative_is_good (p:=p)) f1)
    =(derivativefun (p:=p) f ) :=by
    ext n
    rw[← f2]
    unfold  derivativefun  AdicCompletion.mapAlg AdicCompletion.adicCompletionAux
     AdicCompletion.ReduceModIdeal AdicCompletion.mk
    simp only [smul_eq_mul, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk,
     LinearMap.coe_mk, AddHom.coe_mk]
    exact rfl
  rw[adic_lift _ _  _ f2,adic_lift _ _ _ this]
  simp only[cauchy_equiv,LinearMap.coe_mk, AddHom.coe_mk, LaurentSeries.derivative_apply, LinearMap.coe_comp,
    Function.comp_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right',
    pow_one, Int.cast_add, Int.cast_one]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
  have (a:ℤ_[p]):(const norm ((n:ℤ_[p])+1)).lim *a  =(n+1 )*a:=by simp only [lim_const]
  rw[← this,lim_mul_lim ]
  unfold LaurentSeries.derivative  LaurentSeries.hasseDeriv
  simp only [Nat.cast_one, Ring.choose_one_right', pow_one, zsmul_eq_mul, Int.cast_add,
    Int.cast_one]
  exact rfl



lemma derivativefun_mul (f g : ℤ_[p]⦃X⦄_[p]) :
    derivativefun (p:=p) (f * g) = f •(derivativefun (p:=p) g) + g • (derivativefun (p:=p) f)  :=by
    simp only [smul_eq_mul,mul_comm f _]
    rw[help17]
    have l1:∀ g, Tendsto (fun n ↦ n*(coeff (p:=p) n g)) atBot (𝓝 0) :=by
     intro g
     rw[NormedAddCommGroup.tendsto_atBot ]
     have:=(Tends_to_Zero' g)
     rw[NormedAddCommGroup.tendsto_atBot ] at this
     intro e se
     choose N hn using (this e se)
     use N
     intro m hm
     simp only [ sub_zero] at hn
     simp only [sub_zero, norm_mul]
     rw[← one_mul e]
     refine mul_lt_mul_of_nonneg_of_pos' ( norm_le_one _) (hn m hm) ( norm_nonneg _ ) (Real.zero_lt_one)

    ext n
    unfold Adic_Complection_equiv
    simp only [AdicSeries.coeff_add ,help13,AlgEquiv.coe_mk, Equiv.coe_fn_mk, map_add,
    coeff_mul,help20]
    have:  ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
   (a.1.1 + 1) • (coeff (a.1.1 + 1)) g * (coeff a.1.2) f
    = ∑' (a : (Set.addAntidiagonal ⊤ ⊤ (n+1))), a.1.1•
    (coeff a.1.1) g * (coeff a.1.2) f :=by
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
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         simp only [
           zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_image,
           Set.mem_inter_iff, Function.mem_support, ne_eq, Subtype.exists,
           Set.mem_univ, true_and, Prod.exists]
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
     simp only [ id_eq, Nat.rawCast.eq_1, Int.cast_ofNat_Int, Nat.cast_id, Int.reduceAdd, eq_mpr_eq_cast,
       Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, Int.cast_add, Int.cast_one]

    rw[this]
    have:  ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
    (coeff (a.1.1)) g * (a.1.2 + 1) •(coeff (a.1.2+1)) f
    = ∑' (a : (Set.addAntidiagonal ⊤ ⊤ (n+1))), a.1.2•
    (coeff a.1.1) g * (coeff a.1.2) f :=by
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
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         simp only [
           zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_image,
           Set.mem_inter_iff, Function.mem_support, ne_eq, Subtype.exists,
           Set.mem_univ, true_and, Prod.exists]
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
           · simp only [Set.top_eq_univ, Int.cast_sub, Int.cast_one, sub_add_cancel,
             Int.cast_eq_zero]
             have:= hs.1.1
             simp at this
             exact this
           · simp only [sub_add_cancel]
             exact hs.2
         simp only [Set.top_eq_univ, sub_add_cancel, Prod.mk.eta, Subtype.coe_eta]
     simp only [
       zsmul_eq_mul, Int.cast_add, Int.cast_one]
     unfold Set.BijOn.equiv
     simp only [Set.top_eq_univ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
       id_eq, Nat.rawCast.eq_1, Int.cast_ofNat_Int, Nat.cast_id, Int.reduceAdd, eq_mpr_eq_cast,
       Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, Int.cast_add, Int.cast_one]
     ring


    rw[this]
    rw[← Summable.tsum_add,zsmul_eq_mul,← Summable.tsum_mul_left]
    refine tsum_congr  ?_
    intro b
    have:= b.2.2.2
    simp only[← b.2.2.2, ← zsmul_eq_mul,add_zsmul,← smul_mul_assoc]
    ring
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _
      (Tends_to_Zero' g) (Tends_to_Zero' f)
    exact (this)
    simp only[zsmul_eq_mul]
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _
      (l1 g) (Tends_to_Zero' f)
    exact this
    have(a b c :ℤ_[p]) : a *b* c= b* (a* c) :=by group
    simp only[zsmul_eq_mul,this]
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _
      (Tends_to_Zero' g) (l1 f)
    exact this










lemma derivativefun_one : derivativefun (p:=p) 1 = 0 :=by
 rw[help17]
 simp only [map_zero]
 ext n
 unfold Adic_Complection_equiv
 simp only [ help13, AlgEquiv.coe_mk,
   Equiv.coe_fn_mk, AdicSeries.coeff_zero]
 rw[help20]
 rcases eq_or_ne (n + 1) 0 with j1|j2
 · rw[j1,zero_smul]
 rw[p_sequence_one_coeff_zero _ j2,smul_zero]





noncomputable def derivative : Derivation ℤ_[p] ℤ_[p]⦃X⦄_[p] ℤ_[p]⦃X⦄_[p] where
  toFun a := (derivativefun (p:=p) a)
  map_add' _ _:=map_add _ _ _
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]
  map_one_eq_zero' :=derivativefun_one
  leibniz' a b :=by
   simp only [LinearMap.coe_mk, AddHom.coe_mk]
   rw[derivativefun_mul]

lemma derivative_single : derivative (p:=p) (single (p:=p) 1 1) = 1 :=by
 rw[help17]
 ext n
 unfold Adic_Complection_equiv
 simp only [ help13, AlgEquiv.coe_mk,
   Equiv.coe_fn_mk]
 unfold derivative
 simp only [Derivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
 help20 (single (p:=p) 1 1) n ,coeff_of_single]
 rcases eq_or_ne (n + 1) 1 with j1|j2
 · rw[j1]
   simp only[j1,↓reduceIte]
   have: n=0 :=by exact (Int.add_left_inj 1).mp j1
   simp only [one_smul,← single_equiv_algmap,coeff_of_single,this,↓reduceIte]
   exact Eq.symm p_sequence_one_coeff_zero'

 · simp only[j2,↓reduceIte]
   have:¬ n=0 :=by exact right_ne_add.mp (id (Ne.symm j2))
   simp only [one_smul,← single_equiv_algmap,coeff_of_single,this,↓reduceIte,smul_zero]
   exact Eq.symm (p_sequence_one_coeff_zero n this)




lemma KaehlerDifferential_PSAC_D_apply (P : ℤ_[p]⦃X⦄_[p]) :
(D ℤ_[p] _ P) =(derivative (p:=p) P) • (D ℤ_[p] _ (single (p:=p) 1 1)) :=by



  sorry


noncomputable def KaehlerDifferential_equiv :  Ω[ℤ_[p]⦃X⦄_[p] ⁄ℤ_[p]]
≃ₗ[ℤ_[p]⦃X⦄_[p]] ℤ_[p]⦃X⦄_[p]  where
   __ := (derivative (p:=p)).liftKaehlerDifferential
   invFun :=(Algebra.lsmul ℤ_[p] ℤ_[p] _).toLinearMap.flip (D ℤ_[p] ℤ_[p]⦃X⦄_[p] (single (p:=p) 1 1))
   left_inv :=by
    intro x
    obtain ⟨x, rfl⟩ := linearCombination_surjective _ _ x
    induction' x using Finsupp.induction_linear with x y hx hy x y
    · simp only [map_zero, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.flip_apply,
      AlgHom.toLinearMap_apply, LinearMap.zero_apply]
    · simp only [map_add, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply, Algebra.lsmul_coe] at *; simp only [*]
    ·  rw[KaehlerDifferential_PSAC_D_apply]
       simp only [Finsupp.linearCombination_single, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
         map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, LinearMap.flip_apply,
         AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply, Algebra.lsmul_coe]
       rw[← KaehlerDifferential_PSAC_D_apply (p:=p)  (single (p:=p) 1 1),KaehlerDifferential_PSAC_D_apply (p:=p)  x ]

   right_inv :=by
    intro x
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_coe,
      AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    rw[derivative_single]
    simp only [mul_one]



noncomputable def Residue :
Ω[ℤ_[p]⦃X⦄_[p] ⁄ℤ_[p]] →ₗ[ℤ_[p]] ℤ_[p] where
  toFun a := coeff (-1) (KaehlerDifferential_equiv (p:=p) a)
  map_add' a b:=by simp

  map_smul' r a:=by
    simp only [Int.reduceNeg,LinearEquiv.coe_coe,
     Function.comp_apply, RingHom.id_apply]
    unfold KaehlerDifferential_equiv
    simp_all

lemma equiv_to_derivative :
 (KaehlerDifferential_equiv (p:=p)).compDer (D ℤ_[p] ℤ_[p]⦃X⦄_[p]  ) = derivative (p:=p) :=by
  unfold   KaehlerDifferential_equiv
  simp
  exact Derivation.liftKaehlerDifferential_comp _


noncomputable def DerBasis :=((PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p])):ℤ_[p]⸨X⸩)•
(D ℤ_[p] ℤ_[p]⦃X⦄_[p]  (single (p:=p) 1 1))
lemma Coeff_equiv(f:ℤ_[p]⸨X⸩)(n:ℤ):coeff n (algebraMap _ ℤ_[p]⦃X⦄_[p] f)= f.coeff n :=by
  have: (AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) (algebraMap _  _ f)
    =(algebraMap _ ℤ_[p]⦃X⦄_[p] f):=rfl
  rw[adic_lift _ _ _ this]
  simp only [cauchy_equiv,LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply]
  have(n_1:ℕ ):((algebraMap (HahnSeries ℤ ℤ_[p]) (AdicCompletion.AdicCauchySequence (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩))
                  f)  n_1 = f:=by rfl
  simp only [this]
  calc
   _= CauSeq.lim (const  norm (f.coeff n)) :=by rfl
   _=f.coeff n :=by exact lim_const _

lemma Continuous_of_Residue (f:ℤ_[p]⦃X⦄_[p])
:(fun (x:ℤ_[p]) ↦ Residue (p:=p) (((HahnSeries.ofPowerSeries ℤ ℤ_[p])
(PowerSeries.binomialSeries ℤ_[p] x) • f) • (DerBasis (p:=p))))=
(mahlerEquiv ℤ_[p]).symm (⟨⟨(fun n:ℕ ↦  (coeff (-(n+1):ℤ ) f)),
continuous_of_discreteTopology⟩, cocompact_eq_atTop (α := ℕ) ▸ Tends_to_Zero_1 _ ⟩)∘
  (fun x:ℤ_[p]=> (x-1)) :=by
   ext x
   unfold mahlerEquiv mahlerSeries  Residue KaehlerDifferential_equiv DerBasis
   simp only [ Function.comp_apply,smul_assoc, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
   simp only [ LinearEquiv.coe_mk, LinearMap.map_smul_of_tower, map_smul, smul_eq_mul,
      LinearEquiv.coe_coe, Function.comp_apply]
   have: (derivative (p:=p)).liftKaehlerDifferential (D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
   (ℤ_[p]⸨X⸩)) (single (p:=p) 1 1))   =1 :=by
    calc
     _=(KaehlerDifferential_equiv (p:=p)).compDer (D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
       (ℤ_[p]⸨X⸩)) )  (single (p:=p) 1 1) :=rfl
     _= derivative (p:=p) (single (p:=p) 1 1) :=by rw[equiv_to_derivative]
     _=_:=by  rw[derivative_single]
   rw[this]

   have l1(a :ℤ_[p]⸨X⸩)(b:ℤ_[p]⦃X⦄_[p]):
    a•b=  algebraMap _ ℤ_[p]⦃X⦄_[p] a *b :=rfl
   have:((HahnSeries.ofPowerSeries ℤ ℤ_[p]) (PowerSeries.binomialSeries ℤ_[p] x) •
      (f * (HahnSeries.ofPowerSeries ℤ ℤ_[p]) (PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p])) • 1))=
   (HahnSeries.ofPowerSeries ℤ ℤ_[p]) (PowerSeries.binomialSeries ℤ_[p] (x-1))•f :=by
     simp only[l1]
     have:(PowerSeries.binomialSeries ℤ_[p] (x-1))=(PowerSeries.binomialSeries ℤ_[p] (x))*(PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p]))
      :=by
        rw[← PowerSeries.binomialSeries_add]
        ring_nf
     rw[this]
     simp only [Int.reduceNeg, mul_one, map_mul]
     ring_nf
   rw[this,l1,coeff_mul]
   simp only[Coeff_equiv,PowerSeries.coeff_coe]
   unfold LinearIsometryEquiv.symm
   simp only [ ite_mul, zero_mul,
     LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk,PowerSeries.binomialSeries_coeff,
     Eq.symm (ContinuousMap.tsum_apply (hasSum_mahlerSeries (Tends_to_Zero_1 f)).summable (x-1))]
   rw[eq_comm]
   refine Equiv.tsum_eq_tsum_of_support ?_ fun y ↦ ?_
   refine (Set.BijOn.equiv (fun n =>⟨⟨n,-1+-(n:ℤ)⟩,by simp only [Set.top_eq_univ,
     Int.reduceNeg, Set.mem_addAntidiagonal, Set.mem_univ, add_neg_cancel_comm_assoc, and_self]⟩) ?_)
   constructor
   · intro s hs
     simp only [Set.top_eq_univ, Int.reduceNeg, smul_eq_mul, mul_one, Function.mem_support, Int.natAbs_natCast, ne_eq,
       ite_eq_left_iff, not_lt, Nat.cast_nonneg, mul_eq_zero, forall_const, not_or]
     simp only [neg_add_rev, Int.reduceNeg,Function.mem_support, ne_eq] at hs
     unfold mahlerTerm  mahler at hs
     simp only [Int.reduceNeg,smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
       mul_eq_zero, not_or] at hs
     exact hs
   constructor
   · intro x hx s sx
     simp only [Set.top_eq_univ, Int.reduceNeg, Subtype.mk.injEq, Prod.mk.injEq, Nat.cast_inj,
       add_right_inj, neg_inj, and_self, imp_self]
   intro r hs
   simp only [Set.top_eq_univ, Int.reduceNeg, smul_eq_mul, mul_one,
    Function.mem_support, ne_eq, ite_eq_left_iff, not_lt,
     mul_eq_zero, Classical.not_imp, not_or] at hs
   simp only [Set.top_eq_univ, Int.reduceNeg, neg_add_rev, Set.mem_image, Function.mem_support, ne_eq]
   unfold mahlerTerm  mahler
   simp only [Int.reduceNeg, smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
     mul_eq_zero, not_or]
   use (r.1.1).natAbs
   have:(r.1.1).natAbs =r.1.1:=by
    simp only [Set.top_eq_univ, Int.reduceNeg, Int.natCast_natAbs,
     abs_eq_self]
    exact hs.1
   simp only[this]
   have:r.1.2=-1+-r.1.1 :=by
    have:=r.2.2.2
    simp only [Set.top_eq_univ, Int.reduceNeg] at this
    simp only[←this]
    ring
   refine ⟨⟨hs.2.1,?_⟩,?_⟩
   rw[← this]
   exact hs.2.2
   exact Set.AddAntidiagonal.eq_of_snd_eq_snd (id (Eq.symm this))
   rcases y with ⟨y1,y2⟩
   unfold Set.BijOn.equiv Equiv.ofBijective Set.MapsTo.restrict
   simp only [Set.top_eq_univ, Int.reduceNeg, smul_eq_mul,Int.natAbs_natCast, ne_eq, id_eq, ContinuousMap.mul_apply,
     ContinuousMap.coe_mk, ContinuousMap.const_apply, eq_mp_eq_cast, eq_mpr_eq_cast,
     Nat.rawCast.eq_1, Nat.cast_id, Int.cast_ofNat_Int, Int.rawCast.eq_1, Int.cast_eq,
     Int.ofNat_eq_coe, Equiv.coe_fn_mk, Subtype.map_coe, mul_one, neg_add_rev,
     ( Int.not_ofNat_neg y1),↓reduceIte]
   unfold mahlerTerm  mahler
   simp only [Int.reduceNeg, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
     smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply]











noncomputable def AdicCompletion_to_Continuousfun :
ℤ_[p]⦃X⦄_[p] →ₗ[ℤ_[p]] C(ℤ_[p] ,ℤ_[p])where
  toFun f:= {
    toFun x:= Residue (( (((PowerSeries.binomialSeries ℤ_[p] x):ℤ_[p]⸨X⸩)•f)• (DerBasis (p:=p))))
    continuous_toFun := by
     rw[Continuous_of_Residue]
     refine Continuous.comp ((mahlerEquiv ℤ_[p]).symm _).2 (continuous_sub_right _)
  }
  map_add' a b:=by
    ext x
    simp only [smul_add, ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw[Module.add_smul _ _ DerBasis,map_add Residue _ _ ]
  map_smul' a b:=by
    ext x
    unfold Residue KaehlerDifferential_equiv
    have l1(a :ℤ_[p]⸨X⸩)(b:ℤ_[p]⦃X⦄_[p]):
    a•b=  algebraMap _ ℤ_[p]⦃X⦄_[p] a *b :=rfl
    simp only [Int.reduceNeg, LinearEquiv.coe_mk, smul_assoc, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.map_smul_of_tower,
      map_smul, smul_eq_mul, ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.coe_smul,
      Pi.smul_apply,l1,mul_comm _ (a • b),Int.reduceNeg, Algebra.smul_mul_assoc, map_smul]
    ring_nf


theorem Colmez_exact_sequence : Function.Exact ((Amice_Trans_PowerSeries (p:=p)) ∘
(Amice_iso_2 (p:=p)).toLinearMap)
  (AdicCompletion_to_Continuousfun (p:=p)) :=by
   have gs (n:(C(ℤ_[p], ℤ_[p]) →L[ℤ_[p]] ℤ_[p]) ):(Amice_Trans_PowerSeries (Amice_iso_2 n)) =(algebraMap ℤ_[p]⸨X⸩ (AdicCompletion
     (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) (Amice_iso_2 n)) :=by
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





end PadicInt
