/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang, Hanliu Jiang
-/

import PadicFunctionalAnalysis.PSAC2
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.PowerSeries.Binomial

set_option maxHeartbeats 10000000000000
set_option synthInstance.maxHeartbeats 10000000000000


open Finset IsUltrametricDist NNReal Filter  CauSeq  zero_atBot KaehlerDifferential
open scoped fwdDiff ZeroAtInfty Topology  LaurentSeries PowerSeries
variable {p : ℕ} [hp : Fact p.Prime]

namespace PadicInt

lemma ds4(a:C_₀(ℤ,ℤ_[p]))(r:ℤ) :p_sequence_coeff (p:=p) r
 (AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)})
 ℤ_[p]⸨X⸩ (Adic_Complection_tofun a))= a r:=by
  have:=esg (p:=p) r (AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)})
 ℤ_[p]⸨X⸩ (Adic_Complection_tofun a)) (Adic_Complection_tofun a) rfl
  rw[this]
  unfold cauchy_sequence_coeff AdicCompletion.mapAlg
   Cauchy.seq_map Cauchy_p_adic  HahnSeries.coeff_map_0 Adic_Complection_tofun
  simp only [LinearMap.coe_mk, AddHom.coe_mk,LinearMap.coe_comp,
    Function.comp_apply, HahnSeries.ofSuppBddBelow_coeff]
  refine helper3 _ _ ?_
  unfold CauSeq.LimZero
  intro s hs
  rcases (LE.le.eq_or_gt (norm_nonneg (a r))) with r1|r2
  · use 0
    intro e sr
    simp only [ sub_apply, const_apply]
    rw[r1]
    simp
    rw[r1]
    exact hs
  · obtain ⟨m, hm⟩ := exists_pow_neg_lt p r2
    use m
    intro t tm
    simp only [ sub_apply, const_apply]
    have:¬  ‖a r‖ ≤ (p:ℝ) ^ (-t:ℤ):=by
      by_contra se
      have:¬ (p:ℝ) ^ (-t:ℤ) > (p:ℝ) ^ (-m:ℤ) :=by
        simp only [ gt_iff_lt, not_lt]
        refine (zpow_le_zpow_iff_right₀ ?_).mpr ?_
        simp
        refine Nat.Prime.one_lt (hp.1)
        simp
        exact tm
      exact this (gt_of_ge_of_gt se hm)
    simp only[this]
    simp
    exact hs
noncomputable def Adic_Complection_equiv: (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
 (ℤ_[p]⸨X⸩)) ≃ₗ[ℤ_[p]]
 C_₀(ℤ,ℤ_[p]) where
   toFun a:= ⟨⟨fun n ↦  p_sequence_coeff (p:=p) n a,continuous_of_discreteTopology⟩,
    Tends_to_Zero' a⟩
   map_add' a b:=by
     ext s
     simp
   map_smul' a b:=by
     ext s
     simp
   invFun a :=AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩
    (Adic_Complection_tofun a)
   left_inv r:=by exact ds3 r
   right_inv m:= by
    ext n
    exact ds4  m n

#check HahnSeries.coeff_mul
#check  Set.Elem

lemma  help13 (f:(AdicCompletion.AdicCauchySequence (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))):
     ((AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) f)=
     ((AdicCompletion.mkₐ (Ideal.span {(p:ℤ_[p]⸨X⸩)})) f) :=by rfl
lemma p_sequence_coeff_summable(n:ℤ)( f:(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))):
Summable (fun  a : (Set.mulAntidiagonal ⊤ ⊤ n) ↦ (p_sequence_coeff a.1.1) f * (p_sequence_coeff a.1.2) f):=sorry

theorem p_sequence_coeff_mul (n:ℤ)
(f g:(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))):
p_sequence_coeff (p:=p) n (f*g) =∑' a :(Set.addAntidiagonal ⊤ ⊤ n) ,
(p_sequence_coeff (p:=p) a.1.1 f* p_sequence_coeff (p:=p) a.1.2 g ):=by
  have:=by
      exact AdicCompletion.mk_surjective (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩
  unfold Function.Surjective at this
  rcases (this (f)) with ⟨f1,f2⟩
  rcases (this (g)) with ⟨g1,g2⟩
  have le:
  ((AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) (f1*g1))=f*g :=by
    rw[help13,map_mul,← help13,← help13,f2,g2]
  have( a : (Set.addAntidiagonal ⊤ ⊤ n) ):
p_sequence_coeff (p:=p) a.1.1 f* p_sequence_coeff (p:=p) a.1.2 g =
    cauchy_sequence_coeff (p:=p) a.1.1 f1* cauchy_sequence_coeff (p:=p) a.1.2 g1 :=by
     rw[esg a.1.1 f f1 f2,esg a.1.2 g g1 g2]
  rw[tsum_congr this,esg _ _  _ le]
  unfold cauchy_sequence_coeff AdicCompletion.mapAlg
   Cauchy.seq_map Cauchy_p_adic  HahnSeries.coeff_map_0
  simp
  have:(fun m =>(f1 m * g1 m).coeff n)=fun m => (∑ ij ∈ addAntidiagonal (f1 m).isPWO_support
    (g1 m).isPWO_support n,
   (f1 m).coeff ij.1 * (g1 m).coeff ij.2 ):=by rfl
  simp[this]
  refine helper3 _  _ ?_
  unfold CauSeq.LimZero
  simp only [gt_iff_lt, ge_iff_le, sub_apply, const_apply]
  intro ε hε
  choose s1 hs1 using help11 f1 (ε/2) (half_pos hε)
  choose s2 hs2 using help11 g1 (ε/2) (half_pos hε)
  have (m :ℕ):∑' ( a : (Set.addAntidiagonal ⊤ ⊤ n) ),  (f1 m).coeff a.1.1 * (g1 m).coeff a.1.2 =(∑ ij ∈ addAntidiagonal
  (f1 m).isPWO_support (g1 m).isPWO_support n, (f1 m).coeff ij.1 * (g1 m).coeff ij.2 ) :=by
    have(a :ℤ× ℤ ): Decidable  (a∈ (Set.addAntidiagonal ⊤ ⊤ n)) :=Classical.propDecidable (a ∈ (Set.addAntidiagonal ⊤ ⊤ n))
    have:   ∑' ( a : (Set.addAntidiagonal ⊤ ⊤ n) ),  (f1 m).coeff a.1.1 * (g1 m).coeff a.1.2 =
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
    rw[this]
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
  simp only[← this ]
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
  rw[this]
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
  sorry
  sorry

#check  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty




  sorry
lemma p_sequence_one_coeff_zero (n:ℤ)(hn :¬ n=0 ) :p_sequence_coeff (p:=p) n 1 =0 :=sorry
#check  Ω[(AdicCompletion.AdicCauchySequence (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ⁄ℤ_[p]]
noncomputable def derivativefun0  : C_₀(ℤ,ℤ_[p]) →ₗ[ℤ_[p]] C_₀(ℤ,ℤ_[p]) where
  toFun f:= {
    toFun n:=(n+1)•(f (n+1))
    zero_atBot' :=by
      rcases f with ⟨⟨l1,l2⟩,l3⟩
      simp only [ZeroAtBotContinuousMap.coe_mk, zsmul_eq_mul]
      simp at l3
      rw[NormedAddCommGroup.tendsto_atBot] at l3
      rw[NormedAddCommGroup.tendsto_atBot]
      intro ε hε
      choose N HN using (l3 ε hε)
      use N-1
      intro s s1
      simp only [sub_zero, norm_mul]
      have:=HN (s+1) (Int.add_le_of_le_sub_right s1)
      simp at this
      rw[← one_mul ε]
      refine mul_lt_mul_of_nonneg_of_pos' ( norm_le_one _) this ( norm_nonneg _ ) (Real.zero_lt_one)
  }
  map_add' a b :=by
    ext n
    simp only [ZeroAtBotContinuousMap.coe_add, Pi.add_apply, smul_add, zsmul_eq_mul,
      ZeroAtBotContinuousMap.coe_mk]
  map_smul' a b :=by
    ext n
    simp only [ZeroAtBotContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul,
      ZeroAtBotContinuousMap.coe_mk, RingHom.id_apply]
    ring

#check AdicCompletion.AdicCauchySequence.smul_apply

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



lemma help17(a b :(AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ) : a=b ↔  (Adic_Complection_equiv (p:=p)) a=(Adic_Complection_equiv (p:=p)) b :=by
  constructor
  · intro sab
    rw[sab]
  · intro sab
    rw[← LinearEquiv.symm_apply_apply (Adic_Complection_equiv (p:=p))  a ,
     ← LinearEquiv.symm_apply_apply (Adic_Complection_equiv (p:=p))  b ,sab]


noncomputable def derivativefun :(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))
 →ₗ[ℤ_[p]] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) :=
  AdicCompletion.adicCompletionAux (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (Ideal.span {(p:ℤ_[p]⸨X⸩)})
   (LaurentSeries.derivative ℤ_[p] (V:=ℤ_[p])) derivative_is_good
lemma help20 (f  : (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)))(n:ℤ):p_sequence_coeff (p:=p) n
 (derivativefun (p:=p) f )
= (n+1)•(p_sequence_coeff (p:=p) (n+1) (f)) :=by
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
  rw[esg _ _  _ f2,esg _ _ _ this]
  unfold  cauchy_sequence_coeff Cauchy.seq_map  AdicCompletion.mapAlg  HahnSeries.coeff_map_0 Cauchy_p_adic
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LaurentSeries.derivative_apply, LinearMap.coe_comp,
    Function.comp_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right',
    pow_one, Int.cast_add, Int.cast_one]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
  have (a:ℤ_[p]):(const norm ((n:ℤ_[p])+1)).lim *a  =(n+1 )*a:=by simp only [lim_const]
  rw[← this,lim_mul_lim ]
  exact rfl



lemma derivativefun_mul (f g : (AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))) :
    derivativefun (p:=p) (f * g) = f •(derivativefun (p:=p) g) + g • (derivativefun (p:=p) f)  :=by
    rw[help17]
    ext n
    unfold Adic_Complection_equiv
    simp only [ LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.coe_mk,LinearMap.coe_mk, AddHom.coe_mk,
     ZeroAtBotContinuousMap.coe_mk, smul_eq_mul, map_add,ZeroAtBotContinuousMap.coe_add,  Pi.add_apply,
     help20, p_sequence_coeff_mul]
    sorry





lemma derivativefun_one : derivativefun (p:=p) 1 = 0 :=by
 rw[help17]
 simp only [map_zero]
 ext n
 unfold Adic_Complection_equiv
 simp only [LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.coe_mk,
   ZeroAtBotContinuousMap.coe_mk, ZeroAtBotContinuousMap.coe_zero, Pi.zero_apply]
 simp only [LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_mk,
   AddHom.coe_mk, ZeroAtBotContinuousMap.coe_mk]
 rw[help20]
 rcases eq_or_ne (n + 1) 0 with j1|j2
 · rw[j1,zero_smul]
 rw[p_sequence_one_coeff_zero _ j2,smul_zero]

noncomputable def single := algebraMap _ (AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ((HahnSeries.single 1 1) :(ℤ_[p]⸨X⸩))

noncomputable def derivative : Derivation ℤ_[p] (AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) (AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) where
  toFun a := (derivativefun (p:=p) a)
  map_add' _ _:=map_add _ _ _
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]
  map_one_eq_zero' :=derivativefun_one
  leibniz' a b :=by
   simp only [LinearMap.coe_mk, AddHom.coe_mk]
   rw[derivativefun_mul]



noncomputable def KaehlerDifferential_equiv :  Ω[(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ⁄ℤ_[p]]
≃ₗ[(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))  where
   __ := (derivative (p:=p)).liftKaehlerDifferential
   invFun :=(Algebra.lsmul ℤ_[p] ℤ_[p] _).toLinearMap.flip (D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
    (ℤ_[p]⸨X⸩))  (single (p:=p)))
   left_inv := sorry
   right_inv := sorry




noncomputable def Residue :
Ω[(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ⁄ℤ_[p]] →ₗ[ℤ_[p]] ℤ_[p] where
  toFun a := p_sequence_coeff (p:=p) (-1) (KaehlerDifferential_equiv (p:=p) a)
  map_add' a b:=by simp

  map_smul' r a:=by
    simp only [Int.reduceNeg,LinearEquiv.coe_coe,
     Function.comp_apply, RingHom.id_apply]
    unfold KaehlerDifferential_equiv
    simp_all

lemma equiv_to_derivative (f:(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))):
 (KaehlerDifferential_equiv (p:=p)).compDer (D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
 (ℤ_[p]⸨X⸩)) ) = derivative (p:=p) :=by
  unfold   KaehlerDifferential_equiv
  simp
  exact Derivation.liftKaehlerDifferential_comp _


noncomputable def DerBasis :=((PowerSeries.binomialSeries ℤ_[p] (-1)):ℤ_[p]⸨X⸩)•
(D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
    (ℤ_[p]⸨X⸩))  (single (p:=p)))


noncomputable def AdicCompletion_to_Continuousfun :
(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))→ₗ[ℤ_[p]] C(ℤ_[p] ,ℤ_[p])where
  toFun f:= {
    toFun x:= Residue (( (((PowerSeries.binomialSeries ℤ_[p] x):ℤ_[p]⸨X⸩)•f)• (DerBasis (p:=p))))
    continuous_toFun := sorry
  }
  map_add' a b:=by
    ext x
    simp only [smul_add, ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw[Module.add_smul _ _ DerBasis,map_add Residue _ _ ]
  map_smul' a b:=by
    ext x
    simp only [smul_assoc, ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, ←map_smul]
    sorry
end PadicInt
