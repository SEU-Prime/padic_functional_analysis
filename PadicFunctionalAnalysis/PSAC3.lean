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
  have ls3:=cauchy_sequence_coeff_tends_to_zero' (p:=p) f1
  have ls4:=cauchy_sequence_coeff_tends_to_zero' (p:=p) g1
  rw[NormedAddCommGroup.tendsto_atBot] at  ls3 ls4
  choose s3 hs3 using ls3 (ε/2) (half_pos hε)
  choose s4 hs4 using ls4 (ε/2) (half_pos hε)
  have (m :ℕ):∑' ( a : (Set.addAntidiagonal ⊤ ⊤ n) ),  (f1 m).coeff a.1.1 * (g1 m).coeff a.1.2 =(∑ ij ∈ addAntidiagonal
  (f1 m).isPWO_support (g1 m).isPWO_support n, (f1 m).coeff ij.1 * (g1 m).coeff ij.2 ) :=by
    sorry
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


noncomputable def derivativefun1 :(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))
 →ₗ[ℤ_[p]] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) :=
  AdicCompletion.adicCompletionAux (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (Ideal.span {(p:ℤ_[p]⸨X⸩)})
   (LaurentSeries.derivative ℤ_[p] (V:=ℤ_[p])) derivative_is_good 
lemma help17(a b :(AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ) : a=b ↔  (Adic_Complection_equiv (p:=p)) a=(Adic_Complection_equiv (p:=p)) b :=by
  constructor
  · intro sab
    rw[sab]
  · intro sab
    rw[← LinearEquiv.symm_apply_apply (Adic_Complection_equiv (p:=p))  a ,
     ← LinearEquiv.symm_apply_apply (Adic_Complection_equiv (p:=p))  b ,sab]


noncomputable def derivativefun : (AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) →ₗ[ℤ_[p]] (AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) := ((Adic_Complection_equiv (p:=p)).symm).toLinearMap ∘ₗ
 derivativefun0  ∘ₗ  (Adic_Complection_equiv (p:=p)).toLinearMap
lemma help20 (f  : (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)))(n:ℤ):p_sequence_coeff (p:=p) n
 (derivativefun (p:=p) f )
= (n+1)•(p_sequence_coeff (p:=p) (n+1) (f)) :=by
  have kl:  ((Adic_Complection_equiv (p:=p)).toLinearMap  ∘ₗ  (derivativefun (p:=p))) f =
   ((derivativefun0 (p:=p)) ∘ₗ  (Adic_Complection_equiv (p:=p)).toLinearMap) f :=by
     unfold  derivativefun
     simp
  have:p_sequence_coeff (p:=p) n (derivativefun (p:=p) f ) =
   (((Adic_Complection_equiv (p:=p)).toLinearMap  ∘ₗ  (derivativefun (p:=p))) f) n :=by
    unfold Adic_Complection_equiv
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ZeroAtBotContinuousMap.coe_mk]
  rw[this,kl]
  unfold Adic_Complection_equiv derivativefun0
  simp only [ Int.cast_add, Int.cast_one, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtBotContinuousMap.coe_mk]
lemma derivativefun_mul (f g : (AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))) :
    derivativefun (p:=p) (f * g) = f •(derivativefun (p:=p) g) + g • (derivativefun (p:=p) f)  :=by
    rw[help17]
    ext n
    unfold Adic_Complection_equiv
    simp only [map_add,LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.coe_mk,
      ZeroAtBotContinuousMap.coe_mk, smul_eq_mul, ZeroAtBotContinuousMap.coe_add, Pi.add_apply]
    simp only [ LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ZeroAtBotContinuousMap.coe_mk]
    rw[CommMonoid.mul_comm f (derivativefun  (p:=p) g) ,CommMonoid.mul_comm f g,help20,p_sequence_coeff_mul,p_sequence_coeff_mul,p_sequence_coeff_mul]
    simp only[help20]
    have:  ∑'( a : (Set.addAntidiagonal ⊤ ⊤ n) ),
     (a.1.1 + 1) • (p_sequence_coeff (a.1.1 + 1)) g * (p_sequence_coeff a.1.2) f= ∑'( a : (Set.addAntidiagonal ⊤ ⊤ (n+1)) ),
     (a.1.1) • (p_sequence_coeff a.1.1) g * (p_sequence_coeff a.1.2) f :=by
      apply?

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

 --  exact derivativefun_mul (p:=p) _  _
scoped notation "dX" => derivative

noncomputable def KaehlerDifferential_equiv :  Ω[(AdicCompletion
(Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ⁄ℤ_[p]]
 ≃ₗ[(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))]
 (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩))  where
   __ := (derivative (p:=p)).liftKaehlerDifferential
   invFun :=(Algebra.lsmul ℤ_[p] ℤ_[p] _).toLinearMap.flip (D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
    (ℤ_[p]⸨X⸩))  (single (p:=p)))
   left_inv := sorry
   right_inv := sorry

noncomputable def Residue :
Ω[(AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) ⁄ℤ_[p]] →ₗ[ℤ_[p]] ℤ_[p] where
  toFun a := p_sequence_coeff (p:=p) (-1) (KaehlerDifferential_equiv (p:=p) a)
  map_add' a b:=by
   sorry
  map_smul' :=by sorry
noncomputable def DerBasis :=((PowerSeries.binomialSeries ℤ_[p] (-1)):ℤ_[p]⸨X⸩)•
(D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
    (ℤ_[p]⸨X⸩))  (single (p:=p)))
example(a b :ℤ_[p]⸨X⸩): (a +b )• (DerBasis (p:=p))=a• (DerBasis (p:=p))+b• (DerBasis (p:=p)) :=by
  exact Module.add_smul a b DerBasis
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
