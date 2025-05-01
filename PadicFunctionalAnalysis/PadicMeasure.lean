import PadicFunctionalAnalysis.PadicLim
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra

open Filter
variable {p : ℕ} [hp : Fact p.Prime]


namespace PadicInt
lemma help7 (μ :(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] ) ) (g :C(ℤ_[p],ℤ_[p])) :Continuous
fun b=> μ ⟨g∘(fun( x :ℤ_[p])=> x+b),Continuous.comp g.2 (continuous_add_right b)⟩ :=by
         refine Continuous.comp' μ.2 ?_
         rw[continuous_iff_continuousAt]
         intro x
         unfold ContinuousAt
         simp
         rw[NormedAddCommGroup.tendsto_nhds_nhds]
         intro s hs
         choose e se hsw using (ContinuousMap.uniform_continuity g s hs)
         use e
         constructor
         · exact se
         · intro x' fs
           rw[ContinuousMap.norm_lt_iff _ hs ]
           intro m
           simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, Function.comp_apply]
           have:‖(m+x') -(m+x)‖ < e :=by
             rw[add_sub_add_left_eq_sub]
             exact fs
           exact hsw this

noncomputable def Convolution :(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] ) →
(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )→ (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )
| μ_1 ,μ_2 => {
    toFun g:=μ_2 ⟨fun b=> μ_1 ⟨(g)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp g.2 (continuous_add_right b)⟩,
     help7 μ_1 g⟩

--这些括号可能可以修剪更加简单
    map_add' x y:=by
       simp
       rw[← ContinuousLinearMap.map_add ]
       refine DFunLike.congr rfl ?_
       ext s
       simp
       rw[← ContinuousLinearMap.map_add ]
       refine DFunLike.congr rfl ?_
       ext s
       simp

    map_smul' a b :=by
       simp only [ContinuousMap.coe_smul, RingHom.id_apply]
       rw[←ContinuousLinearMap.map_smul_of_tower]
       refine DFunLike.congr rfl ?_
       ext s
       simp only [ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply]
       rw[←ContinuousLinearMap.map_smul_of_tower]
       refine DFunLike.congr rfl ?_
       ext s
       simp
    cont :=by
         refine Continuous.comp' μ_2.2 ?_
         rw[continuous_iff_continuousAt]
         intro x
         unfold ContinuousAt
         simp
         rw[NormedAddCommGroup.tendsto_nhds_nhds]
         intro s rs
         have:=Continuous.tendsto' μ_1.2 0 0 (ContinuousLinearMap.map_zero μ_1)
         rw[NormedAddCommGroup.tendsto_nhds_nhds] at this
         simp at this
         choose h1 sh use using (this s rs)
         use h1
         constructor
         · exact sh
         · intro e se
           rw[ContinuousMap.norm_lt_iff _ rs ]
           simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk]
           intro x_1
           rw[← ContinuousLinearMap.map_sub μ_1 _ _]
           refine use _ ?_
           rw[ContinuousMap.norm_lt_iff _ sh ]
           intro x_2
           simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, Function.comp_apply]
           rw[← ContinuousMap.sub_apply]
           refine  lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (e - x) (x_2 + x_1)) se

  }

variable {μ_1 μ_2 μ_3 : (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )}

lemma Convolution_Comm :  Convolution μ_1 μ_2 =   Convolution μ_2 μ_1 :=by
 unfold Convolution
 ext f
 have l1:=Riemann_Sum (μ_2)  ⟨fun b=> μ_1 ⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩,
     help7 μ_1 f⟩
 have l2:=Riemann_Sum (μ_1)  ⟨fun b=> μ_2 ⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩,
     help7 μ_2 f⟩
 have l3 (n:ℕ)(x_1:Fin (p^n)):=
 Riemann_Sum (μ_1)  ⟨(f)∘(fun( x :ℤ_[p])=> x+x_1),Continuous.comp f.2 (continuous_add_right (x_1:ℤ_[p]))⟩
 have l4 (n:ℕ)(x_2:Fin (p^n)):=
 Riemann_Sum (μ_2)  ⟨(f)∘(fun( x :ℤ_[p])=> x+x_2),Continuous.comp f.2 (continuous_add_right (x_2:ℤ_[p]))⟩
 simp_all
 rw[NormedAddCommGroup.tendsto_atTop] at l1 l2
 




 sorry

noncomputable instance : Mul (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] ) where
  mul x y := Convolution x y

noncomputable instance :  One (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )  where
  one := {
    toFun x:= x 0
    map_add' a b:=by rfl
    map_smul' a b:=by rfl
    cont :=by
      exact continuous_eval_const 0
  }

noncomputable instance : NatCast (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )  where
  natCast n := n• 1

noncomputable instance : IntCast (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )  where
  intCast n := n• 1


noncomputable instance padicMeasureRing : CommRing  (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] ) where
  __  := ContinuousLinearMap.addCommGroup
  mul :=(· * ·)
  left_distrib a b c:= sorry
  right_distrib :=sorry
  zero_mul :=sorry
  mul_zero:=sorry
  mul_assoc:=sorry
  one_mul:=sorry
  mul_one:=sorry
  mul_comm:=sorry
  natCast_zero :=by
    ext n
    simp only [ContinuousLinearMap.zero_apply]
    calc
     _= 0 • (n 0) :=by rfl
     _=_ :=by simp
  natCast_succ:=sorry
  intCast_negSucc:=sorry
end PadicInt
