import PadicFunctionalAnalysis.PadicLim
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra

open Filter Finset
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

lemma help6 (m :ℕ)(i :ℕ)(f:C(ℤ_[p],ℤ_[p])) : Continuous fun b=> μ_1 ((p_adic_cover (p:=p) m i )•
⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩) :=by sorry

lemma  Double_Riemman_Sum (f :  C(ℤ_[p], ℤ_[p])) : ∀ ε >0 , ∃ N:ℕ ,∀ n≥ N,∀ m≥ N,
‖∑ x :Fin (p^n), (∑ y:Fin (p^m) , f (x+y) *((restriction ⟨padicBasis (p:=p) m y,IsClopen m y ⟩  μ_1) 1 ))*((restriction ⟨padicBasis (p:=p) n x,IsClopen n x ⟩  μ_2) 1)
 - Convolution μ_1 μ_2 f‖ < ε :=by
  unfold Convolution
  simp only [gt_iff_lt, ge_iff_le, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  intro ε hε
  have s1:=Continuous.tendsto' μ_1.2 0 0 (ContinuousLinearMap.map_zero μ_1)
  have s2:=Continuous.tendsto' μ_2.2 0 0 (ContinuousLinearMap.map_zero μ_2)
  rw[NormedAddCommGroup.tendsto_nhds_nhds] at s1 s2
  simp at s1 s2

  choose h2 sh2 use2 using (s2  ε hε)
  choose h1 sh1 use1 using (s1  h2 sh2)
  choose e se hsw using (ContinuousMap.uniform_continuity f h1 sh1)
  obtain ⟨ms, hm1⟩ := exists_pow_neg_lt p se
  use ms
  intro n hn m hm
  rw[help4 n  μ_2]
  simp only [smul_eq_mul, gt_iff_lt]
  rw [←Finset.sum_sub_distrib]
  refine help3 (p:=p) univ_nonempty ?_
  intro i si
  unfold  restriction Mul_measure_by_continuous_function
  simp only [TopologicalSpace.Clopens.coe_mk, smul_eq_mul, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  have :  μ_2  (p_adic_cover n i * ⟨fun b=> μ_1 ⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩,
     help7 μ_1 f⟩) =  ∑ (j: Fin (p^m) ) ,μ_2  (p_adic_cover n i * ⟨fun b=> μ_1 ((p_adic_cover (p:=p) m j )• ⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩),
     help6 _  _ f⟩) :=by
      rw[← map_sum]
      refine DFunLike.congr rfl ?_
      ext sr
      simp
      rw[help4 m μ_1,Finset.mul_sum Finset.univ,]
      simp only [smul_eq_mul]


  rw[this ,mul_comm _ _ ,Finset.mul_sum Finset.univ,←Finset.sum_sub_distrib]
  refine help3 (p:=p) univ_nonempty ?_
  intro j hj
  rw[mul_comm, ←smul_eq_mul ,← ContinuousLinearMap.map_smul_of_tower,←map_sub]
  refine use2 _ ?_
  rw[ContinuousMap.norm_lt_iff _ _ ]
  intro x
  simp only [smul_eq_mul, ContinuousMap.sub_apply, ContinuousMap.coe_smul, ContinuousMap.coe_mk,
    Pi.smul_apply, ContinuousMap.mul_apply]

  rw[mul_comm  _ ((padicBasis n i).indicator 1 x) ,← mul_assoc,←smul_eq_mul ,
  ← ContinuousLinearMap.map_smul_of_tower,←smul_eq_mul ((padicBasis n i).indicator 1 x) _ ,
  ←smul_eq_mul , ← ContinuousLinearMap.map_smul_of_tower,←map_sub]
  refine use1 _ ?_
  rw[ContinuousMap.norm_lt_iff _ _ ]
  intro y
  simp only [smul_eq_mul, ContinuousMap.sub_apply, ContinuousMap.coe_smul, ContinuousMap.coe_mk,
    Pi.smul_apply, ContinuousMap.coe_mul, Pi.mul_apply, Function.comp_apply]
  unfold padicBasis Set.indicator
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
  have (a b c :ℤ_[p]) : a*b-a*c =a*(b-c) :=by exact Eq.symm (mul_sub_left_distrib a b c)
  rw[mul_assoc , mul_comm (f (i +j)) _ ,← mul_sub_left_distrib,← mul_sub_left_distrib,norm_mul,norm_mul]
  rcases (eq_or_ne ((toZModPow n) x) i) with l1|l2
  · rcases (eq_or_ne ((toZModPow m) y) j) with l3|l4
    · simp only[l1,l3,↓reduceIte]
      simp only [norm_one, one_mul, gt_iff_lt]
      refine hsw  ?_
      refine lt_of_le_of_lt ?_ hm1
      have:(toZModPow ms) ((y+x)-((i.1:ℤ_[p])+(j.1:ℤ_[p]))) =0 :=by
        simp only [map_sub, map_add, map_natCast]
        have j1:(toZModPow ms) x = i :=by
          have:  (toZModPow n) (x-(i.1:ℤ_[p]))=0 :=by
             simp only [map_sub, map_add, map_natCast,l1,sub_self]
          rw[← RingHom.mem_ker,ker_toZModPow,← Ideal.span_singleton_pow] at this
          have := (Ideal.pow_le_pow_right hn) this
          rw[Ideal.span_singleton_pow,←ker_toZModPow,RingHom.mem_ker] at this
          simp only [map_sub, map_natCast] at this
          calc
            _=(toZModPow ms) x -i + i :=by ring
            _=0+i :=by rw[this]
            _=_:=by simp
        have j2:(toZModPow ms) y = j :=by
          have:  (toZModPow m) (y-(j.1:ℤ_[p]))=0 :=by
             simp only [map_sub, map_add, map_natCast,l3,sub_self]
          rw[← RingHom.mem_ker,ker_toZModPow,← Ideal.span_singleton_pow] at this
          have := (Ideal.pow_le_pow_right hm) this
          rw[Ideal.span_singleton_pow,←ker_toZModPow,RingHom.mem_ker] at this
          simp only [map_sub, map_natCast] at this
          calc
            _=(toZModPow ms) y -j + j :=by ring
            _=0+j :=by rw[this]
            _=_:=by simp
        rw[j1,j2]
        ring
      rw[← RingHom.mem_ker,ker_toZModPow,← norm_le_pow_iff_mem_span_pow] at this
      rw[PseudoMetricSpace.dist_comm]
      exact this
    · simp only[l4,↓reduceIte,norm_zero, zero_mul, gt_iff_lt,mul_zero]
      exact sh1
  · simp only[l2,↓reduceIte,norm_zero, zero_mul, gt_iff_lt]
    exact sh1
  exact sh1
  exact sh2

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
 rw[NormedAddCommGroup.tendsto_atTop] at l1 l2
 simp[NormedAddCommGroup.tendsto_atTop] at l3 l4
 simp_all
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
