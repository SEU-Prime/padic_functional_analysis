import PadicFunctionalAnalysis.PadicLim
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra

open Filter Finset



variable {p : ℕ} [hp : Fact p.Prime]{ E :Type*}
[NormedCommRing E]

namespace PadicInt


lemma help7 (μ : D(ℤ_[p],E) ) (g :C(ℤ_[p],E)) :Continuous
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
           simp [NormedAddGroup.dist_eq] at hsw
           exact hsw this

noncomputable def Convolution : D(ℤ_[p],E) →D(ℤ_[p],E)→ D(ℤ_[p],E)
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


lemma help6 (m :ℕ)(i :ℕ)(f:C(ℤ_[p],E))(μ_1:  D(ℤ_[p],E)) :
Continuous fun b=> μ_1 ((p_adic_cover (p:=p) (E:=E) m i )•
⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩) :=by
  refine Continuous.comp' μ_1.2 ?_
  refine Continuous.comp' (continuous_const_smul (p_adic_cover m i)) ?_
  refine continuous_iff_continuousAt.mpr ?_
  unfold ContinuousAt
  intro x
  rw[NormedAddCommGroup.tendsto_nhds_nhds]
  intro ε hε
  choose e se hsw using (ContinuousMap.uniform_continuity f ε hε)
  use e
  constructor
  · exact se
  intro x' hx
  rw[ContinuousMap.norm_lt_iff _ hε]
  intro x1
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, Function.comp_apply]
  simp [NormedAddGroup.dist_eq] at hsw
  refine hsw ?_
  simp only [add_sub_add_left_eq_sub]
  exact hx



lemma Sum_Comm (μ_1 μ_2:  D(ℤ_[p],E))
(f :  C(ℤ_[p], E))(  m n : ℕ):
∑ x :Fin (p^n), (∑ y:Fin (p^m) , f (x+y) *((restriction ⟨padicBasis (p:=p) m y,IsClopenL m y ⟩  μ_1) 1 ))
*((restriction ⟨padicBasis (p:=p) n x,IsClopenL n x ⟩  μ_2) 1) =
∑ x :Fin (p^m), (∑ y:Fin (p^n) , f (x+y) *((restriction ⟨padicBasis (p:=p) n y,IsClopenL n y ⟩  μ_2) 1 ))*
((restriction ⟨padicBasis (p:=p) m x,IsClopenL m x ⟩  μ_1) 1):=by
  have:∑ x :Fin (p^n), (∑ y:Fin (p^m) , f (x+y) *((restriction ⟨padicBasis (p:=p) m y,IsClopenL m y ⟩  μ_1) 1 ))
*((restriction ⟨padicBasis (p:=p) n x,IsClopenL n x ⟩  μ_2) 1) =∑ x :Fin (p^n), ∑ y:Fin (p^m) ,
 f (x+y) *((restriction ⟨padicBasis (p:=p) m y,IsClopenL m y ⟩  μ_1) 1 )
*((restriction ⟨padicBasis (p:=p) n x,IsClopenL n x ⟩  μ_2) 1) :=by
    refine sum_equiv ?_ (fun i ↦ ?_) ?_
    rfl
    constructor
    · intro f
      simp
    intro g
    simp
    intro i si
    simp only [Equiv.refl_apply,sum_mul univ]
  rw[this]
  have:∑ x :Fin (p^n), ∑ y:Fin (p^m) ,
 f (x+y) *((restriction ⟨padicBasis (p:=p) m y,IsClopenL m y ⟩  μ_1) 1 )
*((restriction ⟨padicBasis (p:=p) n x,IsClopenL n x ⟩  μ_2) 1) =∑ x :Fin (p^n), ∑ y:Fin (p^m) ,
 f (x+y) *((restriction ⟨padicBasis (p:=p) n x,IsClopenL n x ⟩  μ_2) 1 )
*((restriction ⟨padicBasis (p:=p) m y,IsClopenL m y ⟩  μ_1) 1) :=by
    refine sum_equiv ?_ (fun i ↦ ?_) ?_
    rfl
    constructor
    · intro f
      simp
    intro g
    simp
    intro i si
    refine Finset.sum_congr rfl ?_
    intro x hx
    simp
    ring
  rw[this,sum_comm]
  refine sum_equiv ?_ (fun i ↦ ?_) ?_
  rfl
  constructor
  · intro f
    simp
  intro g
  simp
  intro i si
  simp only [Equiv.refl_apply,sum_mul univ]
  refine Finset.sum_congr rfl ?_
  intro x hx
  ring_nf

@[simp]
theorem Convolution_left_distrib  (μ_1 μ_2 μ_3 :  D(ℤ_[p],E)):
 Convolution μ_1 (μ_2 +μ_3) = Convolution  μ_1 μ_2
+ Convolution  μ_1 μ_3 :=by
  unfold Convolution
  ext f
  simp

@[simp]
theorem Convolution_assoc  (μ_1 μ_2 μ_3 :  D(ℤ_[p],E))
: Convolution ( Convolution  μ_1 μ_2)  μ_3= Convolution  μ_1 (Convolution  μ_2 μ_3 )
 :=by
  ext f
  unfold Convolution
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  refine DFunLike.congr rfl ?_
  ext n
  simp only [ContinuousMap.coe_mk]
  refine DFunLike.congr rfl ?_
  ext m
  simp only [ContinuousMap.coe_mk, Function.comp_apply]
  refine DFunLike.congr rfl ?_
  ext s
  simp only [ContinuousMap.coe_mk, Function.comp_apply]
  ring_nf




noncomputable def Measure_One :    D(ℤ_[p],E) where
    toFun x:= x 0
    map_add' a b:=by rfl
    map_smul' a b:=by rfl
    cont :=by
      exact continuous_eval_const 0


noncomputable instance : Mul ( D(ℤ_[p],E)) where
  mul x y := Convolution x y


@[simp]
theorem Measure_mul {x y :( D(ℤ_[p],E))}: x*y=Convolution x y :=rfl

noncomputable instance :  One  D(ℤ_[p],E)  where
  one := Measure_One


@[simp]
theorem Measure_one : (1: D(ℤ_[p],E))=Measure_One :=rfl


@[simp]
theorem Convolution_one_mul(μ_1 :  D(ℤ_[p],E)) :  Convolution  1  μ_1 =
 μ_1
 :=by
  have:1 =Measure_One (p:=p) (E:=E) :=by rfl
  rw[this]
  ext f
  unfold  Convolution Measure_One
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  refine DFunLike.congr rfl ?_
  ext x
  simp only [ContinuousMap.coe_mk, Function.comp_apply, zero_add]

@[simp]
theorem Convolution_mul_one(μ_1 :  D(ℤ_[p],E)) :  Convolution    μ_1 1=
 μ_1
 :=by
  have:1 =Measure_One (p:=p) (E:=E) :=by rfl
  rw[this]
  ext f
  unfold  Convolution Measure_One
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    add_zero]
  refine DFunLike.congr rfl ?_
  ext x
  simp only [ContinuousMap.coe_mk, Function.comp_apply]


@[simp]
theorem Convolution_mul_zero(μ_1 :  D(ℤ_[p],E)) :  Convolution   μ_1 0  =0
 :=by

  unfold  Convolution
  simp only [ContinuousLinearMap.zero_apply]
  ext n
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.zero_apply]


noncomputable instance : NatCast  D(ℤ_[p],E)  where
  natCast n := n• 1

@[simp]
theorem Convolution_NatCast {n:ℕ}: (n: D(ℤ_[p],E))=n• 1 :=by rfl

noncomputable instance : IntCast  D(ℤ_[p],E)  where
  intCast n := n• 1

@[simp]
theorem Convolution_IntCast {n:ℤ}: (n: D(ℤ_[p],E))=n• 1 :=by rfl

lemma Mul_neg (f :C(ℤ_[p],ℤ_[p]) )(n :ℕ): (-(n +1 :ℕ) :ℤ)• (Measure_One (p:=p) f)=
-((n +1 :ℕ)• (Measure_One (p:=p) f)):=by
  exact neg_smul ((n +1 :ℕ) :ℤ) (Measure_One f)

@[simp]
theorem Convolution_natCast_zero : (0:ℕ ) =(0 :  D(ℤ_[p],E))
 :=by
    ext n
    simp only [ContinuousLinearMap.zero_apply]
    calc
     _= 0 • (n 0) :=by rfl
     _=_ :=by simp

@[simp]
theorem Convolution_natCast_succ {n:ℕ} : (((n+1):ℕ):  D(ℤ_[p],E) ) =(n:  D(ℤ_[p],E)) +1
 :=by
   simp only [Convolution_NatCast, Measure_one]
   exact succ_nsmul Measure_One n


variable[IsUltrametricDist E][NormMulClass E][Nontrivial E]


lemma  Double_Riemman_Sum (μ_1 μ_2:  D(ℤ_[p],E))(f :  C(ℤ_[p],E)) : ∀ ε >0 , ∃ N:ℕ ,∀ n≥ N,∀ m≥ N,
‖∑ x :Fin (p^n), (∑ y:Fin (p^m) , f (x+y) *
((restriction ⟨padicBasis (p:=p) m y,IsClopenL m y ⟩  μ_1) 1 ))*((restriction ⟨padicBasis (p:=p) n x,IsClopenL n x ⟩  μ_2) 1)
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
  refine AdicSeries.IsUltrametricDist.Nonarchimedean univ_nonempty ?_
  intro i si
  unfold  restriction Mul_measure_by_continuous_function
  simp only [TopologicalSpace.Clopens.coe_mk, smul_eq_mul, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  have :  μ_2  (p_adic_cover n i * ⟨fun b=> μ_1 ⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩,
     help7 μ_1 f⟩) =  ∑ (j: Fin (p^m) ) ,μ_2  (p_adic_cover n i * ⟨fun b=> μ_1 ((p_adic_cover (p:=p) m j )• ⟨(f)∘(fun( x :ℤ_[p])=> x+b),Continuous.comp f.2 (continuous_add_right b)⟩),
     help6 _ _   f _⟩) :=by
      rw[← map_sum]
      refine DFunLike.congr rfl ?_
      ext sr
      simp
      rw[help4 m μ_1,Finset.mul_sum Finset.univ,]
      simp only [smul_eq_mul]


  rw[this ,mul_comm _ _ ,Finset.mul_sum Finset.univ,←Finset.sum_sub_distrib]
  refine AdicSeries.IsUltrametricDist.Nonarchimedean univ_nonempty ?_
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
      simp [NormedAddGroup.dist_eq] at  hsw
      simp[IsAbsoluteValue.abv_one' norm]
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
      rw[norm_sub_rev]
      exact this
    · simp only[l4,↓reduceIte,norm_zero, zero_mul, gt_iff_lt,mul_zero]
      exact sh1
  · simp only[l2,↓reduceIte,norm_zero, zero_mul, gt_iff_lt]
    exact sh1
  exact sh1
  exact sh2


@[simp]
theorem Convolution_Comm ( μ_1 μ_2 :  D(ℤ_[p],E)):  Convolution μ_1 μ_2 =   Convolution μ_2 μ_1 :=by
  ext f
  have l1:= Double_Riemman_Sum (μ_1) (μ_2) f
  have l2:=Double_Riemman_Sum (μ_2) (μ_1) f
  choose N1 HN1  using  (Double_Riemman_Sum (μ_1) (μ_2) f)
  choose N2 HN2  using  (Double_Riemman_Sum (μ_2) (μ_1) f)
  by_contra ha
  have:‖ (Convolution μ_1 μ_2) f- (Convolution μ_2 μ_1) f‖  > 0 :=by
    by_contra sg
    simp at sg
    have:  (Convolution μ_1 μ_2) f  = (Convolution μ_2 μ_1) f :=by
      calc
       _ =(Convolution μ_1 μ_2) f -0 :=by simp
       _ =(Convolution μ_1 μ_2) f -((Convolution μ_1 μ_2) f - (Convolution μ_2 μ_1) f) :=by rw[←sg]
       _= _ :=by ring
    exact ha this
  let S:=(max (N1 (‖ (Convolution μ_1 μ_2) f- (Convolution μ_2 μ_1) f‖ /2)  (half_pos this))
   (N2 (‖ (Convolution μ_1 μ_2) f- (Convolution μ_2 μ_1) f‖ /2)  (half_pos this)) )
  have n11 := HN1 (‖ (Convolution μ_1 μ_2) f- (Convolution μ_2 μ_1) f‖ /2)  (half_pos this)
   S (Nat.le_max_left _ _ ) S  (Nat.le_max_left _ _ )
  have n12 := HN2 (‖ (Convolution μ_1 μ_2) f- (Convolution μ_2 μ_1) f‖ /2)  (half_pos this)
   S  (Nat.le_max_right _ _ )  S  (Nat.le_max_right _ _ )
  simp at n11 n12
  rw[Sum_Comm] at n11
  have s1: ‖(Convolution μ_1 μ_2) f - (Convolution μ_2 μ_1) f‖ <
    ‖(Convolution μ_1 μ_2) f - (Convolution μ_2 μ_1) f‖  :=by
   nth_rw 2[← add_halves (‖(Convolution μ_1 μ_2) f - (Convolution μ_2 μ_1) f‖ )]
   refine lt_of_le_of_lt ?_ (add_lt_add n11 n12)
   nth_rw 1 [← sub_add_sub_cancel _  (∑ x :Fin (p^S), (∑ y:Fin (p^S) , f (x+y) *((restriction ⟨padicBasis (p:=p) S y,IsClopenL S y ⟩  μ_2) 1 ))*
((restriction ⟨padicBasis (p:=p) S x,IsClopenL S x ⟩  μ_1) 1)) _ ]
   rw[ norm_sub_rev ]
   exact  norm_add_le _ _
  have:¬ ‖(Convolution μ_1 μ_2) f - (Convolution μ_2 μ_1) f‖ <
    ‖(Convolution μ_1 μ_2) f - (Convolution μ_2 μ_1) f‖  :=by simp only [lt_self_iff_false,
      not_false_eq_true]
  exact  this s1
@[simp]
theorem Convolution_zero_mul(μ_1 :  D(ℤ_[p],E)) :  Convolution  0  μ_1 =0
 :=by
  simp only [Convolution_Comm, Convolution_mul_zero]


@[simp]
theorem Convolution_right_distrib  (μ_1 μ_2 μ_3 :  D(ℤ_[p],E))
:  Convolution  (μ_2 +μ_3) μ_1 = Convolution  μ_2 μ_1
+ Convolution  μ_3 μ_1 :=by
  rw[ Convolution_Comm ,Convolution_left_distrib,Convolution_Comm ,Convolution_Comm μ_1 μ_3 ]


noncomputable instance PadicMeasureRing : CommRing   D(ℤ_[p],E) where
  __  := ContinuousLinearMap.addCommGroup
  mul :=(· * ·)
  left_distrib a b c:=by simp only [Measure_mul, Convolution_left_distrib]
  right_distrib a b c:=by simp only [Measure_mul, Convolution_Comm, Convolution_left_distrib]
  zero_mul a:=by simp only [Measure_mul, Convolution_Comm, Convolution_mul_zero]
  mul_zero a:=by simp only [Measure_mul, Convolution_mul_zero]
  mul_assoc a b c :=by
   simp only [Measure_mul,Convolution_assoc]
  one_mul a:=by simp only [Measure_mul,Convolution_one_mul]
  mul_one a:=by simp only [Measure_mul,Convolution_mul_one]
  mul_comm  a b:=by simp only [Measure_mul, Convolution_Comm]
  natCast_zero :=by simp only [Convolution_natCast_zero]
  natCast_succ n:=by simp only [Convolution_NatCast, Measure_one,succ_nsmul]
  intCast_negSucc n:=by simp only [Convolution_IntCast, Measure_one, negSucc_zsmul,
    Convolution_NatCast]
  intCast_ofNat n :=by simp only [Convolution_IntCast, Measure_one, natCast_zsmul,
    Convolution_NatCast]

variable [Algebra ℤ_[p] E] [ContinuousConstSMul ℤ_[p] E][CompleteSpace E]
noncomputable instance : Algebra ℤ_[p]  D(ℤ_[p],E) :=by
 refine Algebra.ofModule' ?_ ?_
 intro x s
 calc
    _=Convolution (x•(Measure_One (p:=p))) s :=by rfl
    _= _ :=by
      unfold  Convolution Measure_One
      ext n
      simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.smul_apply, ContinuousMap.coe_mk, Function.comp_apply, zero_add]
      rw[← (ContinuousLinearMap.map_smul_of_tower s x n)]
      refine DFunLike.congr rfl rfl
 intro x s
 calc
    _=Convolution s (x•(Measure_One (p:=p)))  :=by rfl
    _= _ :=by
      unfold  Convolution Measure_One
      ext n
      simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.smul_apply, ContinuousMap.coe_mk, add_zero]
      exact rfl


noncomputable instance : Algebra E  D(ℤ_[p],E) :=by
 refine Algebra.ofModule' ?_ ?_
 intro x s
 calc
    _=Convolution (x•(Measure_One (p:=p))) s :=by rfl
    _= _ :=by
      unfold  Convolution Measure_One
      ext n
      simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.smul_apply, ContinuousMap.coe_mk, Function.comp_apply, zero_add]
      rw[← (ContinuousLinearMap.map_smul_of_tower s x n)]
      refine DFunLike.congr rfl rfl
 intro x s
 calc
    _=Convolution s (x•(Measure_One (p:=p)))  :=by rfl
    _= _ :=by
      unfold  Convolution Measure_One
      ext n
      simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.smul_apply, ContinuousMap.coe_mk, add_zero]
      exact rfl

omit [Algebra ℤ_[p] E] [ContinuousConstSMul ℤ_[p] E] [CompleteSpace E]
lemma Algebra_map (s:E): algebraMap  E  D(ℤ_[p],E) s =s• 1 :=by
  exact rfl

end PadicInt
