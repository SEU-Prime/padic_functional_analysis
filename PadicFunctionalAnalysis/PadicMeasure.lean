import PadicFunctionalAnalysis.PadicLim
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra

open Filter Finset

variable (p : ℕ) [hp : Fact p.Prime]{E : Type*}
variable [NormedCommRing E]

namespace PadicInt

lemma Continuous_At (g : C(ℤ_[p], E)) :
    Continuous (fun b => g.comp ⟨fun (x : ℤ_[p]) => x + b, continuous_add_right b⟩) := by
  refine (continuous_iff_continuousAt.mpr fun x => ContinuousAt.tendsto
  (NormedAddCommGroup.tendsto_nhds_nhds.mpr fun s hs => ?_) )
  choose e se hsw using (ContinuousMap.uniform_continuity g s hs)
  refine ⟨e, ⟨se , fun x' fs =>(ContinuousMap.norm_lt_iff _ hs).mpr fun m => ?_ ⟩⟩
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,← dist_eq_norm]
  refine hsw (by simpa [dist_eq_norm, add_sub_add_left_eq_sub] using fs)

noncomputable def Convolution : D(ℤ_[p], E) → D(ℤ_[p], E) → D(ℤ_[p], E)
| μ_1 ,μ_2 => {
  toFun g:=μ_2 ⟨fun b => μ_1 (g.comp ⟨fun(x : ℤ_[p])=> x + b ,
    (continuous_add_right b)⟩ ), Continuous.comp' μ_1.2 (Continuous_At _ _)⟩
  map_add' x y:=by
    simp only [ContinuousMap.add_comp, map_add]
    rw[← ContinuousLinearMap.map_add ]
    refine DFunLike.congr rfl rfl
  map_smul' a b :=by
    simp only [ContinuousMap.smul_comp, ← map_smul,RingHom.id_apply]
    refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
    simp only [map_smul, smul_eq_mul, ContinuousMap.coe_mk, ContinuousMap.coe_smul,Pi.smul_apply]
  cont :=by
    refine Continuous.comp' μ_2.2 (continuous_iff_continuousAt.mpr fun x =>
     ContinuousAt.tendsto (NormedAddCommGroup.tendsto_nhds_nhds.mpr fun s rs => ?_))
    obtain ⟨h1,sh,use⟩:=NormedAddCommGroup.tendsto_nhds_nhds.mp (Continuous.tendsto' μ_1.2 0 0 (ContinuousLinearMap.map_zero μ_1)) s rs
    refine  ⟨h1,⟨sh,fun e se => (ContinuousMap.norm_lt_iff _ rs).mpr fun x_1 => ?_⟩⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk,← ContinuousLinearMap.map_sub]
    simp only [sub_zero, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      ContinuousLinearMap.coe_coe] at use
    refine use _ ((ContinuousMap.norm_lt_iff _ sh).mpr fun x_2 => by simpa [ContinuousMap.sub_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk] using  lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (e - x) (x_2 + x_1)) se)
  }


@[simp]
theorem Convolution_left_distrib  (μ_1 μ_2 μ_3 :  D(ℤ_[p], E)):
 Convolution p μ_1 (μ_2 +μ_3) = Convolution p μ_1 μ_2
+ Convolution p μ_1 μ_3 :=rfl

@[simp]
theorem Convolution_assoc  (μ_1 μ_2 μ_3 :  D(ℤ_[p], E))
: Convolution p (Convolution p μ_1 μ_2)  μ_3= Convolution p μ_1 (Convolution p μ_2 μ_3 ) := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [Convolution, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.comp_assoc]
  refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
  simp only [ContinuousMap.coe_mk]
  refine DFunLike.congr rfl (ContinuousMap.ext fun y => ?_)
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  refine DFunLike.congr rfl (ContinuousMap.ext fun z => ?_)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  ring_nf

noncomputable def Measure_One : D(ℤ_[p], E) where
    toFun x:= x 0
    map_add' a b:=by rfl
    map_smul' a b:=by rfl
    cont :=by
      exact continuous_eval_const 0

noncomputable instance : Mul D(ℤ_[p], E) where
  mul x y := Convolution p x y

@[simp]
theorem Measure_mul {x y : D(ℤ_[p], E)}: x * y = Convolution p x y := rfl

noncomputable instance :  One D(ℤ_[p], E)  where
  one := Measure_One p

@[simp]
theorem Measure_one : (1: D(ℤ_[p], E))=Measure_One p := rfl

@[simp]
theorem Convolution_one_mul(μ_1 : D(ℤ_[p], E)) :  Convolution p 1 μ_1 =
 μ_1 := by
  simp only [Convolution, Measure_one]
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [Measure_One, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_add]

@[simp]
theorem Convolution_mul_one(μ_1 : D(ℤ_[p], E)) :  Convolution p μ_1 1=
 μ_1 := by
  simp only [Convolution, Measure_one]
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [Measure_One, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.coe_mk, add_zero]
  refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]

@[simp]
theorem Convolution_mul_zero(μ_1 : D(ℤ_[p], E)) :  Convolution p μ_1 0  =0
 :=by simpa [Convolution] using (ContinuousLinearMap.ext fun f =>
   (by simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, zero_apply]))

noncomputable instance : NatCast D(ℤ_[p], E)  where
  natCast n := n • 1

@[simp]
theorem Convolution_NatCast {n : ℕ} : (n: D(ℤ_[p], E)) = n • 1 :=by rfl

noncomputable instance : IntCast D(ℤ_[p], E)  where
  intCast n := n • 1

@[simp]
theorem Convolution_IntCast {n : ℤ}: (n: D(ℤ_[p], E)) = n • 1 :=by rfl

lemma Mul_neg (f : C(ℤ_[p], ℤ_[p])) (n : ℕ) : (- (n + 1 : ℕ) : ℤ) • Measure_One p f =
- ((n + 1 : ℕ) • (Measure_One p f)) := neg_smul ((n +1 :ℕ) :ℤ) (Measure_One p f)

@[simp]
theorem Convolution_natCast_zero : (0 : ℕ ) =(0 : D(ℤ_[p], E))
 :=Eq.symm (ContinuousLinearMap.ext fun x => by simp only
[zero_apply, Convolution_NatCast, Measure_one, zero_nsmul])


@[simp]
theorem Convolution_natCast_succ {n : ℕ} : (((n + 1) : ℕ) : D(ℤ_[p], E)) =(n : D(ℤ_[p], E)) + 1
:= by simpa[Convolution_NatCast, Measure_one] using succ_nsmul (Measure_One p) n

variable [IsUltrametricDist E] [Nontrivial E]

lemma  Double_Riemman_Sum (μ_1 μ_2:  D(ℤ_[p], E))(f :  C(ℤ_[p], E)) (ε :ℝ) (hε : ε > 0) : ∃ N:ℕ ,∀ n≥ N,
‖∑ x :Fin (p^n), ∑ y : Fin (p^n) , f (x + y) * (Restriction p (PadicBasis p n y)  μ_1) 1
 * (Restriction p (PadicBasis p n x)  μ_2) 1 - Convolution p μ_1 μ_2 f‖ < ε :=by
  obtain ⟨h2,sh2,use2⟩:=(NormedAddCommGroup.tendsto_nhds_nhds.mp
   (Continuous.tendsto' μ_2.2 0 0 (ContinuousLinearMap.map_zero μ_2))) ε hε
  obtain ⟨h1,sh1,use1⟩:=NormedAddCommGroup.tendsto_nhds_nhds.mp
    (Continuous.tendsto' μ_1.2 0 0 (ContinuousLinearMap.map_zero μ_1)) h2 sh2
  simp at use1 use2
  obtain⟨e,se,hsw⟩:=(ContinuousMap.uniform_continuity f h1 sh1)
  simp[dist_eq_norm] at hsw
  obtain ⟨ms, hm1⟩ := exists_pow_neg_lt p se
  refine ⟨ms,fun n hn => ?_⟩
  simp only [Convolution, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw[Mea_decompose p n μ_2 _, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.Nonarchimedean univ_nonempty fun i si => ?_
  rw[show (⟨fun b => μ_1 (f.comp ⟨fun(x : ℤ_[p])=> x + b , (continuous_add_right b)⟩ ), Continuous.comp' μ_1.2 (Continuous_At _ _)⟩ :C(ℤ_[p] , E))
  =∑ i :Fin (p^n), ⟨fun b => μ_1 (Padic_cover p n i • (f.comp ⟨fun(x : ℤ_[p])=> x + b ,
  (continuous_add_right b)⟩) ), Continuous.comp' μ_1.2 (Continuous.comp' (continuous_const_smul (Padic_cover p n i (E:=E)))
  (Continuous_At _ _))⟩ by refine (ContinuousMap.ext fun t => by
  simp only [ContinuousMap.coe_mk, smul_eq_mul, ContinuousMap.coe_sum, Fintype.sum_apply,
  Mea_decompose p n μ_1 ( f.comp ⟨fun(x : ℤ_[p])=> x + _ ,(continuous_add_right _)⟩)]) , smul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.Nonarchimedean univ_nonempty fun j sj => ?_
  simp only [Restriction, Mul_measure_by_continuous_function, TopologicalSpace.Clopens.coe_mk,
    smul_eq_mul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, one_mul]
  rw[← smul_eq_mul (f (_ + _ ) * μ_1 (_)), ← map_smul _, ← map_sub]
  refine use2 _ ?_
  rw[← smul_eq_mul (f (_ + _ ) ), ← map_smul _]
  refine (ContinuousMap.norm_lt_iff _ sh2 ).mpr fun t => ?_
  simp only [map_smul, smul_eq_mul, ContinuousMap.sub_apply, ContinuousMap.coe_smul,
    ContinuousMap.coe_mk, Pi.smul_apply, ContinuousMap.mul_apply]
  rw[mul_right_comm (f (_ + _ )) _  _ ,← smul_eq_mul _ (μ_1 _),← smul_eq_mul _ (μ_1 (_)), ← map_smul _,← map_smul _,← map_sub μ_1 _ _]
  refine use1 _ ((ContinuousMap.norm_lt_iff _ sh1 ).mpr fun t' => ?_)
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one,
    mul_zero, ite_smul, zero_smul, TopologicalSpace.Clopens.coe_mk, one_smul,
    ContinuousMap.sub_apply]
  rcases (eq_or_ne ((toZModPow n) t) i) with i1|i2
  rcases (eq_or_ne ((toZModPow n) t') j) with j1|j2
  · have ht : t ∈ (PadicBasis p n i : Set ℤ_[p]) := by
      change toZModPow n t = (i : ZMod (p ^ n))
      simpa using i1
    have ht' : t' ∈ (PadicBasis p n j : Set ℤ_[p]) := by
      change toZModPow n t' = (j : ZMod (p ^ n))
      simpa using j1
    simp only [ht, ht', if_pos, ContinuousMap.coe_smul, ContinuousMap.coe_mk,
      Pi.smul_apply, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
      ContinuousMap.mul_apply, ContinuousMap.comp_apply, one_mul]
    refine hsw (lt_of_le_of_lt (le_trans ?_ ((zpow_le_zpow_iff_right₀
       (show 1 < (p:ℝ)  by simpa using (Nat.Prime.one_lt hp.1))).mpr (show
       (- n : ℤ) ≤ (- ms : ℤ) by simpa using hn)) ) hm1)
    simp only[norm_le_pow_iff_mem_span_pow,← ker_toZModPow, RingHom.mem_ker,
     map_sub, map_add, map_natCast, j1, i1]
    ring
  · have ht' : t' ∉ (PadicBasis p n j : Set ℤ_[p]) := by
      intro h
      apply j2
      change t' ∈ Set.preimage (toZModPow n)
        ({(j : ZMod (p ^ n))} : Set (ZMod (p ^ n))) at h
      simpa using h
    have ht : t ∈ (PadicBasis p n i : Set ℤ_[p]) := by
      change toZModPow n t = (i : ZMod (p ^ n))
      simpa using i1
    simp [ht, ht', Padic_cover, sh1]
  · have ht : t ∉ (PadicBasis p n i : Set ℤ_[p]) := by
      intro h
      apply i2
      change t ∈ Set.preimage (toZModPow n)
        ({(i : ZMod (p ^ n))} : Set (ZMod (p ^ n))) at h
      simpa using h
    simp [ht, Padic_cover, sh1]

@[simp]
theorem Convolution_Comm ( μ_1 μ_2 : D(ℤ_[p], E)):  Convolution p μ_1 μ_2 = Convolution p μ_2 μ_1 := by
  refine ContinuousLinearMap.ext fun f => ?_
  choose N1 HN1 using (Double_Riemman_Sum p (μ_1) (μ_2) f)
  choose N2 HN2 using (Double_Riemman_Sum p (μ_2) (μ_1) f)
  by_contra ha
  apply lt_irrefl ‖(Convolution p μ_1 μ_2) f - (Convolution p μ_2 μ_1) f‖
  let S:=(max (N1 (‖ (Convolution p μ_1 μ_2) f- (Convolution p μ_2 μ_1) f‖ / 2)  (half_pos (norm_sub_pos_iff.mpr ha)))
   (N2 (‖(Convolution p μ_1 μ_2) f- (Convolution p μ_2 μ_1) f‖ / 2)  (half_pos (norm_sub_pos_iff.mpr ha))))
  have n11 := HN1 (‖ (Convolution p μ_1 μ_2) f- (Convolution p μ_2 μ_1) f‖ / 2)  (half_pos (norm_sub_pos_iff.mpr ha))
   S (Nat.le_max_left _ _)
  have n12 := HN2 (‖ (Convolution p μ_1 μ_2) f- (Convolution p μ_2 μ_1) f‖ / 2)  (half_pos (norm_sub_pos_iff.mpr ha))
   S  (Nat.le_max_right _ _)
  nth_rw 2[← add_halves (‖(Convolution p μ_1 μ_2) f - (Convolution p μ_2 μ_1) f‖ )]
  refine lt_of_le_of_lt ?_ (add_lt_add n11 n12)
  nth_rw 1 [← sub_add_sub_cancel _  (∑ x :Fin (p ^ S), (∑ y : Fin (p ^ S) , f (x + y) * (Restriction p (PadicBasis p S y) μ_2) 1 *
(Restriction p (PadicBasis p S x) μ_1) 1)) _]
  rw[norm_sub_rev]
  refine le_trans (norm_add_le _ _) (add_le_add_left (le_of_eq (congrArg norm (sub_right_inj.mpr ?_))) _)
  rw[sum_comm]
  refine Finset.sum_congr rfl fun x hx => (Finset.sum_congr rfl fun y hy => by ring_nf)


@[simp]
theorem Convolution_zero_mul(μ_1 :  D(ℤ_[p], E)) :  Convolution p 0 μ_1 =0
 :=by
  simp only [Convolution_Comm, Convolution_mul_zero]

@[simp]
theorem Convolution_right_distrib  (μ_1 μ_2 μ_3 :  D(ℤ_[p], E))
:  Convolution p (μ_2 + μ_3) μ_1 = Convolution p μ_2 μ_1 + Convolution p μ_3 μ_1 :=by
  rw[Convolution_Comm ,Convolution_left_distrib,Convolution_Comm ,Convolution_Comm p μ_1 μ_3]

noncomputable instance PadicMeasureRing : CommRing D(ℤ_[p], E) where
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

noncomputable instance : Algebra ℤ_[p] D(ℤ_[p], E) :=by
  refine Algebra.ofModule' (fun x s => (ContinuousLinearMap.ext fun f => ?_)) (fun x s => (ContinuousLinearMap.ext fun f => ?_))
  simp only [Measure_one, Measure_One, Measure_mul, Convolution, ContinuousLinearMap.coe_smul',
  ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
  ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_add,← (ContinuousLinearMap.map_smul_of_tower s x f)]
  refine DFunLike.congr rfl rfl
  simp only [Measure_one, Measure_One, Measure_mul, Convolution, ContinuousLinearMap.coe_smul',
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    ContinuousMap.coe_mk, add_zero]
  rfl

noncomputable instance : Algebra E D(ℤ_[p], E) :=by
  refine Algebra.ofModule' (fun x s => (ContinuousLinearMap.ext fun f => ?_)) (fun x s => (ContinuousLinearMap.ext fun f => ?_))
  simp only [Measure_one, Measure_One, Measure_mul, Convolution, ContinuousLinearMap.coe_smul',
  ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
  ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_add,← (ContinuousLinearMap.map_smul_of_tower s x f)]
  refine DFunLike.congr rfl rfl
  simp only [Measure_one, Measure_One, Measure_mul, Convolution, ContinuousLinearMap.coe_smul',
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    ContinuousMap.coe_mk, add_zero]
  rfl

omit [Algebra ℤ_[p] E] [ContinuousConstSMul ℤ_[p] E] [CompleteSpace E]
lemma Algebra_map (s:E): algebraMap E D(ℤ_[p], E) s = s • 1 := rfl

end PadicInt
