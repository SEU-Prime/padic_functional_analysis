import PadicFunctionalAnalysis.PadicMeasure
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra



open Filter

variable(p : ℕ)[hp : Fact p.Prime]{E :Type*}[NormedCommRing E]
[IsUltrametricDist E][NormMulClass E][Nontrivial E]

namespace PadicInt

noncomputable def G_action :ℤ_[p] →* (D(ℤ_[p], E)) →ₐ[E]
(D(ℤ_[p], E)) where
  toFun c := {
    toFun μ:=⟨⟨⟨fun (f : C(ℤ_[p],E)) => μ (f.comp (c • ContinuousMap.id ℤ_[p])),
     fun _ _ => by simp only [ContinuousMap.add_comp, map_add]⟩,
     fun _ _ =>id (Eq.symm ((ContinuousLinearMap.map_smul_of_tower μ _  _).symm))⟩, by simpa using
      (Continuous.comp μ.2 (ContinuousMap.continuous_precomp (c • ContinuousMap.id ℤ_[p])))⟩
    map_add' _ _:=rfl
    map_mul' _ _ :=by
      refine Eq.symm (ContinuousLinearMap.ext fun _ => ?_)
      simp only [Measure_mul, Convolution,ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      refine DFunLike.congr rfl (ContinuousMap.ext fun _ => ?_)
      simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
        ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul]
      refine DFunLike.congr rfl (ContinuousMap.ext fun _ => ?_)
      simp only [ContinuousMap.coe_mk, Pi.smul_apply, id_eq, smul_eq_mul,
        ContinuousMap.comp_apply, ContinuousMap.coe_smul, ContinuousMap.coe_id,
        LeftDistribClass.left_distrib]
    map_one':= Eq.symm (ContinuousLinearMap.ext fun _ => by simp only [Measure_one, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Measure_One,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
      ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul, mul_zero])
    map_zero' := Eq.symm (ContinuousLinearMap.ext fun _ => by simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk])
    commutes' s:= Eq.symm (ContinuousLinearMap.ext fun _ => by  simp only [Algebra_map, Measure_one,
      Measure_One, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
      ContinuousMap.coe_id, id_eq, mul_zero])
  }
  map_one' := sorry
  map_mul' := sorry


noncomputable def Add_action (b : ℤ_[p]): D(ℤ_[p], E) →ₗ[E] D(ℤ_[p], E) where
  toFun μ:= ⟨⟨⟨fun (f : C(ℤ_[p],E)) => μ (f.comp ⟨fun (x : ℤ_[p]) => x + b , by exact continuous_add_right b ⟩),
  fun _ _ => by simp⟩, fun _ _ =>id (Eq.symm ((ContinuousLinearMap.map_smul_of_tower μ _  _).symm))⟩, by simpa using
  (Continuous.comp μ.2 (ContinuousMap.continuous_precomp { toFun := fun x ↦ x + b, continuous_toFun := continuous_add_right b }))⟩
  map_add' _ _ := (ContinuousLinearMap.ext fun _ => by simp)
  map_smul' _ _:= (ContinuousLinearMap.ext fun _ => by simp)

noncomputable def varphi : D(ℤ_[p],E) →ₐ[E] D(ℤ_[p], E) := (G_action p p)
--Restriction p (PadicBasis p n i)
variable [Nontrivial E]
lemma measure_sum (μ : D(ℤ_[p],E)) : ∑ (c :Fin p), (Restriction p
(PadicBasis p 1 ↑c) μ) = μ :=by
  refine ContinuousLinearMap.ext fun f => ?_
  simp[Restriction, Mul_measure_by_continuous_function, ← map_sum]
  refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
  nth_rw 2 [(Fun_decompose p 1 f)]
  simpa using (Finset.sum_equiv (finCongr (Eq.symm (Nat.pow_one p)))
  (fun i ↦ ⟨fun s => by simp,fun s => by simp⟩) (fun i hi => by simp[mul_comm]))

noncomputable def Measure_decomposition_0 : D(ℤ_[p], E) ≃ Π (i : Fin p), (⊤ : Set _).image
 (Restriction p (E:= E) (PadicBasis p 1 i))  where
  toFun μ := fun i  => ⟨(Restriction p (E:= E) (PadicBasis p 1 i)) μ  , by simp⟩
  invFun μ := ∑ (i :Fin p) , μ i
  left_inv μ := by nth_rw 2 [← (measure_sum p μ)]
  right_inv μ := by
    refine funext fun i => ?_
    refine SetCoe.ext ?_
    simp
    refine ContinuousLinearMap.ext fun f => ?_
    simp[Restriction, Mul_measure_by_continuous_function]
    have :=(μ i).2
    simp at this
    choose u su using this
    have (a : Fin p) {f}: (μ a).1 (f * (⟨Set.indicator (PadicBasis p 1 i) 1,
      IsClopen.continuous_indicator (PadicBasis p 1 i).2 continuous_one⟩))= if h: a = i then (μ i).1 f else 0 :=by
      have :=(μ a).2
      simp at this
      choose m sm using this
      rcases (eq_or_ne a i) with j1|j2
      rw[j1]
      simp[Set.top_eq_univ, TopologicalSpace.Clopens.coe_mk, ↓reduceDIte, ← su, Restriction, Mul_measure_by_continuous_function]
      refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
      simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk]
      refine IsIdempotentElem.mul_mul_self ?_ (f x)
      simp[Set.indicator,IsIdempotentElem]
      simp[← sm, Restriction, Mul_measure_by_continuous_function,j2]
      have {a}(μ : D(ℤ_[p], E))(ha: a=0) : μ a = 0 :=by simp only [ha, map_zero]
      refine this _ (ContinuousMap.ext fun x => ?_)
      simp
      refine Or.symm (Decidable.not_or_of_imp fun t => (Or.symm (Or.intro_left (f x = 0) ?_)))
      simp only [t]
      by_contra sl
      rw[Nat.pow_one] at sl
      exact j2 (PadicInt.Fin_Mod_equiv p sl)
    simp at this
    simp[this, ←su, Restriction, Mul_measure_by_continuous_function]


lemma fun_l0 (i : Fin p) {b} (h : b ∈ (PadicBasis p 1 i)): ‖(b.1 - i) / ↑p‖ ≤ 1 :=by
  simpa[norm_div, Padic.norm_p, div_inv_eq_mul , Eq.symm (inv_mul_cancel₀ (Ne.symm (NeZero.ne' (p:ℝ))))]  using (mul_le_mul_of_nonneg
  (by simpa[PadicBasis, TopologicalSpace.Clopens.mem_mk, Basis_Equiv] using h)  (Std.IsPreorder.le_refl _) (norm_nonneg _) (Nat.cast_nonneg' _))

noncomputable def fun_l1 (i :Fin p)(g:C(ℤ_[p], E)):C(ℤ_[p],E) where
  toFun :=
    letI {b}:Decidable (b ∈ (PadicBasis p 1 i)) :=
      Classical.propDecidable (b ∈ (PadicBasis p 1 i))
    ( Set.indicator (PadicBasis p 1 i)
     (fun b ↦ if a:(b ∈ (PadicBasis p 1 i)) then g ⟨(b.1-i.1)/p,fun_l0 p i a⟩ else 0))
  continuous_toFun :=by
    refine continuous_indicator (fun a ha => by simp only [SetLike.coe,isClopen_iff_frontier_eq_empty.mp
    (PadicBasis p 1 i).2,Set.mem_empty_iff_false] at ha) (continuousOn_of_forall_continuousAt
    fun x hx => NormedAddCommGroup.tendsto_nhds_nhds.mpr fun ε hε => ?_)
    obtain⟨e,se,hsw⟩:=(ContinuousMap.uniform_continuity g ε hε)
    simp[NormedAddGroup.dist_eq] at hsw
    refine  ⟨((min 1 e )/p) ,⟨div_pos (by simpa [gt_iff_lt, lt_inf_iff, zero_lt_one, true_and]
    using se) (Nat.cast_pos.mpr (Nat.pos_of_neZero p)), fun x' hx' => ?_⟩⟩
    have: x' ∈ PadicBasis p 1 ↑i :=by
      simp only [TopologicalSpace.Clopens.mem_mk, Basis_Equiv, Nat.cast_one, Int.reduceNeg,
         Set.mem_setOf_eq]
      refine le_trans (show ‖x' - i‖ ≤ max ‖x - i‖ ‖x'- x‖ by simpa using (nonarchimedean (x - (i.1 : ℤ_[p])) (x' - x))) (max_le ?_ (le_of_lt (lt_of_lt_of_le hx' (
        (div_le_iff₀' (Nat.cast_pos.mpr (Nat.pos_of_neZero p))).mpr (by simp[(mul_inv_eq_one₀ (Ne.symm (NeZero.ne' (p:ℝ)))).mpr rfl])))))
      rw[(closure_eq_iff_isClosed.mpr (by simpa only [TopologicalSpace.Clopens.coe_mk] using
        (PadicBasis p 1 i.1).2.1)), PadicBasis ,TopologicalSpace.Clopens.coe_mk, Basis_Equiv ,
      Nat.cast_one, Set.mem_setOf_eq]  at hx
      exact hx
    simp only [show  x ∈ PadicBasis p 1 ↑i by simpa only [SetLike.coe,(closure_eq_iff_isClosed.mpr (PadicBasis p 1 _).2.1)] using hx, this,
    ↓reduceDIte]
    sorry
    /-refine hsw ?_
    simp only [← padic_norm_e_of_padicInt, coe_sub, div_sub_div_same, norm_div, Padic.norm_p, div_inv_eq_mul,
    sub_sub_sub_cancel_right ]
    rw[← coe_sub,padic_norm_e_of_padicInt]
    refine lt_of_le_of_lt'  (min_le_right 1 e) (by simpa only [div_mul_cancel₀ (min 1 e) (Ne.symm (NeZero.ne' (p:ℝ)))] using
    (mul_lt_mul_of_pos_of_nonneg' hx' (Preorder.le_refl _) (Nat.cast_pos.mpr (Nat.pos_of_neZero p)) (le_of_lt (div_pos
    (by simpa [gt_iff_lt, lt_inf_iff, zero_lt_one, true_and] using se) (Nat.cast_pos.mpr (Nat.pos_of_neZero p))))))
-/

noncomputable def fun_l2 (i : Fin p): C(ℤ_[p],E) →L[E] C(ℤ_[p],E)  where
  toFun g:= fun_l1 p i g
  map_add' _ _ := by
    refine ContinuousMap.ext fun x => ?_
    simp only [fun_l1, TopologicalSpace.Clopens.coe_mk, TopologicalSpace.Clopens.mem_mk,
      Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.add_apply, ContinuousMap.coe_mk]
    rcases (Classical.em ((toZModPow 1) x = ↑↑i )) with A|B
    · simp only [Set.mem_preimage, A, Set.mem_singleton_iff, Set.indicator_of_mem, ↓reduceDIte]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, B, not_false_eq_true,
      Set.indicator_of_notMem, add_zero]
  map_smul' _ _:=by
    refine ContinuousMap.ext fun x => ?_
    simp[fun_l1]
    rcases (Classical.em ((toZModPow 1) x = ↑↑i)) with A|B
    simp[A]
    simp[B]
  cont :=by
    refine continuous_iff_continuousAt.mpr fun x => (NormedAddCommGroup.tendsto_nhds_nhds.mpr
    fun s rs => ⟨s,⟨rs,fun x' hx => (ContinuousMap.norm_lt_iff _ rs).mpr
    fun y => ?_ ⟩⟩)
    simp[fun_l1]
    rcases (Classical.em ((toZModPow 1) y = ↑↑i)) with A|B
    simpa[A, ↓reduceIte, TopologicalSpace.Clopens.mem_mk, ↓reduceDIte] using
    ((ContinuousMap.norm_lt_iff _ rs).mp hx _)
    simpa[B, ↓reduceIte, TopologicalSpace.Clopens.mem_mk, ↓reduceDIte]

noncomputable def fun_l3 (i : Fin p) (μ : D(ℤ_[p], E)): D(ℤ_[p],E) where
  toFun g :=  μ.1 (fun_l2 p i g)
  map_add' _ _:= by simp
  map_smul' _ _:= by simpa only[← map_smul] using (DFunLike.congr rfl (by simp))
  cont := Continuous.comp' μ.2 (ContinuousLinearMap.continuous (fun_l2 p _))

lemma Fin_have {x} (i :Fin p) : (toZModPow 1) ((p : ℤ_[p]) * x + (i.1 : ℤ_[p])) = ↑↑i :=by
  simpa only [map_add, map_mul, map_natCast, add_eq_right]
  using mul_eq_zero_of_left (by rw[Nat.pow_one p]; exact ZMod.natCast_self p) ((toZModPow 1) x)

noncomputable def fun_equiv (i : Fin p) : (⊤ : Set _).image
 (Restriction p (E:= E) (PadicBasis p 1 i)) ≃ (⊤ : Set _).image
 ((Add_action p i) ∘ (varphi p (E:= E))) where
  toFun μ :={
    val :=  μ.1
    property :=by
      simp
      rcases μ with ⟨l1,kl2⟩
      choose j hj using (by simpa using kl2)
      use (fun_l3 p i j)
      simp[Restriction, Mul_measure_by_continuous_function,fun_l3, Add_action, varphi, G_action, fun_l2, fun_l1, ← hj]
      ext s
      refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
      simp only [ContinuousMap.coe_mk]
      rcases (Classical.em ((toZModPow 1) x = ↑↑i)) with A|B
      simp[A]
      refine DFunLike.congr rfl ?_
      refine ext ?_
      calc
        _ =(x-i).1 + i.1 :=by
          simp only [coe_add, coe_mul, coe_natCast, coe_sub]
          refine (add_left_inj _).mpr ?_
          refine mul_div_cancel_of_imp' fun s => (False.elim ((NeZero.natCast_ne p ℚ_[p]) s))
        _= _ :=by simp
      simp[B]
  }
  invFun μ:= {
    val :=  (Restriction p (E:= E) (PadicBasis p 1 i)) μ.1
    property :=by simp
  }
  left_inv μ :=by
    obtain ⟨μ , hmu⟩ := μ
    simp at hmu
    choose h1 h2 using hmu
    simp[← h2, Restriction]
    refine ContinuousLinearMap.ext fun f => ?_
    simp[Mul_measure_by_continuous_function]
    refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
    rcases (Classical.em ((toZModPow 1) x = ↑↑i )) with A|B
    simp[A]
    simp[B]
  right_inv μ := by
    obtain ⟨μ , hmu⟩ := μ
    simp at hmu
    choose h1 h2 using hmu
    simp[← h2, Add_action, varphi,  G_action]
    ext y
    simp[Restriction, Mul_measure_by_continuous_function]
    refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
    simp[Fin_have]

lemma Res_comp (i j : Fin p) {μ : D(ℤ_[p], E)} : (Restriction p (PadicBasis p 1 ↑i)) ((Restriction p (PadicBasis p 1 ↑j)) ((Add_action p (j.1 : ℤ_[p])) ((varphi p) μ))) =
  if i = j then  ((Add_action p (j.1 : ℤ_[p])) ((varphi p) μ)) else 0 := by
  sorry
/-ext f
  rcases eq_or_ne i j with j1|j2
  simp[j1, Restriction, Mul_measure_by_continuous_function, Add_action, varphi, G_action]
  refine DFunLike.congr rfl ?_
  ext x
  simp[(ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by simp), Set.indicator]
  simp[j2, Restriction, Mul_measure_by_continuous_function, Add_action, varphi, G_action]
  rw[← ContinuousLinearMap.map_zero μ]
  refine DFunLike.congr rfl ?_
  ext x
  simp[(ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by simp)]
  refine Or.symm (Or.intro_left _ ?_)
  by_contra ha
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub j.1 i.1 (p ^ 1)).mp (by simpa using ha)
  simp at this
  obtain ⟨a1, a2⟩ := this
  have f1 := Int.lt_of_le_of_lt (Int.sub_le_self (i.1 : ℤ) (Int.natCast_nonneg j.1)) (Int.ofNat_lt.mpr (i.2))
  have f2 : (i.1 : ℤ) -(j.1 : ℤ) > (- 1) * p := by
    have s1 : (i.1 : ℤ) - (j.1 : ℤ) ≥  (- 1) * (j.1 : ℤ) := by
      simp[(Int.natCast_nonneg i.1)]
    have s2 : (- 1) * (j.1 : ℤ) > (- 1) * p := by
      simp
    exact Int.lt_of_lt_of_le s2 s1
  simp only[a2] at f1 f2
  have : a1 = 0 := by
    have t1 : a1 < 1 := by
      nth_rw 2 [← mul_one (p : ℤ)] at f1
      exact lt_of_nsmul_lt_nsmul_right p f1
    have t2 : a1 > -1 := by
      rw[mul_comm (- 1)] at f2
      exact lt_of_nsmul_lt_nsmul_right p f2
    refine Eq.symm (Int.le_antisymm t2 (Int.le_iff_lt_add_one.mpr t1))
  rw[this] at a2
  simp at a2
  exact Ne.elim j2 (Fin.eq_of_val_eq (by simpa using Int.eq_of_sub_eq_zero a2))
-/


noncomputable def Measure_decomposition : D(ℤ_[p], E) ≃
 Π (i : Fin p), (⊤ : Set _).image ((Add_action p i) ∘ (varphi p (E:= E))) where
   toFun μ :=fun
     | a => fun_equiv p a ((Measure_decomposition_0 p μ) a)
   invFun s := (Measure_decomposition_0 p).symm fun a  => (fun_equiv p a).symm (s a)
   left_inv _ := by sorry
   right_inv f := by sorry
 /-  refine funext fun t => ?_
    ext m
    simp[Measure_decomposition_0, fun_equiv]
    have (i : Fin p) := (f i).2
    simp at this
    choose ht ft using this
    simp[← ft, Res_comp]
    rw[Fintype.sum_eq_single t]
    simp
    intro a ha
    simp[Ne.intro (id (Ne.symm ha))]-/



lemma Measure_sum (μ : D(ℤ_[p], E)) : μ = ∑ (i : Fin p) , Measure_decomposition p μ i  :=by
  nth_rw 1 [← measure_sum p μ]
  exact rfl


noncomputable def psi :D(ℤ_[p],E) →ₗ[E] D(ℤ_[p],E) where
   toFun μ:=fun_l3 p 0 μ
   map_add' _ _ := by
    simp[fun_l3, fun_l2, fun_l1]
    exact rfl
   map_smul' _ _ := by
    simp
    exact rfl

omit [NormMulClass E]
lemma varphi_is_inverse: (psi p (E :=E)) ∘ (varphi p (E :=E)) = id  :=by
  refine (funext fun c => (ContinuousLinearMap.ext fun f => ?_))
  simp only [psi, fun_l3, fun_l2, fun_l1,
  TopologicalSpace.Clopens.coe_mk, TopologicalSpace.Clopens.mem_mk,
  ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, varphi, G_action, AlgHom.coe_mk,
  RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, id_eq]
  refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
  have : (toZModPow 1) ((p: ℤ_[p]) * k) = 0 :=by simpa using Fin_have _ 0
  simp[this]
  refine DFunLike.congr rfl (ext ?_)
  simp
  sorry


lemma psi_comm_with_gamma (a:(ℤ_[p])ˣ): (G_action p a.1) ∘ (psi p) = (psi (p:=p))∘
(G_action p (E :=E) a.1):=by
  refine (funext fun c => (ContinuousLinearMap.ext fun f => ?_))
  simp only [G_action, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, psi,
    fun_l3, fun_l2, fun_l1, TopologicalSpace.Clopens.coe_mk,
    TopologicalSpace.Clopens.mem_mk, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_smul, ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul]
  refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
  simp
  rcases (Classical.em ((toZModPow 1) k = 0)) with j1|j2
  simp[j1]
  refine DFunLike.congr rfl (ext (by simpa only [coe_mul] using mul_div_assoc'  _ _ _))
  have : ¬  (toZModPow 1) (a.1 * k)  = 0 :=by
    simp only [map_mul]
    by_contra sa
    have :NoZeroDivisors (ZMod (p ^ 1)) :=by
      rw[(pow_one p)]
      exact IsLeftCancelMulZero.to_noZeroDivisors (ZMod p)
    simp only [mul_eq_zero] at sa
    rcases sa with j1|j3
    have : a.1 ∈ RingHom.ker (toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) :=by simpa using j1
    simp[ker_toZModPow] at this
    refine (not_isUnit_iff.mpr ((norm_lt_one_iff_dvd _).mpr (Ideal.mem_span_singleton.mp this))) (Units.isUnit a)
    exact j2 j3
  simp[Set.preimage ,Set.indicator, j2]
  intro sa
  simp only [map_mul] at this
  exact fun h ↦ False.elim ((this) sa)


noncomputable def Clopen_set_padic_nonunit :TopologicalSpace.Clopens ℤ_[p] :=⟨(nonunits ℤ_[p]),
⟨nonunits.isClosed, by simpa only [nonunits, not_isUnit_iff] using (isOpen_lt (continuous_norm)
(continuous_const))⟩⟩

noncomputable def Clopen_set_padic_unit :TopologicalSpace.Clopens ℤ_[p]  :=⟨{x | IsUnit x},
 isClopen_compl_iff.mp (Clopen_set_padic_nonunit p).2⟩


lemma lema_3 : id - ((varphi (p:=p) (E :=E)) ∘ (psi (p:=p ) (E :=E)))
= (Restriction p (E := E) (Clopen_set_padic_unit p)).1.1 :=by
  refine (funext fun c => (ContinuousLinearMap.ext fun f => ?_))
  simp[varphi, G_action, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, psi,
     fun_l3, fun_l2, fun_l1, ← map_sub, Restriction, Mul_measure_by_continuous_function]
  refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
  simp[Clopen_set_padic_unit]
  rcases (Classical.em ((toZModPow 1) k = 0)) with A|B
  have: ¬ IsUnit k :=by
    have := RingHom.mem_ker.mpr A
    simp[ker_toZModPow] at this
    refine not_isUnit_iff.mpr ((norm_lt_one_iff_dvd k).mpr (Ideal.mem_span_singleton.mp this))
  simp[A, Set.indicator, this]
  refine sub_eq_zero_of_eq (DFunLike.congr rfl (ext ?_))
  simp only [coe_mul, coe_natCast]
  refine Eq.symm (mul_div_cancel_of_imp' fun t => (False.elim ((NeZero.natCast_ne p ℚ_[p]) t)))
  have:  IsUnit k :=by
    by_contra ha
    have:=Ideal.mem_span_singleton.mpr ((norm_lt_one_iff_dvd k).mp (not_isUnit_iff.mp ha))
    rw[← (pow_one (p:ℤ_[p])),← ker_toZModPow] at this
    simp only [RingHom.mem_ker] at this
    exact B this
  simp[B,Set.indicator, this]


end PadicInt
