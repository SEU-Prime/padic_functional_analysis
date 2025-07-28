import PadicFunctionalAnalysis.PadicMeasure
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra


open Filter

variable(p : ℕ)[hp : Fact p.Prime]{E :Type*}[NormedCommRing E]
[IsUltrametricDist E][NormMulClass E][Nontrivial E]

namespace PadicInt

noncomputable def G_action(c:ℤ_[p]):(D(ℤ_[p],E)) →ₐ[E]
(D(ℤ_[p],E)) where
  toFun μ:=⟨⟨⟨fun (f : C(ℤ_[p],E)) => μ (f.comp (c•ContinuousMap.id ℤ_[p])),
   fun _ _ => by simp only [ContinuousMap.add_comp, map_add]⟩,
   fun _ _ =>id (Eq.symm ((ContinuousLinearMap.map_smul_of_tower μ _  _).symm))⟩, by simpa using
   (Continuous.comp μ.2 (ContinuousMap.continuous_precomp (c • ContinuousMap.id ℤ_[p])))⟩
  map_add' _ _:=rfl
  map_mul' a b :=by
    refine Eq.symm (ContinuousLinearMap.ext fun f => ?_)
    simp only [Measure_mul, Convolution,ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
      ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul]
    refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
    simp only [ContinuousMap.coe_mk, Pi.smul_apply, id_eq, smul_eq_mul,
      ContinuousMap.comp_apply, ContinuousMap.coe_smul, ContinuousMap.coe_id,
       LeftDistribClass.left_distrib]
  map_one':= Eq.symm (ContinuousLinearMap.ext fun f => by simp only [Measure_one, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Measure_One,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
    ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul, mul_zero])
  map_zero' := Eq.symm (ContinuousLinearMap.ext fun f => by simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk])
  commutes' s:= Eq.symm (ContinuousLinearMap.ext fun f => by  simp only [Algebra_map, Measure_one,
    Measure_One, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
    ContinuousMap.coe_id, id_eq, mul_zero])

noncomputable def varphi : (D(ℤ_[p],E)) →ₐ[E] (D(ℤ_[p],E)) := (G_action p p)

noncomputable def Clopen_set_padic_nonunit :TopologicalSpace.Clopens ℤ_[p] :=⟨(nonunits ℤ_[p]),
⟨nonunits.isClosed, by simpa only [nonunits, not_isUnit_iff] using (isOpen_lt (continuous_norm)
(continuous_const))⟩⟩

noncomputable def Clopen_set_padic_unit :TopologicalSpace.Clopens ℤ_[p]  :=⟨{x | IsUnit x},
 isClopen_compl_iff.mp (Clopen_set_padic_nonunit p).2⟩

lemma div_p_isInt (b:ℤ_[p])(nu:¬IsUnit b) :  ‖b.1 / ↑p‖ ≤ 1 :=by
  simpa[show (p:ℝ)⁻¹ * (p:ℝ) = 1 by refine inv_mul_cancel₀ (by simpa [ne_eq, Nat.cast_eq_zero]
  using (NeZero.ne p))] using  (mul_le_mul_of_nonneg ((norm_le_pow_iff_norm_lt_pow_add_one b (-1)).mpr
   (by simpa using not_isUnit_iff.mp nu)) (Preorder.le_refl (p:ℝ)) (norm_nonneg b) (Nat.cast_nonneg' p))

noncomputable def psi_function_1 (g:C(ℤ_[p], E)):C(ℤ_[p],E) where
  toFun :=
    letI {b}:Decidable (b ∈ (Clopen_set_padic_nonunit p)) :=
      Classical.propDecidable (b ∈ nonunits ℤ_[p])
    ( Set.indicator (Clopen_set_padic_nonunit p)
     (fun b ↦ if a:(b ∈ (Clopen_set_padic_nonunit p)) then g ⟨b.1/p,div_p_isInt p b a⟩ else 0))
  continuous_toFun :=by
    refine continuous_indicator (fun a ha => (by simp only [SetLike.coe,isClopen_iff_frontier_eq_empty.mp
    (Clopen_set_padic_nonunit (p:=p)).2,Set.mem_empty_iff_false] at ha)) (continuousOn_of_forall_continuousAt
    fun x hx=> NormedAddCommGroup.tendsto_nhds_nhds.mpr fun ε hε => ?_)
    obtain⟨e,se,hsw⟩:=(ContinuousMap.uniform_continuity g ε hε)
    simp[NormedAddGroup.dist_eq] at hsw
    refine  ⟨((min 1 e )/p) ,⟨div_pos (by simpa [gt_iff_lt, lt_inf_iff, zero_lt_one, true_and]
     using se) (Nat.cast_pos.mpr (Nat.pos_of_neZero p)), fun x' hx' => ?_⟩⟩
    simp only [show ¬IsUnit x by  simpa only [SetLike.coe,
    (closure_eq_iff_isClosed.mpr (Clopen_set_padic_nonunit (p := p)).2.1)] using hx,
    ↓reduceDIte,Clopen_set_padic_nonunit, TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff, show  ¬IsUnit x' by
    refine not_isUnit_iff.mpr (lt_of_le_of_lt (show ‖x'‖ ≤ max ‖x‖ ‖x'- x‖ by simpa
    using (nonarchimedean x (x' - x))) (max_lt (not_isUnit_iff.mp (by simpa only [SetLike.coe,
    (closure_eq_iff_isClosed.mpr (Clopen_set_padic_nonunit (p := p)).2.1)] using hx)) ((lt_inf_iff.mp (
    lt_of_le_of_lt' (div_nat_le_self_of_nonnneg (le_of_lt ((show 0 < min 1 e  by simpa [gt_iff_lt, lt_inf_iff, zero_lt_one,
      true_and] using se))) p) hx')).1))),not_false_eq_true, ↓reduceDIte]
    refine hsw ?_
    simp only [← padic_norm_e_of_padicInt, coe_sub, div_sub_div_same, norm_div, padicNormE.norm_p,
      div_inv_eq_mul]
    rw[← coe_sub,padic_norm_e_of_padicInt]
    refine lt_of_le_of_lt'  (min_le_right 1 e) (by simpa only[div_mul_cancel₀ (min 1 e) (Ne.symm (NeZero.ne' (p:ℝ)))] using
    (mul_lt_mul_of_pos_of_nonneg' hx' (Preorder.le_refl _) (Nat.cast_pos.mpr (Nat.pos_of_neZero p)) (le_of_lt (div_pos
    (by simpa [gt_iff_lt, lt_inf_iff, zero_lt_one, true_and] using se) (Nat.cast_pos.mpr (Nat.pos_of_neZero p))))))

noncomputable def psi_function: C(ℤ_[p],E) →L[E] C(ℤ_[p],E) where
  toFun g:=psi_function_1 p g
  map_add' _ _:=by
    refine ContinuousMap.ext fun x => ?_
    rcases (Classical.em (x ∈ nonunits ℤ_[p])) with A|B
    · simp only [psi_function_1, Clopen_set_padic_nonunit, TopologicalSpace.Clopens.coe_mk,
      TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff, ContinuousMap.add_apply,
      ContinuousMap.coe_mk, Set.indicator, A, ↓reduceIte, ↓reduceDIte]
    · simp only [psi_function_1, Clopen_set_padic_nonunit, TopologicalSpace.Clopens.coe_mk,
      TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff, ContinuousMap.add_apply,
      ContinuousMap.coe_mk, Set.indicator, B, ↓reduceIte, add_zero]
  map_smul' _ _:=by
    refine ContinuousMap.ext fun x => ?_
    simp only [psi_function_1, Clopen_set_padic_nonunit, TopologicalSpace.Clopens.coe_mk,
      TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.coe_mk, Set.indicator, RingHom.id_apply, mul_ite, mul_dite,
      mul_zero]
  cont :=by
    refine continuous_iff_continuousAt.mpr fun x => (NormedAddCommGroup.tendsto_nhds_nhds.mpr
    fun s rs => ⟨s,⟨rs,fun x' hx => (ContinuousMap.norm_lt_iff _ rs).mpr
    fun y => ?_ ⟩⟩)
    simp only [psi_function_1, Clopen_set_padic_nonunit, TopologicalSpace.Clopens.coe_mk,
    TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff, ContinuousMap.sub_apply,
    ContinuousMap.coe_mk, Set.indicator]
    rcases (Classical.em (y ∈ nonunits ℤ_[p])) with A|B
    simpa[A, ↓reduceIte, TopologicalSpace.Clopens.mem_mk, ↓reduceDIte] using
    ((ContinuousMap.norm_lt_iff _ rs).mp hx _)
    simpa[B, ↓reduceIte, TopologicalSpace.Clopens.mem_mk, ↓reduceDIte]

noncomputable def psi :D(ℤ_[p],E) →ₗ[E] D(ℤ_[p],E) where
   toFun a:={
    toFun g := a (psi_function p g)
    map_add' _ _:= by simp
    map_smul' _ _:= by
      simp only [← map_smul]
      refine (DFunLike.congr rfl (by simp only [map_smul, RingHom.id_apply]))
    cont := Continuous.comp' a.2 (ContinuousLinearMap.continuous (psi_function p))
  }
   map_add' _ _ := by
    simp
    exact rfl
   map_smul' _ _ := by
    simp
    exact rfl

omit [NormMulClass E]
lemma varphi_is_inverse: (psi p (E :=E)) ∘ (varphi p (E :=E)) = id  :=by
  refine (funext fun c => (ContinuousLinearMap.ext fun f => ?_))
  simp only [psi, psi_function, psi_function_1, Clopen_set_padic_nonunit,
  TopologicalSpace.Clopens.coe_mk, TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff,
  ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, varphi, G_action, AlgHom.coe_mk,
  RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, id_eq]
  refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
  simp only [TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff, ContinuousMap.comp_apply,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousMap.coe_mk, Set.indicator, mul_mem_nonunits_left p_nonnunit, ↓reduceIte, ↓reduceDIte]
  refine DFunLike.congr rfl (ext (Eq.symm (EuclideanDomain.eq_div_of_mul_eq_right
  (Ne.symm (NeZero.ne' _)) rfl)))


lemma psi_comm_with_gamma (a:(ℤ_[p])ˣ): (G_action p a.1) ∘ (psi p) = (psi (p:=p))∘
(G_action p (E :=E) a.1):=by
  refine (funext fun c => (ContinuousLinearMap.ext fun f => ?_))
  simp only [G_action, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, psi,
    psi_function, psi_function_1, Clopen_set_padic_nonunit, TopologicalSpace.Clopens.coe_mk,
    TopologicalSpace.Clopens.mem_mk, mem_nonunits_iff, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_smul, ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul]
  refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
  simp only [nonunits, TopologicalSpace.Clopens.mem_mk, Set.mem_setOf_eq, ContinuousMap.coe_mk,
    Set.indicator, Classical.ite_not, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
    ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul, IsUnit.mul_iff, Units.isUnit, true_and,
    coe_mul]
  rcases (Classical.em (IsUnit k)) with j1|j2
  simp only [j1, ↓reduceIte, IsUnit.mul_iff, Units.isUnit, and_self]
  simp only [j2, ↓reduceIte, TopologicalSpace.Clopens.mem_mk, Set.mem_setOf_eq, not_false_eq_true,
    ↓reduceDIte, IsUnit.mul_iff, Units.isUnit, and_false]
  refine DFunLike.congr rfl (ext (by simpa [coe_mul] using (mul_div_assoc' _ _ _)))



lemma lema_3 : id-(varphi (p:=p) (E :=E))∘(psi (p:=p ) (E :=E))
= Restriction p (Clopen_set_padic_unit p) :=by
  refine (funext fun c => (ContinuousLinearMap.ext fun f => ?_))
  simp only [varphi, G_action, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, psi,
    psi_function, psi_function_1, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, id_eq, Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
    ContinuousMap.coe_id, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_sub', Restriction,
    Mul_measure_by_continuous_function,← map_sub]
  refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
  simp only [Clopen_set_padic_nonunit, nonunits, TopologicalSpace.Clopens.coe_mk,
    TopologicalSpace.Clopens.mem_mk, Set.mem_setOf_eq, ContinuousMap.sub_apply,
    ContinuousMap.coe_mk, Set.indicator, Classical.ite_not, Clopen_set_padic_unit,
    ContinuousMap.mul_apply, Pi.ofNat_apply, mul_ite, mul_one, mul_zero]
  rcases (Classical.em (IsUnit k)) with A|B
  simp only [A, ↓reduceIte, sub_zero]
  simp only [B, ↓reduceIte, TopologicalSpace.Clopens.mem_mk, Set.mem_setOf_eq, not_false_eq_true,
    ↓reduceDIte]
  refine sub_eq_zero_of_eq (DFunLike.congr rfl (ext (by simpa only [coe_mul, coe_natCast] using (Eq.symm
   (IsUnit.mul_div_cancel (Ne.isUnit (Ne.symm (NeZero.ne' _))) _)))))

end PadicInt
