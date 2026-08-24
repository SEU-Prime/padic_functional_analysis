import PadicFunctionalAnalysis.PadicMeasure
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra



open Filter

variable (p : ℕ) [hp : Fact p.Prime] {E : Type*} [NormedCommRing E]
variable [IsUltrametricDist E] [NormMulClass E] [Nontrivial E]

namespace PadicInt

noncomputable def G_action :ℤ_[p] →* (D(ℤ_[p], E)) →ₐ[E]
(D(ℤ_[p], E)) where
  toFun c := {
    toFun μ:=⟨⟨⟨fun (f : C(ℤ_[p],E)) => μ (f.comp (c • ContinuousMap.id ℤ_[p])),
     fun _ _ => by simp only [ContinuousMap.add_comp, map_add]⟩,
     fun _ _ =>id (Eq.symm ((ContinuousLinearMap.map_smul_of_tower μ _  _).symm))⟩, by
       fun_prop⟩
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
  map_one' := by
    apply AlgHom.ext
    intro μ
    apply ContinuousLinearMap.ext
    intro f
    change μ (f.comp ((1 : ℤ_[p]) • ContinuousMap.id ℤ_[p])) = μ f
    simp
  map_mul' a b := by
    apply AlgHom.ext
    intro μ
    apply ContinuousLinearMap.ext
    intro f
    change μ (f.comp ((a * b) • ContinuousMap.id ℤ_[p])) =
      μ ((f.comp (a • ContinuousMap.id ℤ_[p])).comp
        (b • ContinuousMap.id ℤ_[p]))
    congr 1
    ext x
    simp [mul_assoc]


noncomputable def Add_action (b : ℤ_[p]): D(ℤ_[p], E) →ₗ[E] D(ℤ_[p], E) where
  toFun μ:= ⟨⟨⟨fun (f : C(ℤ_[p],E)) => μ (f.comp ⟨fun (x : ℤ_[p]) => x + b , by exact continuous_add_right b ⟩),
  fun _ _ => by simp⟩, fun _ _ =>id (Eq.symm ((ContinuousLinearMap.map_smul_of_tower μ _  _).symm))⟩, by
    fun_prop⟩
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
    classical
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
      intro sl
      apply j2
      apply PadicInt.Fin_Mod_equiv p
      have ht : (toZModPow 1) x = (a : ZMod (p ^ 1)) := by
        change (toZModPow 1) x ∈ ({(a : ZMod (p ^ 1))} : Set _) at t
        simpa only [Set.mem_singleton_iff] using t
      have hsl : (toZModPow 1) x = (i : ZMod (p ^ 1)) := by
        change (toZModPow 1) x ∈ ({(i : ZMod (p ^ 1))} : Set _) at sl
        simpa only [Set.mem_singleton_iff] using sl
      apply (ZMod.natCast_eq_natCast_iff a i p).2
      have hmod := (ZMod.natCast_eq_natCast_iff a i (p ^ 1)).1 (ht.symm.trans hsl)
      simpa only [Nat.pow_one] using hmod
    simp at this
    simp[this, ←su, Restriction, Mul_measure_by_continuous_function]


lemma fun_l0 (i : Fin p) {b : ℤ_[p]} (h : b ∈ PadicBasis p 1 i.1):
    ‖(b.1 - i) / ↑p‖ ≤ 1 :=by
  have hb : ‖b - (i : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    simpa [PadicBasis, TopologicalSpace.Clopens.mem_mk, Basis_Equiv] using h
  have hnorm : ‖b.1 - (i : ℚ_[p])‖ = ‖b - (i : ℤ_[p])‖ := by
    rw [← padic_norm_e_of_padicInt]
    rfl
  rw [norm_div, Padic.norm_p, hnorm, div_inv_eq_mul]
  calc
    ‖b - (i : ℤ_[p])‖ * (p : ℝ) ≤ (p : ℝ)⁻¹ * p :=
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg p)
    _ = 1 := inv_mul_cancel₀ (Ne.symm (NeZero.ne' (p : ℝ)))

noncomputable def fun_l1_arg (i : Fin p) (b : ℤ_[p])
    (h : b ∈ PadicBasis p 1 i.1) : ℤ_[p] :=
  ⟨(b.1 - (i : ℤ_[p]).1) / (p : ℚ_[p]), fun_l0 p i h⟩

noncomputable def fun_l1 (i :Fin p)(g:C(ℤ_[p], E)):C(ℤ_[p],E) where
  toFun := by
    classical
    exact Set.indicator (PadicBasis p 1 i.1)
      (fun b ↦ if a : b ∈ PadicBasis p 1 i.1 then g (fun_l1_arg p i b a) else 0)
  continuous_toFun :=by
    refine continuous_indicator (fun a ha => by simp only [SetLike.coe,isClopen_iff_frontier_eq_empty.mp
    (PadicBasis p 1 i).2,Set.mem_empty_iff_false] at ha) (continuousOn_of_forall_continuousAt
    fun x hx => NormedAddCommGroup.tendsto_nhds_nhds.mpr fun ε hε => ?_)
    obtain⟨e,se,hsw⟩:=(ContinuousMap.uniform_continuity g ε hε)
    simp[NormedAddGroup.dist_eq] at hsw
    refine  ⟨((min 1 e )/p) ,⟨div_pos (by simpa [gt_iff_lt, lt_inf_iff, zero_lt_one, true_and]
    using se) (Nat.cast_pos.mpr (Nat.pos_of_neZero p)), fun x' hx' => ?_⟩⟩
    have: x' ∈ PadicBasis p 1 ↑i :=by
      refine (Set.ext_iff.mp (Basis_Equiv p 1 (i : ℕ)) x').mpr ?_
      simp only [Set.mem_setOf_eq, Nat.cast_one, Int.reduceNeg, zpow_neg, zpow_one]
      refine le_trans (show ‖x' - i‖ ≤ max ‖x - i‖ ‖x'- x‖ by simpa using (nonarchimedean (x - (i.1 : ℤ_[p])) (x' - x))) (max_le ?_ (le_of_lt (lt_of_lt_of_le hx' (
        (div_le_iff₀' (Nat.cast_pos.mpr (Nat.pos_of_neZero p))).mpr (by simp[(mul_inv_eq_one₀ (Ne.symm (NeZero.ne' (p:ℝ)))).mpr rfl])))))
      have hxmem : x ∈ (PadicBasis p 1 i : Set ℤ_[p]) :=
        (closure_minimal Set.Subset.rfl (PadicBasis p 1 i).2.1) hx
      have hxnorm := (Set.ext_iff.mp (Basis_Equiv p 1 (i : ℕ)) x).mp hxmem
      simpa only [Set.mem_setOf_eq, Nat.cast_one, Int.reduceNeg, zpow_neg, zpow_one] using hxnorm
    have hxmem : x ∈ PadicBasis p 1 i :=
      (closure_minimal Set.Subset.rfl (PadicBasis p 1 i).2.1) hx
    simp only [hxmem, this, ↓reduceDIte]
    have hcont :
        ‖-g (fun_l1_arg p i x hxmem) + g (fun_l1_arg p i x' this)‖ < ε := by
      refine hsw ?_
      change ‖-((x.1 - (i : ℤ_[p]).1) / (p : ℚ_[p])) +
        ((x'.1 - (i : ℤ_[p]).1) / (p : ℚ_[p]))‖ < e
      rw [show -((x.1 - (i : ℤ_[p]).1) / (p : ℚ_[p])) +
        ((x'.1 - (i : ℤ_[p]).1) / (p : ℚ_[p])) = (x'.1 - x.1) / p by ring]
      rw [norm_div, Padic.norm_p, div_inv_eq_mul, ← PadicInt.coe_sub,
        PadicInt.padic_norm_e_of_padicInt]
      refine lt_of_le_of_lt' (min_le_right 1 e) (by
        simpa only [div_mul_cancel₀ (min 1 e) (Ne.symm (NeZero.ne' (p : ℝ)))] using
          (mul_lt_mul_of_pos_of_nonneg' hx' (Preorder.le_refl _)
            (Nat.cast_pos.mpr (Nat.pos_of_neZero p))
            (le_of_lt (div_pos
              (by simpa [gt_iff_lt, lt_inf_iff, zero_lt_one, true_and] using se)
              (Nat.cast_pos.mpr (Nat.pos_of_neZero p))))))
    rw [sub_eq_add_neg, add_comm]
    exact hcont

@[simp]
theorem fun_l1_apply_of_mem (i : Fin p) (g : C(ℤ_[p], E)) (b : ℤ_[p])
    (h : b ∈ PadicBasis p 1 i.1) : fun_l1 p i g b = g (fun_l1_arg p i b h) := by
  classical
  simp [fun_l1, h]

@[simp]
theorem fun_l1_apply_of_not_mem (i : Fin p) (g : C(ℤ_[p], E)) (b : ℤ_[p])
    (h : b ∉ PadicBasis p 1 i.1) : fun_l1 p i g b = 0 := by
  classical
  simp [fun_l1, h]

noncomputable def fun_l2 (i : Fin p): C(ℤ_[p],E) →L[E] C(ℤ_[p],E)  where
  toFun g:= fun_l1 p i g
  map_add' _ _ := by
    classical
    refine ContinuousMap.ext fun x => ?_
    by_cases hx : x ∈ PadicBasis p 1 i
    · simp [fun_l1, hx]
    · simp [fun_l1, hx]
  map_smul' _ _:=by
    classical
    refine ContinuousMap.ext fun x => ?_
    by_cases hx : x ∈ PadicBasis p 1 i
    · simp [fun_l1, hx]
    · simp [fun_l1, hx]
  cont :=by
    classical
    refine continuous_iff_continuousAt.mpr fun x => (NormedAddCommGroup.tendsto_nhds_nhds.mpr
    fun s rs => ⟨s,⟨rs,fun x' hx => (ContinuousMap.norm_lt_iff _ rs).mpr
    fun y => ?_ ⟩⟩)
    by_cases hy : y ∈ PadicBasis p 1 i
    · simpa [fun_l1, hy] using ((ContinuousMap.norm_lt_iff _ rs).mp hx (fun_l1_arg p i y hy))
    · simpa [fun_l1, hy] using rs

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
      have hxmem : x ∈ PadicBasis p 1 i := by
        change (toZModPow 1) x = (i : ZMod (p ^ 1))
        exact A
      simp only [Set.indicator_of_mem hxmem, dite_eq_left hxmem, ContinuousMap.mul_apply,
        ContinuousMap.coe_mk, Pi.one_apply, mul_one]
      apply congrArg s
      apply Subtype.ext
      calc
        _ =(x-i).1 + i.1 :=by
          simp only [coe_add, coe_mul, coe_natCast, coe_sub]
          refine (add_left_inj _).mpr ?_
          refine mul_div_cancel_of_imp' fun s => (False.elim ((NeZero.natCast_ne p ℚ_[p]) s))
        _= _ :=by simp
      have hxnot : x ∉ PadicBasis p 1 i := by
        intro hxmem
        apply B
        exact hxmem
      simp [Set.indicator, hxnot]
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
    by_cases hx : x ∈ PadicBasis p 1 i
    · simp [hx]
    · simp [hx]
  right_inv μ := by
    obtain ⟨μ , hmu⟩ := μ
    simp at hmu
    choose h1 h2 using hmu
    simp[← h2, Add_action, varphi,  G_action]
    ext y
    simp[Restriction, Mul_measure_by_continuous_function]
    refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
    have hx : (p : ℤ_[p]) * x + (i : ℤ_[p]) ∈ PadicBasis p 1 i := by
      change (toZModPow 1) ((p : ℤ_[p]) * x + (i : ℤ_[p])) = (i : ZMod (p ^ 1))
      exact Fin_have p i
    simp [Set.indicator, hx]

lemma Res_comp (i j : Fin p) {μ : D(ℤ_[p], E)} : (Restriction p (PadicBasis p 1 ↑i)) ((Restriction p (PadicBasis p 1 ↑j)) ((Add_action p (j.1 : ℤ_[p])) ((varphi p) μ))) =
  if i = j then  ((Add_action p (j.1 : ℤ_[p])) ((varphi p) μ)) else 0 := by
  ext f
  rcases eq_or_ne i j with j1 | j2
  · subst i
    rw [if_pos rfl]
    change μ _ = μ _
    refine DFunLike.congr rfl ?_
    ext x
    have hx : (p : ℤ_[p]) * x + (j : ℤ_[p]) ∈ PadicBasis p 1 j := by
      change (toZModPow 1) ((p : ℤ_[p]) * x + (j : ℤ_[p])) =
        (j : ZMod (p ^ 1))
      exact Fin_have p j
    simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_smul, ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul,
      Set.indicator_of_mem hx, Pi.one_apply, mul_one]
  · rw [if_neg j2]
    change μ _ = 0
    rw [← ContinuousLinearMap.map_zero μ]
    refine DFunLike.congr rfl ?_
    ext x
    have hxj : (p : ℤ_[p]) * x + (j : ℤ_[p]) ∈ PadicBasis p 1 j := by
      change (toZModPow 1) ((p : ℤ_[p]) * x + (j : ℤ_[p])) =
        (j : ZMod (p ^ 1))
      exact Fin_have p j
    have hxi : (p : ℤ_[p]) * x + (j : ℤ_[p]) ∉ PadicBasis p 1 i := by
      intro hmem
      change (toZModPow 1) ((p : ℤ_[p]) * x + (j : ℤ_[p])) =
        (i : ZMod (p ^ 1)) at hmem
      apply j2
      apply Fin_Mod_equiv p
      have hcast : (i : ZMod (p ^ 1)) = (j : ZMod (p ^ 1)) :=
        hmem.symm.trans (Fin_have p j)
      rw [Nat.pow_one] at hcast
      exact hcast
    simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_smul, ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul,
      Set.indicator_of_notMem hxi, Set.indicator_of_mem hxj, Pi.one_apply, mul_zero,
      zero_mul, ContinuousMap.zero_apply]


noncomputable def Measure_decomposition : D(ℤ_[p], E) ≃
 Π (i : Fin p), (⊤ : Set _).image ((Add_action p i) ∘ (varphi p (E:= E))) where
   toFun μ :=fun
     | a => fun_equiv p a ((Measure_decomposition_0 p μ) a)
   invFun s := (Measure_decomposition_0 p).symm fun a  => (fun_equiv p a).symm (s a)
   left_inv μ := by
    change (Measure_decomposition_0 p).symm
      (fun a => (fun_equiv p a).symm
        (fun_equiv p a ((Measure_decomposition_0 p μ) a))) = μ
    have hpointwise :
        (fun a => (fun_equiv p a).symm
          (fun_equiv p a ((Measure_decomposition_0 p μ) a))) =
          Measure_decomposition_0 p μ := by
      funext a
      exact (fun_equiv p a).symm_apply_apply _
    rw [hpointwise]
    exact (Measure_decomposition_0 p).symm_apply_apply μ
   right_inv f := by
    let g := fun a => (fun_equiv p a).symm (f a)
    have hg : Measure_decomposition_0 p ((Measure_decomposition_0 p).symm g) = g :=
      (Measure_decomposition_0 p).apply_symm_apply g
    funext i
    change fun_equiv p i
      ((Measure_decomposition_0 p ((Measure_decomposition_0 p).symm g)) i) = f i
    rw [congrFun hg i]
    exact (fun_equiv p i).apply_symm_apply (f i)



lemma Measure_sum (μ : D(ℤ_[p], E)) : μ = ∑ (i : Fin p) , Measure_decomposition p μ i  :=by
  nth_rw 1 [← measure_sum p μ]
  exact rfl


noncomputable def psi :D(ℤ_[p],E) →ₗ[E] D(ℤ_[p],E) where
   toFun μ:=fun_l3 p (0 : Fin p) μ
   map_add' _ _ := by
    simp[fun_l3, fun_l2, fun_l1]
    exact rfl
   map_smul' _ _ := by
    simp
    exact rfl

omit [NormMulClass E] in
lemma varphi_is_inverse: (psi p (E :=E)) ∘ (varphi p (E :=E)) = id  :=by
  refine (funext fun c => (ContinuousLinearMap.ext fun f => ?_))
  simp only [psi, fun_l3, fun_l2, fun_l1,
  TopologicalSpace.Clopens.coe_mk, TopologicalSpace.Clopens.mem_mk,
  ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, varphi, G_action, AlgHom.coe_mk,
  RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, id_eq]
  refine DFunLike.congr rfl (ContinuousMap.ext fun k => ?_)
  have : (toZModPow 1) ((p: ℤ_[p]) * k) = 0 :=by simpa using Fin_have _ 0
  simp [this]
  sorry


lemma psi_comm_with_gamma (a:(ℤ_[p])ˣ): (G_action p a.1) ∘ (psi p) = (psi (p:=p))∘
(G_action p (E :=E) a.1):=by
  sorry


noncomputable def Clopen_set_padic_nonunit :TopologicalSpace.Clopens ℤ_[p] :=⟨(nonunits ℤ_[p]),
⟨nonunits.isClosed, by simpa only [nonunits, not_isUnit_iff] using (isOpen_lt (continuous_norm)
(continuous_const))⟩⟩

noncomputable def Clopen_set_padic_unit :TopologicalSpace.Clopens ℤ_[p]  :=⟨{x | IsUnit x},
 isClopen_compl_iff.mp (Clopen_set_padic_nonunit p).2⟩


lemma lema_3 : id - ((varphi (p:=p) (E :=E)) ∘ (psi (p:=p ) (E :=E)))
= (Restriction p (E := E) (Clopen_set_padic_unit p)).1.1 :=by
  sorry


end PadicInt
