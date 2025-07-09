import PadicFunctionalAnalysis.PadicMeasure
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra


open Filter
variable {p : ℕ} [hp : Fact p.Prime]{ E :Type*}[NormedCommRing E]
[IsUltrametricDist E] [NormMulClass E] [Nontrivial E]


namespace PadicInt




noncomputable def G_action (c:ℤ_[p]):(D(ℤ_[p],E)) →ₐ[E]
(D(ℤ_[p],E)) where
  toFun μ:= {
     toFun f :=  μ (f.comp (c•ContinuousMap.id ℤ_[p]))
     map_add' _ _ :=by
      rw[(ContinuousLinearMap.map_add μ  _ _).symm]
      exact rfl
     map_smul' u _:=by
      simp only [RingHom.id_apply, smul_eq_mul]
      exact id (Eq.symm ((ContinuousLinearMap.map_smul_of_tower μ u  _).symm))
     cont :=by
      refine Continuous.comp μ.2 ?_
      rw[continuous_iff_continuousAt]
      intro g
      unfold ContinuousAt
      simp
      rw[NormedAddCommGroup.tendsto_nhds_nhds]
      intro s rs
      use s
      constructor
      · exact rs
      · intro k ks
        rw[ContinuousMap.norm_lt_iff]
        · intro x
          simp
          rw[← ContinuousMap.sub_apply]
          exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (k - g) (c * x)) ks
        · exact rs
 }
  map_add' a b :=by
    ext c
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk]
  map_mul' a b :=by
    ext n
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk,Measure_mul]
    unfold Convolution
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_comp,
      ContinuousMap.coe_smul, ContinuousMap.coe_id]
    refine DFunLike.congr rfl ?_
    ext m
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.coe_smul,
      ContinuousMap.coe_id, Pi.smul_apply, id_eq, smul_eq_mul]
    refine DFunLike.congr rfl ?_
    ext k
    simp only [ContinuousMap.coe_mk, Function.comp_apply, Pi.smul_apply, id_eq, smul_eq_mul,
      ContinuousMap.comp_apply, ContinuousMap.coe_smul, ContinuousMap.coe_id]
    ring_nf
  map_one':=by
    ext f
    simp only [Measure_one, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    unfold Measure_One
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.comp_apply, ContinuousMap.coe_smul, ContinuousMap.coe_id, Pi.smul_apply, id_eq,
      smul_eq_mul, mul_zero]
  map_zero' :=by
    ext f
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk]
  commutes':=by
    intro s
    ext f
    simp only [Algebra_map, Measure_one, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    unfold Measure_One
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.comp_apply, ContinuousMap.coe_smul, ContinuousMap.coe_id, Pi.smul_apply, id_eq,
      smul_eq_mul, mul_zero]


noncomputable def varphi :(D(ℤ_[p],E)) →ₐ[E]
(D(ℤ_[p],E)) := (G_action p)

noncomputable def Clopen_set_padic_nonunit :TopologicalSpace.Clopens ℤ_[p] where
  carrier :=(nonunits ℤ_[p])
  isClopen' :=by
    constructor
    · exact nonunits.isClosed
    · have:(nonunits ℤ_[p])ᶜ={a |‖a‖=1}:=by
         have: (nonunits ℤ_[p])ᶜ={x | IsUnit x}:=by
           have: {x | IsUnit x}ᶜ=(nonunits ℤ_[p]):=rfl
           exact compl_eq_comm.mp this
         rw[this]
         ext x
         constructor
         · intro ha
           refine Set.mem_setOf.mpr (PadicInt.isUnit_iff.mp ha)
         · intro  ha
           refine Set.mem_setOf.mpr (PadicInt.isUnit_iff.mpr ha)
      refine isClosed_compl_iff.mp ?_
      rw[this]
      refine isClosed_eq (continuous_norm) (continuous_const)

noncomputable def Clopen_set_padic_unit :TopologicalSpace.Clopens ℤ_[p] where
  carrier :={x | IsUnit x}
  isClopen' :=by
     have: {x | IsUnit x}ᶜ=(nonunits ℤ_[p]):=rfl
     refine isClopen_compl_iff.mp ?_
     rw[this]
     exact Clopen_set_padic_nonunit.2

lemma div_p (b:ℤ_[p])(sh:b∈ (Clopen_set_padic_nonunit)) :  ‖b.1 / ↑p‖ ≤ 1 :=by
  have:‖b.1‖<(p:ℝ)^(-1+1:ℤ ):=by
     simp
     exact  PadicInt.mem_nonunits.mp sh
  have:=(Padic.norm_le_pow_iff_norm_lt_pow_add_one (b.1) (-1)).mpr this
  simp
  simp at this
  have:=mul_le_mul_of_nonneg_right this (Nat.cast_nonneg' p)
  rw[ inv_mul_cancel₀ (Ne.symm (NeZero.ne' (p:ℝ)))] at this

  exact this


noncomputable def psi_function_1 (g:C(ℤ_[p], E)):C(ℤ_[p],E)where
  toFun b:= letI:Decidable (b∈ (Clopen_set_padic_nonunit)) :=
               by exact Classical.propDecidable (b ∈ nonunits ℤ_[p])
        if a:(b∈(Clopen_set_padic_nonunit)) then g ⟨b.1/p,div_p b a⟩ else 0
  continuous_toFun :=by
     let s:=(fun (b:ℤ_[p]) =>
        letI:Decidable (b∈ (Clopen_set_padic_nonunit)) :=
           by exact  Classical.propDecidable (b ∈ nonunits ℤ_[p])
       if a:(b∈(Clopen_set_padic_nonunit)) then g ⟨b.1/p, div_p b a⟩ else 0  )
     rw[continuous_iff_continuousAt]
     intro x
     rcases (Classical.em (x ∈ Clopen_set_padic_nonunit)) with A|B
     ·have:Filter.Tendsto s (nhds x) ( nhds (s x) ):=by
        rw[NormedAddCommGroup.tendsto_nhds_nhds]
        intro m hs
        have dt (x' : ℤ_[p])(es: ‖x' - x‖ < 1) :x'∈ (Clopen_set_padic_nonunit) :=by
          have:‖x'‖<1:=by
            have :=by exact PadicInt.nonarchimedean  (p:=p) (x' - x) x
            simp at this
            rcases this with s1|s2
            exact lt_of_le_of_lt s1 es
            exact lt_of_le_of_lt s2 (PadicInt.mem_nonunits.mp A)
          have:=PadicInt.mem_nonunits.mpr this
          exact this
        have dt2 (x' : ℤ_[p])(re: x'∈ (Clopen_set_padic_nonunit)):
           s x' =  g ⟨x'.1/p,div_p x' re⟩ :=by exact dif_pos re
        have:∃ δ > 0, ∀ (x' : ℤ_[p]), ‖x' - ⟨↑x / ↑p, div_p x A⟩‖ < δ
           → ‖g x' - g ⟨↑x / ↑p, div_p x A⟩‖ < m :=by
         have:=g.2
         rw[continuous_iff_continuousAt] at this
         have:=(this ⟨↑x / ↑p, div_p x A⟩)
         unfold ContinuousAt at this
         rw[NormedAddCommGroup.tendsto_nhds_nhds] at this
         exact this m hs
        choose u_1 j1 j2 using this
        use min ((p:ℝ)⁻¹) (u_1*(p:ℝ)⁻¹)
        constructor
        · simp
          constructor
          · exact Nat.pos_of_neZero p
          · refine mul_pos j1 (by simp;exact Nat.pos_of_neZero p)
        · intro j rj
          have:=lt_of_le_of_lt' (by simp; exact Or.symm (Or.inr (Nat.cast_inv_le_one p)) ) rj
          rw[dt2 j (dt j this)]
          rw[dt2 x A]
          let ej:ℤ_[p]:=⟨j.1 / p, (div_p j (dt j this)) ⟩
          have:‖ej-(⟨x.1 /p, (div_p x A)⟩)‖ <u_1 :=by
            unfold ej
            have:‖ej-(⟨x.1 /p, (div_p x A)⟩)‖ =‖j.1 / p-x.1 /p‖ :=rfl
            rw[this]
            have:j.1 / p-x.1 /p=(j.1 -x.1 )/ p:=by ring
            rw[this]
            simp
            have:‖j.1-x.1‖<u_1 * (p:ℝ)⁻¹:=by
               have:‖j.1-x.1‖=‖j-x‖:=rfl
               rw[this]
               have:=min_le_right (↑p)⁻¹ (u_1 * (↑p)⁻¹)
               exact lt_of_le_of_lt' this rj

            have:‖j.1-x.1‖*(p:ℝ)<u_1 * (p:ℝ)⁻¹*(p:ℝ):=by
              have y:(p:ℝ)>0 :=by
                      simp
                      exact Nat.pos_of_neZero p
              exact (mul_lt_mul_iff_of_pos_right y).mpr this
            have s:u_1 * (p:ℝ)⁻¹*(p:ℝ)=u_1 :=by
                      ring_nf
                      refine mul_inv_cancel_right₀ ?_ u_1
                      simp
                      exact NeZero.ne p
            rw[s] at this
            exact this

          exact j2 ej this
      exact this
     ·have:Filter.Tendsto s (nhds x) ( nhds (s x) ):=by
        rw[NormedAddCommGroup.tendsto_nhds_nhds]
        intro m hs
        have dt (x' : ℤ_[p])(es: ‖x' - x‖ < 1) :x'∉ (Clopen_set_padic_nonunit) :=by
          have g1:=PadicInt.isUnit_iff.mp (IsLocalRing.notMem_maximalIdeal.mp B)
          have e:‖x'‖ =1 :=by
             have:‖(x' - x) +x‖=max ‖x' - x‖  ‖x‖ :=by
               refine IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ?_
               by_contra s
               rw[g1] at s
               rw[s] at es
               exact (lt_self_iff_false 1).mp es
             simp at this
             rw[this]
             apply le_antisymm
             simp
             rw[g1]
             simp
             exact PadicInt.norm_le_one (x' - x)
             simp
             rw[g1]
             simp
          have:x'∉(nonunits ℤ_[p]):=by
            refine (Set.mem_compl_iff (nonunits ℤ_[p]) x').mp ?_
            have: (nonunits ℤ_[p])ᶜ={x | IsUnit x}:=by
              have: {x | IsUnit x}ᶜ=(nonunits ℤ_[p]):=rfl
              exact compl_eq_comm.mp this
            rw[this]
            refine Set.mem_setOf.mpr (PadicInt.isUnit_iff.mpr e)
          exact this

        have dt2 (x' : ℤ_[p])(re: x'∉ (Clopen_set_padic_nonunit)):
         s x' =  0:=by
            unfold s
            simp [re]

        use 1
        constructor
        simp
        intro j sj
        rw[dt2 x B]
        rw[dt2 j (dt j sj)]
        simp
        exact hs
      exact this



noncomputable def psi_function: C(ℤ_[p],E) →L[E] C(ℤ_[p],E) where
  toFun g:=psi_function_1 g

  map_add' a b :=by

    ext x
    simp
    rcases (Classical.em (x ∈ Clopen_set_padic_nonunit)) with A|B
    · unfold psi_function_1
      simp[A]
    · unfold psi_function_1
      simp[B]



  map_smul' s e:=by

    ext x
    simp
    rcases (Classical.em (x ∈ Clopen_set_padic_nonunit)) with A|B
    · unfold psi_function_1
      simp[A]
    · unfold psi_function_1
      simp[B]
  cont :=by
      rw[continuous_iff_continuousAt]
      intro g
      unfold ContinuousAt
      simp
      rw[NormedAddCommGroup.tendsto_nhds_nhds]
      intro s rs
      use s
      constructor
      · exact rs
      ·  intro x sx
         rw[ContinuousMap.norm_lt_iff ]
         ·intro y
          rcases (Classical.em (y ∈ Clopen_set_padic_nonunit)) with A|B
          · unfold psi_function_1
            simp[A]
            have:‖x ⟨↑y / ↑p, div_p y A⟩ - g ⟨↑y / ↑p, div_p y A⟩‖
             =‖(x -g) ⟨↑y / ↑p, div_p y A⟩‖:=rfl
            rw[this]
            exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (x - g) ⟨y.1 / p, div_p y A⟩) sx
          · unfold psi_function_1
            simp[B]
            exact rs
         ·exact rs






noncomputable def psi :D(ℤ_[p], E)→ₗ[E]
D(ℤ_[p], E) where
   toFun a:={
    toFun g := a ( psi_function g)
    map_add' x y:=by
      simp
    map_smul' m g:=by
      simp only [←map_smul]
      refine DFunLike.congr rfl (by simp only [map_smul, RingHom.id_apply] )
    cont :=by
     refine Continuous.comp' a.2 (ContinuousLinearMap.continuous psi_function)
  }
   map_add' a b :=by
      simp
      exact rfl
   map_smul' a b :=by
    simp
    exact rfl


lemma c1:IsClopen (nonunits ℤ_[p]) :=by
  constructor
  · exact nonunits.isClosed
  · have:(nonunits ℤ_[p])ᶜ={a |‖a‖=1}:=by
       have: (nonunits ℤ_[p])ᶜ={x | IsUnit x}:=compl_eq_comm.mp rfl
       rw[this]
       ext x
       constructor
       · intro s
         refine Set.mem_setOf.mpr (PadicInt.isUnit_iff.mp s)
       · intro s
         refine Set.mem_setOf.mpr (PadicInt.isUnit_iff.mpr s)
    refine isClosed_compl_iff.mp ?_
    rw[this]
    refine isClosed_eq (continuous_norm) (continuous_const)
lemma ns :IsClopen ({a | IsUnit a}: Set ℤ_[p]):=by
  have:({a | IsUnit a}: Set ℤ_[p])ᶜ=(nonunits ℤ_[p]) :=rfl
  refine isClopen_compl_iff.mp c1



lemma lema_1: (psi (p:=p))∘(varphi (p:=p) (E :=E)) = id :=by
   ext c hs
   unfold psi varphi psi_function G_action psi_function_1
   simp_all
   refine DFunLike.congr_arg c ?_
   ext r
   simp
   have:p * r∈ (Clopen_set_padic_nonunit) :=mul_mem_nonunits_left (PadicInt.p_nonnunit)
   simp[this]
   refine DFunLike.congr_arg hs ?_
   refine ext ?_
   simp
   refine Eq.symm (CancelDenoms.cancel_factors_eq_div rfl ?_)
   simp
   exact NeZero.ne p

lemma lema_11 (a:(ℤ_[p])ˣ): (G_action (p:=p) a.1)∘(psi (p:=p)) = (psi (p:=p))∘
(G_action (p:=p) (E :=E) a.1):=by
  unfold psi G_action psi_function psi_function_1
  ext f x
  simp
  refine DFunLike.congr_arg f ?_
  ext y
  simp
  rcases (Classical.em (y ∈ Clopen_set_padic_nonunit)) with l1|l2
  · refine Lean.Grind.dite_cond_eq_true' (eq_true l1) ?_
    rw[Lean.Grind.dite_cond_eq_true']
    · simp
      exact mul_mem_nonunits_right l1
    refine ContinuousMap.congr_arg x (PadicInt.ext (by simp ;ring))

  simp[l2]
  have: ↑a * y ∉ Clopen_set_padic_nonunit :=by
    unfold Clopen_set_padic_nonunit
    simp
    exact IsLocalRing.notMem_maximalIdeal.mp l2
  simp[this]

lemma lema_3 : id-(varphi (p:=p) (E :=E))∘(psi (p:=p ) (E :=E))
= restriction (p:=p) ⟨({a | IsUnit a}: Set ℤ_[p]),ns⟩
:=by
  ext a b
  unfold psi varphi psi_function restriction G_action psi_function_1
   Mul_measure_by_continuous_function
  simp_all
  rw[← ContinuousLinearMap.map_sub]
  refine DFunLike.congr_arg a ?_
  ext x
  simp
  have: Decidable (x ∈ Clopen_set_padic_nonunit):=by
   exact Classical.propDecidable (x ∈ Clopen_set_padic_nonunit)
  rcases (Decidable.em ( x ∈ Clopen_set_padic_nonunit )) with j1|j2
  · simp[j1]
    have: ↑p* ⟨x.1 / ↑p, div_p x j1⟩=x :=by
     refine PadicInt.ext ?_
     simp
     ring_nf
     refine (mul_inv_eq_iff_eq_mul₀ (Ne.symm (NeZero.ne' (p:ℚ_[p])))).mpr (by ring)
    rw[this]
    simp only [sub_self]
    refine Eq.symm (mul_eq_zero_of_right (b x) ((Set.indicator_eq_zero_iff_notMem E).mpr j1))
  · simp[j2]
    simp[IsLocalRing.notMem_maximalIdeal.mp j2]


end PadicInt
