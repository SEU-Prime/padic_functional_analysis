import PadicFunctionalAnalysis.AdicSeries
import PadicFunctionalAnalysis.AmiceEquiv
import PadicFunctionalAnalysis.ColmezTrans
import PadicFunctionalAnalysis.AdicSummable

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0


variable (p : ℕ) [hp : Fact (Nat.Prime p)] {K : Type*} [NontriviallyNormedField K]
[Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

open Finset Filter Polynomial ValuativeRel Valued.integer
open scoped PowerSeries LaurentSeries

namespace AdicSeries

def HasComp (f : AdicSeries 𝒪[K]) (g : (AdicSeries 𝒪[K])ˣ): Prop :=
( ∀ d , Summable fun (a: ℤ) => f.coeff a * (g ^ a).1.coeff d) ∧
(Tendsto (fun n ↦ ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n) atBot (nhds 0))


noncomputable def comp (f : AdicSeries 𝒪[K]) (g : (AdicSeries 𝒪[K])ˣ)
: AdicSeries 𝒪[K]  :=
  letI:Decidable (f.HasComp g) :=Classical.propDecidable (f.HasComp g)
  if h:(f.HasComp g) then (mk (fun n ↦ ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n) h.2) else 0

scoped infixr:90 " ∘ᵃ  " => AdicSeries.comp

@[simp]
theorem coeff_comp {f : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ} {n} (h : f.HasComp g) :
     (f ∘ᵃ g).coeff n = ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n :=by
  simp only [AdicSeries.comp,h, ↓reduceDIte]


theorem add_HasComp {f₁ f₂ : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ}
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂).HasComp g := by
  obtain ⟨N₁, L1⟩ := h₁
  obtain ⟨N₂, L2⟩ := h₂
  refine ⟨fun d => (by simpa [add_mul] using (N₁ _).add (N₂ _)) , (by simpa[add_mul, (Summable.tsum_add (N₁ _) (N₂ _))] using L1.add L2)⟩


theorem add_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂) ∘ᵃ g =f₁ ∘ᵃ g + f₂ ∘ᵃ g  :=by
    ext n
    simp[comp,h₁,h₂,add_HasComp h₁ h₂,add_mul, (Summable.tsum_add (h₁.1 _) (h₂.1 _))]

theorem one_HasComp {g : (AdicSeries 𝒪[K])ˣ} : (1 : ( AdicSeries 𝒪[K])).HasComp g := by
  have l1 {n} : ∑' (a : ℤ), (if a = 0 then coeff ((g ^ a).1) n else 0) =
    ∑ a ∈ {( 0 : ℤ)}, if a = 0 then coeff ((g ^ a).1) n else 0 := by
    refine tsum_eq_sum fun b hb => (by simp at hb ; simp[hb])
  refine ⟨fun s => summable_iff_vanishing_norm.mpr fun l hs => ⟨{0}, fun t ht => (by simp at ht ; simp[ht, hs])⟩
   , NormedAddCommGroup.tendsto_atBot.mpr fun s hs => ⟨-1 , fun n hi => ?_⟩⟩
  simp
  have : ¬ n = 0 :=by
    refine Int.ne_of_lt (Int.lt_of_le_sub_one hi)
  simp[this, hs]


theorem one_comp {g : (AdicSeries 𝒪[K])ˣ} : (1 : AdicSeries 𝒪[K]) ∘ᵃ g = 1 := by
  ext n
  have l1 {n}: ∑' (a : ℤ), (if a = 0 then coeff ((g ^ a).1) n else 0) =
    ∑ a ∈ {( 0 :ℤ)}, if a = 0 then coeff ((g ^ a).1) n else 0 :=by
    refine tsum_eq_sum fun b hb => (by simp at hb ; simp[hb])
  simp[comp, one_HasComp, l1]

theorem zero_HasComp {g : (AdicSeries 𝒪[K])ˣ} : (0 : AdicSeries 𝒪[K]).HasComp g :=
⟨fun d => by simpa using summable_zero, by simp⟩

theorem zero_comp {g : (AdicSeries 𝒪[K])ˣ} : (0 : AdicSeries 𝒪[K]) ∘ᵃ g = 0 := by simp[comp, zero_HasComp] ; rfl


theorem mul_HasComp {f₁ f₂ : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ}
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) : (f₁ * f₂).HasComp g := by
  obtain ⟨N₁,L1⟩ := h₁
  obtain ⟨N₂,L2⟩ := h₂
  refine ⟨fun d => ?_ , ?_⟩
  sorry
  sorry

theorem mul_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ}
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) : (f₁ * f₂) ∘ᵃ g = f₁ ∘ᵃ g * f₁ ∘ᵃ g := by sorry

lemma IsUnit_padic (r : ℤ_[p]): IsUnit (PowerSeries.binomialSeries 𝒪[K] r - 1 : AdicSeries 𝒪[K]) :=by

  sorry


/-example  {x : HahnSeries ℤ 𝒪[K]} : IsUnit x ↔ IsUnit (x.leadingCoeff) := by
  constructor
  · rintro ⟨⟨u, i, ui, iu⟩, rfl⟩
    refine
      .of_mul_eq_one (i.leadingCoeff)
        ((coeff_mul_order_add_order u i).symm.trans ?_)
    rw [ui, coeff_one, if_pos]
    rw [← order_mul (left_ne_zero_of_mul_eq_one ui) (right_ne_zero_of_mul_eq_one ui), ui, order_one]
  · rintro ⟨⟨u, i, ui, iu⟩, hx⟩
    rw [Units.val_mk] at hx
    rw [hx] at iu
    have h :=
      SummableFamily.one_sub_self_mul_hsum_powers (unit_aux x iu _ (neg_add_cancel x.order))
    rw [sub_sub_cancel] at h
    exact isUnit_of_mul_isUnit_right (.of_mul_eq_one _ h)
-/
lemma Summable_of_Z {f g : ℤ → 𝒪[K]} (hf : Tendsto f atBot (nhds 0))
(hg : Tendsto g atTop (nhds 0)) : Summable (fun a : ℤ ↦ f a * g a) := by
  rw[summable_iff_vanishing_norm]
  intro ε hs
  rw[NormedAddCommGroup.tendsto_atBot] at hf
  rw[NormedAddCommGroup.tendsto_atTop] at hg
  choose  N1 hN1 using (hf ε hs)
  choose  N2 hN2 using (hg ε hs)
  simp at hN1 hN2
  refine ⟨(Ioo N1 N2) , fun t ht => ?_ ⟩
  rcases (Finset.eq_empty_or_nonempty t) with j1|j2
  · rw[j1]
    simp only [Finset.sum_empty, norm_zero]
    exact hs
  refine IsUltrametricDist.Nonarchimedean j2 fun k jk => ?_
  have : ¬ k ∈ (Ioo N1 N2) :=by exact Disjoint.notMem_of_mem_left_finset ht jk
  simp only [mem_Ioo, not_and, not_lt] at this
  rcases (Decidable.em (N1 < k)) with j1|j2
  have s1: N2 ≤ k := (this j1)
  rw[norm_mul,← one_mul ε]
  refine mul_lt_mul' (PadicField.val_int_le_one K (f k)) (hN2 _ s1)
   (norm_nonneg _) Real.zero_lt_one
  simp only [not_lt] at j2
  rw[norm_mul,← mul_one ε]
  refine mul_lt_mul_of_nonneg_of_pos (hN1 k j2) (PadicField.val_int_le_one K _)
    (norm_nonneg _) Real.zero_lt_one




lemma IsUnit_Hascomp {f : AdicSeries 𝒪[K]} (a : ℤ_[p]) : f.HasComp  (IsUnit.unit (IsUnit_padic p a)) := by
  refine ⟨fun d => Summable_of_Z f.2 (NormedAddCommGroup.tendsto_atTop.mpr fun s hs => ⟨max 0 d,fun n hn => ?_⟩),
   NormedAddCommGroup.tendsto_atBot.mpr fun s hs => ?_⟩
  have : n = n.natAbs := by
    refine Int.eq_natAbs_of_nonneg (le_of_max_le_left hn)
  have : ((IsUnit.unit (IsUnit_padic p (K:= K) a)) ^ n).1 = ((IsUnit.unit (IsUnit_padic p (K:= K) a)) ^ n.natAbs).1
   := by
     refine Units.val_inj.mpr ?_
     nth_rw 1 [this]
     exact rfl
  simp[this]
  have : ((PowerSeriesEmbadding K) (PowerSeries.binomialSeries (↥𝒪[K]) a) - 1) ^ n.natAbs =
    (PowerSeriesEmbadding K) (((PowerSeries.binomialSeries (↥𝒪[K]) a) - 1) ^ n.natAbs) :=by
    simp
  rcases Int.lt_or_le d 0 with j1 | j2
  rw[this]
  simpa [PowerSeriesEmbadding, j1]
  have : (((PowerSeriesEmbadding K) (PowerSeries.binomialSeries (↥𝒪[K]) a) - 1) ^ n.natAbs).coeff d
    = (((PowerSeries.binomialSeries (↥𝒪[K]) a) - 1) ^ n.natAbs).coeff d.natAbs :=by
    rw[this]
    simp only [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      ite_eq_right_iff]
    exact fun a_1 ↦ False.elim ((Int.not_lt_of_ge j2) a_1)
  simp[this]
  have : (((PowerSeries.binomialSeries (↥𝒪[K]) a) - 1) ^ n.natAbs).coeff d.natAbs = 0 :=by
    sorry
  simpa[this]
  obtain ⟨u ,su⟩ := NormedAddCommGroup.tendsto_atBot.mp f.2 (s/2) (by exact half_pos hs)
  use min u 0
  intro v sv
  simp only [sub_zero]
  have : (s/2) < s :=by exact div_two_lt_of_pos hs
  refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_) (div_two_lt_of_pos hs)
  sorry

noncomputable def SummableFamily.comp (a : ℤ_[p]) (f : SummableFamily 𝒪[K] ℤ) : SummableFamily 𝒪[K] ℤ  where
  toFun n:= (f n) ∘ᵃ (IsUnit.unit (IsUnit_padic p a))
  Summable := sorry
  Zero_AtBot' := sorry

def SummableFamily.self (f : AdicSeries 𝒪[K]) : SummableFamily 𝒪[K] ℤ where
    toFun n := single n (f.coeff n)
    Summable := sorry
    Zero_AtBot' := sorry


lemma Self.equiv (f : AdicSeries 𝒪[K]) : (SummableFamily.self f).hsum  =  f :=by sorry

lemma Comp.equiv (a : ℤ_[p]) (f : AdicSeries 𝒪[K]) : (SummableFamily.comp _  a (SummableFamily.self  f)).hsum
 =  f ∘ᵃ (IsUnit.unit (IsUnit_padic p a)) := by
  ext n
  refine Subtype.ext_iff.mp ?_
  simp [comp, IsUnit_Hascomp,  SummableFamily.hsum]
  unfold SummableFamily.self SummableFamily.comp
  simp only [SummableFamily.coe_mk]
  sorry

lemma comp_equiv_if_equiv (a : ℤ_[p]) (l k: SummableFamily 𝒪[K] ℤ) (sl : l.hsum = k.hsum):
(SummableFamily.comp  _ a l).hsum =  (SummableFamily.comp _  a k).hsum :=by sorry

lemma Compplus.equiv (a b: ℤ_[p]) (f : AdicSeries 𝒪[K]) : (SummableFamily.comp _ a (SummableFamily.comp _ b (SummableFamily.self f))).hsum
 =  (f ∘ᵃ (IsUnit.unit (IsUnit_padic p b))) ∘ᵃ (IsUnit.unit (IsUnit_padic p a)):= by
  rw[← Comp.equiv  _ a]
  refine comp_equiv_if_equiv _  _ _ _ ?_
  simp[Comp.equiv, Self.equiv]

lemma binomialmul (a b :ℤ_[p]) : (PowerSeries.binomialSeries 𝒪[K] b - 1) ∘ᶠ
 (PowerSeries.binomialSeries 𝒪[K] a - 1) =  (PowerSeries.binomialSeries 𝒪[K] (a * b) - 1) := by sorry

lemma G_action_equiv (a b :ℤ_[p])  {f : AdicSeries 𝒪[K]} :
(f ∘ᵃ (IsUnit.unit (IsUnit_padic p b))) ∘ᵃ (IsUnit.unit (IsUnit_padic p a)) =
  f ∘ᵃ (IsUnit.unit (IsUnit_padic p (a * b))) :=by
  rw [← Compplus.equiv , ← Comp.equiv]
  refine AdicSeries.SummableFamily.hsum_equiv 𝒪[K] ℤ (SummableFamily.ext _ _ fun a1 => ?_)
  simp [SummableFamily.self, SummableFamily.comp]

  sorry
  /-rw [← Compplus.equiv , ← Comp.equiv _ (a * b) _]
  refine AdicSeries.SummableFamily.hsum_equiv _  (SummableFamily.ext fun a1 => ?_)
 simp [SummableFamily.self, SummableFamily.comp, SummableFamily.PS_Smul, mul_comp (has_comp p K _) (has_comp p K _),
  pow_comp (has_comp p K _)]
  refine Or.symm (Or.inr ?_)
  rw[binomialmul]-/


noncomputable def G_action :ℤ_[p] →* ((AdicSeries 𝒪[K]) →ₐ[𝒪[K]] (AdicSeries 𝒪[K])) where
  toFun a:= {
    toFun f:=f ∘ᵃ (IsUnit.unit (IsUnit_padic p a))
    map_one' := one_comp
    map_mul' _ _ := sorry /-mul_comp (IsUnit_Hascomp p _) (IsUnit_Hascomp p _)-/
    map_zero' := zero_comp
    map_add' _ _ := sorry /-add_comp (IsUnit_Hascomp p _) (IsUnit_Hascomp p _)-/
    commutes' := sorry
  }
  map_one' :=by
    ext f n
    simp[coeff_comp (IsUnit_Hascomp p _)]
    have {a:ℤ}: ((IsUnit.unit (IsUnit_padic p (1 : ℤ_[p]))) ^ a).1  =(single a (1 : 𝒪[K])) :=by sorry
    simp only [this, coeff_single, mul_ite, mul_one, mul_zero]
    calc
    _= ∑ a ∈ { n } , if n = a then f.coeff a else 0 :=by
      refine tsum_eq_sum (fun a ha => ?_)
      simp at ha
      simp[show  ¬  n= a by exact fun a_1 ↦ ha (id (Eq.symm a_1))]
    _= _ :=sum_ite_eq_of_mem {n} n f.coeff (mem_singleton.mpr rfl)
  map_mul' := sorry



noncomputable def varphi :(AdicSeries 𝒪[K])  →ₐ[𝒪[K]]
 (AdicSeries 𝒪[K]) := (G_action p p)


lemma varphi_norm_le (f : AdicSeries 𝒪[K]) : ‖f‖ = ‖varphi p f‖   := by sorry

lemma varphi_Injective  :Function.Injective  (varphi p  (K := K)) := by
  refine (injective_iff_map_eq_zero' (varphi p)).mpr fun a  =>  ⟨fun ha => (AdicSeries_norm_eq_zero K).mp  ?_,
   fun ha => (AdicSeries_norm_eq_zero K).mp  ?_⟩
  rw[← AdicSeries_norm_eq,varphi_norm_le p, ha]
  simp only [AdicSeries_norm_eq, AdicSeries_zero, norm_zero]
  rw[← AdicSeries_norm_eq, ←varphi_norm_le p, ha]
  simp only [AdicSeries_norm_eq, AdicSeries_zero, norm_zero]

#check Subalgebra.map (varphi p (K := K)) ⊤

noncomputable instance : Algebra (Subalgebra.map (varphi p (K := K)) ⊤) (AdicSeries 𝒪[K]) :=by
  exact (Subalgebra.map (varphi p (K := K)) ⊤).toAlgebra

noncomputable instance : Algebra 𝒪[K] (Subalgebra.map (varphi p (K := K)) ⊤)  :=by
  exact (Subalgebra.map (varphi p) ⊤).algebra'

noncomputable instance : DivisionRing (Subalgebra.map (varphi p (K := K)) ⊤) := sorry

noncomputable instance : Module (Subalgebra.map (varphi p (K := K)) ⊤) (AdicSeries 𝒪[K]) :=by
  exact (Subalgebra.map (varphi p) ⊤).moduleLeft

noncomputable instance : Module.Finite (Subalgebra.map (varphi p (K := K)) ⊤) (AdicSeries 𝒪[K]) := sorry

def psi_set : Set (AdicSeries 𝒪[K]) := {i | ∃ x : Fin p ,
  i = PowerSeries.binomialSeries 𝒪[K] (x.1 : ℤ) • (1 : (AdicSeries 𝒪[K]))}

def norm_le_Ideal {a : ℝ} (sa : a > 0): Ideal 𝒪[K] where
  carrier :={ x | ‖x‖ ≤ a }
  add_mem' {b c} hb hc := by
    simp_all only [Set.mem_setOf_eq]
    refine le_trans' (max_le hb hc) (IsUltrametricDist.norm_add_le_max b c)
  zero_mem' := by simp ; exact Std.le_of_lt sa
  smul_mem' c {x} hx:= by
    simp_all only [Set.mem_setOf_eq, smul_eq_mul, norm_mul]
    sorry

def Ideal_quot_map {a : ℝ} (sa : a > 0) : (AdicSeries 𝒪[K]) →+* (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩ where
  toFun  x:= {
    coeff n:= x.coeff n
    isPWO_support' := sorry
  }
  map_one' := sorry
  map_mul' := sorry
  map_zero' := sorry
  map_add' := sorry


noncomputable def ker_equiv {a : ℝ} (sa : a > 0): RingHom.ker (Ideal_quot_map (K := K) sa) =
((norm_le_Ideal (K := K) sa).map (algebraMap _ (AdicSeries 𝒪[K]))) := sorry

def p_pow {a : ℝ} (sa : a > 0): (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩
→ (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩ := fun
  | .mk coeff isPWO_support' => {
    coeff n := if (p: ℤ) ∣ n then (coeff (n/(p: ℤ))) else 0
    isPWO_support' := sorry
  }

noncomputable def p_pow_series {a : ℝ} (sa : a > 0)(x : (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩) :
 HahnSeries.SummableFamily ℤ (𝒪[K] ⧸ (norm_le_Ideal sa))
 ℤ where
  toFun n := HahnSeries.single (p*n) (x.coeff (p * n))
  isPWO_iUnion_support' := sorry
  finite_co_support' g := sorry

lemma p_pow_equiv {a : ℝ} (sa : a > 0)(x : (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩) : (p_pow_series p sa x).hsum =
  p_pow (K := K) p sa x :=by sorry

noncomputable def Ideal_quot_map_lift {a : ℝ} (sa : a > 0) : SummableFamily 𝒪[K] ℤ →
 HahnSeries.SummableFamily ℤ (𝒪[K] ⧸ (norm_le_Ideal sa))  ℤ := fun
   | .mk toFun Summable Zero_AtBot' => {
     toFun n := Ideal_quot_map (K := K) sa (toFun n)
     isPWO_iUnion_support' := sorry
     finite_co_support' := sorry
   }
lemma lift_comp {a : ℝ} (sa : a > 0) (x : SummableFamily 𝒪[K] ℤ) :  Ideal_quot_map (K := K) sa (x.hsum) =
  (Ideal_quot_map_lift (K := K) sa x).hsum := by sorry

lemma p_pow_surj {a : ℝ} (sa : a > 0) : Function.Injective  (p_pow (K:=K) p sa) := sorry
lemma p_pow_zero {a : ℝ} (sa : a > 0) : p_pow (K := K) p sa 0 =0 :=by sorry
lemma p_pow_trans{f : AdicSeries 𝒪[K]}(sa : (p : ℝ)^(-1 : ℤ) *‖f‖ > 0): Ideal_quot_map (K := K) sa (varphi p f) = (p_pow (K := K) p sa
  (Ideal_quot_map (K := K) sa f)) := by
  simp[varphi, G_action,← Comp.equiv, lift_comp,← p_pow_equiv]
  have {x y :  HahnSeries.SummableFamily ℤ (𝒪[K] ⧸ (norm_le_Ideal sa))  ℤ} (rs : x = y): x.hsum =y.hsum :=by rw[rs]
  refine this (HahnSeries.SummableFamily.ext_iff.mpr fun n => ?_)
  simp only [Int.reduceNeg, Ideal_quot_map_lift, SummableFamily.comp, SummableFamily.self,
    SummableFamily.coe_mk, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one,
    HahnSeries.SummableFamily.coe_mk, p_pow_series]


  sorry

#check Comp.equiv
lemma psi_only {x : Fin p → AdicSeries 𝒪[K]} (hp : ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i) = 0) :
  ∀ i , x i = 0 := by
  by_contra sa
  simp at sa
  choose l sl  using sa
  have :=l.2
  have :∃ y : Fin p → AdicSeries 𝒪[K] ,  PowerSeries.binomialSeries 𝒪[K] (p - 1 - l : ℤ) • (∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i)) = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (y i) ∧  y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩ = x l :=by
    -- a difficulit step
    sorry
  obtain ⟨y, ⟨hy1, hy2⟩⟩:=this
  have : ‖x l‖ > 0 := by
    by_contra sa
    have : ‖x l‖ > 0 ∨ ‖x l‖ = 0 :=by exact Decidable.lt_or_eq_of_le' (Metric.nonneg_of_mem_sphere rfl)
    rcases this with j1|j2
    exact sa j1
    exact sl ((AdicSeries_norm_eq_zero K).mp j2)
  have l0: ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩‖ > 0 := by simpa[hy2]
  have l1 : (p : ℝ)^(-1 : ℤ) * ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩‖ > 0 :=by
    refine Left.mul_pos ?_ l0
    simp
    exact Nat.pos_of_neZero p
  have j: Ideal_quot_map (K := K) l1 (∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (y i)) = 0
   := by rw[← hy1, hp] ; simp
  have : Ideal_quot_map (K := K) l1 (∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
  varphi p (y i)) = ∑ i : Fin p , PowerSeries.binomialSeries (𝒪[K] ⧸ (norm_le_Ideal l1)) (i.1 : ℤ) • (p_pow (K := K) p l1
  (Ideal_quot_map (K := K) l1 (y i))) := by
    simp only [map_sum]
    sorry
  rw[j] at this
  have ln :  (Ideal_quot_map (K := K) l1 (y ⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩)) = 0 := by
    ext s
    have j: ((Ideal_quot_map l1) (y ⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩)).coeff s = (∑ i : Fin p , PowerSeries.binomialSeries (𝒪[K] ⧸ (norm_le_Ideal l1)) (i.1 : ℤ) • (p_pow (K := K) p l1
  (Ideal_quot_map (K := K) l1 (y i)))).coeff (s * p + p - 1) := by
      simp only [HahnSeries.coeff_sum]
      have :  ∑ i : Fin p , ((PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) (i.1 : ℤ)  • p_pow p l1
        ((Ideal_quot_map l1) (y i))).coeff (s * p + p - 1)) = ((PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) ((p - 1 : ℕ): ℤ)  • p_pow p l1
        ((Ideal_quot_map l1) (y ⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩))).coeff (s * p + p - 1)) := by
        refine Fintype.sum_eq_single (⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩ : Fin p) fun ⟨s1,s2⟩ hs => ?_
        simp at hs
        have fb: s1 ≤ p - 2 :=by sorry
        have (f : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩){s : ℤ}: PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s • f =
         (PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩)* f := by
          rfl
        simp only[this, HahnSeries.coeff_mul]
        refine sum_eq_zero fun x hx => ?_
        rcases (Int.lt_or_le x.1 0) with j1 | j2
        rw[PowerSeries.coeff_coe]
        simp[j1]
        rcases (Int.lt_or_le x.1 (s1 + 1)) with j1 | j3
        rw[PowerSeries.coeff_coe]
        simp only [Int.not_lt_of_ge j2, ↓reduceIte, PowerSeries.binomialSeries_coeff]
        have :=(Finset.mem_addAntidiagonal.mp hx).2.2
        have : x.2 = s * p + p - 1 - x.1 := by
          exact Eq.symm ((fun {b a c} ↦ Int.sub_eq_iff_eq_add'.mpr) (id (Eq.symm this)))
        simp[p_pow, this]
        intro hx
        choose l sl using hx
        have w:  p - 1 - x.1 = p*(l - s) := by sorry
        have :  p - 1 - x.1 > 0 :=by sorry
        have w: p - 1 - x.1 ≥ p :=by sorry
        have : ¬ p - 1 - x.1 ≥ p :=by sorry
        exact False.elim (this w)
        rw[PowerSeries.coeff_coe]
        simp only [Int.not_lt_of_ge j2, ↓reduceIte, PowerSeries.binomialSeries_coeff]
        have : Ring.choose (s1 : ℤ) x.1.natAbs = 0 := by
          simpa[Ring.choose_natCast s1 x.1.natAbs] using Nat.choose_eq_zero_iff.mpr (Int.ofNat_lt.mp (by simpa[Int.natAbs_of_nonneg j2]))
        simp[this]
      rw[this]
      have (f : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩){s : ℤ}: PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s • f =
        (PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩)* f := by
        rfl
      simp only[this, HahnSeries.coeff_mul]
      sorry

    -- a difficulit step
    rw[j, ← this]
    simp
  have : (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩) ∈  RingHom.ker (Ideal_quot_map (K := K) l1) := by simpa[RingHom.ker] using ln
  rw[ker_equiv] at this
  have : ‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ ≤ (p : ℝ)^(-1 : ℤ) *‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ :=by
    nth_rw 1 [AdicSeries_norm_eq]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
    simp only[norm_mk, BoundedContinuousFunction.coe_mk]
    by_contra sa
    have : ¬ (Ideal_quot_map (K := K) l1 (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)).coeff x = 0 :=by
      by_contra hg
      simp[Ideal_quot_map] at hg
      have : (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩).coeff x  ∈ (norm_le_Ideal l1) := by
          exact (Submodule.Quotient.mk_eq_zero (norm_le_Ideal l1)).mp hg
      simp only [norm_le_Ideal, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_setOf_eq] at this
      exact sa this
    have n:(Ideal_quot_map (K := K) l1 (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)).coeff x = 0 :=by
      rw[ln] ; simp
    exact this n
  have l: ¬  ‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ ≤ (p : ℝ)^(-1 : ℤ) *‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ :=by
    simp only [not_le]
    refine (mul_lt_iff_lt_one_left l0).mpr ?_
    sorry
  exact l this

#check RingHom.quotientKerEquivOfSurjective
lemma psi_exsit (f : AdicSeries 𝒪[K]): ∃! x : Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by
  sorry




noncomputable def psi: (AdicSeries 𝒪[K])  →ₗ[𝒪[K]] (AdicSeries 𝒪[K])  where
   toFun x := (psi_exsit p x).choose 0
   map_add' x y:=by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p y)
    obtain ⟨h3,l3⟩ :=Exists.choose_spec (psi_exsit p (x+y))
    have : x + y = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (((psi_exsit p x).choose i) +
     ((psi_exsit p y).choose i)) :=by simpa[h1, h2, map_add, LeftDistribClass.left_distrib] using Eq.symm sum_add_distrib
    rw[← (l3 _ this) ]
   map_smul' a x:= by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p (a•x))
    have : a • x = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
     varphi p (a • (psi_exsit p x).choose i)  :=by
      simp[map_smul,  h1, smul_sum]
      refine sum_congr rfl fun s hs => ?_
      sorry
    simp[← (l2 _ this)]

lemma varphi_is_inverse  : (psi p (K:=K)) ∘ (varphi p (K:=K))  = id :=by
  refine Eq.symm (funext fun f => ?_)
  simp[id_eq, psi]
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p (varphi p f))
  have : (varphi p f) =∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
   varphi p (if i = 0 then f else 0) :=by sorry
  simp[← (l1 _ this)]
/-  apply?
lemma action_equiv (a : ℤ_[p]) :   G_action a  ∘ AdicSeries.BoundedSeriesEmbadding (E:=E) =
 AdicSeries.BoundedSeriesEmbadding (E:=E) ∘  (PowerSeries.G_action p (E := E) a)  :=by
  ext f s
  simp[G_action, AdicSeries.BoundedSeriesEmbadding, PowerSeries.G_action, AdicSeries.comp,
  PowerSeries.comp, IsUnit_Hascomp _, PowerSeries.has_comp' _ _]
  sorry


variable [CharZero E]
lemma psi_equiv  :   (psi (E:=E)) ∘ AdicSeries.BoundedSeriesEmbadding (E:=E) =
 AdicSeries.BoundedSeriesEmbadding (E:=E) ∘  (PowerSeries.psi p (E := E))  :=by
  sorry

lemma X_inverse_is_stab : (psi) (single (-1) (1 : E)) = single (-1) (1 : E) :=by
  have : (single (-1) (1 : E)) = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi (single (-1) (1 : E))
  :=by
    sorry
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p (single (-1) (1 : E)))
  simp[psi, ← (l1 _ this)]




/-lemma bounded_pow (i : ℕ):∃ C, ∀ X Y , dist (coeff X (1 + (X:E⟦X⟧))^i) (coeff Y (1 + (X:E⟦X⟧))^i) ≤ C :=by sorry-/
-/
