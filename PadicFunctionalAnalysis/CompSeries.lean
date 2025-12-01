import PadicFunctionalAnalysis.AdicSeries
import PadicFunctionalAnalysis.AmiceEquiv
import PadicFunctionalAnalysis.ColmezTrans

set_option maxHeartbeats 0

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

lemma IsUnit_Hascomp {f : AdicSeries 𝒪[K]} (a : ℤ_[p]) : f.HasComp  (IsUnit.unit (IsUnit_padic p a)) := by
  refine ⟨fun d => ?_, ?_⟩
  sorry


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


lemma psi_exsit (f : AdicSeries 𝒪[K]): ∃! x: Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by sorry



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
