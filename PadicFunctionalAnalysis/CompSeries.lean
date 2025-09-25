import PadicFunctionalAnalysis.AdicSeries
import PadicFunctionalAnalysis.AmiceEquiv
import PadicFunctionalAnalysis.ColmezTrans

set_option maxHeartbeats 0

variable {p : ℕ}[hp : Fact (Nat.Prime p)]{E : Type*}[NormedCommRing E]
[Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E][NormMulClass E][IsDomain E]
[NormOneClass E][IsUltrametricDist E][CompleteSpace E][Nontrivial E]

open Finset Filter Polynomial
open scoped PowerSeries LaurentSeries

namespace AdicSeries

def HasComp (f : (AdicSeries E)) (g : (AdicSeries E)ˣ): Prop :=
( ∀ d , Summable fun (a: ℤ) => f.coeff a * (g ^ a).1.coeff d) ∧
(Tendsto (fun n ↦ ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n) atBot (nhds 0))
∧ (∃ C, ∀ (x y : ℤ), dist (∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff x)
 (∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff y) ≤ C)


noncomputable def comp (f :(AdicSeries E)) (g : (AdicSeries E)ˣ)
  : AdicSeries E  :=
  letI:Decidable (f.HasComp g) :=Classical.propDecidable (f.HasComp g)
  if h:(f.HasComp g)  then (mk (fun n ↦ ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n)
  h.2.1 h.2.2) else 0


scoped infixr:90 " ∘ᵃ  " => AdicSeries.comp



theorem add_HasComp {f₁ f₂  :(AdicSeries E)}
{ g :(AdicSeries E)ˣ } (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂).HasComp g := by
  obtain ⟨N₁,⟨hN11,hN12⟩⟩ := h₁
  obtain ⟨N₂,⟨hN21,hN22⟩⟩ := h₂
  constructor
  intro d
  sorry
  constructor
  have:= (hN11.add hN21)
  sorry
  sorry

theorem add_comp {f₁ f₂  :(AdicSeries E)}{ g : (AdicSeries E)ˣ} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂)∘ᵃ   g =f₁  ∘ᵃ  g + f₂ ∘ᵃ g  := by


  sorry


theorem one_HasComp { g :( AdicSeries E)ˣ }:
    (1:( AdicSeries E)).HasComp g := by sorry


theorem one_comp { g :( AdicSeries E)ˣ }:
    (1:( AdicSeries E))∘ᵃ  g =1:= by sorry

theorem zero_HasComp { g :( AdicSeries E)ˣ }:
    (0:( AdicSeries E)).HasComp g := by sorry

theorem zero_comp { g :( AdicSeries E)ˣ }:
    (0:( AdicSeries E)) ∘ᵃ  g =0 := by sorry


theorem mul_HasComp {f₁ f₂  :(AdicSeries E)}{ g :( AdicSeries E)ˣ }
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁*f₂).HasComp g := by sorry


theorem  coeff_comp {f  :(AdicSeries E)}{g :( AdicSeries E)ˣ} {n}(h : f.HasComp g) :
     (f ∘ᵃ  g).coeff n =  ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n :=by
  simp only [AdicSeries.comp,h, ↓reduceDIte]


theorem mul_comp {f  g:(AdicSeries E)}{ h :( AdicSeries E)ˣ }(n : g.HasComp h)(m : f.HasComp h) :
    (f * g) ∘ᵃ  h = f ∘ᵃ  h * g ∘ᵃ  h := by sorry



lemma IsUnit_p : IsUnit (AdicSeries.binomialSeries p E p : AdicSeries E) :=by
  sorry


lemma HasComp_p (f :(AdicSeries E)) :f.HasComp (IsUnit.unit (IsUnit_p (p:=p) (E:=E))) :=by
 sorry


lemma IsUnit_punit (r:ℤ_[p]ˣ): IsUnit (AdicSeries.binomialSeries p E r : AdicSeries E) :=by
  sorry


lemma HasComp_punit  (r:ℤ_[p]ˣ)(f :(AdicSeries E)) : f.HasComp (IsUnit.unit (IsUnit_punit r)) :=by
  sorry


noncomputable def varphi :(AdicSeries E) →+* (AdicSeries E) where
  toFun f:=   f ∘ᵃ (IsUnit.unit (IsUnit_p (p:=p) (E:=E)))
  map_one' := one_comp
  map_mul' _ _:= mul_comp (HasComp_p _) (HasComp_p _)
  map_zero' :=zero_comp
  map_add' _ _ := add_comp  (HasComp_p _) (HasComp_p _)


noncomputable def G_action (r:ℤ_[p]ˣ) : (AdicSeries E) →+* (AdicSeries E) where
  toFun f:=   f ∘ᵃ (IsUnit.unit (IsUnit_punit r (p:=p) (E:=E)))
  map_one' := one_comp
  map_mul' _ _:= mul_comp (HasComp_punit r _) (HasComp_punit r _)
  map_zero' :=zero_comp
  map_add' _ _ := add_comp  (HasComp_punit r _) (HasComp_punit r _)
