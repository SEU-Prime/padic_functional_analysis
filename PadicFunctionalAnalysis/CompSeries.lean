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

@[simp]
theorem coeff_comp {f : (AdicSeries E)}{g : (AdicSeries E)ˣ}{n}(h : f.HasComp g) :
     (f ∘ᵃ g).coeff n = ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n :=by
  simp only [AdicSeries.comp,h, ↓reduceDIte]


theorem add_HasComp {f₁ f₂  :(AdicSeries E)}
{ g :(AdicSeries E)ˣ } (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂).HasComp g := by
  obtain ⟨N₁,⟨hN11,⟨C1,HC1⟩⟩⟩ := h₁
  obtain ⟨N₂,⟨hN21,⟨C2,HC2⟩⟩⟩ := h₂
  refine ⟨fun d => (by simpa [add_mul] using (N₁ _).add (N₂ _)) , ⟨(by simpa[add_mul, (Summable.tsum_add (N₁ _) (N₂ _))] using (hN11).add (hN21)), ⟨C1+C2 , fun x y
  => ?_⟩⟩⟩
  have :dist (∑' (a : ℤ), (f₁ + f₂).coeff a * ((g ^ a).1).coeff x) (∑' (a : ℤ), (f₁ + f₂).coeff a * ((g ^ a).1).coeff y)
  =‖(∑' (a : ℤ), (f₁).coeff a  * ((g ^ a).1).coeff x -∑' (a : ℤ), (f₁).coeff a * ((g ^ a).1).coeff y)
  +(∑' (a : ℤ), (f₂).coeff a  * ((g ^ a).1).coeff x -∑' (a : ℤ), (f₂).coeff a * ((g ^ a).1).coeff y)‖ :=by
    calc
    _= ‖(∑' (a : ℤ), (f₁ + f₂).coeff a * ((g ^ a).1).coeff x) - (∑' (a : ℤ), (f₁ + f₂).coeff a * ((g ^ a).1).coeff y)‖ :=by
      exact NormedAddGroup.dist_eq _ _
    _ = ‖( ∑' (b : ℤ), f₁.coeff b * ((g ^ b).1).coeff x + ∑' (b : ℤ), f₂.coeff b * ((g ^ b).1).coeff x)
    -( ∑' (b : ℤ), f₁.coeff b * ((g ^ b).1).coeff y + ∑' (b : ℤ), f₂.coeff b * ((g ^ b).1).coeff y)‖  :=by
      simp[add_mul, Summable.tsum_add (N₁ _) (N₂ _)]
    _=_:=by ring_nf
  rw[this]
  refine le_trans (norm_add_le _ _) (by simpa [← NormedAddGroup.dist_eq] using add_le_add (HC1 x y) (HC2 x y))

theorem add_comp {f₁ f₂  :(AdicSeries E)}{ g : (AdicSeries E)ˣ} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂) ∘ᵃ g =f₁ ∘ᵃ g + f₂ ∘ᵃ g  :=by
    ext n
    simp[comp,h₁,h₂,add_HasComp h₁ h₂,add_mul, (Summable.tsum_add (h₁.1 _) (h₂.1 _))]

theorem one_HasComp { g :( AdicSeries E)ˣ}:
    (1:( AdicSeries E)).HasComp g := by
  have l1 {n}: ∑' (a : ℤ), (if a = 0 then coeff ((g ^ a).1) n else 0) =
    ∑ a ∈ {( 0 :ℤ)}, if a = 0 then coeff ((g ^ a).1) n else 0 :=by
    refine tsum_eq_sum fun b hb => (by simp at hb ; simp[hb])
  refine ⟨fun s => summable_iff_vanishing_norm.mpr fun l hs => ⟨{0}, fun t ht => (by simp at ht ; simp[ht, hs])⟩
   , ⟨NormedAddCommGroup.tendsto_atBot.mpr fun s hs => ⟨-1 , fun n hi => ?_⟩ , ⟨2, fun x y => ?_⟩⟩⟩
  simp
  have :  ¬ n = 0 :=by
    refine Int.ne_of_lt (Int.lt_of_le_sub_one hi)
  simp[this, l1, hs]
  simp[l1]
  refine le_trans (dist_le_norm_add_norm _ _) ?_
  rcases eq_or_ne x 0 with j1|j2
  rcases eq_or_ne y 0 with j3|j4
  simp[j1, j3, one_add_one_eq_two]
  simp[j1,j4]
  rcases eq_or_ne y 0 with j3|j4
  simp[j2,j3]
  simp[j2,j4]


theorem one_comp {g :( AdicSeries E)ˣ}: (1:( AdicSeries E)) ∘ᵃ g = 1 := by
  ext n
  have l1 {n}: ∑' (a : ℤ), (if a = 0 then coeff ((g ^ a).1) n else 0) =
    ∑ a ∈ {( 0 :ℤ)}, if a = 0 then coeff ((g ^ a).1) n else 0 :=by
    refine tsum_eq_sum fun b hb => (by simp at hb ; simp[hb])
  simp[comp, one_HasComp, l1]

theorem zero_HasComp { g :( AdicSeries E)ˣ} : (0:( AdicSeries E)).HasComp g := by
   refine ⟨fun d => by simpa using summable_zero,⟨by simp,⟨0,by simp⟩⟩⟩


theorem zero_comp { g :( AdicSeries E)ˣ }: (0:( AdicSeries E)) ∘ᵃ g =0 := by simp[comp, zero_HasComp] ; rfl


theorem mul_HasComp {f₁ f₂  :(AdicSeries E)}{g :( AdicSeries E)ˣ}
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) : (f₁ * f₂).HasComp g := by
  obtain ⟨N₁,⟨hN11,⟨C1,HC1⟩⟩⟩ := h₁
  obtain ⟨N₂,⟨hN21,⟨C2,HC2⟩⟩⟩ := h₂
  refine ⟨fun d => ?_ , ⟨?_, ?_⟩⟩
  sorry
  sorry
  sorry

theorem mul_comp {f  g:(AdicSeries E)}{ h :( AdicSeries E)ˣ}(n : g.HasComp h)(m : f.HasComp h) :
    (f * g) ∘ᵃ h = f ∘ᵃ h * g ∘ᵃ h := by sorry





lemma IsUnit_padic (r : ℤ_[p]): IsUnit (AdicSeries.binomialSeries p E r - 1 : AdicSeries E) :=by
  sorry


lemma IsUnit_Hascomp {f : (AdicSeries E)}(a : ℤ_[p]) : f.HasComp  (IsUnit.unit (IsUnit_padic a)) :=sorry


noncomputable def G_action :ℤ_[p] →* ((AdicSeries E) →ₐ[E] (AdicSeries E)) where
  toFun a:= {
    toFun f:=f ∘ᵃ (IsUnit.unit (IsUnit_padic a))
    map_one' := one_comp
    map_mul' _ _ := mul_comp (IsUnit_Hascomp _) (IsUnit_Hascomp _)
    map_zero' := zero_comp
    map_add' _ _ := add_comp (IsUnit_Hascomp _) (IsUnit_Hascomp _)
    commutes' := sorry
  }
  map_one' :=by
    ext f n
    simp[coeff_comp (IsUnit_Hascomp _)]
    have {a:ℤ}: ((IsUnit.unit (IsUnit_padic (1 : ℤ_[p]))) ^ a).1  =(single a (1 : E)) :=by sorry
    simp only [this, coeff_single, mul_ite, mul_one, mul_zero]
    calc
    _= ∑ a ∈ { n } , if n = a then f.coeff a else 0 :=by
      refine tsum_eq_sum (fun a ha => ?_)
      simp at ha
      simp[show  ¬  n= a by exact fun a_1 ↦ ha (id (Eq.symm a_1))]
    _= _ :=sum_ite_eq_of_mem {n} n f.coeff (mem_singleton.mpr rfl)
  map_mul' := sorry



noncomputable def varphi :(AdicSeries E)  →ₐ[E]
 (AdicSeries E) := (G_action (p:=p) p)


lemma psi_exsit (f : AdicSeries E): ∃! x: Fin p → AdicSeries E ,
f = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi (p:=p) (E:=E) (x i) :=by sorry



noncomputable def psi: (AdicSeries E)  →ₗ[E] (AdicSeries E)  where
   toFun x := (psi_exsit x).choose 0
   map_add' x y:=by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit (p:=p) x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit (p:=p) y)
    obtain ⟨h3,l3⟩ :=Exists.choose_spec (psi_exsit (p:=p) (x+y))
    have : x+y = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi (p:=p) (((psi_exsit x).choose i) +
     ((psi_exsit y).choose i)) :=by simpa[h1, h2, map_add, LeftDistribClass.left_distrib] using Eq.symm sum_add_distrib
    rw[← (l3 _ this) ]
   map_smul' a x:= by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit (p:=p) x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit (p:=p) (a•x))
    have : a • x = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 •
     varphi (p:=p) (a • (psi_exsit (p:=p) x).choose i)  :=by
      simp[map_smul,  h1, smul_sum]
      refine sum_congr rfl fun s hs => ?_
      sorry
    simp[← (l2 _ this)]

lemma varphi_is_inverse  : (psi (p:=p) (E:=E)) ∘ (varphi (p:=p) (E:=E))  = id :=by
  refine Eq.symm (funext fun f => ?_)
  simp[id_eq, psi]
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit (p:=p) (varphi (p:=p) f))
  have : (varphi (p:=p) f) =∑ i :Fin p , AdicSeries.binomialSeries p E i.1 •
   varphi (p:=p) (if i = 0 then f else 0) :=by sorry
  simp[← (l1 _ this)]

lemma action_equiv (a : ℤ_[p]) :   G_action a  ∘ AdicSeries.BoundedSeriesEmbadding (E:=E) =
 AdicSeries.BoundedSeriesEmbadding (E:=E) ∘  (PowerSeries.G_action p (E := E) a)  :=by
  ext f s
  simp[G_action, AdicSeries.BoundedSeriesEmbadding, PowerSeries.G_action, AdicSeries.comp,
  PowerSeries.comp, IsUnit_Hascomp _, PowerSeries.has_comp' _ _]
  sorry


variable [CharZero E]
lemma psi_equiv  :   (psi (p:=p) (E:=E)) ∘ AdicSeries.BoundedSeriesEmbadding (E:=E) =
 AdicSeries.BoundedSeriesEmbadding (E:=E) ∘  (PowerSeries.psi p (E := E))  :=by
  sorry

lemma X_inverse_is_stab : (psi (p:=p)) (single (-1) (1 : E)) = single (-1) (1 : E) :=by
  have : (single (-1) (1 : E)) = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi (p:=p) (single (-1) (1 : E))
  :=by
    sorry
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit (p:=p) (single (-1) (1 : E)))
  simp[psi, ← (l1 _ this)]




/-lemma bounded_pow (i : ℕ):∃ C, ∀ X Y , dist (coeff X (1 + (X:E⟦X⟧))^i) (coeff Y (1 + (X:E⟦X⟧))^i) ≤ C :=by sorry-/
