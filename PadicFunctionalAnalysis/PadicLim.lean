import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.RingHoms
import PadicFunctionalAnalysis.Lemmas2


open Filter Finset
variable (p : ℕ) [hp : Fact p.Prime]

variable {R : Type*} {E : Type*} [Semiring R] [TopologicalSpace R]
variable [TopologicalSpace E] [CommRing E] [IsTopologicalSemiring E] [Module R E]

notation "D(" R "," E ")" => ContinuousLinearMap (RingHom.id E) C(R, E) E

namespace PadicInt

lemma Basis_Equiv (n : ℕ) (a : ℕ) : (Set.preimage (PadicInt.toZModPow n) {(a :ZMod (p ^ n))}) = { b : ℤ_[p] | ‖b - a‖ ≤
 (p : ℝ)^( -n : ℤ)} := Set.ext fun x => ⟨fun hx => ((norm_le_pow_iff_mem_span_pow (x - (a:ℤ_[p])) n).mpr
  (by simpa [← ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast]
  using (sub_eq_zero_of_eq (by simpa [ Set.mem_preimage,
  Set.mem_singleton_iff] using  hx)))) ,fun hx => by
  simp only [ Set.mem_setOf_eq,norm_le_pow_iff_mem_span_pow, ← ker_toZModPow
  , RingHom.mem_ker,map_sub, map_natCast] at hx ;
  simpa using (congrFun (congrArg HAdd.hAdd (hx)) (a:ZMod (p ^ n)))⟩

abbrev PadicBasis (n : ℕ)(a : ℕ) : (TopologicalSpace.Clopens ℤ_[p]) :=
⟨Set.preimage (PadicInt.toZModPow n) {(a :ZMod (p ^ n))}, ⟨by simpa only[Basis_Equiv] using (isClosed_le (Continuous.norm
(continuous_sub_right (a:ℤ_[p]))) (continuous_const)) , by simpa only[Basis_Equiv,norm_le_pow_iff_norm_lt_pow_add_one] using
 (isOpen_lt (Continuous.norm  (continuous_sub_right (a:ℤ_[p])))
 (continuous_const))⟩⟩

variable{E : Type*}[NormedCommRing E]

noncomputable abbrev Padic_cover (n : ℕ)(a : ℕ): C(ℤ_[p],E) := ⟨Set.indicator
(PadicBasis p n a) 1, IsClopen.continuous_indicator (PadicBasis p n a).2 continuous_one⟩

noncomputable def Mul_measure_by_continuous_function (f : C(ℤ_[p], E)):
D(ℤ_[p], E) →+ D(ℤ_[p], E) := ⟨⟨fun μ =>⟨⟨⟨fun g => μ (g • f),fun s u => by simp only [smul_eq_mul,
  RightDistribClass.right_distrib,ContinuousLinearMap.map_add]⟩,
  by simp only [smul_eq_mul, Algebra.smul_mul_assoc, map_smul, RingHom.id_apply, implies_true]
   ⟩,by simpa using Continuous.comp' μ.2 (continuous_mul_const f)⟩, by simp ; rfl⟩, fun x y => by ext f ; simp⟩

noncomputable def Restriction (U : TopologicalSpace.Clopens ℤ_[p]
):  D(ℤ_[p], E) →+D(ℤ_[p], E) := Mul_measure_by_continuous_function p (⟨Set.indicator U 1,
  IsClopen.continuous_indicator U.2 continuous_one⟩)

lemma Sum_equiv (n : ℕ)(μ : D(ℤ_[p], E))(f : C(ℤ_[p], E)) : ∑ ( i : Fin (p^n)) , f i * (Restriction p (PadicBasis p n i) μ) 1
 - ∑ (i: Fin (p^n)), μ (Padic_cover p n i (E:=E) • f) = ∑ ( i : Fin (p^n)) , μ ( f i • Padic_cover p n i -
 Padic_cover p n i (E:=E) • f) :=by simpa [smul_eq_mul, map_sub, map_smul, sum_sub_distrib, sub_left_inj]
  using (Finset.sum_congr rfl fun x hx => (by simp[Restriction, Mul_measure_by_continuous_function,
  TopologicalSpace.Clopens.coe_mk,smul_eq_mul, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
  one_mul, Padic_cover]))

lemma Fin_Mod_equiv (n:ℕ){a b :Fin n}(hab : (a : ZMod n) = b): a = b :=by
  rcases (Fin.le_or_lt b a) with l1|l2
  · obtain ⟨c,sc⟩ :=exists_eq_mul_left_of_dvd ((Nat.modEq_iff_dvd' l1).mp
     ((ZMod.natCast_eq_natCast_iff (↑b) (↑a) n).mp (id (Eq.symm hab))))
    refine Fin.eq_of_val_eq ?_
    rw[(Nat.sub_eq_iff_eq_add l1).mp rfl,sc,Nat.add_eq_right,mul_eq_zero]
    by_contra ha
    obtain ⟨f1,f2⟩:=by simpa using ha
    apply (Nat.not_le_of_lt a.isLt)
    rw[(Nat.sub_eq_iff_eq_add l1).mp rfl,sc]
    exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left n (Nat.zero_lt_of_ne_zero f1))
  · obtain ⟨c,sc⟩ :=exists_eq_mul_left_of_dvd ((Nat.modEq_iff_dvd' (Nat.le_of_succ_le l2)).mp
     ((ZMod.natCast_eq_natCast_iff (↑a) (↑b) n).mp hab))
    refine Fin.eq_of_val_eq ?_
    rw[(Nat.sub_eq_iff_eq_add (Fin.le_of_lt l2)).mp rfl,sc,Nat.right_eq_add, mul_eq_zero]
    by_contra ha
    obtain ⟨f1,f2⟩:=by simpa using ha
    apply (Nat.not_le_of_lt b.isLt)
    rw[(Nat.sub_eq_iff_eq_add (Fin.le_of_lt l2)).mp rfl,sc]
    exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left n (Nat.zero_lt_of_ne_zero f1))

variable[Nontrivial E]

lemma Fun_decompose (n : ℕ)(f : C(ℤ_[p], E)) : f =  ∑ i : Fin (p ^ n) , Padic_cover p (E:=E) n i • f :=by
  refine ContinuousMap.ext fun x => ?_
  have l1 (i:Fin (p^n)) : (PadicBasis p n i).1.indicator (1:ℤ_[p] → E) x = if i =⟨(x.appr n),appr_lt x n⟩ then 1
      else 0 :=by
    rcases (eq_or_ne i ⟨(x.appr n),appr_lt x n⟩) with j1|j2
    · simp only [Set.indicator, j1, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply,
      ↓reduceIte, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]
      rfl
    · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Pi.ofNat_apply, j2,
      ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
      by_contra sa
      exact j2 (id (Eq.symm ( Fin_Mod_equiv  (p^n) sa)))
  have flk : ∑ (i : Fin (p^n) ),  (PadicBasis p n i).1.indicator 1 x * f x  =
    f x * ( ∑ (i : Fin (p^n) ), if i =⟨(x.appr n),appr_lt x n⟩ then 1 else 0) :=by
    simpa only[ Finset.mul_sum Finset.univ (fun i: Fin (p^n) ↦ if i = ⟨(x.appr n), appr_lt x n⟩ then 1 else 0) (f x)]
    using Finset.sum_congr rfl fun s hs  =>( by simp only [l1, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero])
  change f x = (Finset.univ.sum fun i : Fin (p ^ n) =>
    Padic_cover p (E := E) n (i : ℕ) • f) x
  rw [ContinuousMap.coe_sum]
  change f x = (∑ i : Fin (p ^ n),
    ((Padic_cover p (E := E) n (i : ℕ) • f : C(ℤ_[p], E)) : ℤ_[p] → E)) x
  rw [Fintype.sum_apply]
  simp only [ContinuousMap.smul_apply', Padic_cover]
  change f x = ∑ i : Fin (p ^ n),
    (Set.preimage (PadicInt.toZModPow n) {(i : ZMod (p ^ n))}).indicator 1 x * f x
  simpa using id (Eq.symm flk)

lemma Mea_decompose (n:ℕ )(μ : D(ℤ_[p],E))(f : C(ℤ_[p], E)) :
 μ f =  ∑ (i : Fin (p^n)) , μ ((Padic_cover (p:=p) (E:=E) n i )•  f):=by
  simpa only[← map_sum] using  DFunLike.congr rfl (Fun_decompose p n f)

variable [IsUltrametricDist E]


lemma Riemann_Sum (μ : D(ℤ_[p], E))(f:C(ℤ_[p], E)) :
  Tendsto (fun n : ℕ ↦ ∑ (i : Fin (p^n)) , f i * (Restriction p (PadicBasis p n i) μ) 1)
    atTop (nhds (μ f)) :=by
  refine NormedAddCommGroup.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨h1, sh, use⟩ :=(NormedAddCommGroup.tendsto_nhds_nhds.mp (Continuous.tendsto' μ.2 0 0 (ContinuousLinearMap.map_zero μ))) ε hε
  choose e se hsw using (ContinuousMap.uniform_continuity f h1 sh)
  obtain ⟨ms, hm⟩ := exists_pow_neg_lt p se
  refine ⟨ms, fun n smm => ?_⟩
  rw[Mea_decompose p n,Sum_equiv,Eq.symm (Finset.sum_range fun i ↦ μ (f ↑i • Padic_cover p n i - Padic_cover p n i • f))]
  refine IsUltrametricDist.Nonarchimedean (Aesop.range_nonempty (Ne.symm (NeZero.ne' (p ^ n)))) fun m fm => ?_
  simp only [sub_zero, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, ContinuousLinearMap.coe_coe] at use
  refine use _ ((ContinuousMap.norm_lt_iff _ sh).mpr fun x => ?_)
  simp only [smul_eq_mul, ContinuousMap.sub_apply, ContinuousMap.coe_smul, ContinuousMap.coe_mk,
    TopologicalSpace.Clopens.coe_mk, Pi.smul_apply, Set.indicator, PadicBasis, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, ContinuousMap.mul_apply,
    ite_mul, one_mul, zero_mul]
  rcases (eq_or_ne ((toZModPow n) x) ↑m) with l1|l2
  · have hxmem : x ∈ (PadicBasis p n m : Set ℤ_[p]) := by
      change toZModPow n x ∈ ({(m : ZMod (p ^ n))} : Set (ZMod (p ^ n)))
      simpa using l1
    simp only [hxmem, if_pos, ← dist_eq_norm]
    refine hsw (lt_of_le_of_lt ?_ hm)
    refine Preorder.le_trans _  ((p :ℝ)^ (-n :ℤ )) _  (by simp only[dist_eq_norm,
     norm_le_pow_iff_mem_span_pow,← ker_toZModPow, RingHom.mem_ker,map_sub, map_natCast,l1,sub_self]) ((zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr
     (Nat.Prime.one_lt hp.1)) ).mpr (by simpa [neg_le_neg_iff, Nat.cast_le] using smm))
  · have hxmem : x ∉ (PadicBasis p n m : Set ℤ_[p]) := by
      intro hx
      apply l2
      change x ∈ Set.preimage (toZModPow n) ({(m : ZMod (p ^ n))} : Set (ZMod (p ^ n))) at hx
      simpa using hx
    simpa [hxmem, sub_self, norm_zero] using sh

end PadicInt
