import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.RingHoms

open Filter Finset
variable {p : ℕ} [hp : Fact p.Prime]


namespace PadicInt

abbrev padicBasis (n:ℕ)(a : ℕ) : (Set ℤ_[p]) :=Set.preimage (PadicInt.toZModPow n) {(a :ZMod (p ^ n))}
lemma help1 (n:ℕ)(a :ℕ):(padicBasis (p:=p) n a) ={b:ℤ_[p]|‖b-a‖ ≤ (p:ℝ)^(-n :ℤ)} :=by
       ext x
       constructor
       · intro sx
         unfold padicBasis at sx
         simp at sx
         have:(toZModPow n) (x -(a:ℤ_[p]))  = 0 :=by
          simp
          rw[sx]
          simp
         simp only [ Set.mem_setOf_eq, ge_iff_le]
         have:  (x -(a:ℤ_[p]))  ∈ RingHom.ker (toZModPow n) :=by exact this
         rw[ker_toZModPow ] at this
         exact (norm_le_pow_iff_mem_span_pow (x - (a:ℤ_[p])) n).mpr this


       · intro sx
         simp only [Set.mem_setOf_eq] at sx
         simp
         rw[norm_le_pow_iff_mem_span_pow] at sx
         have:  (x -(a:ℤ_[p]))  ∈ RingHom.ker (toZModPow n) :=by
           rw[ker_toZModPow ]
           exact sx
         simp at this
         rw[← add_zero (a:(ZMod (p ^ n)) ),← this]
         ring


lemma IsClopen (n:ℕ)(a :ℕ) : IsClopen  (padicBasis (p:=p) n a) :=by
 rw[help1]
 constructor
 · refine isClosed_le (Continuous.norm  (continuous_sub_right (a:ℤ_[p]))) (continuous_const)
 · have l1 :IsOpen {b:ℤ_[p]|‖b-a‖ < (p:ℝ)^(-n+1 :ℤ)} :=by
    refine isOpen_lt (Continuous.norm  (continuous_sub_right (a:ℤ_[p]))) (continuous_const)
   have :{b:ℤ_[p]|‖b-a‖ < (p:ℝ)^(-n+1 :ℤ)} = {b:ℤ_[p]|‖b-a‖ ≤  (p:ℝ)^(-n :ℤ)} :=by
            ext x
            constructor
            · intro sx
              simp at sx
              simp only [ Set.mem_setOf_eq]
              rw[norm_le_pow_iff_norm_lt_pow_add_one]
              exact sx
            · intro sx
              simp only [ Set.mem_setOf_eq] at sx
              simp only [ Set.mem_setOf_eq]
              rw[←norm_le_pow_iff_norm_lt_pow_add_one]
              exact sx
   rw[this] at l1
   exact l1

noncomputable def Mul_measure_by_continuous_function :
 C(ℤ_[p],ℤ_[p])→ (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] ) →
(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )
  | f, μ =>{
    toFun  :=fun  g => μ (g • f)
    map_add' _ _:=by
     rw[smul_eq_mul,RightDistribClass.right_distrib,ContinuousLinearMap.map_add
      ,← smul_eq_mul,← smul_eq_mul ]
    map_smul' _ _:=by
      simp only [smul_eq_mul, Algebra.smul_mul_assoc, map_smul, RingHom.id_apply]
    cont := Continuous.comp'  μ.2 (continuous_mul_right f)
  }

lemma help2 (n:ℕ)(a b :Fin n)(hab : (a:ZMod ( n) )=b):a =b :=by
      rcases (Fin.le_or_lt b a) with l1|l2
      · have : n ∣ a.1-b.1 :=by
          refine (Nat.modEq_iff_dvd' l1).mp ?_
          exact (ZMod.natCast_eq_natCast_iff (↑b) (↑a) n).mp (id (Eq.symm hab))
        have :∃ c :ℕ , (a.1-b.1)=c*n :=by
          exact exists_eq_mul_left_of_dvd this
        choose c sc using this
        refine Fin.eq_of_val_eq ?_
        rw[(Nat.sub_eq_iff_eq_add l1).mp rfl,sc]
        simp only [Nat.add_eq_right,mul_eq_zero]
        by_contra sa
        simp at sa
        have :  a.1 ≥ n :=by
          rw[(Nat.sub_eq_iff_eq_add l1).mp rfl,sc]
          exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left n (Nat.zero_lt_of_ne_zero sa.1))
        have l:¬ a.1 ≥ n:=by
           simp only [ge_iff_le, not_le, Fin.is_lt]
        exact l this
      · have : n ∣ b.1-a.1 :=by

          refine (Nat.modEq_iff_dvd' (Nat.le_of_succ_le l2)).mp ?_
          exact (ZMod.natCast_eq_natCast_iff (↑a) (↑b) n).mp hab
        have :∃ c :ℕ , (b.1-a.1)=c*n :=by
          exact exists_eq_mul_left_of_dvd this
        choose c sc using this
        refine Fin.eq_of_val_eq ?_
        rw[(Nat.sub_eq_iff_eq_add (Nat.le_of_succ_le l2)).mp rfl,sc]
        simp only [right_eq_add, mul_eq_zero]
        by_contra sa
        simp at sa
        have :  b.1 ≥ n :=by
          rw[(Nat.sub_eq_iff_eq_add (Nat.le_of_succ_le l2)).mp rfl,sc]
          exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left (n) (Nat.zero_lt_of_ne_zero sa.1))
        have l:¬ b.1 ≥ n:=by
           simp only [ge_iff_le, not_le, Fin.is_lt]
        exact l this
lemma help3 {α : Type*} {F : α → ℤ_[p]} {t : ℝ } {s : Finset α} :
    s.Nonempty → (∀ i ∈ s, ‖F i‖  < t) →  ‖(∑ i ∈ s, F i)‖  < t := by
  classical
    refine s.induction_on (by rintro ⟨-, ⟨⟩⟩) ?_
    rintro a S haS IH - ht
    by_cases hs : S.Nonempty
    · rw [Finset.sum_insert haS]
      exact
        lt_of_le_of_lt (nonarchimedean _ _ )
          (max_lt (ht a (Finset.mem_insert_self a S))
            (IH hs fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)))
    · simp_all
noncomputable instance restriction (U:TopologicalSpace.Clopens ℤ_[p]
)(a:(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )): (C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]]  ℤ_[p] )
:= Mul_measure_by_continuous_function (⟨Set.indicator U 1,
 IsClopen.continuous_indicator U.2 continuous_one⟩) a

noncomputable abbrev p_adic_cover (n :ℕ )(a :ℕ):C(ℤ_[p],ℤ_[p]) :=
⟨Set.indicator (padicBasis (p:=p) n a) 1,
IsClopen.continuous_indicator (IsClopen n a) continuous_one⟩

lemma help41 (n:ℕ )(f:C(ℤ_[p],ℤ_[p]) ) :
 f =  ∑ (i: Fin (p^n) ) , ((p_adic_cover (p:=p) n i )•  f):=by
     ext m
     simp
     have l1 (i:Fin (p^n)) : (padicBasis n i).indicator (1:ℤ_[p] → ℤ_[p]) m = if i =⟨(m.appr n),appr_lt m n⟩ then 1
      else 0 :=by

        rcases (eq_or_ne i ⟨(m.appr n),appr_lt m n⟩) with j1|j2
        · simp only[j1,↓reduceIte]
          unfold Set.indicator padicBasis
          simp only [Fin.val_natCast, ZMod.natCast_mod, Set.mem_preimage, Set.mem_singleton_iff,
            Pi.one_apply, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]
          exact rfl
        · simp only[j2,↓reduceIte]
          unfold Set.indicator padicBasis
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, ite_eq_right_iff,
            one_ne_zero, imp_false]
          have : (toZModPow n) m = (⟨(m.appr n),appr_lt m n⟩ :Fin (p^n) ) :=by exact rfl
          rw[this]
          by_contra sa

          exact j2 (id (Eq.symm ( help2 (p^n) _ _   sa)))
     have flk: ∑ (i: Fin (p^n) ),  (padicBasis n i).indicator 1 m*f m  =
      f m * ( ∑ (i: Fin (p^n) ), if i =⟨(m.appr n),appr_lt m n⟩ then 1 else 0)
      :=by
         rw[ Finset.mul_sum Finset.univ (fun i: Fin (p^n) ↦ if i = ⟨(m.appr n), appr_lt m n⟩ then 1 else 0) (f m)]
         refine Finset.sum_congr rfl ?_
         intro x
         simp only [Finset.mem_univ, forall_const]
         simp_rw[l1]
         ring
     rw[Fintype.sum_ite_eq' _ fun j ↦ 1] at flk
     simp only [mul_one] at flk
     exact id (Eq.symm flk)
lemma help4 (n:ℕ )(μ :(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]] ℤ_[p] ))(f:C(ℤ_[p],ℤ_[p]) ) :
 μ f =  ∑ (i: Fin (p^n) ) , μ ((p_adic_cover (p:=p) n i )•  f):=by
      rw[← map_sum]
      refine DFunLike.congr rfl ?_
      exact help41 n f
lemma help5 (n:ℕ )(μ :(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]] ℤ_[p] ))(f:C(ℤ_[p],ℤ_[p]) ):∑ (i: Fin (p^n) ), f i * (restriction ⟨padicBasis (p:=p) n i,IsClopen n i ⟩ μ) 1 -
     ∑ (i: Fin (p^n) ), μ (p_adic_cover (p:=p) n i • f) = ∑ (i: Fin (p^n) ), μ (
        f i • p_adic_cover (p:=p) n i -p_adic_cover (p:=p) n i •f) :=by
       refine sub_eq_of_eq_add ?_
       rw[← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl ?_
       intro s sx
       unfold p_adic_cover restriction Mul_measure_by_continuous_function
       simp only [TopologicalSpace.Clopens.coe_mk, smul_eq_mul, ContinuousLinearMap.coe_mk',
         LinearMap.coe_mk, AddHom.coe_mk, one_mul, map_sub, map_smul, sub_add_cancel]
lemma Riemann_Sum (μ :(C(ℤ_[p],ℤ_[p]) →L[ℤ_[p]] ℤ_[p] ))(f:C(ℤ_[p],ℤ_[p]) ) :
Tendsto (fun n :ℕ  ↦ ∑ (i: Fin (p^n) ) ,f i * (restriction ⟨padicBasis (p:=p) n i,IsClopen n i ⟩ μ 1) )
(atTop) (nhds (μ f)) :=by
   rw[NormedAddCommGroup.tendsto_atTop]
   intro ε hε
   have:=Continuous.tendsto' μ.2 0 0 (ContinuousLinearMap.map_zero μ)
   rw[NormedAddCommGroup.tendsto_nhds_nhds] at this
   simp at this
   choose h1 sh use using (this  ε hε)
   choose e se hsw using (ContinuousMap.uniform_continuity f h1 sh)
   obtain ⟨ms, hm⟩ := exists_pow_neg_lt p se
   use ms
   intro n snm
   rw[help4,help5,Eq.symm (Finset.sum_range fun i ↦ μ (f ↑i • p_adic_cover n i - p_adic_cover n i • f))]
   refine help3 (p:=p) (Aesop.range_nonempty (Ne.symm (NeZero.ne' (p ^ n)))) ?_
   intro m fm
   refine use _ ?_
   rw[ContinuousMap.norm_lt_iff _ sh]
   intro x
   unfold p_adic_cover padicBasis Set.indicator
   simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul,
     ContinuousMap.sub_apply, ContinuousMap.coe_smul, ContinuousMap.coe_mk, Pi.smul_apply, mul_ite,
     mul_one, mul_zero, ContinuousMap.mul_apply, ite_mul, one_mul, zero_mul]
   rcases (eq_or_ne ((toZModPow n) x) ↑m) with l1|l2
   · simp only[l1,↓reduceIte]
     refine hsw ?_
     refine lt_of_le_of_lt ?_ hm
     have:(toZModPow n) ((m :ℤ_[p])-x) =0 :=by
      simp only [map_sub, map_natCast]
      rw[l1]
      simp only [sub_self]
     rw[← RingHom.mem_ker,ker_toZModPow,← norm_le_pow_iff_mem_span_pow] at this
     refine Preorder.le_trans _ _ _  this ?_
     refine (zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr (Nat.Prime.one_lt hp.1)) ).mpr ?_
     simp only [neg_le_neg_iff, Nat.cast_le]
     exact snm

   · simp only[l2,↓reduceIte,sub_self, norm_zero]
     exact sh



















end PadicInt
