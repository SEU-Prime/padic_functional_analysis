import Mathlib


example (ha : CommRing (Quaternion ℝ)) : False :=by
  have: QuaternionAlgebra.mk (0,(1:ℝ),0,0) *QuaternionAlgebra.mk (0,0,(1:ℝ),0)
  =QuaternionAlgebra.mk (0,0,0,(1:ℝ)) :=by sorry
  sorry
example (I: Set (Quaternion ℝ))(hi :Nonempty I)
(ha:( ∀( i r :(Quaternion ℝ) ), (i ∈  I ) →  r*i ∈ I )) :
 I ={0}  ∨ I = ⊤
:=by
  obtain ⟨a,haj⟩:=nonempty_subtype.mp hi
  have: 0∈ I :=by simpa using ha a 0 haj
  have: {0} ≤ I :=by
    refine Set.le_iff_subset.mpr ?_
    exact Set.singleton_subset_iff.mpr this
  have:{0} =I  ∨  {0}<I   :=by refine le_iff_eq_or_lt.mp this
  rcases this with j1|j2
  rw[j1]
  simp
  simp only [Set.lt_eq_ssubset] at j2
  obtain ⟨m,hm⟩ :=Set.exists_of_ssubset j2
  simp at hm
  have: 1 ∈ I :=by simpa[inv_mul_cancel₀ hm.2] using ha m m⁻¹ hm.1
  have: I=⊤ :=by
   refine Eq.symm (Set.ext ?_)
   intro s
   constructor
   intro hs
   simpa using ha 1 s this
   intro se
   simp
  rw[this]
  simp
