instance  : CommSemiring (AdicSeries ℤ E) :=
  { inferInstanceAs (NonUnitalCommSemiring (AdicSeries ℤ E)),
    inferInstanceAs (Semiring (AdicSeries ℤ E)) with }

instance  : NonUnitalNonAssocRing (AdicSeries ℤ E) :=
  { inferInstanceAs (NonUnitalNonAssocSemiring (AdicSeries ℤ E)),
    inferInstanceAs (AddGroup (AdicSeries ℤ E)) with }

instance: NonUnitalRing (AdicSeries ℤ E) :=
  { inferInstanceAs (NonUnitalNonAssocRing (AdicSeries ℤ E)),
    inferInstanceAs (NonUnitalSemiring (AdicSeries ℤ E)) with }

instance : NonAssocRing (AdicSeries ℤ E) :=
  { inferInstanceAs (NonUnitalNonAssocRing (AdicSeries ℤ E)),
    inferInstanceAs (NonAssocSemiring (AdicSeries ℤ E)) with }

instance: Ring (AdicSeries ℤ E) :=
  { inferInstanceAs (Semiring (AdicSeries ℤ E)),
    inferInstanceAs (AddCommGroup (AdicSeries ℤ E)) with }

instance  : NonUnitalCommRing (AdicSeries ℤ E) :=
  { inferInstanceAs (NonUnitalCommSemiring (AdicSeries ℤ E)),
    inferInstanceAs (NonUnitalRing (AdicSeries ℤ E)) with }

instance : CommRing (AdicSeries ℤ E) :=
  { inferInstanceAs (CommSemiring (AdicSeries ℤ E)),
    inferInstanceAs (Ring (AdicSeries ℤ E)) with }

@[simps]
def single_zero.ringMap  : E →+* (AdicSeries ℤ E) :=
  { single.addMonoidHom 0 with
    map_one' :=rfl
    map_mul' a  b :=by
      unfold  single.addMonoidHom
      simp only [ZeroHom.toFun_eq_coe, single_mul, add_zero]
    map_zero'  :=by
      unfold  single.addMonoidHom
      simp only [ZeroHom.toFun_eq_coe, map_zero]

      }

end Mul
