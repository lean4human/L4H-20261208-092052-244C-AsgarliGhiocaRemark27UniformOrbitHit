import Target

open Polynomial

universe u

private noncomputable def witnessCoefficients {L : Type u} [Field L] : Fin (4 - 1) → L[X] :=
  ![C 1, X, X]

private theorem witnessFamily {L : Type u} [Field L]
    (parameter x : AlgebraicClosure L) :
    remark27Family 4 witnessCoefficients parameter x =
      x ^ 4 + 1 + parameter * x * (x + 1) := by
  simp [remark27Family, witnessCoefficients, Fin.sum_univ_three, remark27Value]
  ring

private theorem witnessFixesNegOne {L : Type u} [Field L] [CharP L 3]
    (parameter : AlgebraicClosure L) :
    remark27Family 4 witnessCoefficients parameter (-1) = -1 := by
  have : CharP (AlgebraicClosure L) 3 := charP_of_injective_algebraMap
    (algebraMap L (AlgebraicClosure L)).injective 3
  rw [witnessFamily]
  have hthree : (3 : AlgebraicClosure L) = 0 := CharP.cast_eq_zero _ 3
  linear_combination hthree

private theorem witnessNegOneNeOne {L : Type u} [Field L] [CharP L 3] :
    (-1 : AlgebraicClosure L) ≠ 1 := by
  have : CharP (AlgebraicClosure L) 3 := charP_of_injective_algebraMap
    (algebraMap L (AlgebraicClosure L)).injective 3
  intro h
  have hthree : (3 : AlgebraicClosure L) = 0 := CharP.cast_eq_zero _ 3
  have hone : (1 : AlgebraicClosure L) = 0 := by linear_combination hthree + h
  exact one_ne_zero hone

theorem wishpool_disproof : ¬ wishpool_target_prop.{u} := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let L := ULift.{u} (ZMod 3)
  have hinfinite := @h L inferInstance 3 inferInstance inferInstance 4 (by decide)
    witnessCoefficients (C 0) (C (-1)) (C 1)
  have hpersistent : ∃ k : ℕ, 0 < k ∧
      (∀ parameter : AlgebraicClosure L,
        (remark27Family 4 witnessCoefficients parameter)^[k]
          (remark27Value (C 0) parameter) = remark27Value (C 1) parameter) :=
    ⟨1, by decide, fun parameter => by
      simp [remark27Value, witnessFamily]⟩
  obtain ⟨k, hk, hfirst⟩ := hpersistent
  obtain ⟨parameter, hparameter⟩ := (hinfinite ⟨k, hk, Or.inl hfirst⟩).nonempty
  obtain ⟨m, n, _, _, _, hsecond⟩ := hparameter
  have hiterate := (Function.IsFixedPt.iterate (witnessFixesNegOne parameter) n)
  have hhit : (remark27Family 4 witnessCoefficients parameter)^[n] (-1) = 1 := by
    simpa [remark27Value] using hsecond
  exact (witnessNegOneNeOne (L := L)) (hiterate.symm.trans hhit)
