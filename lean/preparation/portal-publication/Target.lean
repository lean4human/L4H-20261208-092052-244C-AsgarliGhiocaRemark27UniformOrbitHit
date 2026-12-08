import Mathlib

open Polynomial

universe u

/-- Specialize a polynomial in the parameter at a point of the algebraic closure. -/
noncomputable def remark27Value {L : Type u} [Field L]
    (a : L[X]) (parameter : AlgebraicClosure L) : AlgebraicClosure L :=
  a.eval₂ (algebraMap L (AlgebraicClosure L)) parameter

/-- The monic family in equation (2.3.1), with its degree-`d - 1` term absent. -/
noncomputable def remark27Family {L : Type u} [Field L] (d : ℕ)
    (c : Fin (d - 1) → L[X]) (parameter x : AlgebraicClosure L) : AlgebraicClosure L :=
  x ^ d + ∑ i : Fin (d - 1), remark27Value (c i) parameter * x ^ (i : ℕ)

/-- The sufficiency expectation for condition (2), discussed in Remark 2.7. -/
def wishpool_target_prop : Prop :=
  ∀ (L : Type u) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (d : ℕ), 2 ≤ d → ∀ (c : Fin (d - 1) → L[X]) (α₁ α₂ β : L[X]),
    let f := remark27Family d c
    let a₁ := remark27Value α₁
    let a₂ := remark27Value α₂
    let b := remark27Value β
    (∃ k : ℕ, 0 < k ∧
      ((∀ parameter, (f parameter)^[k] (a₁ parameter) = b parameter) ∨
       (∀ parameter, (f parameter)^[k] (a₂ parameter) = b parameter))) →
    Set.Infinite {parameter : AlgebraicClosure L |
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        (f parameter)^[m] (a₁ parameter) = b parameter ∧
        (f parameter)^[n] (a₂ parameter) = b parameter}
