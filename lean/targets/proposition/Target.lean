import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

/-- Multiplication of a nonempty list of factors. The empty case is unused for degree at least two. -/
def KrishnaSmaleMeanValue.factorProd {A : Type*} [Mul A] [Zero A] : List A → A
  | [] => 0
  | [x] => x
  | x :: tail@(_ :: _) => x * KrishnaSmaleMeanValue.factorProd tail

def KrishnaSmaleMeanValue.poly {A : Type*} [NonUnitalCommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) : A :=
  KrishnaSmaleMeanValue.factorProd (List.ofFn fun i => z - a i)

def KrishnaSmaleMeanValue.deriv {A : Type*} [NonUnitalCommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, KrishnaSmaleMeanValue.factorProd ((List.ofFn fun i => z - a i).eraseIdx j)

/-- Krishna, arXiv:2206.08154v1, Conjecture 2.1 with coefficient one. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [NonUnitalCommCStarAlgebra A] (n : ℕ), 2 ≤ n →
    ∀ (a : Fin n → A) (z : A), KrishnaSmaleMeanValue.deriv a z ≠ 0 →
      ∃ w : A, KrishnaSmaleMeanValue.deriv a w = 0 ∧ 0 < ‖z - w‖ ∧
        ‖KrishnaSmaleMeanValue.poly a z - KrishnaSmaleMeanValue.poly a w‖ /
          ‖z - w‖ ≤ ‖KrishnaSmaleMeanValue.deriv a z‖
