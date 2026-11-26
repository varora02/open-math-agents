import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cvetkovic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Strictness of the adjacency inertia bound for the four-cycle. -/
namespace GraphCertificate

open Matrix Polynomial SimpleGraph

/-- The maximum independent-set size of the four-cycle. -/
theorem cycleFour_indepNum : (cycleGraph 4).indepNum = 2 := by
  rw [indep_num_eq_computable]
  decide +kernel

/-- Candidate diagonalization witnesses from the integral-spectrum generator. -/
private theorem cycleFour_charpoly : ((cycleGraph 4).adjMatrix ℚ).charpoly = X ^ 4 - 4 * X ^ 2 := by
  let P : Matrix (Fin 4) (Fin 4) ℚ := !![-1,-1,0,1; 1,0,-1,1; -1,1,0,1; 1,0,1,1]
  let Q : Matrix (Fin 4) (Fin 4) ℚ := !![1/2,-1/2,1/2,-1/2; 0,0,0,0; 0,0,0,0; 1/2,1/2,1/2,1/2]
  let d : Fin 4 → ℚ := ![-2, 0, 0, 2]
  have ha : P * Q = (cycleGraph 4).adjMatrix ℚ := by decide +kernel
  have hd : Q * P = diagonal d := by decide +kernel
  rw [← ha, charpoly_mul_comm, hd, charpoly_diagonal]
  norm_num [d, Fin.prod_univ_succ, Polynomial.C_ofNat] <;> ring

theorem cycleFour_cvetkovic : cvetkovic (cycleGraph 4) = 3 := by
  let roots : Multiset ℝ := -2 ::ₘ 0 ::ₘ 0 ::ₘ 2 ::ₘ 0
  have hA : ((cycleGraph 4).adjMatrix ℚ).map (Rat.castHom ℝ) = (cycleGraph 4).adjMatrix ℝ := by
    ext i j
    by_cases h : (cycleGraph 4).Adj i j <;> simp [adjMatrix_apply, h]
  have hp : ((cycleGraph 4).adjMatrix ℝ).charpoly = X ^ 4 - 4 * X ^ 2 := by
    rw [← hA, charpoly_map, cycleFour_charpoly]
    simp
  have hf : (roots.map (fun a => X - C a)).prod = X ^ 4 - 4 * X ^ 2 := by
    norm_num [roots, Polynomial.C_ofNat] <;> ring
  have hr : ((cycleGraph 4).adjMatrix ℝ).charpoly.roots = roots := by
    rw [hp, ← hf, roots_multiset_prod_X_sub_C]
  unfold cvetkovic
  rw [hr]
  simp only [roots, Multiset.countP_cons, Multiset.countP_zero]
  norm_num

theorem cycleFour_strict : (cycleGraph 4).indepNum < cvetkovic (cycleGraph 4) := by
  rw [cycleFour_indepNum, cycleFour_cvetkovic]
  decide

#print axioms cycleFour_strict

end GraphCertificate
