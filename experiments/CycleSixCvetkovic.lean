import FormalConjectures.WrittenOnTheWallII.Test

-- Credit: @varora02 (private calibration only)

namespace GraphCertificate

open Matrix Polynomial

abbrev M := Matrix (Fin 6) (Fin 6) ℚ

def adjacency : M := !![0, 1, 0, 0, 0, 1;
    1, 0, 1, 0, 0, 0;
    0, 1, 0, 1, 0, 0;
    0, 0, 1, 0, 1, 0;
    0, 0, 0, 1, 0, 1;
    1, 0, 0, 0, 1, 0]

private def P : M := !![-1, -1, -1, -1, 1, 1;
    1, 1, 0, -1, 0, 1;
    -1, 0, 1, 0, -1, 1;
    1, -1, -1, 1, -1, 1;
    -1, 1, 0, 1, 0, 1;
    1, 0, 1, 0, 1, 1]

private def Q : M := !![1/3, -1/3, 1/3, -1/3, 1/3, -1/3;
    1/6, -1/3, 1/6, 1/6, -1/3, 1/6;
    1/6, 1/6, -1/3, 1/6, 1/6, -1/3;
    -1/6, -1/3, -1/6, 1/6, 1/3, 1/6;
    1/6, -1/6, -1/3, -1/6, 1/6, 1/3;
    1/3, 1/3, 1/3, 1/3, 1/3, 1/3]

private def eigenvalues : Fin 6 → ℚ := ![-2, -1, -1, 1, 1, 2]

theorem charpoly_certificate : adjacency.charpoly = (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 4 : ℚ[X]) := by
  have hA : P * Q = adjacency := by decide +kernel
  have hD : Q * P = Matrix.diagonal eigenvalues := by decide +kernel
  rw [← hA, Matrix.charpoly_mul_comm, hD, Matrix.charpoly_diagonal]
  norm_num [eigenvalues, Fin.prod_univ_succ] <;> simp only [Polynomial.C_ofNat] <;> ring


theorem cycle_charpoly : ((SimpleGraph.cycleGraph 6).adjMatrix ℚ).charpoly =
    (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 4 : ℚ[X]) := by
  have h : (SimpleGraph.cycleGraph 6).adjMatrix ℚ = adjacency := by decide +kernel
  rw [h, charpoly_certificate]


end GraphCertificate
namespace OMA

open Matrix Polynomial SimpleGraph WrittenOnTheWallII.Test

private lemma cycle_charpoly_real :
    (C6.adjMatrix ℝ).charpoly = (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 4 : ℝ[X]) := by
  have h : (C6.adjMatrix ℚ).map (algebraMap ℚ ℝ) = C6.adjMatrix ℝ := by
    ext i j
    by_cases edge : C6.Adj i j <;> simp [adjMatrix_apply, edge]
  rw [← h, Matrix.charpoly_map, GraphCertificate.cycle_charpoly]
  simp

private def values : Multiset ℝ := -2 ::ₘ -1 ::ₘ -1 ::ₘ 1 ::ₘ 1 ::ₘ 2 ::ₘ 0

private lemma cycle_roots : (C6.adjMatrix ℝ).charpoly.roots = values := by
  rw [cycle_charpoly_real, ← Polynomial.roots_multiset_prod_X_sub_C values]
  congr 1
  simp [values] <;> simp only [Polynomial.C_ofNat] <;> ring

end OMA

open SimpleGraph

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  unfold cvetkovic
  rw [OMA.cycle_roots]
  simp only [OMA.values, Multiset.countP_cons, Multiset.countP_zero]
  norm_num
