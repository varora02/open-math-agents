import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An exact finite certificate for the planar Moser spindle. Coordinates are
scaled by 12. Their squared distances have the form (p + q √3 √11) / 144. -/

namespace MoserSpindle

private structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def coords : Fin 7 → Coeff :=
  ![⟨0,0,0,0⟩, ⟨12,0,0,0⟩, ⟨6,0,6,0⟩, ⟨6,0,-6,0⟩,
    ⟨10,0,0,2⟩, ⟨5,-1,5,1⟩, ⟨5,1,-5,1⟩]

private noncomputable def realPoint (v : Coeff) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((v.a : ℝ) * Real.sqrt 3 + v.b * Real.sqrt 11) / 12,
     (v.c + v.d * (Real.sqrt 3 * Real.sqrt 11)) / 12]

noncomputable def point (i : Fin 7) := realPoint (coords i)

private def diff (u v : Coeff) : Coeff :=
  ⟨u.a-v.a, u.b-v.b, u.c-v.c, u.d-v.d⟩

private def rationalPart (z : Coeff) : ℤ := 3*z.a^2 + 11*z.b^2 + z.c^2 + 33*z.d^2
private def radicalPart (z : Coeff) : ℤ := 2*(z.a*z.b + z.c*z.d)

private theorem radical_sq : (Real.sqrt 3 * Real.sqrt 11)^2 = 33 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

private theorem distance_formula (u v : Coeff) :
    144 * dist (realPoint u) (realPoint v)^2 =
      ((rationalPart (diff u v) : ℤ) : ℝ) +
      (radicalPart (diff u v) : ℝ) * (Real.sqrt 3 * Real.sqrt 11) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [realPoint, Real.dist_eq, rationalPart, radicalPart, diff, sq_abs]
  ring_nf
  simp [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
  ring

private def P (i j : Fin 7) := rationalPart (diff (coords i) (coords j))
private def Q (i j : Fin 7) := radicalPart (diff (coords i) (coords j))

/-- Decidable edge test for the seven labeled vertices. -/
def edge (i j : Fin 7) : Bool := decide (P i j = 144 ∧ Q i j = 0)

theorem point_injective : Function.Injective point := by
  intro i j hij
  have h := distance_formula (coords i) (coords j)
  change 144 * dist (point i) (point j)^2 = (P i j : ℝ) + Q i j * _ at h
  rw [hij, dist_self] at h
  have hs : (P i j : ℝ)^2 = 33 * (Q i j : ℝ)^2 := by
    have hm : (P i j : ℝ) = -(Q i j * (Real.sqrt 3 * Real.sqrt 11)) := by linarith
    rw [hm, neg_sq, mul_pow, radical_sq, mul_comm]
  have hi : (P i j)^2 = 33 * (Q i j)^2 := by exact_mod_cast hs
  have cert : ∀ i j : Fin 7, (P i j)^2 = 33 * (Q i j)^2 → i = j := by decide +kernel
  exact cert i j hi

theorem edge_iff_unit_distance (i j : Fin 7) : edge i j = true ↔ dist (point i) (point j) = 1 := by
  have h := distance_formula (coords i) (coords j)
  change 144 * dist (point i) (point j)^2 = (P i j : ℝ) + Q i j * _ at h
  simp only [edge, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hq⟩
    rw [hp, hq] at h
    norm_num at h
    rcases h with h | h
    · exact h
    · linarith [dist_nonneg (x := point i) (y := point j)]
  · intro hdist
    rw [hdist] at h
    have hm : 144 - (P i j : ℝ) = (Q i j : ℝ) * (Real.sqrt 3 * Real.sqrt 11) := by linarith
    have hs : (144 - (P i j : ℝ))^2 = 33 * (Q i j : ℝ)^2 := by
      rw [hm, mul_pow, radical_sq, mul_comm]
    have hi : (144 - P i j)^2 = 33 * (Q i j)^2 := by exact_mod_cast hs
    have cert : ∀ i j : Fin 7, (144 - P i j)^2 = 33 * (Q i j)^2 → P i j = 144 ∧ Q i j = 0 := by
      decide +kernel
    exact cert i j hi

theorem eleven_edges :
    (Finset.univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 < ij.2 ∧ edge ij.1 ij.2)).card = 11 := by
  decide +kernel

theorem every_triple_has_unit_pair (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (point i) (point j) = 1 ∨ dist (point i) (point k) = 1 ∨ dist (point j) (point k) = 1 := by
  simp only [← edge_iff_unit_distance]
  have cert : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → edge i j ∨ edge i k ∨ edge j k := by
    decide +kernel
  exact cert i j k hij hik hjk

theorem independent_pair : dist (point 0) (point 1) ≠ 1 := by
  intro h
  exact (by decide +kernel : edge 0 1 ≠ true) ((edge_iff_unit_distance 0 1).2 h)

#print axioms point_injective
#print axioms edge_iff_unit_distance
#print axioms eleven_edges
#print axioms every_triple_has_unit_pair
#print axioms independent_pair

end MoserSpindle
