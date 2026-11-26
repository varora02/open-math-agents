import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

/-!
# A multipartite lower bound for graph Ramsey numbers

For a connected simple graph `G` on `m + 1` vertices, `ramsey_lower` proves
`k * m + 1 ≤ graphRamsey (⊤ : SimpleGraph (Fin (k + 1))) G`. The red graph has
`k` parts with `m` vertices each. Its red cliques meet each part at most once,
and its connected blue subgraphs lie in one part.
-/

namespace RamseyMultipartite
open SimpleGraph

/-- Red edges join vertices with different labels. Each label has a fiber of size m. -/
def multipartite (k m : ℕ) : SimpleGraph (Fin k × Fin m) :=
  (⊤ : SimpleGraph (Fin k)).comap Prod.fst

theorem obstruction_general (k m : ℕ) (G : SimpleGraph (Fin (m + 1))) (hG : G.Connected) :
    ¬ ((⊤ : SimpleGraph (Fin (k + 1))).IsContained (multipartite k m) ∨
        G.IsContained (multipartite k m)ᶜ) := by
  intro copies
  rcases copies with redCopy | blueCopy
  · obtain ⟨f⟩ := redCopy
    have inj : Function.Injective (fun i => (f i).1) := by
      intro i j heq
      by_contra hne
      have hdiff : (f i).1 ≠ (f j).1 := f.toHom.map_adj ((top_adj i j).2 hne)
      exact hdiff heq
    have h := Fintype.card_le_of_injective _ inj
    simp at h
  · obtain ⟨f⟩ := blueCopy
    have same_side (i j) : (f i).1 = (f j).1 := by
      obtain ⟨p⟩ := hG i j
      induction p with
      | nil => rfl
      | cons h _ ih =>
        exact (not_ne_iff.mp (f.toHom.map_adj h).2).trans ih
    have inj : Function.Injective (fun i => (f i).2) := by
      intro i j heq
      exact f.injective (Prod.ext (same_side i j) heq)
    have h := Fintype.card_le_of_injective _ inj
    simp at h


private theorem obstruction_below (k m N : ℕ) (hN : N ≤ k * m)
    (G : SimpleGraph (Fin (m + 1))) (hG : G.Connected) :
    ∃ C : SimpleGraph (Fin N), ¬ ((⊤ : SimpleGraph (Fin (k + 1))).IsContained C ∨
      G.IsContained Cᶜ) := by
  obtain ⟨e⟩ : Nonempty (Fin N ↪ Fin k × Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hN)
  let M := multipartite k m
  let t := SimpleGraph.Embedding.comap e M
  refine ⟨M.comap e, ?_⟩
  intro h
  exact obstruction_general k m G hG (h.imp (fun p => p.trans t.isContained)
    (fun p => p.trans (SimpleGraph.Embedding.complEquiv t).isContained))

private theorem copy_of_clique {n N : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (hs : S.card = n)
    (adj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C.Adj x y) : H.IsContained C := by
  classical
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  refine ⟨⟨⟨fun x => (e x).1, ?_⟩, ?_⟩⟩
  · intro i j hij
    apply adj _ (e i).2 _ (e j).2
    exact fun h => hij.ne (e.injective (Subtype.ext h))
  · intro i j hij
    exact e.injective (Subtype.ext hij)

-- A nonempty set of Ramsey sizes is essential since Nat.sInf of the empty set is zero.
private theorem ramsey_sizes_nonempty (s t : ℕ) (A : SimpleGraph (Fin s))
    (B : SimpleGraph (Fin t)) :
    {N : ℕ | ∀ C : SimpleGraph (Fin N), A.IsContained C ∨ B.IsContained Cᶜ}.Nonempty := by
  classical
  let N := (t + s).choose t
  refine ⟨N, ?_⟩
  intro C
  let c (e : Finset (Fin N)) := decide (∃ u ∈ e, ∃ v ∈ e, C.Adj u v)
  have cp (u v : Fin N) : c {u, v} = decide (C.Adj u v) := by
    simp [c, C.adj_comm]
  have h := Combinatorics.Diagonal.hasRamseyProperty_choose t s c Finset.univ
    (by simp [N])
  rcases h with ⟨S, -, hs, hc⟩ | ⟨S, -, hs, hc⟩
  · right
    apply copy_of_clique B _ S hs
    intro u hu v hv hne
    have hh := hc {u, v} (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (by simp [hne])
    rw [cp] at hh
    exact (C.compl_adj u v).2 ⟨hne, of_decide_eq_false hh⟩
  · left
    apply copy_of_clique A _ S hs
    intro u hu v hv hne
    have hh := hc {u, v} (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (by simp [hne])
    rw [cp] at hh
    exact of_decide_eq_true hh

/-- For a connected graph on `m + 1` vertices, the Ramsey number against a clique on
`k + 1` vertices is at least `k * m + 1`. -/
theorem ramsey_lower (k m : ℕ) (G : SimpleGraph (Fin (m + 1))) (hG : G.Connected) :
    k * m + 1 ≤ graphRamsey (⊤ : SimpleGraph (Fin (k + 1))) G := by
  unfold graphRamsey
  apply le_csInf (ramsey_sizes_nonempty _ _ _ _)
  intro N hN
  by_contra! h
  obtain ⟨C, bad⟩ := obstruction_below k m N (by omega) G hG
  exact bad (hN C)

#print axioms ramsey_lower
end RamseyMultipartite
