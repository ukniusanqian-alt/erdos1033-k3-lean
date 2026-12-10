module

public import Erdos1033Lower.Transfer5
public import Erdos1033Lower.Transfer6
public import Erdos1033Lower.Transfer7

/-!
# Erdős 1033: the lower bounds for every `n`

`heavy_triangle_of_matrix` translates a statement about boolean adjacency matrices into a statement
about `SimpleGraph (Fin n)`; `not_cliqueFree_of_card_edges` is Mantel's theorem in the form used
here.

From the 7-vertex certificate (`Transfer7.lean`):

* `lower_4574_3125_of_triangle`: a graph on `n` vertices with at least `n² / 4` edges and at least
  one triangle has a triangle whose degrees sum to more than `(4574/3125) n`
  (`4574/3125 = 1.46368`).
* `lower_4574_3125`: a graph on `n` vertices with more than `n² / 4` edges has a triangle whose
  degrees sum to more than `(4574/3125) n`.

From the 6-vertex certificate (`Transfer6.lean`), independently of the above:

* `lower_99_68_of_triangle`: a graph on `n` vertices with at least `n² / 4` edges and at least one
  triangle has a triangle whose degrees sum to more than `(99/68) n`.
* `lower_99_68`: a graph on `n` vertices with more than `n² / 4` edges has a triangle whose degrees
  sum to more than `(99/68) n`.

From the 5-vertex certificate (`Transfer5.lean`), independently of the above and with a lighter
kernel check: `lower_143_100_of_triangle` and `lower_143_100`, the same statements with `143/100`.

There is no hypothesis on `n`.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The boolean adjacency matrix of a graph. -/
def adjMatrix : Fin n → Fin n → Bool := fun u v => decide (G.Adj u v)

theorem adjMatrix_symm (u v : Fin n) : adjMatrix G u v = adjMatrix G v u :=
  decide_eq_decide.2 (G.adj_comm u v)

theorem adjMatrix_irrefl (u : Fin n) : adjMatrix G u u = false := by
  simp [adjMatrix]

theorem deg_adjMatrix (v : Fin n) : deg (adjMatrix G) v = (G.degree v : ℤ) := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
  simp [deg, adjMatrix, bi]

theorem sum_deg_adjMatrix : ∑ v, deg (adjMatrix G) v = 2 * (#G.edgeFinset : ℤ) := by
  simp only [deg_adjMatrix]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Mantel's theorem: a graph on `n` vertices with more than `n² / 4` edges has a triangle. -/
theorem not_cliqueFree_of_card_edges (hE : n ^ 2 < 4 * #G.edgeFinset) : ¬G.CliqueFree 3 := by
  intro hfree
  have h := mantel (adjMatrix G) (adjMatrix_symm G) (by
    rintro a b c ⟨hab, hac, hbc⟩
    exact hfree {a, b, c} (SimpleGraph.is3Clique_triple_iff.2
      ⟨of_decide_eq_true hab, of_decide_eq_true hac, of_decide_eq_true hbc⟩))
  rw [sum_deg_adjMatrix, Fintype.card_fin] at h
  have h' : 4 * #G.edgeFinset ≤ n ^ 2 := by
    have : (4 * #G.edgeFinset : ℤ) ≤ (n : ℤ) ^ 2 := by linarith
    exact_mod_cast this
  omega

/-- From boolean matrices to graphs: if every graph (as a matrix) on `Fin n` with at least `n² / 4`
edges and a triangle has a triangle of degree sum more than `(p/q) n`, the same holds for `G`. -/
theorem heavy_triangle_of_matrix (p q : ℕ)
    (H : ∀ A : Fin n → Fin n → Bool, (∀ u v, A u v = A v u) → (∀ u, A u u = false) →
      (Fintype.card (Fin n) : ℤ) ^ 2 ≤ 2 * ∑ a, deg A a →
      (∃ a b c, A a b = true ∧ A a c = true ∧ A b c = true) →
      ∃ a b c, A a b = true ∧ A a c = true ∧ A b c = true ∧
        (p : ℤ) * (Fintype.card (Fin n) : ℤ) < q * (deg A a + deg A b + deg A c))
    (hE : n ^ 2 ≤ 4 * #G.edgeFinset) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ p * n < q * ∑ v ∈ t, G.degree v := by
  obtain ⟨t, ht⟩ : ∃ t, G.IsNClique 3 t := by
    by_contra hno
    exact hK fun t ht => hno ⟨t, ht⟩
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  obtain ⟨a, b, c, hab, hac, hbc, hsum⟩ := H (adjMatrix G) (adjMatrix_symm G) (adjMatrix_irrefl G)
    (by
      rw [sum_deg_adjMatrix, Fintype.card_fin]
      have : n ^ 2 ≤ 2 * (2 * #G.edgeFinset) := by omega
      exact_mod_cast this)
    ⟨a, b, c, decide_eq_true hab, decide_eq_true hac, decide_eq_true hbc⟩
  have hab' : G.Adj a b := of_decide_eq_true hab
  have hac' : G.Adj a c := of_decide_eq_true hac
  have hbc' : G.Adj b c := of_decide_eq_true hbc
  refine ⟨{a, b, c}, SimpleGraph.is3Clique_triple_iff.2 ⟨hab', hac', hbc'⟩, ?_⟩
  rw [Finset.sum_insert (by simp [hab'.ne, hac'.ne]), Finset.sum_insert (by simp [hbc'.ne]),
    Finset.sum_singleton]
  rw [Fintype.card_fin, deg_adjMatrix, deg_adjMatrix, deg_adjMatrix] at hsum
  rw [← add_assoc]
  exact_mod_cast hsum

/-- A graph on `n` vertices with at least `n² / 4` edges and at least one triangle has a triangle
whose degrees sum to more than `(143/100) n`. -/
theorem lower_143_100_of_triangle (hE : n ^ 2 ≤ 4 * #G.edgeFinset) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ 143 * n < 100 * ∑ v ∈ t, G.degree v := by
  refine heavy_triangle_of_matrix G 143 100 ?_ hE hK
  intro A hs hi hE' htri
  by_contra hcon
  obtain ⟨a, b, c, habc⟩ := htri
  refine N5.no_triangle A hs hi ?_ hE' a b c habc
  intro a b c hab hac hbc
  by_contra h
  exact hcon ⟨a, b, c, hab, hac, hbc, by push_cast; exact not_le.1 h⟩

/-- A graph on `n` vertices with more than `n² / 4` edges has a triangle whose degrees sum to more
than `(143/100) n`. -/
theorem lower_143_100 (hE : n ^ 2 < 4 * #G.edgeFinset) :
    ∃ t, G.IsNClique 3 t ∧ 143 * n < 100 * ∑ v ∈ t, G.degree v :=
  lower_143_100_of_triangle G hE.le (not_cliqueFree_of_card_edges G hE)

/-- A graph on `n` vertices with at least `n² / 4` edges and at least one triangle has a triangle
whose degrees sum to more than `(99/68) n`. -/
theorem lower_99_68_of_triangle (hE : n ^ 2 ≤ 4 * #G.edgeFinset) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ 99 * n < 68 * ∑ v ∈ t, G.degree v := by
  refine heavy_triangle_of_matrix G 99 68 ?_ hE hK
  intro A hs hi hE' htri
  by_contra hcon
  obtain ⟨a, b, c, habc⟩ := htri
  refine N6.no_triangle A hs hi ?_ hE' a b c habc
  intro a b c hab hac hbc
  by_contra h
  exact hcon ⟨a, b, c, hab, hac, hbc, by push_cast; exact not_le.1 h⟩

/-- A graph on `n` vertices with more than `n² / 4` edges has a triangle whose degrees sum to more
than `(99/68) n`. -/
theorem lower_99_68 (hE : n ^ 2 < 4 * #G.edgeFinset) :
    ∃ t, G.IsNClique 3 t ∧ 99 * n < 68 * ∑ v ∈ t, G.degree v :=
  lower_99_68_of_triangle G hE.le (not_cliqueFree_of_card_edges G hE)

/-- A graph on `n` vertices with at least `n² / 4` edges and at least one triangle has a triangle
whose degrees sum to more than `(4574/3125) n`. -/
theorem lower_4574_3125_of_triangle (hE : n ^ 2 ≤ 4 * #G.edgeFinset) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ 4574 * n < 3125 * ∑ v ∈ t, G.degree v := by
  refine heavy_triangle_of_matrix G 4574 3125 ?_ hE hK
  intro A hs hi hE' htri
  by_contra hcon
  obtain ⟨a, b, c, habc⟩ := htri
  refine N7.no_triangle A hs hi ?_ hE' a b c habc
  intro a b c hab hac hbc
  by_contra h
  exact hcon ⟨a, b, c, hab, hac, hbc, by push_cast; exact not_le.1 h⟩

/-- A graph on `n` vertices with more than `n² / 4` edges has a triangle whose degrees sum to more
than `(4574/3125) n`. -/
theorem lower_4574_3125 (hE : n ^ 2 < 4 * #G.edgeFinset) :
    ∃ t, G.IsNClique 3 t ∧ 4574 * n < 3125 * ∑ v ∈ t, G.degree v :=
  lower_4574_3125_of_triangle G hE.le (not_cliqueFree_of_card_edges G hE)

end Erdos1033Lower
