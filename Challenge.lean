module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Challenge: lower bounds `4574/3125` and `99/68` for Erdős Problem 1033, for every `n`

Let `h(n)` be the largest number such that every graph on `n` vertices with more than `n² / 4`
edges contains a triangle whose vertices have degrees summing to at least `h(n)`. This is a problem
of Bollobás and Erdős, see https://www.erdosproblems.com/1033. Fan (*Degree sum for a triangle in a
graph*, J. Graph Theory 12 (1988), 249–263) proved `h(n) ≥ (21/16) n`.

The first statement below says `h(n) > (4574/3125) n` for every `n` (`4574/3125 = 1.46368`). It has
the shape of `Erdos1033.erdos_1033.variants.fan` of google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/1033.lean`), with `21 * n ≤ 16 * _` replaced by
`4574 * n < 3125 * _`. The second statement has the weaker hypotheses "at least `n² / 4` edges and
at least one triangle". The third and fourth statements are the same with `99/68 = 1.4558…`; they
follow from the first two, and are kept because they have an independent proof. This file imports
only Mathlib.
-/

@[expose] public section

namespace Erdos1033

/-- Every graph on `n` vertices with more than `n² / 4` edges contains a triangle whose vertex
degrees sum to more than `(4574/3125) n`. -/
theorem erdos_1033.variants.lower_4574_3125 (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 < 4 * G.edgeFinset.card) :
    ∃ t, G.IsNClique 3 t ∧ 4574 * n < 3125 * ∑ v ∈ t, G.degree v := by
  sorry

/-- Every graph on `n` vertices with at least `n² / 4` edges and at least one triangle contains a
triangle whose vertex degrees sum to more than `(4574/3125) n`. -/
theorem erdos_1033.variants.lower_4574_3125_of_triangle (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 ≤ 4 * G.edgeFinset.card) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ 4574 * n < 3125 * ∑ v ∈ t, G.degree v := by
  sorry

/-- Every graph on `n` vertices with more than `n² / 4` edges contains a triangle whose vertex
degrees sum to more than `(99/68) n`. -/
theorem erdos_1033.variants.lower_99_68 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : n ^ 2 < 4 * G.edgeFinset.card) :
    ∃ t, G.IsNClique 3 t ∧ 99 * n < 68 * ∑ v ∈ t, G.degree v := by
  sorry

/-- Every graph on `n` vertices with at least `n² / 4` edges and at least one triangle contains a
triangle whose vertex degrees sum to more than `(99/68) n`. -/
theorem erdos_1033.variants.lower_99_68_of_triangle (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 ≤ 4 * G.edgeFinset.card) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ 99 * n < 68 * ∑ v ∈ t, G.degree v := by
  sorry

end Erdos1033
