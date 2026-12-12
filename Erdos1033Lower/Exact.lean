module

public import Erdos1033Lower.Main
public import Erdos1033Lower.Upper

/-!
# Erdős 1033: the exact value `h(3682) = 5390`

Let `h(n)` be the largest number such that every graph on `n` vertices with more than `n² / 4`
edges contains a triangle whose vertices have degree sum at least `h(n)`.

* Lower bound (`Main.lean`): a graph on `3682` vertices with more than `3682² / 4` edges has a
  triangle of degree sum more than `(4574/3125) · 3682 = 5389.26…`, hence at least `5390`.
* Upper bound (`Upper.lean`): there is a graph on `3682` vertices with more than `3682² / 4` edges
  in which every triangle has degree sum at most `5390`.

Hence `h(3682) = 5390` (`exact_3682`).
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower

open scoped Classical in
/-- There is a graph on `3682` vertices with more than `3682² / 4` edges in which every triangle
has degree sum at most `5390`. -/
theorem upper_3682 :
    ∃ G : SimpleGraph (Fin 3682), 3682 ^ 2 < 4 * #G.edgeFinset ∧
      ∀ s : Finset (Fin 3682), G.IsNClique 3 s → ∑ v ∈ s, G.degree v ≤ 5390 :=
  upper_385_263 1 one_pos

/-- A graph on `3682` vertices with more than `3682² / 4` edges has a triangle whose degrees sum
to at least `5390`. -/
theorem lower_3682 (G : SimpleGraph (Fin 3682)) [DecidableRel G.Adj]
    (hE : 3682 ^ 2 < 4 * #G.edgeFinset) :
    ∃ t, G.IsNClique 3 t ∧ 5390 ≤ ∑ v ∈ t, G.degree v := by
  obtain ⟨t, ht, h⟩ := lower_4574_3125 G hE
  exact ⟨t, ht, by omega⟩

/-- `h(3682) = 5390`: the largest `h` such that every graph on `3682` vertices with more than
`3682² / 4` edges has a triangle whose degrees sum to at least `h` is `5390`. -/
theorem exact_3682 :
    IsGreatest {h : ℕ | ∀ (G : SimpleGraph (Fin 3682)) [DecidableRel G.Adj],
      3682 ^ 2 < 4 * #G.edgeFinset → ∃ t, G.IsNClique 3 t ∧ h ≤ ∑ v ∈ t, G.degree v} 5390 := by
  refine ⟨fun G _ hE => lower_3682 G hE, fun h hh => ?_⟩
  classical
  obtain ⟨G, hE, hT⟩ := upper_3682
  obtain ⟨t, ht, hle⟩ := hh G (by convert hE)
  exact hle.trans (by convert hT t ht)

end Erdos1033Lower
