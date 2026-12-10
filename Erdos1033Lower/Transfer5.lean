module

public import Erdos1033Lower.Check5

/-!
# Erdős 1033: the exact transfer for the 5-vertex certificate

`no_triangle`: let `A` be the (symmetric, irreflexive) boolean adjacency matrix of a graph on a
finite type `V` with `m` vertices. If every triangle `a b c` has
`deg a + deg b + deg c ≤ (143/100) m`, and the graph has at least `m² / 4` edges, then the graph has
no triangle.

Proof. Sum the weight `W` of the pulled-back labelled graph over **all** maps `φ : Fin 5 → V`
(injective or not: a non-injective `φ` still pulls back to a graph on five labelled vertices).

* Relabelling `φ` by a permutation of `Fin 5` permutes the maps, so the sum of `W` equals `1/120` of
  the sum of the symmetrised weight, which is `≤ 0` pointwise by the certificate (`cert_check`).
* Written as a five-fold sum over `a b c d e : V`, the sum of `W` splits into four parts:
  two sum-of-squares parts, each `≥ 0` because the tables are Gram matrices; the degree-sum part,
  which is at least `m²` times the number of (ordered) triangles, because for a triangle `a b c` the
  sum over `e` of `143 - 100 #{neighbours of e among a b c}` is
  `143 m - 100 (deg a + deg b + deg c) ≥ 0`; and the edge part, which is a non-negative multiple of
  `2 ∑ deg - m² ≥ 0`.

Every identity is exact, so the statement holds for every `m`.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower.N5

variable {V : Type*} [Fintype V]

/-- The labelled graph on `Fin 5` pulled back along `φ`. -/
def pat (A : V → V → Bool) (φ : Fin 5 → V) : Fin 5 → Fin 5 → Bool := fun i j => A (φ i) (φ j)

theorem sum_fin5 (F : (Fin 5 → V) → ℤ) :
    ∑ φ, F φ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F ![a, b, c, d, e] := by
  simp only [sum_fin_succ, sum_fin_zero]

/-! ### Symmetrisation -/

theorem sum_W_nonpos (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false) :
    ∑ φ : Fin 5 → V, W (pat A φ) ≤ 0 := by
  have key : ∀ l : List P5, (∀ p ∈ l, Function.Bijective p.app) →
      ∑ φ : Fin 5 → V, (l.map fun p => W fun i j => pat A φ (p.app i) (p.app j)).sum =
        l.length * ∑ φ : Fin 5 → V, W (pat A φ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      have h1 := sum_comp_perm (fun φ => W (pat A φ)) p.app (h p List.mem_cons_self)
      have h2 : ∑ φ : Fin 5 → V, W (fun i j => pat A φ (p.app i) (p.app j)) =
          ∑ φ : Fin 5 → V, W (pat A φ) := h1
      rw [h2]
      push_cast
      ring
  have h1 : ∑ φ : Fin 5 → V, symSum (pat A φ) ≤ 0 :=
    Finset.sum_nonpos fun φ _ => cert_check _ (fun i j => hs _ _) (fun i => hi _)
  have h2 := key plist plist_bijective
  rw [plist_length] at h2
  have h3 : ∑ φ : Fin 5 → V, symSum (pat A φ) = (120 : ℕ) * ∑ φ : Fin 5 → V, W (pat A φ) := h2
  rw [h3] at h1
  push_cast at h1
  linarith

/-! ### The four parts -/

theorem part_S3 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      m3 (A a b) (A a c) (A b c) *
        ldot (L3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
          (L3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  simp only [← Finset.mul_sum]
  exact mul_nonneg (m3_nonneg _ _ _)
    (sum_ldot_nonneg fun d => L3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))

theorem part_S1 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      m1 * ldot (L1 (A a b) (A a c) (A b c)) (L1 (A a d) (A a e) (A d e)) := by
  refine Finset.sum_nonneg fun a _ => ?_
  have h := sum_ldot_nonneg fun x : V × V => L1 (A a x.1) (A a x.2) (A x.1 x.2)
  simp only [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum]
  exact mul_nonneg m1_nonneg h

theorem part_L (A : V → V → Bool)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      100 * (deg A a + deg A b + deg A c) ≤ 143 * (Fintype.card V : ℤ)) :
    ∑ a : V, ∑ b : V, ∑ c : V, (Fintype.card V : ℤ) ^ 2 * bi (A a b && A a c && A b c) ≤
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
        cond (A a b && A a c && A b c)
          (lam (A a d) (A b d) (A c d) * (143 - 100 * (bi (A a e) + bi (A b e) + bi (A c e))) + 1)
          0 := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  cases h : (A a b && A a c && A b c)
  · simp [bi]
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hab, hac⟩, hbc⟩ := h
    have hsum : ∑ e : V, (143 - 100 * (bi (A a e) + bi (A b e) + bi (A c e))) =
        143 * (Fintype.card V : ℤ) - 100 * (deg A a + deg A b + deg A c) := by
      simp only [deg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hnn : 0 ≤ ∑ d : V, ∑ e : V,
        lam (A a d) (A b d) (A c d) * (143 - 100 * (bi (A a e) + bi (A b e) + bi (A c e))) := by
      simp only [← Finset.mul_sum, hsum]
      refine Finset.sum_nonneg fun d _ => mul_nonneg (lam_nonneg _ _ _) ?_
      linarith [hT a b c hab hac hbc]
    have hb : bi true = 1 := rfl
    have hc : ∑ _d : V, ∑ _e : V, (1 : ℤ) = (Fintype.card V : ℤ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    simp only [Bool.cond_true, Finset.sum_add_distrib, hb, mul_one, hc]
    linarith

theorem part_K2 (A : V → V → Bool)
    (hE : (Fintype.card V : ℤ) ^ 2 ≤ 2 * ∑ a, deg A a) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      alpha (A a b) (A a c) (A b c) * (2 * bi (A d e) - 1) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  simp only [← Finset.mul_sum, sum_sign]
  exact mul_nonneg (alpha_nonneg _ _ _) (by linarith)

/-! ### The transfer -/

/-- **Exact transfer.** If every triangle has degree sum at most `(143/100) m` and the graph has at
least `m² / 4` edges (`m² ≤ 2 ∑ deg`), then the graph has no triangle. -/
theorem no_triangle (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      100 * (deg A a + deg A b + deg A c) ≤ 143 * (Fintype.card V : ℤ))
    (hE : (Fintype.card V : ℤ) ^ 2 ≤ 2 * ∑ a, deg A a) (a b c : V) :
    ¬(A a b = true ∧ A a c = true ∧ A b c = true) := by
  rintro ⟨hab, hac, hbc⟩
  have h0 := sum_W_nonpos A hs hi
  rw [sum_fin5] at h0
  have h1 : ∀ a b c d e : V, W (pat A ![a, b, c, d, e]) =
      m3 (A a b) (A a c) (A b c) *
          ldot (L3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
            (L3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) +
        m1 * ldot (L1 (A a b) (A a c) (A b c)) (L1 (A a d) (A a e) (A d e)) +
        cond (A a b && A a c && A b c)
          (lam (A a d) (A b d) (A c d) * (143 - 100 * (bi (A a e) + bi (A b e) + bi (A c e))) + 1)
          0 +
        alpha (A a b) (A a c) (A b c) * (2 * bi (A d e) - 1) :=
    fun _ _ _ _ _ => rfl
  simp only [h1, Finset.sum_add_distrib] at h0
  have h3 := part_S3 A
  have h4 := part_S1 A
  have h5 := part_L A hT
  have h6 := part_K2 A hE
  -- the number of ordered triangles is positive
  have h7 : (1 : ℤ) ≤ ∑ a : V, ∑ b : V, ∑ c : V, bi (A a b && A a c && A b c) := by
    have e1 : bi (A a b && A a c && A b c) = 1 := by simp [hab, hac, hbc, bi]
    have hnn : ∀ x y z : V, 0 ≤ bi (A x y && A x z && A y z) := fun _ _ _ => bi_nonneg _
    calc (1 : ℤ) = bi (A a b && A a c && A b c) := e1.symm
      _ ≤ ∑ z : V, bi (A a b && A a z && A b z) :=
          Finset.single_le_sum (f := fun z => bi (A a b && A a z && A b z))
            (fun z _ => hnn a b z) (Finset.mem_univ c)
      _ ≤ ∑ y : V, ∑ z : V, bi (A a y && A a z && A y z) :=
          Finset.single_le_sum (f := fun y => ∑ z : V, bi (A a y && A a z && A y z))
            (fun y _ => Finset.sum_nonneg fun z _ => hnn a y z) (Finset.mem_univ b)
      _ ≤ ∑ x : V, ∑ y : V, ∑ z : V, bi (A x y && A x z && A y z) :=
          Finset.single_le_sum (f := fun x => ∑ y : V, ∑ z : V, bi (A x y && A x z && A y z))
            (fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => hnn x y z)
            (Finset.mem_univ a)
  have hm : (1 : ℤ) ≤ (Fintype.card V : ℤ) := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
    exact_mod_cast this
  simp only [← Finset.mul_sum] at h5
  nlinarith

end Erdos1033Lower.N5
