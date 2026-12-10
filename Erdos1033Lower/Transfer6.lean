module

public import Erdos1033Lower.Check6

/-!
# Erdős 1033: the exact transfer for the 6-vertex certificate

`no_triangle`: let `A` be the (symmetric, irreflexive) boolean adjacency matrix of a graph on a
finite type `V` with `m` vertices. If every triangle `a b c` has
`deg a + deg b + deg c ≤ (99/68) m`, and the graph has at least `m² / 4` edges, then the graph has
no triangle.

Proof. Sum the weight `W` of the pulled-back labelled graph over **all** maps `φ : Fin 6 → V`
(injective or not: a non-injective `φ` still pulls back to a graph on six labelled vertices).

* Relabelling `φ` by a permutation of `Fin 6` permutes the maps, so the sum of `W` equals `1/720` of
  the sum of the symmetrised weight, which is `≤ 0` pointwise by the certificate (`cert_check`).
* Written as a six-fold sum over `a b c d e f : V`, the sum of `W` splits into five parts:
  three sum-of-squares parts, each `≥ 0` because the tables are Gram matrices; the degree-sum part,
  which is at least `m³` times the number of (ordered) triangles, because for a triangle `a b c`
  the sum over `f` of `99 - 68 #{neighbours of f among a b c}` is
  `99 m - 68 (deg a + deg b + deg c) ≥ 0` and its multiplier (a non-negative table plus a Gram
  form) is `≥ 0`; and the edge part, which is a non-negative multiple (again a non-negative table
  plus a Gram form) of `2 ∑ deg - m² ≥ 0`.

Every identity is exact, so the statement holds for every `m`.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower.N6

variable {V : Type*} [Fintype V]

/-- The labelled graph on `Fin 6` pulled back along `φ`. -/
def pat (A : V → V → Bool) (φ : Fin 6 → V) : Fin 6 → Fin 6 → Bool := fun i j => A (φ i) (φ j)

theorem sum_fin6 (F : (Fin 6 → V) → ℤ) :
    ∑ φ, F φ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F ![a, b, c, d, e, f] := by
  simp only [sum_fin_succ, sum_fin_zero]

/-! ### Symmetrisation -/

theorem sum_W_nonpos (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false) :
    ∑ φ : Fin 6 → V, W (pat A φ) ≤ 0 := by
  have key : ∀ l : List P6, (∀ p ∈ l, Function.Bijective p.app) →
      ∑ φ : Fin 6 → V, (l.map fun p => W fun i j => pat A φ (p.app i) (p.app j)).sum =
        l.length * ∑ φ : Fin 6 → V, W (pat A φ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      have h1 := sum_comp_perm (fun φ => W (pat A φ)) p.app (h p List.mem_cons_self)
      have h2 : ∑ φ : Fin 6 → V, W (fun i j => pat A φ (p.app i) (p.app j)) =
          ∑ φ : Fin 6 → V, W (pat A φ) := h1
      rw [h2]
      push_cast
      ring
  have h1 : ∑ φ : Fin 6 → V, symSum (pat A φ) ≤ 0 :=
    Finset.sum_nonpos fun φ _ => cert_check _ (fun i j => hs _ _) (fun i => hi _)
  have h2 := key plist plist_bijective
  rw [plist_length] at h2
  have h3 : ∑ φ : Fin 6 → V, symSum (pat A φ) = (720 : ℕ) * ∑ φ : Fin 6 → V, W (pat A φ) := h2
  rw [h3] at h1
  push_cast at h1
  linarith

/-! ### The five parts -/

theorem part_S4 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
      m4 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) *
        ldot (L4 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e))
          (L4 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) (A a f) (A b f) (A c f) (A d f)) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun d _ => ?_
  simp only [← Finset.mul_sum]
  exact mul_nonneg (m4_nonneg _ _ _ _ _ _)
    (sum_ldot_nonneg fun e =>
      L4 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e))

theorem part_S2 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
      m2 (A a b) *
        ldot (L2 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d))
          (L2 (A a b) (A a e) (A a f) (A b e) (A b f) (A e f)) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have h := sum_ldot_nonneg fun x : V × V =>
    L2 (A a b) (A a x.1) (A a x.2) (A b x.1) (A b x.2) (A x.1 x.2)
  simp only [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum]
  exact mul_nonneg (m2_nonneg _) h

theorem part_S0 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
      m0 * ldot (L0 (A a b) (A a c) (A b c)) (L0 (A d e) (A d f) (A e f)) := by
  have h := sum_ldot_nonneg fun x : V × V × V =>
    L0 (A x.1 x.2.1) (A x.1 x.2.2) (A x.2.1 x.2.2)
  simp only [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum]
  exact mul_nonneg m0_nonneg h

theorem part_K3 (A : V → V → Bool)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      68 * (deg A a + deg A b + deg A c) ≤ 99 * (Fintype.card V : ℤ)) :
    ∑ a : V, ∑ b : V, ∑ c : V, (Fintype.card V : ℤ) ^ 3 * bi (A a b && A a c && A b c) ≤
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
        cond (A a b && A a c && A b c)
          ((lam (A a d) (A a e) (A b d) (A b e) (A c d) (A c e) (A d e) +
              mR * ldot (LR (A a d) (A b d) (A c d)) (LR (A a e) (A b e) (A c e))) *
            (99 - 68 * (bi (A a f) + bi (A b f) + bi (A c f))) + 1)
          0 := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  cases h : (A a b && A a c && A b c)
  · simp [bi]
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hab, hac⟩, hbc⟩ := h
    have hsum : ∑ f : V, (99 - 68 * (bi (A a f) + bi (A b f) + bi (A c f))) =
        99 * (Fintype.card V : ℤ) - 68 * (deg A a + deg A b + deg A c) := by
      simp only [deg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hq1 : 0 ≤ ∑ d : V, ∑ e : V,
        lam (A a d) (A a e) (A b d) (A b e) (A c d) (A c e) (A d e) :=
      Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => lam_nonneg _ _ _ _ _ _ _
    have hq2 : 0 ≤ ∑ d : V, ∑ e : V,
        mR * ldot (LR (A a d) (A b d) (A c d)) (LR (A a e) (A b e) (A c e)) := by
      simp only [← Finset.mul_sum]
      exact mul_nonneg mR_nonneg (sum_ldot_nonneg fun d => LR (A a d) (A b d) (A c d))
    have hq : 0 ≤ ∑ d : V, ∑ e : V,
        (lam (A a d) (A a e) (A b d) (A b e) (A c d) (A c e) (A d e) +
          mR * ldot (LR (A a d) (A b d) (A c d)) (LR (A a e) (A b e) (A c e))) := by
      simp only [Finset.sum_add_distrib]
      linarith
    have hb : bi true = 1 := rfl
    have hc : ∑ _d : V, ∑ _e : V, ∑ _f : V, (1 : ℤ) = (Fintype.card V : ℤ) ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hnn := mul_nonneg hq (sub_nonneg.2 (hT a b c hab hac hbc))
    rw [Finset.sum_mul] at hnn
    simp only [Finset.sum_mul] at hnn
    simp only [Bool.cond_true, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hb, mul_one, hc]
    linarith

theorem part_K2 (A : V → V → Bool)
    (hE : (Fintype.card V : ℤ) ^ 2 ≤ 2 * ∑ a, deg A a) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
      (alpha (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) +
          mS (A a b) * ldot (LS (A a b) (A a c) (A b c)) (LS (A a b) (A a d) (A b d))) *
        (2 * bi (A e f) - 1) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hq1 : 0 ≤ ∑ c : V, ∑ d : V, alpha (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => alpha_nonneg _ _ _ _ _ _
  have hq2 : 0 ≤ ∑ c : V, ∑ d : V,
      mS (A a b) * ldot (LS (A a b) (A a c) (A b c)) (LS (A a b) (A a d) (A b d)) := by
    simp only [← Finset.mul_sum]
    exact mul_nonneg (mS_nonneg _) (sum_ldot_nonneg fun c => LS (A a b) (A a c) (A b c))
  have hq : 0 ≤ ∑ c : V, ∑ d : V,
      (alpha (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) +
        mS (A a b) * ldot (LS (A a b) (A a c) (A b c)) (LS (A a b) (A a d) (A b d))) := by
    simp only [Finset.sum_add_distrib]
    linarith
  have hnn := mul_nonneg hq (sub_nonneg.2 hE)
  rw [Finset.sum_mul] at hnn
  simp only [Finset.sum_mul] at hnn
  simp only [← Finset.mul_sum, sum_sign]
  exact hnn

/-! ### The transfer -/

/-- **Exact transfer.** If every triangle has degree sum at most `(99/68) m` and the graph has at
least `m² / 4` edges (`m² ≤ 2 ∑ deg`), then the graph has no triangle. -/
theorem no_triangle (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      68 * (deg A a + deg A b + deg A c) ≤ 99 * (Fintype.card V : ℤ))
    (hE : (Fintype.card V : ℤ) ^ 2 ≤ 2 * ∑ a, deg A a) (a b c : V) :
    ¬(A a b = true ∧ A a c = true ∧ A b c = true) := by
  rintro ⟨hab, hac, hbc⟩
  have h0 := sum_W_nonpos A hs hi
  rw [sum_fin6] at h0
  have h1 : ∀ a b c d e f : V, W (pat A ![a, b, c, d, e, f]) =
      m4 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) *
          ldot (L4 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e))
            (L4 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) (A a f) (A b f) (A c f) (A d f)) +
        m2 (A a b) *
          ldot (L2 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d))
            (L2 (A a b) (A a e) (A a f) (A b e) (A b f) (A e f)) +
        m0 * ldot (L0 (A a b) (A a c) (A b c)) (L0 (A d e) (A d f) (A e f)) +
        cond (A a b && A a c && A b c)
          ((lam (A a d) (A a e) (A b d) (A b e) (A c d) (A c e) (A d e) +
              mR * ldot (LR (A a d) (A b d) (A c d)) (LR (A a e) (A b e) (A c e))) *
            (99 - 68 * (bi (A a f) + bi (A b f) + bi (A c f))) + 1)
          0 +
        (alpha (A a b) (A a c) (A a d) (A b c) (A b d) (A c d) +
            mS (A a b) * ldot (LS (A a b) (A a c) (A b c)) (LS (A a b) (A a d) (A b d))) *
          (2 * bi (A e f) - 1) :=
    fun _ _ _ _ _ _ => rfl
  simp only [h1, Finset.sum_add_distrib] at h0
  have h3 := part_S4 A
  have h4 := part_S2 A
  have h5 := part_S0 A
  have h6 := part_K3 A hT
  have h7 := part_K2 A hE
  -- the number of ordered triangles is positive
  have h8 : (1 : ℤ) ≤ ∑ a : V, ∑ b : V, ∑ c : V, bi (A a b && A a c && A b c) := by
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
  simp only [← Finset.mul_sum] at h6
  have hpos : 0 < (Fintype.card V : ℤ) ^ 3 *
      ∑ a : V, ∑ b : V, ∑ c : V, bi (A a b && A a c && A b c) :=
    mul_pos (pow_pos (by linarith) 3) (by linarith)
  linarith

end Erdos1033Lower.N6
