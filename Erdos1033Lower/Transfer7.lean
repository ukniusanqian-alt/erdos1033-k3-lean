module

public import Erdos1033Lower.Check7

/-!
# Erdős 1033: the exact transfer for the 7-vertex certificate

`no_triangle`: let `A` be the (symmetric, irreflexive) boolean adjacency matrix of a graph on a
finite type `V` with `m` vertices. If every triangle `a b c` has
`deg a + deg b + deg c ≤ (4574/3125) m`, and the graph has at least `m² / 4` edges, then the graph
has no triangle.

Proof. Sum the weight `W` of the pulled-back labelled graph over **all** maps `φ : Fin 7 → V`
(injective or not: a non-injective `φ` still pulls back to a graph on seven labelled vertices).

* Relabelling `φ` by a permutation of `Fin 7` permutes the maps, so the sum of `W` equals `1/2520`
  of the sum of the symmetrised weight `halfSum`, which is `≤ 0` pointwise by the certificate
  (`cert_check`).
* Written as a seven-fold sum over `a b c d e f g : V`, the sum of `W` splits into five parts:
  three sum-of-squares parts (five, three and one labelled vertices), each `≥ 0` because the
  tables are Gram matrices; the degree-sum part, which is at least `m⁴` times the number of
  (ordered) triangles, because for a triangle `a b c` the sum over `d` of
  `4574 - 3125 #{neighbours of d among a b c}` is `4574 m - 3125 (deg a + deg b + deg c) ≥ 0` and
  its multiplier (a non-negative table plus Gram forms) is `≥ 0`; and the edge part, which is a
  non-negative multiple (again a non-negative table plus Gram forms) of `2 ∑ deg - m² ≥ 0`.

Every identity is exact, so the statement holds for every `m`.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower.N7

variable {V : Type*} [Fintype V]

/-- The labelled graph on `Fin 7` pulled back along `φ`. -/
def pat (A : V → V → Bool) (φ : Fin 7 → V) : Fin 7 → Fin 7 → Bool := fun i j => A (φ i) (φ j)

theorem sum_fin7 (F : (Fin 7 → V) → ℤ) :
    ∑ φ, F φ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, F ![a, b, c, d, e, f, g] := by
  simp only [sum_fin_succ, sum_fin_zero]

/-! ### Symmetrisation -/

theorem sum_W_nonpos (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false) :
    ∑ φ : Fin 7 → V, W (pat A φ) ≤ 0 := by
  have key : ∀ l : List P7, (∀ p ∈ l, Function.Bijective p.app) →
      ∑ φ : Fin 7 → V, (l.map fun p => W fun i j => pat A φ (p.app i) (p.app j)).sum =
        l.length * ∑ φ : Fin 7 → V, W (pat A φ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      have h1 := sum_comp_perm (fun φ => W (pat A φ)) p.app (h p List.mem_cons_self)
      have h2 : ∑ φ : Fin 7 → V, W (fun i j => pat A φ (p.app i) (p.app j)) =
          ∑ φ : Fin 7 → V, W (pat A φ) := h1
      rw [h2]
      push_cast
      ring
  have h1 : ∑ φ : Fin 7 → V, halfSum (pat A φ) ≤ 0 :=
    Finset.sum_nonpos fun φ _ => cert_check _ (fun i j => hs _ _) (fun i => hi _)
  have e : ∀ φ : Fin 7 → V, halfSum (pat A φ) =
      (hlist.map fun p => W fun i j => pat A φ (p.app i) (p.app j)).sum :=
    fun φ => sum_chunks _ hch
  have h2 := key hlist fun p hp => p.app_bijective (hlist_spec p hp).1
  rw [hlist_length] at h2
  simp only [e] at h1
  rw [h2] at h1
  push_cast at h1
  linarith

/-! ### The five parts -/

theorem part_S5 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V, ∑ g : V,
      (b5 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e)).m *
        ldot
          ((b5 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e)).L
            (A a f) (A b f) (A c f) (A d f) (A e f))
          ((b5 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e)).L
            (A a g) (A b g) (A c g) (A d g) (A e g)) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => ?_
  simp only [← Finset.mul_sum]
  exact mul_nonneg (b5 _ _ _ _ _ _ _ _ _ _).hm
    (sum_ldot_nonneg fun f =>
      (b5 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e)).L
        (A a f) (A b f) (A c f) (A d f) (A e f))

theorem part_S3 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V, ∑ g : V,
      (b3 (A a b) (A a c) (A b c)).m *
        ldot
          ((b3 (A a b) (A a c) (A b c)).L (A a d) (A a e) (A b d) (A b e) (A c d) (A c e) (A d e))
          ((b3 (A a b) (A a c) (A b c)).L (A a f) (A a g) (A b f) (A b g) (A c f) (A c g)
            (A f g)) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  have h := sum_ldot_nonneg fun x : V × V =>
    (b3 (A a b) (A a c) (A b c)).L (A a x.1) (A a x.2) (A b x.1) (A b x.2) (A c x.1) (A c x.2)
      (A x.1 x.2)
  simp only [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum]
  exact mul_nonneg (b3 _ _ _).hm h

theorem part_S1 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V, ∑ g : V,
      m1 * ldot (L1 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d))
        (L1 (A a e) (A a f) (A a g) (A e f) (A e g) (A f g)) := by
  refine Finset.sum_nonneg fun a _ => ?_
  have h := sum_ldot_nonneg fun x : V × V × V =>
    L1 (A a x.1) (A a x.2.1) (A a x.2.2) (A x.1 x.2.1) (A x.1 x.2.2) (A x.2.1 x.2.2)
  simp only [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum]
  exact mul_nonneg m1_nonneg h

theorem sum4_mul_add_one (P : V → ℤ) (Q : V → V → V → ℤ) :
    ∑ d : V, ∑ e : V, ∑ f : V, ∑ g : V, (Q e f g * P d + 1) =
      (∑ e : V, ∑ f : V, ∑ g : V, Q e f g) * (∑ d : V, P d) + (Fintype.card V : ℤ) ^ 4 := by
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

theorem part_K3 (A : V → V → Bool)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      3125 * (deg A a + deg A b + deg A c) ≤ 4574 * (Fintype.card V : ℤ)) :
    ∑ a : V, ∑ b : V, ∑ c : V, (Fintype.card V : ℤ) ^ 4 * bi (A a b && A a c && A b c) ≤
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V, ∑ g : V,
        cond (A a b && A a c && A b c)
          ((lam (A a e) (A a f) (A a g) (A b e) (A b f) (A b g) (A c e) (A c f) (A c g) (A e f)
                (A e g) (A f g) +
              mR (A a e) (A b e) (A c e) *
                ldot (LR (A a e) (A b e) (A c e) (A a f) (A b f) (A c f) (A e f))
                  (LR (A a e) (A b e) (A c e) (A a g) (A b g) (A c g) (A e g))) *
            (4574 - 3125 * (bi (A a d) + bi (A b d) + bi (A c d))) + 1)
          0 := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  cases h : (A a b && A a c && A b c)
  · simp [bi]
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hab, hac⟩, hbc⟩ := h
    have hsum : ∑ d : V, (4574 - 3125 * (bi (A a d) + bi (A b d) + bi (A c d))) =
        4574 * (Fintype.card V : ℤ) - 3125 * (deg A a + deg A b + deg A c) := by
      simp only [deg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hq1 : 0 ≤ ∑ e : V, ∑ f : V, ∑ g : V,
        lam (A a e) (A a f) (A a g) (A b e) (A b f) (A b g) (A c e) (A c f) (A c g) (A e f)
          (A e g) (A f g) :=
      Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ =>
        (Xo_spec _ _ _ _ _ _ _ _ _ _ _ _).2.2.1
    have hq2 : 0 ≤ ∑ e : V, ∑ f : V, ∑ g : V,
        mR (A a e) (A b e) (A c e) *
          ldot (LR (A a e) (A b e) (A c e) (A a f) (A b f) (A c f) (A e f))
            (LR (A a e) (A b e) (A c e) (A a g) (A b g) (A c g) (A e g)) := by
      refine Finset.sum_nonneg fun e _ => ?_
      simp only [← Finset.mul_sum]
      exact mul_nonneg (mR_nonneg _ _ _)
        (sum_ldot_nonneg fun f => LR (A a e) (A b e) (A c e) (A a f) (A b f) (A c f) (A e f))
    have hq : 0 ≤ ∑ e : V, ∑ f : V, ∑ g : V,
        (lam (A a e) (A a f) (A a g) (A b e) (A b f) (A b g) (A c e) (A c f) (A c g) (A e f)
            (A e g) (A f g) +
          mR (A a e) (A b e) (A c e) *
            ldot (LR (A a e) (A b e) (A c e) (A a f) (A b f) (A c f) (A e f))
              (LR (A a e) (A b e) (A c e) (A a g) (A b g) (A c g) (A e g))) := by
      simp only [Finset.sum_add_distrib]
      linarith
    have key := sum4_mul_add_one
      (fun d => 4574 - 3125 * (bi (A a d) + bi (A b d) + bi (A c d)))
      (fun e f g =>
        lam (A a e) (A a f) (A a g) (A b e) (A b f) (A b g) (A c e) (A c f) (A c g) (A e f)
            (A e g) (A f g) +
          mR (A a e) (A b e) (A c e) *
            ldot (LR (A a e) (A b e) (A c e) (A a f) (A b f) (A c f) (A e f))
              (LR (A a e) (A b e) (A c e) (A a g) (A b g) (A c g) (A e g)))
    have hnn := mul_nonneg hq (sub_nonneg.2 (hT a b c hab hac hbc))
    have hb : bi true = 1 := rfl
    simp only [Bool.cond_true]
    rw [key, hsum, hb, mul_one]
    linarith

theorem part_K2 (A : V → V → Bool)
    (hE : (Fintype.card V : ℤ) ^ 2 ≤ 2 * ∑ a, deg A a) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V, ∑ g : V,
      (alpha (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e) +
          mS3 (A a b) (A a c) (A b c) *
            ldot (LS3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
              (LS3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) +
          mS1 * ldot (LS1 (A a b) (A a c) (A b c)) (LS1 (A a d) (A a e) (A d e))) *
        (2 * bi (A f g) - 1) := by
  have h1 : 0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      alpha (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ =>
        (Yo_spec _ _ _ _ _ _ _ _ _ _).2.2
  have h2 : 0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      mS3 (A a b) (A a c) (A b c) *
        ldot (LS3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
          (LS3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
    simp only [← Finset.mul_sum]
    exact mul_nonneg (mS3_nonneg _ _ _)
      (sum_ldot_nonneg fun d => LS3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
  have h3 : 0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      mS1 * ldot (LS1 (A a b) (A a c) (A b c)) (LS1 (A a d) (A a e) (A d e)) := by
    refine Finset.sum_nonneg fun a _ => ?_
    have h := sum_ldot_nonneg fun x : V × V => LS1 (A a x.1) (A a x.2) (A x.1 x.2)
    simp only [Fintype.sum_prod_type] at h
    simp only [← Finset.mul_sum]
    exact mul_nonneg mS1_nonneg h
  have hY : 0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      (alpha (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e) +
        mS3 (A a b) (A a c) (A b c) *
          ldot (LS3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
            (LS3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) +
        mS1 * ldot (LS1 (A a b) (A a c) (A b c)) (LS1 (A a d) (A a e) (A d e))) := by
    simp only [Finset.sum_add_distrib]
    linarith
  have hnn := mul_nonneg hY (sub_nonneg.2 hE)
  have e : ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V, ∑ g : V,
      (alpha (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e) +
          mS3 (A a b) (A a c) (A b c) *
            ldot (LS3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
              (LS3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) +
          mS1 * ldot (LS1 (A a b) (A a c) (A b c)) (LS1 (A a d) (A a e) (A d e))) *
        (2 * bi (A f g) - 1) =
      (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
        (alpha (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e) +
          mS3 (A a b) (A a c) (A b c) *
            ldot (LS3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
              (LS3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) +
          mS1 * ldot (LS1 (A a b) (A a c) (A b c)) (LS1 (A a d) (A a e) (A d e)))) *
        (2 * ∑ a, deg A a - (Fintype.card V : ℤ) ^ 2) := by
    simp only [← Finset.mul_sum, sum_sign, ← Finset.sum_mul]
  rw [e]
  exact hnn

/-! ### The transfer -/

/-- **Exact transfer.** If every triangle has degree sum at most `(4574/3125) m` and the graph has
at least `m² / 4` edges (`m² ≤ 2 ∑ deg`), then the graph has no triangle. -/
theorem no_triangle (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      3125 * (deg A a + deg A b + deg A c) ≤ 4574 * (Fintype.card V : ℤ))
    (hE : (Fintype.card V : ℤ) ^ 2 ≤ 2 * ∑ a, deg A a) (a b c : V) :
    ¬(A a b = true ∧ A a c = true ∧ A b c = true) := by
  rintro ⟨hab, hac, hbc⟩
  have h0 := sum_W_nonpos A hs hi
  rw [sum_fin7] at h0
  have h1 : ∀ a b c d e f g : V, W (pat A ![a, b, c, d, e, f, g]) =
      (b5 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e)).m *
          ldot
            ((b5 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e)).L
              (A a f) (A b f) (A c f) (A d f) (A e f))
            ((b5 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e)).L
              (A a g) (A b g) (A c g) (A d g) (A e g)) +
        (b3 (A a b) (A a c) (A b c)).m *
          ldot
            ((b3 (A a b) (A a c) (A b c)).L (A a d) (A a e) (A b d) (A b e) (A c d) (A c e) (A d e))
            ((b3 (A a b) (A a c) (A b c)).L (A a f) (A a g) (A b f) (A b g) (A c f) (A c g)
              (A f g)) +
        m1 * ldot (L1 (A a b) (A a c) (A a d) (A b c) (A b d) (A c d))
          (L1 (A a e) (A a f) (A a g) (A e f) (A e g) (A f g)) +
        cond (A a b && A a c && A b c)
          ((lam (A a e) (A a f) (A a g) (A b e) (A b f) (A b g) (A c e) (A c f) (A c g) (A e f)
                (A e g) (A f g) +
              mR (A a e) (A b e) (A c e) *
                ldot (LR (A a e) (A b e) (A c e) (A a f) (A b f) (A c f) (A e f))
                  (LR (A a e) (A b e) (A c e) (A a g) (A b g) (A c g) (A e g))) *
            (4574 - 3125 * (bi (A a d) + bi (A b d) + bi (A c d))) + 1)
          0 +
        (alpha (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) (A d e) +
            mS3 (A a b) (A a c) (A b c) *
              ldot (LS3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))
                (LS3 (A a b) (A a c) (A b c) (A a e) (A b e) (A c e)) +
            mS1 * ldot (LS1 (A a b) (A a c) (A b c)) (LS1 (A a d) (A a e) (A d e))) *
          (2 * bi (A f g) - 1) :=
    fun _ _ _ _ _ _ _ => rfl
  simp only [h1, Finset.sum_add_distrib] at h0
  have h3 := part_S5 A
  have h4 := part_S3 A
  have h5 := part_S1 A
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
  have hpos : 0 < (Fintype.card V : ℤ) ^ 4 *
      ∑ a : V, ∑ b : V, ∑ c : V, bi (A a b && A a c && A b c) :=
    mul_pos (pow_pos (by linarith) 4) (by linarith)
  linarith

end Erdos1033Lower.N7
