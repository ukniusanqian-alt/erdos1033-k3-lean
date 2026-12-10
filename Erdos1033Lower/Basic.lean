module

public import Mathlib

/-!
# Erdős 1033: common definitions and lemmas

A graph on a finite type `V` is given by a symmetric, irreflexive boolean matrix
`A : V → V → Bool`.

* `bi`, `sel8`, `ldot`, `all2`: the building blocks of the certificate data (evaluated by the
  kernel).
* `sum_ldot_nonneg`: a Gram form `∑ x, ∑ y, ⟨v x, v y⟩` is non-negative.
* `sum_comp_perm`, `sum_fin_succ`: sums over all maps `Fin k → V`.
* `list_sum_eq_sum_perm`, `sum_perm_comp`: sums over the permutations of `Fin k`.
* `sum_sign`: `∑ d, ∑ e, (2 [d ~ e] - 1) = 2 ∑ deg - m²`.
* `mantel`: Mantel's theorem.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower

/-- `1` for `true`, `0` for `false`. -/
def bi (b : Bool) : ℤ := cond b 1 0

/-- Eight-way selection by three booleans: returns `a_(x + 2y + 4z)`. -/
def sel8 {α : Type} (x y z : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 : α) : α :=
  cond z (cond y (cond x a7 a6) (cond x a5 a4)) (cond y (cond x a3 a2) (cond x a1 a0))

/-- Dot product of two lists of integers (entries beyond the shorter list are ignored). -/
def ldot : List ℤ → List ℤ → ℤ
  | a :: u, b :: v => a * b + ldot u v
  | _, _ => 0

/-- A boolean predicate holds for both booleans. -/
def all2 (p : Bool → Bool) : Bool := p false && p true

theorem all2_eq_true {p : Bool → Bool} : all2 p = true ↔ ∀ b, p b = true := by
  simp [all2, Bool.forall_bool]

theorem bi_nonneg (b : Bool) : 0 ≤ bi b := by cases b <;> decide

theorem ldot_head_tail (u v : List ℤ) :
    ldot u v = u.headD 0 * v.headD 0 + ldot u.tail v.tail := by
  cases u <;> cases v <;> simp [ldot]

theorem sum_mul_self_nonneg {ι : Type*} [Fintype ι] (f : ι → ℤ) : 0 ≤ ∑ x, ∑ y, f x * f y := by
  rw [← Finset.sum_mul_sum]
  exact mul_self_nonneg _

theorem sum_ldot_nonneg_aux {ι : Type*} [Fintype ι] :
    ∀ (n : ℕ) (v : ι → List ℤ), (∀ x, (v x).length ≤ n) → 0 ≤ ∑ x, ∑ y, ldot (v x) (v y)
  | 0, v, h => by
    have h0 : ∀ x, v x = [] := fun x => List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (h x))
    simp [h0, ldot]
  | n + 1, v, h => by
    have ih := sum_ldot_nonneg_aux n (fun x => (v x).tail) (fun x => by
      have := h x
      simp only [List.length_tail]
      omega)
    have h0 := sum_mul_self_nonneg fun x => (v x).headD 0
    have e : ∑ x, ∑ y, ldot (v x) (v y) =
        ∑ x, ∑ y, (v x).headD 0 * (v y).headD 0 + ∑ x, ∑ y, ldot (v x).tail (v y).tail := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => ldot_head_tail _ _
    rw [e]
    exact add_nonneg h0 ih

/-- A Gram form is non-negative. -/
theorem sum_ldot_nonneg {ι : Type*} [Fintype ι] (v : ι → List ℤ) :
    0 ≤ ∑ x, ∑ y, ldot (v x) (v y) :=
  sum_ldot_nonneg_aux (∑ x, (v x).length) v fun x =>
    Finset.single_le_sum (f := fun x => (v x).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)

variable {V : Type*} [Fintype V]

/-- The degree of `v` for a boolean adjacency matrix. -/
def deg (A : V → V → Bool) (v : V) : ℤ := ∑ w, bi (A v w)

/-! ### Sums over maps `Fin k → V` -/

theorem sum_comp_perm {k : ℕ} (F : (Fin k → V) → ℤ) (π : Fin k → Fin k)
    (hπ : Function.Bijective π) : ∑ φ : Fin k → V, F (φ ∘ π) = ∑ φ : Fin k → V, F φ :=
  Equiv.sum_comp ((Equiv.ofBijective π hπ).symm.arrowCongr (Equiv.refl V)) F

theorem sum_fin_succ {n : ℕ} (F : (Fin (n + 1) → V) → ℤ) :
    ∑ φ, F φ = ∑ a, ∑ ψ : Fin n → V, F (Matrix.vecCons a ψ) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => V)).sum_comp F, Fintype.sum_prod_type]
  rfl

theorem sum_fin_zero (F : (Fin 0 → V) → ℤ) : ∑ φ, F φ = F ![] := by
  rw [Fintype.sum_unique]
  congr 1

/-! ### Sums over permutations of `Fin k` -/

/-- A duplicate-free list of `k!` bijections of `Fin k` lists every permutation exactly once. -/
theorem list_sum_eq_sum_perm {k : ℕ} (l : List (Fin k → Fin k))
    (hbij : ∀ g ∈ l, Function.Bijective g) (hnd : l.Nodup) (hlen : l.length = k.factorial)
    (F : (Fin k → Fin k) → ℤ) : (l.map F).sum = ∑ σ : Equiv.Perm (Fin k), F ⇑σ := by
  classical
  have hsub : l.toFinset ⊆
      Finset.univ.image fun σ : Equiv.Perm (Fin k) => (⇑σ : Fin k → Fin k) := by
    intro g hg
    rw [List.mem_toFinset] at hg
    exact Finset.mem_image.2 ⟨Equiv.ofBijective g (hbij g hg), Finset.mem_univ _, rfl⟩
  have hcard : #(Finset.univ.image fun σ : Equiv.Perm (Fin k) => (⇑σ : Fin k → Fin k)) ≤
      #l.toFinset := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
    calc #(Finset.univ.image fun σ : Equiv.Perm (Fin k) => (⇑σ : Fin k → Fin k))
        ≤ #(Finset.univ : Finset (Equiv.Perm (Fin k))) := Finset.card_image_le
      _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← List.sum_toFinset F hnd, Finset.eq_of_subset_of_card_le hsub hcard, Finset.sum_image]
  intro σ _ τ _ h
  exact DFunLike.coe_injective h

/-- Composing with a fixed permutation permutes the permutations. -/
theorem sum_perm_comp {k : ℕ} (F : (Fin k → Fin k) → ℤ) (τ : Equiv.Perm (Fin k)) :
    ∑ σ : Equiv.Perm (Fin k), F (⇑τ ∘ ⇑σ) = ∑ σ : Equiv.Perm (Fin k), F ⇑σ :=
  Equiv.sum_comp (Equiv.mulLeft τ) fun σ => F ⇑σ

/-- Summing the sign `2 [d ~ e] - 1` over all ordered pairs. -/
theorem sum_sign (A : V → V → Bool) :
    ∑ d : V, ∑ e : V, (2 * bi (A d e) - 1) =
      2 * ∑ a, deg A a - (Fintype.card V : ℤ) ^ 2 := by
  simp only [deg, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-! ### Mantel's theorem -/

/-- **Mantel's theorem**: a triangle-free graph on `m` vertices has at most `m² / 4` edges. -/
theorem mantel (A : V → V → Bool) (hs : ∀ u v, A u v = A v u)
    (hno : ∀ a b c, ¬(A a b = true ∧ A a c = true ∧ A b c = true)) :
    2 * ∑ a, deg A a ≤ (Fintype.card V : ℤ) ^ 2 := by
  set m : ℤ := (Fintype.card V : ℤ) with hm_def
  set E : ℤ := ∑ a, deg A a with hE_def
  -- two adjacent vertices have disjoint neighbourhoods
  have hpair : ∀ v w, bi (A v w) * (deg A v + deg A w) ≤ bi (A v w) * m := by
    intro v w
    cases hvw : A v w
    · simp [bi]
    · have hle : deg A v + deg A w ≤ m := by
        unfold deg
        rw [← Finset.sum_add_distrib]
        calc ∑ u, (bi (A v u) + bi (A w u)) ≤ ∑ _u : V, (1 : ℤ) := by
              refine Finset.sum_le_sum fun u _ => ?_
              have := hno v w u
              cases hvu : A v u <;> cases hwu : A w u <;> simp_all [bi]
          _ = m := by simp [hm_def]
      simpa [bi] using hle
  -- the sum of squared degrees, counted along edges from both ends
  have h1 : ∑ v, deg A v ^ 2 = ∑ v, ∑ w, bi (A v w) * deg A v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sq, ← Finset.sum_mul]
    rfl
  have h2 : ∑ v, deg A v ^ 2 = ∑ v, ∑ w, bi (A v w) * deg A w := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [hs]
  have hsq : 2 * ∑ v, deg A v ^ 2 = ∑ v, ∑ w, bi (A v w) * (deg A v + deg A w) := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have hle : 2 * ∑ v, deg A v ^ 2 ≤ m * E := by
    rw [hsq]
    calc ∑ v, ∑ w, bi (A v w) * (deg A v + deg A w)
        ≤ ∑ v, ∑ w, bi (A v w) * m :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hpair v w
      _ = m * E := by
          simp only [hE_def, deg, ← Finset.sum_mul]
          ring
  have hcs : E ^ 2 ≤ m * ∑ v, deg A v ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun v => deg A v)
    simpa [hE_def, hm_def] using this
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  by_contra hcon
  rw [not_le] at hcon
  have hEpos : 0 < E := by nlinarith
  have h3 : m * (2 * ∑ v, deg A v ^ 2) ≤ m * (m * E) := mul_le_mul_of_nonneg_left hle hm
  have h4 : m ^ 2 * E < 2 * E * E := mul_lt_mul_of_pos_right hcon hEpos
  nlinarith

end Erdos1033Lower
