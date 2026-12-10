module

public import Erdos1033Lower.Basic

/-!
# Erdős 1033: tools for the 7-vertex certificate

The 7-vertex certificate is checked by the kernel on tables of natural numbers. This file contains
the definitions that the kernel evaluates, written so that every step is cheap (binary trees of
closed terms, recursors instead of compiled recursion, `Nat.add`/`Nat.mul` on literals), and the
lemmas that relate them to the definitions used in the proofs.

* `t2`, `t4`, `t8`: a table indexed by booleans, as a tree.
* `ldotR`: the dot product `ldot`, by recursors (`ldotR_eq`).
* `B21`: the 21 adjacency bits of a labelled graph on seven vertices; `P7`: a map `Fin 7 → Fin 7`.
* `sumA`, `sumAA`: sums of natural numbers over (lists of) lists (`sumAA_cast`).
* `lexLt`, `valF`: lexicographic comparison of two bit strings (`lexLt_val`, `lexLt_app`).
* `Blk5`, `Blk3`: a sum-of-squares block together with its table of Gram values, shifted by an
  offset to natural numbers; `chk5`, `chk3`, `chk3s` are the kernel checks that produce them.
-/

@[expose] public noncomputable section

namespace Erdos1033Lower.N7

/-! ### Tables -/

/-- A table with two entries: `t2 x0 x1 b = x_b`. -/
def t2 {α : Type} (x0 x1 : α) : Bool → α := fun a => cond a x1 x0

/-- A table with four entries: `t4 x0 … x3 a b = x_(a + 2b)`. -/
def t4 {α : Type} (x0 x1 x2 x3 : α) : Bool → Bool → α :=
  fun a b => cond b (cond a x3 x2) (cond a x1 x0)

/-- A table with eight entries: `t8 x0 … x7 a b c = x_(a + 2b + 4c)`. -/
def t8 {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : Bool → Bool → Bool → α :=
  fun a b c => cond c (cond b (cond a x7 x6) (cond a x5 x4)) (cond b (cond a x3 x2) (cond a x1 x0))

/-! ### Dot products -/

/-- The dot product `ldot`, written with recursors. -/
def ldotR (u v : List ℤ) : ℤ :=
  List.rec (motive := fun _ => List ℤ → ℤ) (fun _ => 0)
    (fun a _ ih v =>
      List.rec (motive := fun _ => ℤ) 0 (fun b v' _ => Int.add (Int.mul a b) (ih v')) v) u v

theorem ldotR_eq (u v : List ℤ) : ldotR u v = ldot u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      have h1 : ldotR (a :: u) (b :: v) = a * b + ldotR u v := rfl
      have h2 : ldot (a :: u) (b :: v) = a * b + ldot u v := rfl
      rw [h1, h2, ih]

theorem ldot_comm (u v : List ℤ) : ldot u v = ldot v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      have h1 : ldot (a :: u) (b :: v) = a * b + ldot u v := rfl
      have h2 : ldot (b :: v) (a :: u) = b * a + ldot v u := rfl
      rw [h1, h2, ih, mul_comm]

/-! ### Labelled graphs and maps on seven vertices -/

/-- The adjacency bits of a labelled graph on `{0,…,6}`; `bij` is the bit of the pair `i < j`. The
order is such that the graph on the first `k` vertices is a prefix. -/
structure B21 where
  b01 : Bool
  b02 : Bool
  b12 : Bool
  b03 : Bool
  b13 : Bool
  b23 : Bool
  b04 : Bool
  b14 : Bool
  b24 : Bool
  b34 : Bool
  b05 : Bool
  b15 : Bool
  b25 : Bool
  b35 : Bool
  b45 : Bool
  b06 : Bool
  b16 : Bool
  b26 : Bool
  b36 : Bool
  b46 : Bool
  b56 : Bool

/-- Seven-way selection by a natural number (`≥ 6` gives the last entry). -/
def pick7 {α : Type} (x0 x1 x2 x3 x4 x5 x6 : α) : ℕ → α
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | _ => x6

/-- A map `Fin 7 → Fin 7` given by its seven values. -/
structure P7 where
  a : Fin 7
  b : Fin 7
  c : Fin 7
  d : Fin 7
  e : Fin 7
  f : Fin 7
  g : Fin 7

/-- The map itself. -/
def P7.app (p : P7) (i : Fin 7) : Fin 7 := pick7 p.a p.b p.c p.d p.e p.f p.g i.val

/-- The values of the map as a number in base 7. -/
def P7.code (p : P7) : ℕ :=
  (((((p.a.val * 7 + p.b.val) * 7 + p.c.val) * 7 + p.d.val) * 7 + p.e.val) * 7 + p.f.val) * 7 +
    p.g.val

/-- The map composed with the exchange of `5` and `6`. -/
def P7.sw (p : P7) : P7 := ⟨p.a, p.b, p.c, p.d, p.e, p.g, p.f⟩

theorem P7.app_bijective (p : P7) (h : [p.a, p.b, p.c, p.d, p.e, p.f, p.g].Nodup) :
    Function.Bijective p.app := by
  rw [← Finite.injective_iff_bijective]
  have h1 : p.app = ![p.a, p.b, p.c, p.d, p.e, p.f, p.g] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, ← List.nodup_ofFn]
  simpa using h

theorem P7.app_injective : Function.Injective P7.app := by
  rintro ⟨a, b, c, d, e, f, g⟩ ⟨a', b', c', d', e', f', g'⟩ h
  have h0 : a = a' := congrFun h 0
  have h1 : b = b' := congrFun h 1
  have h2 : c = c' := congrFun h 2
  have h3 : d = d' := congrFun h 3
  have h4 : e = e' := congrFun h 4
  have h5 : f = f' := congrFun h 5
  have h6 : g = g' := congrFun h 6
  subst h0 h1 h2 h3 h4 h5 h6
  rfl

/-! ### Sums over lists of lists -/

/-- `∑ f a` over a list, by a recursor. -/
def sumA (f : B21 → ℕ) (l : List B21) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l

/-- `∑ f a` over a list of lists, by a recursor. -/
def sumAA (f : B21 → ℕ) (L : List (List B21)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun l _ ih => Nat.add (sumA f l) ih) L

theorem sumA_cast (f : B21 → ℕ) (g : B21 → ℤ) (off : ℕ) (h : ∀ a, (f a : ℤ) = g a + off)
    (l : List B21) : (sumA f l : ℤ) = (l.map g).sum + (l.length : ℕ) * off := by
  induction l with
  | nil => simp [sumA]
  | cons a l ih =>
    have e : sumA f (a :: l) = f a + sumA f l := rfl
    rw [e, Nat.cast_add, ih, h]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem sumAA_cast (f : B21 → ℕ) (g : B21 → ℤ) (off : ℕ) (h : ∀ a, (f a : ℤ) = g a + off)
    (L : List (List B21)) :
    (sumAA f L : ℤ) =
      (L.map fun l => (l.map g).sum).sum + ((L.map List.length).sum : ℕ) * off := by
  induction L with
  | nil => simp [sumAA]
  | cons l L ih =>
    have e : sumAA f (l :: L) = sumA f l + sumAA f L := rfl
    rw [e, Nat.cast_add, ih, sumA_cast f g off h]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    ring

/-- A sum over a list of lists is the sum over the concatenation. -/
theorem sum_chunks {α : Type} (f : α → ℤ) (L : List (List α)) :
    (L.map fun l => (l.map f).sum).sum = (L.flatten.map f).sum := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.map_append, List.sum_append]

/-! ### Lexicographic comparison -/

/-- For a list of pairs `(x, y)`: the string of the `x` is lexicographically smaller than the string
of the `y`. -/
def lexLt (l : List (Bool × Bool)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih => cond p.1 (cond p.2 ih false) (cond p.2 true ih)) l

/-- The value of a bit string, first bit most significant. -/
def valF : List Bool → ℕ
  | [] => 0
  | b :: l => cond b (2 ^ l.length) 0 + valF l

theorem valF_lt (l : List Bool) : valF l < 2 ^ l.length := by
  induction l with
  | nil => simp [valF]
  | cons b l ih =>
    cases b <;> simp only [valF, Bool.cond_true, Bool.cond_false, List.length_cons, pow_succ] <;>
      omega

theorem lexLt_val (l : List (Bool × Bool)) (h : lexLt l = true) :
    valF (l.map Prod.fst) < valF (l.map Prod.snd) := by
  induction l with
  | nil => exact absurd h (by decide)
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    have e : lexLt ((x, y) :: l) = cond x (cond y (lexLt l) false) (cond y true (lexLt l)) := rfl
    rw [e] at h
    have hx := valF_lt (l.map Prod.fst)
    have hlen : (l.map Prod.fst).length = (l.map Prod.snd).length := by simp
    simp only [List.map_cons, valF]
    cases x <;> cases y <;> simp only [Bool.cond_true, Bool.cond_false] at h ⊢
    · have := ih h; omega
    · rw [← hlen]; omega
    · exact absurd h (by decide)
    · have := ih h; rw [hlen]; omega

theorem lexLt_app (l m : List (Bool × Bool)) (h : lexLt l = true) : lexLt (l ++ m) = true := by
  induction l with
  | nil => exact absurd h (by decide)
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    have e : lexLt ((x, y) :: l) = cond x (cond y (lexLt l) false) (cond y true (lexLt l)) := rfl
    have e' : lexLt ((x, y) :: l ++ m) =
        cond x (cond y (lexLt (l ++ m)) false) (cond y true (lexLt (l ++ m))) := rfl
    rw [e] at h
    rw [e']
    cases x <;> cases y <;> simp only [Bool.cond_true, Bool.cond_false] at h ⊢
    · exact ih h
    · exact absurd h (by decide)
    · exact ih h

/-! ### Sum-of-squares blocks with their tables -/

/-- A sum-of-squares block with five labelled vertices: scale factor `m`, factor rows `L` (indexed
by the flag of one vertex) and the table `Q = m ⟨L, L⟩ + off` of natural numbers. -/
structure Blk5 (off : ℕ) where
  m : ℤ
  hm : 0 ≤ m
  L : Bool → Bool → Bool → Bool → Bool → List ℤ
  Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ
  h : ∀ f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : Bool,
    (Q f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : ℤ) = m * ldot (L f0 f1 f2 f3 f4) (L g0 g1 g2 g3 g4) + off

/-- The empty block. -/
def Blk5.zero (off : ℕ) : Blk5 off :=
  ⟨0, le_refl 0, fun _ _ _ _ _ => [], fun _ _ _ _ _ _ _ _ _ _ => off, by intros; simp⟩

/-- The kernel check behind `Blk5.h`. -/
def chk5 (off : ℕ) (m : ℤ) (L : Bool → Bool → Bool → Bool → Bool → List ℤ)
    (Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : Bool :=
  all2 fun f0 => all2 fun f1 => all2 fun f2 => all2 fun f3 => all2 fun f4 => all2 fun g0 =>
    all2 fun g1 => all2 fun g2 => all2 fun g3 => all2 fun g4 =>
      decide (Int.ofNat (Q f0 f1 f2 f3 f4 g0 g1 g2 g3 g4) =
        Int.add (Int.mul m (ldotR (L f0 f1 f2 f3 f4) (L g0 g1 g2 g3 g4))) (Int.ofNat off))

theorem chk5_sound {off : ℕ} {m : ℤ} {L : Bool → Bool → Bool → Bool → Bool → List ℤ}
    {Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ}
    (h : chk5 off m L Q = true) (f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : Bool) :
    (Q f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : ℤ) =
      m * ldot (L f0 f1 f2 f3 f4) (L g0 g1 g2 g3 g4) + off := by
  simp only [chk5, all2_eq_true, decide_eq_true_eq] at h
  have h1 := h f0 f1 f2 f3 f4 g0 g1 g2 g3 g4
  rw [ldotR_eq] at h1
  exact h1

/-- A sum-of-squares block with three labelled vertices; the flag of an ordered pair `(x, y)` has
the arguments `(0~x, 0~y, 1~x, 1~y, 2~x, 2~y, x~y)`, and `hs` says that the rows do not depend on
the order of the pair. -/
structure Blk3 (off : ℕ) where
  m : ℤ
  hm : 0 ≤ m
  L : Bool → Bool → Bool → Bool → Bool → Bool → Bool → List ℤ
  Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Bool → ℕ
  h : ∀ f0 f1 f2 f3 f4 f5 f6 g0 g1 g2 g3 g4 g5 g6 : Bool,
    (Q f0 f1 f2 f3 f4 f5 f6 g0 g1 g2 g3 g4 g5 g6 : ℤ) =
      m * ldot (L f0 f1 f2 f3 f4 f5 f6) (L g0 g1 g2 g3 g4 g5 g6) + off
  hs : ∀ f0 f1 f2 f3 f4 f5 f6 : Bool, L f1 f0 f3 f2 f5 f4 f6 = L f0 f1 f2 f3 f4 f5 f6

/-- The empty block. -/
def Blk3.zero (off : ℕ) : Blk3 off :=
  ⟨0, le_refl 0, fun _ _ _ _ _ _ _ => [], fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => off, by intros; simp,
    fun _ _ _ _ _ _ _ => rfl⟩

/-- The kernel check behind `Blk3.h`. -/
def chk3 (off : ℕ) (m : ℤ) (L : Bool → Bool → Bool → Bool → Bool → Bool → Bool → List ℤ)
    (Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Bool → ℕ) : Bool :=
  all2 fun f0 => all2 fun f1 => all2 fun f2 => all2 fun f3 => all2 fun f4 => all2 fun f5 =>
    all2 fun f6 => all2 fun g0 => all2 fun g1 => all2 fun g2 => all2 fun g3 => all2 fun g4 =>
      all2 fun g5 => all2 fun g6 =>
        decide (Int.ofNat (Q f0 f1 f2 f3 f4 f5 f6 g0 g1 g2 g3 g4 g5 g6) =
          Int.add (Int.mul m (ldotR (L f0 f1 f2 f3 f4 f5 f6) (L g0 g1 g2 g3 g4 g5 g6)))
            (Int.ofNat off))

theorem chk3_sound {off : ℕ} {m : ℤ}
    {L : Bool → Bool → Bool → Bool → Bool → Bool → Bool → List ℤ}
    {Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Bool → ℕ}
    (h : chk3 off m L Q = true) (f0 f1 f2 f3 f4 f5 f6 g0 g1 g2 g3 g4 g5 g6 : Bool) :
    (Q f0 f1 f2 f3 f4 f5 f6 g0 g1 g2 g3 g4 g5 g6 : ℤ) =
      m * ldot (L f0 f1 f2 f3 f4 f5 f6) (L g0 g1 g2 g3 g4 g5 g6) + off := by
  simp only [chk3, all2_eq_true, decide_eq_true_eq] at h
  have h1 := h f0 f1 f2 f3 f4 f5 f6 g0 g1 g2 g3 g4 g5 g6
  rw [ldotR_eq] at h1
  exact h1

/-- The kernel check behind `Blk3.hs`. -/
def chk3s (L : Bool → Bool → Bool → Bool → Bool → Bool → Bool → List ℤ) : Bool :=
  all2 fun f0 => all2 fun f1 => all2 fun f2 => all2 fun f3 => all2 fun f4 => all2 fun f5 =>
    all2 fun f6 => decide (L f1 f0 f3 f2 f5 f4 f6 = L f0 f1 f2 f3 f4 f5 f6)

theorem chk3s_sound {L : Bool → Bool → Bool → Bool → Bool → Bool → Bool → List ℤ}
    (h : chk3s L = true) (f0 f1 f2 f3 f4 f5 f6 : Bool) :
    L f1 f0 f3 f2 f5 f4 f6 = L f0 f1 f2 f3 f4 f5 f6 := by
  simp only [chk3s, all2_eq_true, decide_eq_true_eq] at h
  exact h f0 f1 f2 f3 f4 f5 f6

end Erdos1033Lower.N7
