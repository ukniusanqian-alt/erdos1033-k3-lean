module

public import Erdos1033Lower.Cert5

/-!
# Erdős 1033: kernel checks of the 5-vertex certificate

Finite facts about the data of `Cert5.lean`, proved by kernel evaluation (`decide +kernel`, no
`native_decide`):

* `m3_nonneg`, `m1_nonneg`, `lam_nonneg`, `alpha_nonneg`: the multipliers are non-negative;
* `symList_le`: for each of the `2^10` labelled graphs on five vertices, the weight `W10` summed
  over the 120 relabellings is `≤ 0`;
* `plist_nodup`: the 120 entries of `plist` are permutations.

`cert_check` restates `symList_le` for a symmetric irreflexive boolean matrix on `Fin 5`.
-/

@[expose] public noncomputable section

namespace Erdos1033Lower.N5

theorem m3_nonneg : ∀ t0 t1 t2 : Bool, 0 ≤ m3 t0 t1 t2 := by
  decide +kernel

theorem m1_nonneg : 0 ≤ m1 := by
  decide +kernel

theorem lam_nonneg : ∀ f0 f1 f2 : Bool, 0 ≤ lam f0 f1 f2 := by
  decide +kernel

theorem alpha_nonneg : ∀ t0 t1 t2 : Bool, 0 ≤ alpha t0 t1 t2 := by
  decide +kernel

/-- The certificate inequality, for all `2^10` labelled graphs on five vertices. -/
theorem symList_le : ∀ b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool,
    (symList b01 b02 b03 b04 b12 b13 b14 b23 b24 b34).sum ≤ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `symList` lists the summands of `symSum (mkB …)`; this holds by unfolding definitions. -/
theorem symSum_mkB (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool) :
    symSum (mkB b01 b02 b03 b04 b12 b13 b14 b23 b24 b34) =
      (symList b01 b02 b03 b04 b12 b13 b14 b23 b24 b34).sum :=
  rfl

/-- A symmetric irreflexive boolean matrix on `Fin 5` is determined by its ten upper entries. -/
theorem mkB_eq (B : Fin 5 → Fin 5 → Bool) (hs : ∀ i j, B i j = B j i) (hi : ∀ i, B i i = false) :
    B = mkB (B 0 1) (B 0 2) (B 0 3) (B 0 4) (B 1 2) (B 1 3) (B 1 4) (B 2 3) (B 2 4) (B 3 4) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mkB, pick5, hi, hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1, hs 3 2, hs 4 2,
      hs 4 3]

/-- The certificate inequality for every labelled graph on five vertices. -/
theorem cert_check (B : Fin 5 → Fin 5 → Bool) (hs : ∀ i j, B i j = B j i)
    (hi : ∀ i, B i i = false) : symSum B ≤ 0 := by
  rw [mkB_eq B hs hi, symSum_mkB]
  exact symList_le _ _ _ _ _ _ _ _ _ _

theorem plist_nodup : ∀ p ∈ plist, [p.a, p.b, p.c, p.d, p.e].Nodup := by
  decide +kernel

theorem P5.app_bijective (p : P5) (h : [p.a, p.b, p.c, p.d, p.e].Nodup) :
    Function.Bijective p.app := by
  rw [← Finite.injective_iff_bijective]
  have h1 : p.app = ![p.a, p.b, p.c, p.d, p.e] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, ← List.nodup_ofFn]
  simpa using h

theorem plist_bijective : ∀ p ∈ plist, Function.Bijective p.app :=
  fun p hp => p.app_bijective (plist_nodup p hp)

theorem plist_length : plist.length = 120 := rfl

end Erdos1033Lower.N5
