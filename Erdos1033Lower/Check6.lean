module

public import Erdos1033Lower.Cert6

/-!
# Erdős 1033: kernel checks of the 6-vertex certificate

Finite facts about the data of `Cert6.lean`, proved by kernel evaluation (`decide +kernel`, no
`native_decide`), and the reduction of the certificate inequality to them.

* `m4_nonneg`, …, `alpha_nonneg`: the multipliers are non-negative.
* `checkAll_eq`: for each labelled graph on six vertices whose code does not decrease under the
  five transpositions of consecutive vertices (325 of the `2^15` labelled graphs), the weight `W15`
  summed over the 720 relabellings is `≤ 0`.
* `symSum_perm`: the symmetrised weight is invariant under relabelling, because `plist` lists every
  permutation of `Fin 6` exactly once.
* `symSum_mkB_le`: induction on the code: a graph without `isMin` has a relabelling with a smaller
  code and the same symmetrised weight.

`cert_check` is the certificate inequality for a symmetric irreflexive boolean matrix on `Fin 6`.
-/

@[expose] public noncomputable section

namespace Erdos1033Lower.N6

/-! ### Signs of the multipliers -/

theorem m4_nonneg : ∀ t0 t1 t2 t3 t4 t5 : Bool, 0 ≤ m4 t0 t1 t2 t3 t4 t5 := by
  decide +kernel

theorem m2_nonneg : ∀ t : Bool, 0 ≤ m2 t := by
  decide +kernel

theorem m0_nonneg : 0 ≤ m0 := by
  decide +kernel

theorem mR_nonneg : 0 ≤ mR := by
  decide +kernel

theorem mS_nonneg : ∀ t : Bool, 0 ≤ mS t := by
  decide +kernel

theorem lam_nonneg : ∀ f0 f1 f2 f3 f4 f5 f6 : Bool, 0 ≤ lam f0 f1 f2 f3 f4 f5 f6 := by
  decide +kernel

theorem alpha_nonneg : ∀ t0 t1 t2 t3 t4 t5 : Bool, 0 ≤ alpha t0 t1 t2 t3 t4 t5 := by
  decide +kernel

/-! ### The certificate inequality for the graphs with `isMin` -/

/-- The certificate inequality, for the labelled graphs on six vertices with `isMin`. -/
theorem checkAll_eq : checkAll = true := by
  decide +kernel

theorem check (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool)
    (h : isMin b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 = true) :
    (symList b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45).sum ≤ 0 := by
  have h0 := checkAll_eq
  simp only [checkAll, all2_eq_true] at h0
  have h1 := h0 b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45
  rw [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

set_option maxRecDepth 1000000 in
/-- `symList` lists the summands of `symSum (mkB …)`; this holds by unfolding definitions. -/
theorem symSum_mkB (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) :
    symSum (mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45) =
      (symList b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45).sum :=
  rfl

/-- A symmetric irreflexive boolean matrix on `Fin 6` is determined by its fifteen upper entries. -/
theorem mkB_eq (B : Fin 6 → Fin 6 → Bool) (hs : ∀ i j, B i j = B j i) (hi : ∀ i, B i i = false) :
    B = mkB (B 0 1) (B 0 2) (B 0 3) (B 0 4) (B 0 5) (B 1 2) (B 1 3) (B 1 4) (B 1 5) (B 2 3) (B 2 4)
      (B 2 5) (B 3 4) (B 3 5) (B 4 5) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mkB, pick6, hi, hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 5 0, hs 2 1, hs 3 1, hs 4 1, hs 5 1,
      hs 3 2, hs 4 2, hs 5 2, hs 4 3, hs 5 3, hs 5 4]

/-! ### `plist` lists every permutation once -/

theorem plist_vals_nodup : ∀ p ∈ plist, [p.a, p.b, p.c, p.d, p.e, p.f].Nodup := by
  decide +kernel

theorem P6.app_bijective (p : P6) (h : [p.a, p.b, p.c, p.d, p.e, p.f].Nodup) :
    Function.Bijective p.app := by
  rw [← Finite.injective_iff_bijective]
  have h1 : p.app = ![p.a, p.b, p.c, p.d, p.e, p.f] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, ← List.nodup_ofFn]
  simpa using h

theorem plist_bijective : ∀ p ∈ plist, Function.Bijective p.app :=
  fun p hp => p.app_bijective (plist_vals_nodup p hp)

theorem plist_length : plist.length = 720 := by
  decide +kernel

theorem plist_codes_chain : (plist.map P6.code).IsChain (· < ·) := by
  decide +kernel

theorem plist_nodup : plist.Nodup :=
  List.Nodup.of_map P6.code (plist_codes_chain.pairwise.imp fun h => ne_of_lt h)

theorem P6.app_injective : Function.Injective P6.app := by
  rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h
  have h0 : a = a' := congrFun h 0
  have h1 : b = b' := congrFun h 1
  have h2 : c = c' := congrFun h 2
  have h3 : d = d' := congrFun h 3
  have h4 : e = e' := congrFun h 4
  have h5 : f = f' := congrFun h 5
  subst h0 h1 h2 h3 h4 h5
  rfl

/-- The symmetrised weight is the sum over all permutations of `Fin 6`. -/
theorem symSum_eq (B : Fin 6 → Fin 6 → Bool) :
    symSum B = ∑ σ : Equiv.Perm (Fin 6), W fun i j => B (σ i) (σ j) := by
  have h := list_sum_eq_sum_perm (plist.map P6.app)
    (fun g hg => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      exact plist_bijective p hp)
    (plist_nodup.map P6.app_injective)
    (by rw [List.length_map, plist_length]; rfl)
    (fun g => W fun i j => B (g i) (g j))
  rw [← h, List.map_map]
  rfl

/-- The symmetrised weight is invariant under relabelling. -/
theorem symSum_perm (B : Fin 6 → Fin 6 → Bool) (p : P6) (hp : Function.Bijective p.app) :
    symSum (fun i j => B (p.app i) (p.app j)) = symSum B := by
  rw [symSum_eq, symSum_eq]
  exact sum_perm_comp (fun g => W fun i j => B (g i) (g j)) (Equiv.ofBijective p.app hp)

/-! ### Exchanging two consecutive vertices -/

theorem sw0_bijective : Function.Bijective sw0.app := sw0.app_bijective (by decide)

theorem mkB_sw0 (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) :
    mkB b01 b12 b13 b14 b15 b02 b03 b04 b05 b23 b24 b25 b34 b35 b45 =
      fun i j => mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 (sw0.app i)
        (sw0.app j) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sw1_bijective : Function.Bijective sw1.app := sw1.app_bijective (by decide)

theorem mkB_sw1 (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) :
    mkB b02 b01 b03 b04 b05 b12 b23 b24 b25 b13 b14 b15 b34 b35 b45 =
      fun i j => mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 (sw1.app i)
        (sw1.app j) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sw2_bijective : Function.Bijective sw2.app := sw2.app_bijective (by decide)

theorem mkB_sw2 (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) :
    mkB b01 b03 b02 b04 b05 b13 b12 b14 b15 b23 b34 b35 b24 b25 b45 =
      fun i j => mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 (sw2.app i)
        (sw2.app j) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sw3_bijective : Function.Bijective sw3.app := sw3.app_bijective (by decide)

theorem mkB_sw3 (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) :
    mkB b01 b02 b04 b03 b05 b12 b14 b13 b15 b24 b23 b25 b34 b45 b35 =
      fun i j => mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 (sw3.app i)
        (sw3.app j) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sw4_bijective : Function.Bijective sw4.app := sw4.app_bijective (by decide)

theorem mkB_sw4 (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) :
    mkB b01 b02 b03 b05 b04 b12 b13 b15 b14 b23 b25 b24 b35 b34 b45 =
      fun i j => mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 (sw4.app i)
        (sw4.app j) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### The certificate inequality for all labelled graphs -/

theorem symSum_mkB_le : ∀ (n : ℕ) (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 :
  Bool),
    code15 b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 = n →
      symSum (mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45) ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 hn
    by_cases hmin : isMin b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 = true
    · rw [symSum_mkB]
      exact check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmin
    · have step : ∀ (p : P6) (_ : Function.Bijective p.app)
          (c01 c02 c03 c04 c05 c12 c13 c14 c15 c23 c24 c25 c34 c35 c45 : Bool),
          mkB c01 c02 c03 c04 c05 c12 c13 c14 c15 c23 c24 c25 c34 c35 c45 =
            (fun i j => mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 (p.app i)
              (p.app j)) →
          code15 c01 c02 c03 c04 c05 c12 c13 c14 c15 c23 c24 c25 c34 c35 c45 <
            code15 b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 →
          symSum (mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45) ≤ 0 := by
        intro p hp c01 c02 c03 c04 c05 c12 c13 c14 c15 c23 c24 c25 c34 c35 c45 hB hlt
        rw [← symSum_perm (mkB b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45) p hp,
          ← hB]
        exact ih _ (hn ▸ hlt) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
      simp only [isMin, Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le] at hmin
      rcases hmin with (((h | h) | h) | h) | h
      · exact step sw0 sw0_bijective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (mkB_sw0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) h
      · exact step sw1 sw1_bijective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (mkB_sw1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) h
      · exact step sw2 sw2_bijective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (mkB_sw2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) h
      · exact step sw3 sw3_bijective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (mkB_sw3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) h
      · exact step sw4 sw4_bijective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (mkB_sw4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) h

/-- The certificate inequality for every labelled graph on six vertices. -/
theorem cert_check (B : Fin 6 → Fin 6 → Bool) (hs : ∀ i j, B i j = B j i)
    (hi : ∀ i, B i i = false) : symSum B ≤ 0 := by
  rw [mkB_eq B hs hi]
  exact symSum_mkB_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl

end Erdos1033Lower.N6
