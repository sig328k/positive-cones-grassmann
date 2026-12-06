/-
# `δ(n)` の上界（論文 Section 7, Problem 2 で述べられている評価）

`δ(n) = max_P dim span(P ∩ 𝔪) ≤ 2^n - 1 - ⌊n/2⌋`（`delta_upper`）。

証明: 線形写像 `Φ(x) = (body(x), x の θ_1, …, θ_n の係数)` を考えると、`ker Φ` の次元は
`2^n - (n+1)`。`V = span(P ∩ 𝔪)` の `Φ` による像は（Corollary 5.2 により）次元 `⌈n/2⌉` 以下。
次元公式から `dim V ≤ 2^n - (n+1) + ⌈n/2⌉ = 2^n - 1 - ⌊n/2⌋`。
-/
import PositiveCones.Example65

namespace PositiveCones
open ExteriorAlgebra Module

variable {n : ℕ}

/-- `none ↦ ∅`, `some i ↦ {i}`。 -/
def idx : Option (Fin n) → Finset (Fin n)
  | none => ∅
  | some i => {i}

theorem idx_injective : Function.Injective (idx (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp only [idx] at h
  · rfl
  · exact (Finset.singleton_ne_empty b h.symm).elim
  · exact (Finset.singleton_ne_empty a h).elim
  · rw [Finset.singleton_inj.1 h]

/-- `Φ(x) = (θ_∅ の係数, θ_{1} の係数, …, θ_{n} の係数)`。 -/
noncomputable def Φ : Grassmann n →ₗ[ℝ] (Option (Fin n) → ℝ) :=
  LinearMap.pi fun o => coeff (idx o)

theorem Φ_apply (x : Grassmann n) (o : Option (Fin n)) : Φ x o = coeff (idx o) x := rfl

theorem Φ_surjective : Function.Surjective (Φ (n := n)) := by
  classical
  intro v
  refine ⟨∑ o, v o • Bs n (idx o), ?_⟩
  funext o'
  simp only [Φ_apply, map_sum, map_smul, coeff_B, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single o']
  · simp
  · intro o _ ho; rw [if_neg (fun h => ho (idx_injective h))]
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable instance : Module.Finite ℝ (Grassmann n) := Module.Finite.of_basis (Bs n)

theorem finrank_grassmann : finrank ℝ (Grassmann n) = 2 ^ n := by
  rw [finrank_eq_card_basis (Bs n), Fintype.card_finset, Fintype.card_fin]

theorem finrank_ker_Φ : finrank ℝ (LinearMap.ker (Φ (n := n))) = 2 ^ n - (n + 1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (Φ (n := n))
  rw [LinearMap.range_eq_top.2 Φ_surjective, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_option, Fintype.card_fin, finrank_grassmann] at h
  omega

/-- 線形部分の係数ベクトル。 -/
noncomputable def linCoeff (x : Grassmann n) : Fin n → ℝ := fun j => coeff {j} x

theorem algebraMapInv_B (s : Finset (Fin n)) :
    algebraMapInv (Bs n s) = if s = ∅ then 1 else 0 := by
  rw [B_eq_prod, map_list_prod, List.map_map]
  by_cases hs : s = ∅
  · subst hs; simp
  · rw [if_neg hs]
    apply List.prod_eq_zero
    have hpos : 0 < s.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs)
    simp only [List.mem_map, Function.comp_apply]
    exact ⟨s.orderEmbOfFin rfl ⟨0, hpos⟩, List.mem_ofFn.2 ⟨_, rfl⟩, by simp [ι', ExteriorAlgebra.algebraMapInv]⟩

theorem coeff_empty_eq (x : Grassmann n) : coeff ∅ x = algebraMapInv x := by
  have : coeff (n := n) ∅ = (algebraMapInv (R := ℝ) (M := Fin n → ℝ)).toLinearMap := by
    apply (Bs n).ext
    intro s
    rw [coeff_B, AlgHom.toLinearMap_apply, algebraMapInv_B]
  rw [this]; rfl

theorem B_mem_exteriorPower (s : Finset (Fin n)) : Bs n s ∈ ⋀[ℝ]^s.card (Fin n → ℝ) := by
  rw [ExteriorAlgebra.basis_apply]
  exact ExteriorAlgebra.ιMulti_range ℝ _ ⟨_, rfl⟩

/-- `x - (θ_∅ の係数)·1 - ι(線形部分) ∈ F_2`。 -/
theorem sub_linCoeff_mem (x : Grassmann n) :
    x - coeff ∅ x • (1 : Grassmann n) - ι ℝ (linCoeff x) ∈ filt (Fin n → ℝ) 2 := by
  classical
  let R : Grassmann n →ₗ[ℝ] Grassmann n :=
    LinearMap.id - (coeff ∅).smulRight (1 : Grassmann n) - (ι ℝ).comp
      (LinearMap.pi fun j => coeff {j})
  have hR : ∀ y, R y = y - coeff ∅ y • (1 : Grassmann n) - ι ℝ (linCoeff y) := fun y => rfl
  suffices h : ∀ y, R y ∈ filt (Fin n → ℝ) 2 by rw [← hR]; exact h x
  have hspan : (⊤ : Submodule ℝ (Grassmann n)) ≤ (filt (Fin n → ℝ) 2).comap R := by
    rw [← (Bs n).span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    show R (Bs n s) ∈ filt (Fin n → ℝ) 2
    rw [hR]
    have hlin : linCoeff (Bs n s) = fun j => if s = {j} then 1 else 0 := by
      funext j; simp [linCoeff, coeff_B]
    rcases Nat.lt_or_ge s.card 2 with hc | hc
    · rcases (show s.card = 0 ∨ s.card = 1 by omega) with h0 | h1
      · rw [Finset.card_eq_zero] at h0
        subst h0
        have hB : Bs n ∅ = 1 := by rw [B_eq_prod]; simp
        have hl : linCoeff (Bs n (∅ : Finset (Fin n))) = 0 := by
          rw [hlin]; funext j; simp
        rw [hl, coeff_B, if_pos rfl, hB, one_smul, sub_self, map_zero, sub_zero]
        exact Submodule.zero_mem _
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
        have hB : Bs n {j} = ι' j := by
          have := prod_sorted (L := [j]) (by simp) (by simp)
          simpa using this.symm
        have hl : linCoeff (Bs n {j}) = Pi.single j 1 := by
          rw [hlin]; funext k
          by_cases hk : k = j
          · subst hk; simp
          · rw [if_neg (fun h => hk (Finset.singleton_inj.1 h).symm), Pi.single_eq_of_ne hk]
        rw [hl, coeff_B, if_neg (Finset.singleton_ne_empty j), hB, zero_smul, sub_zero, sub_self]
        exact Submodule.zero_mem _
    · have hne : s ≠ ∅ := by rintro rfl; simp at hc
      have hl : linCoeff (Bs n s) = 0 := by
        rw [hlin]; funext j
        rw [if_neg]; · rfl
        rintro rfl; simp at hc
      rw [hl, coeff_B, if_neg hne, zero_smul, sub_zero, map_zero, sub_zero]
      exact mem_filt hc (B_mem_exteriorPower s)
  exact fun y => hspan Submodule.mem_top

/-- `𝔪` の元は `x - ι(線形部分) ∈ F_2`。 -/
theorem sub_linCoeff_mem_of_maxIdeal {x : Grassmann n} (hx : x ∈ maxIdeal n) :
    x - ι ℝ (linCoeff x) ∈ filt (Fin n → ℝ) 2 := by
  have h := sub_linCoeff_mem x
  have h0 : coeff ∅ x = 0 := by rw [coeff_empty_eq]; exact hx
  rwa [h0, zero_smul, sub_zero] at h

/-- `P ∩ 𝔪` の `Φ` での像の張る空間の次元は `⌈n/2⌉` 以下。 -/
theorem finrank_map_le (P : PositiveCone (Grassmann n)) :
    finrank ℝ ((Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}).map Φ) ≤ (n + 1) / 2 := by
  classical
  set S : Set (Grassmann n) := {x | x ∈ P ∧ x ∈ maxIdeal n}
  rw [Submodule.map_span]
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ (Φ '' S)
  rw [← hspan]
  have hfin : b.Finite := hli.setFinite
  haveI : Fintype b := hfin.fintype
  rw [finrank_span_set_eq_card hli]
  set e := Fintype.equivFin b
  -- 各基底ベクトルを `Φ(x_i)`（`x_i ∈ P ∩ 𝔪`）と書く
  have hx : ∀ i : Fin (Fintype.card b), ∃ x ∈ S, Φ x = (e.symm i : Option (Fin n) → ℝ) :=
    fun i => hbS (e.symm i).2
  choose x hxS hxΦ using hx
  have hli' : LinearIndependent ℝ (fun i => linCoeff (x i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hli2 : LinearIndependent ℝ (fun i => (e.symm i : Option (Fin n) → ℝ)) :=
      hli.comp e.symm e.symm.injective
    rw [Fintype.linearIndependent_iff] at hli2
    apply hli2 c
    funext o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hxΦ, Φ_apply]
    rcases o with _ | j
    · simp only [idx, coeff_empty_eq]
      exact Finset.sum_eq_zero fun i _ => by rw [(hxS i).2, mul_zero]
    · have := congrFun hc j
      simpa [linCoeff, idx] using this
  have := rank_upper n P hli' x (fun i => (hxS i).1)
    (fun i => sub_linCoeff_mem_of_maxIdeal (hxS i).2)
  rwa [Set.toFinset_card]

/-- **`δ(n) ≤ 2^n - 1 - ⌊n/2⌋`**（論文 Problem 2 の前置き）。 -/
theorem delta_upper (P : PositiveCone (Grassmann n)) :
    finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) ≤ 2 ^ n - 1 - n / 2 := by
  set V := Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}
  let f := (Φ (n := n)).domRestrict V
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at h1
  have h2 : finrank ℝ (LinearMap.ker f) ≤ 2 ^ n - (n + 1) := by
    rw [← finrank_ker_Φ, ← Submodule.finrank_map_subtype_eq V (LinearMap.ker f)]
    apply Submodule.finrank_mono
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have h3 : finrank ℝ (V.map Φ) ≤ (n + 1) / 2 := finrank_map_le P
  have h4 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  omega

end PositiveCones
