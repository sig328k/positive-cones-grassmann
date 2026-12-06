/-
# `n = 2` の場合の分類（論文 Corollary 5.4）

`Λ_2` の ℝ-cone `P` について、`P₀ = P ∩ 𝔪` として現れうる集合は、ちょうど
「`𝔪` に含まれる尖った凸錐 `C` で、元の線形部分がすべて一本の直線上にあるもの」。

* `linPart_exists` : `x ∈ 𝔪` には線形部分 `ℓ` があり `x - ℓ ∈ F_2`（一般の `n`）。
* `P0_common_line` : （⇒）`P ∩ 𝔪` の線形部分は共通の直線上にある。
* `exists_cone_of_common_line` : （⇐）そのような `C` に対し `P ∩ 𝔪 = C` となる ℝ-cone `P` がある。
-/
import PositiveCones.GrassmannRank
import PositiveCones.Decomposition

namespace PositiveCones

open ExteriorAlgebra

/-- `x ∈ 𝔪` は `x = ι(ℓ) + (2 次以上)` と書ける。 -/
theorem linPart_exists (n : ℕ) {x : Grassmann n} (hx : x ∈ maxIdeal n) :
    ∃ ℓ : Fin n → ℝ, x - ι ℝ ℓ ∈ filt (Fin n → ℝ) 2 := by
  classical
  let 𝒜 : ℕ → Submodule ℝ (Grassmann n) := fun i => ⋀[ℝ]^i (Fin n → ℝ)
  let c : ℕ → Grassmann n := fun k => (DirectSum.decompose 𝒜 x k : Grassmann n)
  have hc : ∀ k, c k ∈ ⋀[ℝ]^k (Fin n → ℝ) := fun k => (DirectSum.decompose 𝒜 x k).2
  have hcz : ∀ k, n < k → c k = 0 := by
    intro k hk
    have := hc k
    rw [exteriorPower_eq_bot n hk] at this
    exact (Submodule.mem_bot ℝ).1 this
  have hsum : x = ∑ k ∈ Finset.range (n + 1), c k := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range]
      by_contra h
      apply DFinsupp.mem_support_iff.1 hk
      exact Subtype.ext (hcz k (by omega))
    · intro k _ hk
      have := DFinsupp.notMem_support_iff.1 hk
      simp only [this, ZeroMemClass.coe_zero]
  have hc0 : c 0 = 0 := by
    have h1 := homog_zero (hc 0)
    have hx0 : ExteriorAlgebra.algebraMapInv x = 0 := RingHom.mem_ker.1 hx
    have h2 : ExteriorAlgebra.algebraMapInv x = ExteriorAlgebra.algebraMapInv (c 0) := by
      rw [hsum, map_sum, Finset.sum_eq_single 0]
      · intro k _ hk; exact algebraMapInv_homog (by omega) (hc k)
      · simp
    rw [h1, ← h2, hx0, map_zero]
  -- c 1 = ι ℓ
  have h1 : c 1 ∈ LinearMap.range (ι ℝ : (Fin n → ℝ) →ₗ[ℝ] _) := by
    have := hc 1; rwa [exteriorPower, pow_one] at this
  obtain ⟨ℓ, hℓ⟩ := h1
  refine ⟨ℓ, ?_⟩
  have hrest : ∀ k ∈ Finset.range (n + 1), k ≠ 1 → c k ∈ filt (Fin n → ℝ) 2 := by
    intro k _ hk1
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [hc0]; exact Submodule.zero_mem _
    · exact mem_filt (by omega) (hc k)
  by_cases h1n : 1 ∈ Finset.range (n + 1)
  · rw [hℓ, hsum, ← Finset.sum_erase_eq_sub h1n]
    exact Submodule.sum_mem _ fun k hk =>
      hrest k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  · have hn : n = 0 := by simp at h1n; omega
    have : c 1 = 0 := hcz 1 (by omega)
    rw [hℓ, this, sub_zero, hsum]
    exact Submodule.sum_mem _ fun k hk => hrest k hk (by simp at hk; omega)

/-- `F_2` の元は `𝔪` に入る。 -/
theorem mem_maxIdeal_of_filt (n : ℕ) {x : Grassmann n} {ℓ : Fin n → ℝ}
    (hx : x - ι ℝ ℓ ∈ filt (Fin n → ℝ) 2) : x ∈ maxIdeal n := by
  show ExteriorAlgebra.algebraMapInv x = 0
  have h := algebraMapInv_filt (by norm_num) hx
  rw [map_sub] at h
  have hι : ExteriorAlgebra.algebraMapInv (ι ℝ ℓ) = 0 := by simp [ExteriorAlgebra.algebraMapInv]
  rw [hι, sub_zero] at h
  exact h

/-- `Λ_2` では `x, y ∈ 𝔪` の積は線形部分の外積: `xy = ℓ_x ∧ ℓ_y`。 -/
theorem mul_eq_wedge_two {x y : Grassmann 2} {a b : Fin 2 → ℝ}
    (hx : x - ι ℝ a ∈ filt (Fin 2 → ℝ) 2) (hy : y - ι ℝ b ∈ filt (Fin 2 → ℝ) 2) :
    x * y = ι ℝ a * ι ℝ b := by
  have hy1 : y ∈ filt (Fin 2 → ℝ) 1 := by
    have : y = ι ℝ b + (y - ι ℝ b) := by abel
    rw [this]
    exact Submodule.add_mem _ (mem_filt le_rfl (ι_mem_one b)) (filt_antitone (by norm_num) hy)
  have e : x * y - ι ℝ a * ι ℝ b = ι ℝ a * (y - ι ℝ b) + (x - ι ℝ a) * y := by noncomm_ring
  have h1 := filt_mul (mem_filt (le_refl 1) (ι_mem_one a)) hy
  have h2 := filt_mul hx hy1
  rw [show 1 + 2 = 3 from rfl] at h1
  rw [show 2 + 1 = 3 from rfl] at h2
  have h3 := Submodule.add_mem _ h1 h2
  rw [← e, filt_eq_bot 2 (by norm_num)] at h3
  exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 h3)

/-- `ι a * ι b = 0` で `a ≠ 0` なら `b = t a`。 -/
theorem proportional_of_wedge_zero {a b : Fin 2 → ℝ} (ha : a ≠ 0)
    (h : ι ℝ a * ι ℝ b = (0 : Grassmann 2)) : ∃ t : ℝ, b = t • a := by
  by_contra hne
  push Not at hne
  have hli : LinearIndependent ℝ ![a, b] :=
    (LinearIndependent.pair_iff' ha).2 fun t ht => hne t ht.symm
  apply ιMulti_ne_zero hli
  rw [ιMulti_apply]
  simpa [List.ofFn_succ] using h

/-- **Corollary 5.4（⇒）**: `Λ_2` の ℝ-cone `P` について、`P ∩ 𝔪` の元の線形部分は
共通の直線 `ℝ v` の上にある。 -/
theorem P0_common_line (P : RCone (Grassmann 2)) :
    ∃ v : Fin 2 → ℝ, ∀ x ∈ P, x ∈ maxIdeal 2 → ∃ t : ℝ, x - ι ℝ (t • v) ∈ filt (Fin 2 → ℝ) 2 := by
  classical
  -- P ∩ 𝔪 の二元の積は 0（定理 B(i), N(2) = 2）
  have hprod : ∀ x ∈ P, x ∈ maxIdeal 2 → ∀ y ∈ P, y ∈ maxIdeal 2 → x * y = 0 := by
    intro x hx hxm y hy hym
    have := grassmann_upper 2 P.toPositiveCone ![x, y] (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption) 1
    change (List.ofFn fun j : Fin 2 => ![x, y] j).prod = 0 at this
    simpa [List.ofFn_succ] using this
  by_cases hall : ∀ x ∈ P, x ∈ maxIdeal 2 → x ∈ filt (Fin 2 → ℝ) 2
  · exact ⟨0, fun x hx hxm => ⟨0, by simpa using hall x hx hxm⟩⟩
  · push Not at hall
    obtain ⟨x₀, hx₀, hx₀m, hx₀f⟩ := hall
    obtain ⟨v, hv⟩ := linPart_exists 2 hx₀m
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv; exact hx₀f hv
    refine ⟨v, fun y hy hym => ?_⟩
    obtain ⟨b, hb⟩ := linPart_exists 2 hym
    have hw : ι ℝ v * ι ℝ b = (0 : Grassmann 2) := by
      rw [← mul_eq_wedge_two hv hb]; exact hprod x₀ hx₀ hx₀m y hy hym
    obtain ⟨t, rfl⟩ := proportional_of_wedge_zero hv0 hw
    exact ⟨t, hb⟩

/-- **Corollary 5.4（⇐）**: `C` が `𝔪` に含まれる尖った凸錐で、元の線形部分が共通の直線
`ℝ v` 上にあれば、`P ∩ 𝔪 = C` となる ℝ-cone `P` が存在する。 -/
theorem exists_cone_of_common_line (C : Set (Grassmann 2)) (h0 : (0 : Grassmann 2) ∈ C)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C)
    (hpt : ∀ x ∈ C, -x ∈ C → x = 0) (hm : ∀ x ∈ C, x ∈ maxIdeal 2) (v : Fin 2 → ℝ)
    (hline : ∀ x ∈ C, ∃ t : ℝ, x - ι ℝ (t • v) ∈ filt (Fin 2 → ℝ) 2) :
    ∃ P : RCone (Grassmann 2), ∀ x, x ∈ P ∧ x ∈ maxIdeal 2 ↔ x ∈ C := by
  -- C は積で閉じる（積はすべて 0）
  have hmul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ C := by
    intro x hx y hy
    obtain ⟨s, hs⟩ := hline x hx
    obtain ⟨t, ht⟩ := hline y hy
    rw [mul_eq_wedge_two hs ht, map_smul, map_smul, smul_mul_smul_comm, ι_sq_zero, smul_zero]
    exact h0
  let C' : RCone (Grassmann 2) :=
    { carrier := C, zero_mem' := h0, add_mem' := fun ha hb => hadd _ ha _ hb
      mul_mem' := fun ha hb => hmul _ ha _ hb, pointed' := fun ha hna => hpt _ ha hna
      smul_mem' := fun hc _ ha => hsmul _ hc _ ha }
  let b := (ExteriorAlgebra.algebraMapInv : Grassmann 2 →ₐ[ℝ] ℝ)
  let D : ConeData b :=
    { K := ∅, P₀ := C'
      K_ker := fun _ h => absurd h (Set.notMem_empty _)
      P₀_ker := fun z hz => hm z hz
      K_convex := fun _ h => absurd h (Set.notMem_empty _)
      K_circ := fun _ h => absurd h (Set.notMem_empty _)
      compat_add := fun _ h => absurd h (Set.notMem_empty _)
      compat_mul_left := fun _ h => absurd h (Set.notMem_empty _)
      compat_mul_right := fun _ h => absurd h (Set.notMem_empty _) }
  refine ⟨D.ofData, fun x => ?_⟩
  have := Set.ext_iff.1 D.P₀_ofData x
  exact this

end PositiveCones
