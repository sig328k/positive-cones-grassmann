/-
# 正の Nagata–Higman 定理への注意（論文 Remark 3.2）

* `positive_nagata_higman_optimal` : **Remark 3.2 (2)**。`P ∩ L` に `x^{N-1} ≠ 0` となる `x` が
  あれば、Theorem 3.1 の指数 `N` はこれ以上小さくできない。
* `identity_principle_nat` : 係数が自然数の場合の **Remark 3.2 (3)**（任意の環）。
* `identity_principle` : **Remark 3.2 (3)**。`L` 上で多重線形恒等式
  `Σ_σ c_σ x_{σ(1)}⋯x_{σ(m)} = 0`（`c_σ ∈ ℚ≥0`）が成り立てば、`x_i ∈ P ∩ L` について
  `c_σ > 0` となる語 `x_{σ(1)}⋯x_{σ(m)}` は `0`。

（Remark 3.2 (1)「錐の公理 (1) しか使わない」は、Lean では `positive_nagata_higman` が
スカラー倍も単位元も仮定しない `PositiveCone` について述べられていることで反映されている。）
-/
import PositiveCones.NagataHigman

namespace PositiveCones

variable {A : Type*} [Ring A]

theorem nsmul_mem_cone (P : PositiveCone A) {a : A} (ha : a ∈ P) (k : ℕ) : k • a ∈ P := by
  have := P.sum_mem (Finset.range k) (p := fun _ => a) (fun _ _ => ha)
  simpa using this

theorem word_mem (P : PositiveCone A) {m : ℕ} (hm : 0 < m) (x : Fin m → A) (hx : ∀ i, x i ∈ P)
    (σ : Equiv.Perm (Fin m)) : word x σ ∈ P := by
  unfold word
  apply P.list_prod_mem
  · intro h
    rw [List.ofFn_eq_nil_iff] at h
    omega
  · intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact hx _

/-- **Remark 3.2 (2)**: 指数の最良性。 -/
theorem positive_nagata_higman_optimal (P : PositiveCone A) (L : Set A) {N : ℕ} {x : A}
    (hx : x ∈ P) (hxL : x ∈ L) (hpow : x ^ (N - 1) ≠ 0) :
    ∃ y : Fin (N - 1) → A, (∀ i, y i ∈ P) ∧ (∀ i, y i ∈ L) ∧ (List.ofFn y).prod ≠ 0 :=
  ⟨fun _ => x, fun _ => hx, fun _ => hxL, by simpa [List.ofFn_const, List.prod_replicate] using hpow⟩

/-- **Remark 3.2 (3)**（自然数係数版）: `x_i ∈ P` で `Σ_σ c_σ • x_{σ(1)}⋯x_{σ(m)} = 0` なら、
各項 `c_σ • x_{σ(1)}⋯x_{σ(m)}` が `0`。 -/
theorem identity_principle_nat (P : PositiveCone A) {m : ℕ} (c : Equiv.Perm (Fin m) → ℕ)
    (x : Fin m → A) (hx : ∀ i, x i ∈ P) (hid : ∑ σ, c σ • word x σ = 0)
    (σ : Equiv.Perm (Fin m)) : c σ • word x σ = 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {σ} := by
      ext τ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim τ σ
    rw [this, Finset.sum_singleton] at hid
    exact hid
  · exact P.eq_zero_of_sum_eq_zero Finset.univ
      (fun τ _ => nsmul_mem_cone P (word_mem P hm x hx τ) _) hid σ (Finset.mem_univ _)

/-- **Remark 3.2 (3)**: 非負有理数係数の多重線形恒等式の原理（`ℚ` 上の代数）。 -/
theorem identity_principle [Algebra ℚ A] (P : PositiveCone A) {m : ℕ} (L : Set A)
    (c : Equiv.Perm (Fin m) → ℚ) (hc0 : ∀ σ, 0 ≤ c σ)
    (hid : ∀ y : Fin m → A, (∀ i, y i ∈ L) → ∑ σ, c σ • word y σ = 0)
    (x : Fin m → A) (hP : ∀ i, x i ∈ P) (hL : ∀ i, x i ∈ L)
    (σ : Equiv.Perm (Fin m)) (hσ : 0 < c σ) : word x σ = 0 := by
  classical
  -- 分母を払う: `D = Π_τ den(c_τ)` とすると `D c_τ ∈ ℕ`
  set D : ℕ := ∏ τ, (c τ).den with hDdef
  have hD : ∀ τ, ∃ k : ℕ, (D : ℚ) * c τ = k := by
    intro τ
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun τ => (c τ).den) (Finset.mem_univ τ)
    refine ⟨e * (c τ).num.toNat, ?_⟩
    have hnum : (((c τ).num.toNat : ℤ) : ℚ) = (c τ).num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 (hc0 τ))]
    rw [hDdef, he]
    push_cast
    rw [show (((c τ).num.toNat : ℕ) : ℚ) = (((c τ).num.toNat : ℤ) : ℚ) from rfl, hnum,
      ← Rat.mul_den_eq_num]
    ring
  choose k hk using hD
  have hsum : ∑ τ, k τ • word x τ = 0 := by
    have : ∑ τ, k τ • word x τ = (D : ℚ) • ∑ τ, c τ • word x τ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [smul_smul, hk, Nat.cast_smul_eq_nsmul]
    rw [this, hid x hL, smul_zero]
  have h1 := identity_principle_nat P k x hP hsum σ
  have hkpos : (k σ : ℚ) ≠ 0 := by
    rw [← hk]
    refine mul_ne_zero (Nat.cast_ne_zero.2 ?_) hσ.ne'
    exact Finset.prod_ne_zero_iff.2 fun τ _ => (c τ).den_nz
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h1
  calc word x σ = ((k σ : ℚ)⁻¹ * k σ) • word x σ := by rw [inv_mul_cancel₀ hkpos, one_smul]
    _ = 0 := by rw [mul_smul, h1, smul_zero]

end PositiveCones
