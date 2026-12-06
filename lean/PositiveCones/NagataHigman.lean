/-
# 定理 A（正の Nagata–Higman 定理）

論文 §3, Theorem 3.1 に対応。

論文では「多項式写像が恒等的に 0 なら係数も 0」（体が無限であること、標数 0）を使って
分極恒等式
  `∑_{σ ∈ S_N} x_{σ(1)} ⋯ x_{σ(N)} = 0`
を導いている。ここでは代わりに **包除原理による分極公式**
  `∑_{S ⊆ {1,…,N}} (-1)^{N-|S|} (∑_{i∈S} x_i)^N = ∑_{σ ∈ S_N} x_{σ(1)} ⋯ x_{σ(N)}`
を証明して使う。この公式は任意の（非可換）環で成り立つので、
**体も標数 0 も不要**で、`L` は加法について閉じていれば十分であることがわかる
（論文の定理 A の一般化になっている）。
-/
import PositiveCones.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators
open Finset

namespace PositiveCones

variable {A : Type*} [Ring A]

/-- 語 (word): `f : Fin n → ι` に対して `x_{f(0)} x_{f(1)} ⋯ x_{f(n-1)}`。 -/
def word {ι : Type*} (x : ι → A) {n : ℕ} (f : Fin n → ι) : A :=
  (List.ofFn fun j => x (f j)).prod

/-- 非可換な多項展開: `(∑_i y_i)^n = ∑_{f : Fin n → ι} y_{f(0)} ⋯ y_{f(n-1)}`。 -/
theorem sum_pow_eq_sum_word {ι : Type*} [Fintype ι] (y : ι → A) (n : ℕ) :
    (∑ i, y i) ^ n = ∑ f : Fin n → ι, word y f := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
    simp [word, List.ofFn_succ, Fin.consEquiv]

/-- 一部の文字を `0` に置き換えた語: どれかの文字が `S` の外なら `0`。 -/
theorem word_indicator {ι : Type*} [DecidableEq ι] (x : ι → A) (S : Finset ι) {n : ℕ}
    (f : Fin n → ι) :
    word (fun i => if i ∈ S then x i else 0) f = if ∀ j, f j ∈ S then word x f else 0 := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h := ih (fun j => f j.succ)
    simp only [word, List.ofFn_succ, List.prod_cons] at h ⊢
    rw [h]
    by_cases h0 : f 0 ∈ S
    · by_cases hall : ∀ j : Fin n, f j.succ ∈ S
      · have : ∀ j, f j ∈ S := fun j => Fin.cases h0 hall j
        simp [h0, hall, this]
      · have : ¬ ∀ j, f j ∈ S := fun h' => hall fun j => h' j.succ
        simp [h0, hall, this]
    · have : ¬ ∀ j, f j ∈ S := fun h' => h0 (h' 0)
      simp [h0, this]

/-- `(∑_{i∈S} x_i)^n = ∑_{f : Fin n → ι} [f の値がすべて S に入る] x_{f(0)} ⋯ x_{f(n-1)}`。 -/
theorem sum_finset_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A) (S : Finset ι)
    (n : ℕ) :
    (∑ i ∈ S, x i) ^ n = ∑ f : Fin n → ι, if ∀ j, f j ∈ S then word x f else 0 := by
  have : ∑ i ∈ S, x i = ∑ i, (if i ∈ S then x i else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [this, sum_pow_eq_sum_word]
  exact Finset.sum_congr rfl fun f _ => word_indicator x S f

/-- 符号の和: `∑_{S ⊇ T} (-1)^{N-|S|} = [T = 全体]`（包除原理の核心）。 -/
theorem sum_sign_supset {N : ℕ} (T : Finset (Fin N)) :
    ∑ S : Finset (Fin N), (if T ⊆ S then (-1 : ℤ) ^ (N - S.card) else 0) =
      if T = univ then 1 else 0 := by
  -- `S = Uᶜ` と置き換える
  rw [← (Equiv.ofBijective _ compl_involutive.bijective : Finset (Fin N) ≃ _).sum_comp]
  simp only [Equiv.ofBijective_apply]
  have h1 : ∀ U : Finset (Fin N), (if T ⊆ Uᶜ then (-1 : ℤ) ^ (N - Uᶜ.card) else 0) =
      if U ∈ Tᶜ.powerset then (-1 : ℤ) ^ U.card else 0 := by
    intro U
    have hc : N - Uᶜ.card = U.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ U
      simp only [Fintype.card_fin] at this
      omega
    have e : (T ⊆ Uᶜ) ↔ (U ∈ Tᶜ.powerset) := by
      rw [Finset.mem_powerset, Finset.subset_compl_comm]
    rw [hc]; exact if_congr e rfl rfl
  rw [Finset.sum_congr rfl fun U _ => h1 U, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_powerset_neg_one_pow_card]
  exact if_congr (Finset.compl_eq_empty_iff T) rfl rfl

/-- 全射な `f : Fin N → Fin N` にわたる和は、置換にわたる和に等しい。 -/
theorem sum_surjective_eq_sum_perm {N : ℕ} (w : (Fin N → Fin N) → A) :
    ∑ f ∈ univ.filter (fun f : Fin N → Fin N => Function.Surjective f), w f =
      ∑ σ : Equiv.Perm (Fin N), w σ := by
  symm
  refine Finset.sum_bij (fun σ _ => ⇑σ) (fun σ _ => by simpa using σ.surjective)
    (fun σ _ τ _ h => Equiv.coe_fn_injective h) (fun f hf => ?_) (fun _ _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hf, hf⟩, Finset.mem_univ _, rfl⟩

/-- 分極公式の一般形（任意の次数 `k`）:
`∑_{S ⊆ {1,…,N}} (-1)^{N-|S|} (∑_{i∈S} x_i)^k = ∑_{f : Fin k → Fin N 全射} x_{f(0)} ⋯ x_{f(k-1)}`。 -/
theorem polarization_gen {N : ℕ} (x : Fin N → A) (k : ℕ) :
    ∑ S : Finset (Fin N), ((-1 : ℤ) ^ (N - S.card)) • (∑ i ∈ S, x i) ^ k =
      ∑ f ∈ univ.filter (fun f : Fin k → Fin N => Function.Surjective f), word x f := by
  classical
  simp_rw [sum_finset_pow, Finset.smul_sum]
  rw [Finset.sum_comm]
  have key : ∀ f : Fin k → Fin N,
      ∑ S : Finset (Fin N), ((-1 : ℤ) ^ (N - S.card)) • (if ∀ j, f j ∈ S then word x f else 0)
        = if Function.Surjective f then word x f else 0 := by
    intro f
    have hT : ∀ S : Finset (Fin N), (∀ j, f j ∈ S) ↔ univ.image f ⊆ S := by
      intro S; simp [Finset.subset_iff]
    have : ∀ S : Finset (Fin N),
        ((-1 : ℤ) ^ (N - S.card)) • (if ∀ j, f j ∈ S then word x f else 0) =
          (if univ.image f ⊆ S then (-1 : ℤ) ^ (N - S.card) else 0) • word x f := by
      intro S
      by_cases h : ∀ j, f j ∈ S
      · simp [h, (hT S).1 h]
      · simp [h, show ¬ univ.image f ⊆ S from fun h' => h ((hT S).2 h')]
    rw [Finset.sum_congr rfl fun S _ => this S, ← Finset.sum_smul, sum_sign_supset]
    have hs : univ.image f = univ ↔ Function.Surjective f := by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.coe_univ, Set.range_eq_univ]
    by_cases h : Function.Surjective f
    · simp [h, hs.2 h]
    · simp [h, show ¬ univ.image f = univ from fun h' => h (hs.1 h')]
  rw [Finset.sum_congr rfl fun f _ => key f, ← Finset.sum_filter]

/-- **包除原理による分極公式**（任意の環で成立）:
`∑_{S ⊆ {1,…,N}} (-1)^{N-|S|} (∑_{i∈S} x_i)^N = ∑_{σ ∈ S_N} x_{σ(1)} ⋯ x_{σ(N)}`。 -/
theorem polarization {N : ℕ} (x : Fin N → A) :
    ∑ S : Finset (Fin N), ((-1 : ℤ) ^ (N - S.card)) • (∑ i ∈ S, x i) ^ N =
      ∑ σ : Equiv.Perm (Fin N), word x σ := by
  rw [polarization_gen]
  exact sum_surjective_eq_sum_perm (word x)

/-- 次数が変数の個数より小さいと、分極の和は 0。 -/
theorem polarization_low {N : ℕ} (x : Fin N → A) {k : ℕ} (hk : k < N) :
    ∑ S : Finset (Fin N), ((-1 : ℤ) ^ (N - S.card)) • (∑ i ∈ S, x i) ^ k = 0 := by
  rw [polarization_gen]
  refine Finset.sum_eq_zero fun f hf => ?_
  have hsurj := (Finset.mem_filter.1 hf).2
  have := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fin] at this
  omega

/-- **定理 A（正の Nagata–Higman 定理, 論文 Theorem 3.1）**。

`L` を加法について閉じた部分集合（`AddSubmonoid`）で、すべての `y ∈ L` について `y^N = 0`
とする。`P` を正錐とする。このとき `x_1, …, x_N ∈ P ∩ L` と任意の置換 `σ` について
`x_{σ(1)} ⋯ x_{σ(N)} = 0`。

（論文では体 `F` 上の代数・標数 0・`L` は部分空間を仮定しているが、ここではそれらは不要。） -/
theorem positive_nagata_higman (P : PositiveCone A) (L : AddSubmonoid A) {N : ℕ}
    (hL : ∀ y ∈ L, y ^ N = 0) (x : Fin N → A) (hP : ∀ i, x i ∈ P) (hxL : ∀ i, x i ∈ L)
    (σ : Equiv.Perm (Fin N)) : word x σ = 0 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `N = 0` なら `1 = 0^0 = 0` で環は自明
    have h1 : (1 : A) = 0 := by simpa using hL 0 L.zero_mem
    exact (subsingleton_of_zero_eq_one h1.symm).elim _ _
  · -- 分極公式の左辺は 0
    have hzero : ∑ σ : Equiv.Perm (Fin N), word x σ = 0 := by
      rw [← polarization]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [hL _ (L.sum_mem fun i _ => hxL i), smul_zero]
    -- 各項は正錐に入る
    have hmem : ∀ τ : Equiv.Perm (Fin N), word x τ ∈ P := by
      intro τ
      refine P.list_prod_mem ?_ ?_
      · simp only [ne_eq, List.ofFn_eq_nil_iff]; omega
      · intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
        exact hP _
    exact P.eq_zero_of_sum_eq_zero univ (fun τ _ => hmem τ) hzero σ (Finset.mem_univ σ)

/-- 定理 A の後半: `P ∩ L` の元の **`N` 個以上** の積はすべて `0`。 -/
theorem positive_nagata_higman_long (P : PositiveCone A) (L : AddSubmonoid A) {N : ℕ}
    (hL : ∀ y ∈ L, y ^ N = 0) (k : ℕ) (x : Fin (N + k) → A) (hP : ∀ i, x i ∈ P)
    (hxL : ∀ i, x i ∈ L) : (List.ofFn x).prod = 0 := by
  induction k with
  | zero =>
    simpa [word] using positive_nagata_higman P L hL x hP hxL 1
  | succ k ih =>
    rw [List.ofFn_succ', List.prod_concat]
    convert zero_mul (x (Fin.last _)) using 2
    exact ih (fun i => x i.castSucc) (fun i => hP _) (fun i => hxL _)

end PositiveCones
