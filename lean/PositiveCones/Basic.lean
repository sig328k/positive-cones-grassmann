/-
# 正錐 (positive cone) の定義と基本補題

論文 §1, §2 に対応。

* `PositiveCone A` : 環 `A` の部分集合 `P` で
  `P + P ⊆ P`, `P * P ⊆ P`, `P ∩ (-P) = {0}` を満たすもの。
* `RCone A` : 実代数 `A` の正錐で、さらに `ℝ≥0 • P ⊆ P` を満たすもの (論文の「ℝ-cone」)。
* 補題 `PositiveCone.eq_zero_of_sum_eq_zero` : 論文 Lemma 2.1 (sum-zero)。
* 補題 `PositiveCone.mul_eq_zero_of_anticomm` : 論文 Lemma 2.2 (anticommuting)。
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic

open scoped BigOperators Pointwise

/-- 環 `A` の正錐。論文の式 (1): `P+P ⊆ P`, `PP ⊆ P`, `P ∩ (-P) = {0}`。
（`P ∩ (-P) = {0}` は「`0 ∈ P`」と「`a, -a ∈ P` なら `a = 0`」の二つに分けて書く。） -/
structure PositiveCone (A : Type*) [Ring A] where
  /-- 正錐の台集合 -/
  carrier : Set A
  zero_mem' : (0 : A) ∈ carrier
  add_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  mul_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  pointed' : ∀ {a : A}, a ∈ carrier → -a ∈ carrier → a = 0

namespace PositiveCone

variable {A : Type*} [Ring A]

instance : SetLike (PositiveCone A) A where
  coe P := P.carrier
  coe_injective P Q h := by cases P; cases Q; congr

variable (P : PositiveCone A)

theorem zero_mem : (0 : A) ∈ P := P.zero_mem'

theorem add_mem {a b : A} (ha : a ∈ P) (hb : b ∈ P) : a + b ∈ P := P.add_mem' ha hb

theorem mul_mem {a b : A} (ha : a ∈ P) (hb : b ∈ P) : a * b ∈ P := P.mul_mem' ha hb

theorem pointed {a : A} (ha : a ∈ P) (hna : -a ∈ P) : a = 0 := P.pointed' ha hna

/-- `P ∩ (-P) = {0}` という論文どおりの形。 -/
theorem inter_neg_eq : (P : Set A) ∩ (-(P : Set A)) = {0} := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_neg, SetLike.mem_coe, Set.mem_singleton_iff]

  constructor
  · rintro ⟨h1, h2⟩; exact P.pointed h1 h2
  · rintro rfl; simpa using P.zero_mem

/-- 正の元の `k+1` 乗は正。 -/
theorem pow_succ_mem {a : A} (ha : a ∈ P) (k : ℕ) : a ^ (k + 1) ∈ P := by
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ]; exact P.mul_mem ih ha

/-- 正の元の有限和は正。 -/
theorem sum_mem {ι : Type*} (s : Finset ι) {p : ι → A} (hp : ∀ i ∈ s, p i ∈ P) :
    ∑ i ∈ s, p i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.zero_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact P.add_mem (hp i (Finset.mem_insert_self i s))
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

/-- 正の元の空でないリストの積は正。 -/
theorem list_prod_mem : ∀ {l : List A}, l ≠ [] → (∀ a ∈ l, a ∈ P) → l.prod ∈ P
  | [], h, _ => absurd rfl h
  | [a], _, hl => by simpa using hl a (by simp)
  | a :: b :: l, _, hl => by
    rw [List.prod_cons]
    exact P.mul_mem (hl a (by simp))
      (list_prod_mem (by simp) fun c hc => hl c (List.mem_cons_of_mem a hc))

/-- **論文 Lemma 2.1 (sum-zero)**: 正の元 `p₁, …, p_k` の和が `0` なら、すべて `0`。 -/
theorem eq_zero_of_sum_eq_zero {ι : Type*} (s : Finset ι) {p : ι → A}
    (hp : ∀ i ∈ s, p i ∈ P) (hsum : ∑ i ∈ s, p i = 0) : ∀ i ∈ s, p i = 0 := by
  classical
  intro i hi
  have hrest : ∑ j ∈ s.erase i, p j ∈ P :=
    P.sum_mem _ fun j hj => hp j (Finset.mem_of_mem_erase hj)
  have hsplit : p i + ∑ j ∈ s.erase i, p j = 0 := by
    rw [Finset.add_sum_erase s p hi]; exact hsum
  have : -p i = ∑ j ∈ s.erase i, p j := by
    rw [neg_eq_iff_add_eq_zero]; exact hsplit
  exact P.pointed (hp i hi) (this ▸ hrest)

/-- 二つの正の元の和が `0` なら両方 `0`（`eq_zero_of_sum_eq_zero` の `k = 2` の場合）。 -/
theorem eq_zero_of_add_eq_zero {a b : A} (ha : a ∈ P) (hb : b ∈ P) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hb' : -a = b := neg_eq_of_add_eq_zero_right h
  have ha0 : a = 0 := P.pointed ha (hb' ▸ hb)
  refine ⟨ha0, ?_⟩
  rw [← hb', ha0, neg_zero]

/-- **論文 Lemma 2.2 (anticommuting)**: `x, y ∈ P` が反可換 `xy = -yx` なら `xy = yx = 0`。 -/
theorem mul_eq_zero_of_anticomm {x y : A} (hx : x ∈ P) (hy : y ∈ P) (h : x * y = -(y * x)) :
    x * y = 0 ∧ y * x = 0 :=
  P.eq_zero_of_add_eq_zero (P.mul_mem hx hy) (P.mul_mem hy hx) (by rw [h, neg_add_cancel])

end PositiveCone

/-- 実代数 `A` の **ℝ-cone**: 正錐であって、非負の実数倍で閉じているもの。 -/
structure RCone (A : Type*) [Ring A] [Algebra ℝ A] extends PositiveCone A where
  smul_mem' : ∀ {c : ℝ}, 0 ≤ c → ∀ {a : A}, a ∈ carrier → c • a ∈ carrier

namespace RCone

variable {A : Type*} [Ring A] [Algebra ℝ A]

instance : SetLike (RCone A) A where
  coe P := P.carrier
  coe_injective P Q h := by
    rcases P with ⟨⟨_⟩⟩; rcases Q with ⟨⟨_⟩⟩; congr

variable (P : RCone A)

theorem mem_toPositiveCone {a : A} : a ∈ P.toPositiveCone ↔ a ∈ P := Iff.rfl

theorem smul_mem {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : a ∈ P) : c • a ∈ P := P.smul_mem' hc ha

end RCone

namespace PositiveCones

section Binomial

variable {A : Type*} [Ring A]

/-- 論文 Lemma 2.3 の二項公式: `o` と `e` が可換で `o² = 0` なら
`(o + e)^{k+1} = e^{k+1} + (k+1) • (o * e^k)`。 -/
theorem pow_add_of_sq_zero {o e : A} (hcomm : o * e = e * o) (hsq : o * o = 0) (k : ℕ) :
    (o + e) ^ (k + 1) = e ^ (k + 1) + (k + 1) • (o * e ^ k) := by
  have hc : Commute o e := hcomm
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h1 : o * e ^ k * o = 0 := by
      rw [mul_assoc, ← (hc.pow_right k).eq, ← mul_assoc, hsq, zero_mul]
    have h2 : e ^ (k + 1) * o = o * e ^ (k + 1) := ((hc.pow_right (k + 1)).eq).symm
    have h3 : o * e ^ k * e = o * e ^ (k + 1) := by rw [mul_assoc, ← pow_succ]
    rw [pow_succ, ih]
    calc (e ^ (k + 1) + (k + 1) • (o * e ^ k)) * (o + e)
        = e ^ (k + 1) * o + e ^ (k + 1) * e + (k + 1) • (o * e ^ k * o)
            + (k + 1) • (o * e ^ k * e) := by
          simp only [add_mul, mul_add, smul_mul_assoc]; abel
      _ = e ^ (k + 1 + 1) + (k + 1 + 1) • (o * e ^ (k + 1)) := by
          rw [h1, h2, h3, ← pow_succ, smul_zero, add_zero, succ_nsmul _ (k + 1)]
          abel

end Binomial

end PositiveCones
