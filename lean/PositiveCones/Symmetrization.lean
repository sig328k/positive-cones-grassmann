/-
# 対称化恒等式（論文 Proposition 3.3）

超可換代数 `A = A₀ ⊕ A₁` で、`z_i = o_i + e_i`（`o_i` 奇, `e_i` 偶）とすると
  `∑_{σ ∈ S_r} z_{σ(1)} ⋯ z_{σ(r)} = r! (e_R + ∑_i o_i e_{R∖{i}})`。

ここでは超可換性を、使う性質だけの仮定として書く（一般の環で成立）:
* `e_i` どうし、`o_i` と `e_j` は可換
* `o_i o_j = -o_j o_i`、`o_i² = 0`

論文の証明（制限した置換の符号の平均）とは違い、`NagataHigman.lean` の
包除原理による分極公式と二項公式 `(o+e)^r = e^r + r o e^{r-1}` を組み合わせて示す。
`r = m + 1`（`r ≥ 1`）の形で述べ、`e_{R∖{i}}` は `Fin.succAbove i` で `i` 以外を並べた積で表す。
-/
import PositiveCones.NagataHigman

open scoped BigOperators
open Finset

namespace PositiveCones

variable {A : Type*} [Ring A]

/-- 互いに可換な元の語は、並べ替えても値が変わらない。 -/
theorem word_perm_of_commute {N : ℕ} (x : Fin N → A) (hx : ∀ i j, Commute (x i) (x j))
    (σ : Equiv.Perm (Fin N)) : word x σ = (List.ofFn x).prod := by
  unfold word
  apply List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm σ x)
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  exact hx _ _

/-- 可換な族の分極: `∑_S (-1)^{N-|S|} (∑_{i∈S} x_i)^N = N! · x_1 ⋯ x_N`。 -/
theorem polarization_commute {N : ℕ} (x : Fin N → A) (hx : ∀ i j, Commute (x i) (x j)) :
    ∑ S : Finset (Fin N), ((-1 : ℤ) ^ (N - S.card)) • (∑ i ∈ S, x i) ^ N =
      N.factorial • (List.ofFn x).prod := by
  rw [polarization]
  simp only [word_perm_of_commute x hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- `i ∉ S` となる `S` にわたる和を、`Fin m` の部分集合にわたる和に付け替える。 -/
theorem sum_not_mem_eq {m : ℕ} (i : Fin (m + 1)) (F : Finset (Fin (m + 1)) → A) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin (m + 1)) => i ∉ S), F S =
      ∑ T : Finset (Fin m), F (T.map (Fin.succAboveEmb i)) := by
  classical
  symm
  refine Finset.sum_nbij' (fun T => T.map (Fin.succAboveEmb i))
    (fun S => univ.filter (fun j => i.succAbove j ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro T _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.succAboveEmb_apply, not_exists, not_and]
    exact fun j _ => Fin.succAbove_ne i j
  · intro S _; exact Finset.mem_univ _
  · intro T _
    ext j
    simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show x ≠ i from fun h => hS (h ▸ hx))
      exact ⟨j, hj ▸ hx, hj⟩
  · intro T _; rfl

/-- 可換な族について、`i` を含む `S` だけの分極（次数 `m`）は `m! · ∏_{j ≠ i} x_j`。 -/
theorem polarization_mark {m : ℕ} (x : Fin (m + 1) → A) (hx : ∀ i j, Commute (x i) (x j))
    (i : Fin (m + 1)) :
    ∑ S : Finset (Fin (m + 1)),
        (if i ∈ S then ((-1 : ℤ) ^ (m + 1 - S.card)) • (∑ j ∈ S, x j) ^ m else 0) =
      m.factorial • (List.ofFn fun j => x (i.succAbove j)).prod := by
  classical
  have hsplit : ∀ S : Finset (Fin (m + 1)),
      (if i ∈ S then ((-1 : ℤ) ^ (m + 1 - S.card)) • (∑ j ∈ S, x j) ^ m else 0) =
        ((-1 : ℤ) ^ (m + 1 - S.card)) • (∑ j ∈ S, x j) ^ m -
          (if i ∉ S then ((-1 : ℤ) ^ (m + 1 - S.card)) • (∑ j ∈ S, x j) ^ m else 0) := by
    intro S; by_cases h : i ∈ S <;> simp [h]
  rw [Finset.sum_congr rfl fun S _ => hsplit S, Finset.sum_sub_distrib,
    polarization_low x (Nat.lt_succ_self m), zero_sub, ← Finset.sum_filter, sum_not_mem_eq]
  have hT : ∀ T : Finset (Fin m),
      ((-1 : ℤ) ^ (m + 1 - (T.map (Fin.succAboveEmb i)).card)) •
          (∑ j ∈ T.map (Fin.succAboveEmb i), x j) ^ m =
        -(((-1 : ℤ) ^ (m - T.card)) • (∑ j ∈ T, x (i.succAbove j)) ^ m) := by
    intro T
    rw [Finset.card_map, Finset.sum_map]
    have hc : m + 1 - T.card = (m - T.card) + 1 := by
      have := Finset.card_le_univ T; simp only [Fintype.card_fin] at this; omega
    rw [hc, pow_succ, mul_neg_one, neg_smul]
    rfl
  rw [Finset.sum_congr rfl fun T _ => hT T, Finset.sum_neg_distrib, neg_neg,
    polarization_commute (fun j => x (i.succAbove j)) (fun a b => hx _ _)]

/-- **論文 Proposition 3.3（対称化恒等式）**（`r = m + 1` の場合）。 -/
theorem symmetrization {m : ℕ} (o e : Fin (m + 1) → A)
    (hee : ∀ i j, Commute (e i) (e j)) (hoe : ∀ i j, Commute (o i) (e j))
    (hoo : ∀ i j, o i * o j = -(o j * o i)) (hsq : ∀ i, o i * o i = 0) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), word (fun i => o i + e i) σ =
      (m + 1).factorial • ((List.ofFn e).prod +
        ∑ i, o i * (List.ofFn fun j => e (i.succAbove j)).prod) := by
  classical
  rw [← polarization]
  -- 各 S について (o_S + e_S)^{m+1} = e_S^{m+1} + (m+1) o_S e_S^m
  have hbin : ∀ S : Finset (Fin (m + 1)),
      (∑ i ∈ S, (o i + e i)) ^ (m + 1) =
        (∑ i ∈ S, e i) ^ (m + 1) + (m + 1) • ((∑ i ∈ S, o i) * (∑ i ∈ S, e i) ^ m) := by
    intro S
    rw [Finset.sum_add_distrib, add_comm (∑ i ∈ S, o i)]
    rw [add_comm (∑ i ∈ S, e i)]
    apply pow_add_of_sq_zero
    · exact (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => hoe i j).eq
    · -- o_S² = 0（S についての帰納法）
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, add_mul, mul_add, mul_add, hsq, ih, zero_add, add_zero]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ => by rw [hoo a j, neg_add_cancel]
  simp_rw [hbin, smul_add, Finset.sum_add_distrib]
  rw [polarization_commute e hee]
  congr 1
  -- 第 2 項
  have hS : ∀ S : Finset (Fin (m + 1)),
      ((-1 : ℤ) ^ (m + 1 - S.card)) • ((∑ i ∈ S, o i) * (∑ i ∈ S, e i) ^ m) =
        ∑ i, o i *
          (if i ∈ S then ((-1 : ℤ) ^ (m + 1 - S.card)) • (∑ j ∈ S, e j) ^ m else 0) := by
    intro S
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, mul_smul_comm]
  simp_rw [smul_comm _ (m + 1), ← Finset.smul_sum, hS]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, polarization_mark e hee, mul_smul_comm, ← Finset.smul_sum,
    smul_smul, Nat.factorial_succ]

end PositiveCones
