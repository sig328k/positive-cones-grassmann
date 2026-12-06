/-
# 最大の `K`（論文 Remark 4.3）

`b : A → ℝ` を代数準同型とすると、`P = {x : b(x) > 0} ∪ {0}` はいつでも ℝ-cone になる
（`bodyPosCone`）。分解 `(K, P₀)` で言えば `K = 𝔫` 全体、`P₀ = {0}` に当たる
（`coneK_bodyPosCone`, `coneP₀_bodyPosCone`）。つまり `K` はいくらでも大きくなれるが、
反可換性の制約はすべて `P₀` の側に現れる。
-/
import PositiveCones.Decomposition

namespace PositiveCones

variable {A : Type*} [Ring A] [Algebra ℝ A] (b : A →ₐ[ℝ] ℝ)

/-- `P = {x : b(x) > 0} ∪ {0}`。 -/
def bodyPosCone : RCone A where
  carrier := {x | x = 0 ∨ 0 < b x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · left; simp
    · right; simpa using hy
    · right; simpa using hx
    · right; rw [map_add]; linarith
  mul_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · left; simp
    · left; simp
    · left; simp
    · right; rw [map_mul]; exact mul_pos hx hy
  pointed' := by
    rintro x (rfl | hx) (hnx | hnx)
    · rfl
    · rfl
    · exact neg_eq_zero.1 hnx
    · rw [map_neg] at hnx; linarith
  smul_mem' := by
    rintro c hc x (rfl | hx)
    · left; simp
    · rcases hc.eq_or_lt with rfl | hc
      · left; simp
      · right; rw [map_smul, smul_eq_mul]; exact mul_pos hc hx

theorem mem_bodyPosCone {x : A} : x ∈ bodyPosCone b ↔ x = 0 ∨ 0 < b x := Iff.rfl

/-- `K = 𝔫` 全体。 -/
theorem coneK_bodyPosCone : coneK b (bodyPosCone b) = {x | b x = 0} := by
  ext x
  simp only [coneK, Set.mem_setOf_eq]
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, Or.inr ?_⟩
    rw [map_add, map_one, hx]; norm_num

/-- `P₀ = {0}`。 -/
theorem coneP₀_bodyPosCone : coneP₀ b (bodyPosCone b) = {0} := by
  ext x
  simp only [coneP₀, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨(rfl | hx), hb⟩
    · rfl
    · rw [hb] at hx; exact absurd hx (lt_irrefl 0)
  · rintro rfl
    exact ⟨(bodyPosCone b).toPositiveCone.zero_mem, map_zero b⟩

end PositiveCones
