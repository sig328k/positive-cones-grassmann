/-
# 生成元から ℝ-cone を作る（論文 Theorem 5.6, Example 5.5 の抽象的な部分）

論文 Theorem 5.6（tilting 構成）の証明は二段階に分かれている。

1. 具体的な計算: 生成元 `z_k = θ_k(1 + η_{k-1})` のすべての非零の積（語）`w` について、
   ある線形汎関数 `f` が `f(w) = 1` を満たす（符号 `ε_S` の計算）。
2. 抽象的な議論: 積で閉じた集合 `G` と、`G` 上で正の線形汎関数 `f` があれば、
   `G` が生成する凸錐 `C` は加法・乗法・非負スカラー倍で閉じ、`C ∩ (-C) = {0}`。

このファイルでは 2. を一般の実代数で証明する（`coneOf`）。
1. は `Tilting.lean` で形式化している。
-/
import PositiveCones.Basic

namespace PositiveCones

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- `G` が生成する凸錐（`0`, `G` の元, 和, 非負スカラー倍で閉じた最小の集合）。 -/
inductive InCone (G : Set A) : A → Prop
  | zero : InCone G 0
  | gen {g : A} : g ∈ G → InCone G g
  | add {a b : A} : InCone G a → InCone G b → InCone G (a + b)
  | smul {c : ℝ} {a : A} : 0 ≤ c → InCone G a → InCone G (c • a)

variable {G : Set A}

/-- `G` が積で（`0` を除いて）閉じていれば、凸錐も積で閉じる。 -/
theorem InCone.mul (hG : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G ∨ g * h = 0) {a b : A}
    (ha : InCone G a) (hb : InCone G b) : InCone G (a * b) := by
  induction ha with
  | zero => simpa using InCone.zero
  | add _ _ iha ihb => rw [add_mul]; exact InCone.add iha ihb
  | smul hc _ ih => rw [smul_mul_assoc]; exact InCone.smul hc ih
  | @gen g hg =>
    induction hb with
    | zero => simpa using InCone.zero
    | add _ _ iha ihb => rw [mul_add]; exact InCone.add iha ihb
    | smul hc _ ih => rw [mul_smul_comm]; exact InCone.smul hc ih
    | @gen h hh =>
      rcases hG g hg h hh with h1 | h1
      · exact InCone.gen h1
      · rw [h1]; exact InCone.zero

/-- `f` が `G` 上で正なら、凸錐の元 `x` は `f(x) ≥ 0` で、`f(x) = 0` なら `x = 0`。 -/
theorem InCone.pos (f : A →ₗ[ℝ] ℝ) (hf : ∀ g ∈ G, 0 < f g) {x : A} (hx : InCone G x) :
    0 ≤ f x ∧ (f x = 0 → x = 0) := by
  induction hx with
  | zero => simp
  | @gen g hg => exact ⟨(hf g hg).le, fun h => absurd h (hf g hg).ne'⟩
  | @add a b _ _ iha ihb =>
    refine ⟨by rw [map_add]; linarith [iha.1, ihb.1], fun h => ?_⟩
    rw [map_add] at h
    have h1 : f a = 0 := by linarith [iha.1, ihb.1]
    have h2 : f b = 0 := by linarith [iha.1, ihb.1]
    rw [iha.2 h1, ihb.2 h2, add_zero]
  | @smul c a hc _ ih =>
    refine ⟨by rw [map_smul, smul_eq_mul]; exact mul_nonneg hc ih.1, fun h => ?_⟩
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h
    rcases h with h | h
    · rw [h, zero_smul]
    · rw [ih.2 h, smul_zero]

/-- **抽象的な構成定理**: `G` が積で閉じていて、`G` 上で正の線形汎関数 `f` があれば、
`G` の生成する凸錐は ℝ-cone になる。 -/
def coneOf (G : Set A) (hG : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G ∨ g * h = 0)
    (f : A →ₗ[ℝ] ℝ) (hf : ∀ g ∈ G, 0 < f g) : RCone A where
  carrier := {x | InCone G x}
  zero_mem' := InCone.zero
  add_mem' ha hb := InCone.add ha hb
  mul_mem' ha hb := InCone.mul hG ha hb
  pointed' {a} ha hna := by
    have h1 := (InCone.pos f hf ha).1
    have h2 := (InCone.pos f hf hna).1
    rw [map_neg] at h2
    exact (InCone.pos f hf ha).2 (by linarith)
  smul_mem' hc _ ha := InCone.smul hc ha

theorem subset_coneOf (G : Set A) (hG : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G ∨ g * h = 0)
    (f : A →ₗ[ℝ] ℝ) (hf : ∀ g ∈ G, 0 < f g) {g : A} (hg : g ∈ G) :
    g ∈ coneOf G hG f hf :=
  InCone.gen hg

end PositiveCones
