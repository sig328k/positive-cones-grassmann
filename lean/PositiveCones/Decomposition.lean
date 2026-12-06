/-
# 局所代数の ℝ-cone の分解（論文 Theorem 4.2 = 定理 C の中心部分）

設定は `Body.lean` と同じ: `A` は実代数、`b : A →ₐ[ℝ] ℝ` は body、`b x = 0` なら `x` は冪零。
`𝔫 = ker b` とする。ℝ-cone `P` に対し

* `K P  = {x ∈ 𝔫 | 1 + x ∈ P}`
* `P₀ P = P ∩ 𝔫`

とおくと、

1. `P = {0} ∪ ℝ_{>0}(1 + K) ∪ P₀`（`mem_iff_decomp`）
2. `K` は凸で `K ∘ K ⊆ K`（`x ∘ y = x + y + xy`）、`P₀` は ℝ-cone、
   両立条件 `K + P₀ ⊆ K`, `(1+K)P₀ ⊆ P₀`, `P₀(1+K) ⊆ P₀` が成り立つ
3. 逆に、これらの条件を満たす `(K, P₀)` から ℝ-cone `Q` が作れ（`ofData`）、
   二つの対応は互いに逆（`K_ofData`, `P₀_ofData`, `mem_iff_decomp`）
-/
import PositiveCones.Body

namespace PositiveCones

variable {A : Type*} [Ring A] [Algebra ℝ A] (b : A →ₐ[ℝ] ℝ)

/-- `K = {x ∈ 𝔫 | 1 + x ∈ P}` -/
def coneK (P : RCone A) : Set A := {x | b x = 0 ∧ 1 + x ∈ P}

/-- `P₀ = P ∩ 𝔫` -/
def coneP₀ (P : RCone A) : Set A := {x | x ∈ P ∧ b x = 0}

/-- **分解 1**: `x ∈ P ⟺ x = 0 ∨ x ∈ ℝ_{>0}(1 + K) ∨ x ∈ P₀`。 -/
theorem mem_iff_decomp [Nontrivial A] (hnil : ∀ x, b x = 0 → IsNilpotent x) (P : RCone A)
    (x : A) :
    x ∈ P ↔ x = 0 ∨ (∃ a : ℝ, 0 < a ∧ ∃ k ∈ coneK b P, x = a • (1 + k)) ∨ x ∈ coneP₀ b P := by
  constructor
  · intro hx
    by_cases hb : b x = 0
    · exact Or.inr (Or.inr ⟨hx, hb⟩)
    · have hpos : 0 < b x := lt_of_le_of_ne (body_nonneg P b hnil hx) (Ne.symm hb)
      refine Or.inr (Or.inl ⟨b x, hpos, (b x)⁻¹ • x - 1, ⟨?_, ?_⟩, ?_⟩)
      · simp [map_sub, inv_mul_cancel₀ hpos.ne']
      · rw [add_sub_cancel]; exact P.smul_mem (inv_nonneg.2 hpos.le) hx
      · rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · rintro (rfl | ⟨a, ha, k, hk, rfl⟩ | hx)
    · exact P.toPositiveCone.zero_mem
    · exact P.smul_mem ha.le hk.2
    · exact hx.1

/-- `K` は凸。 -/
theorem coneK_convex (P : RCone A) {x y : A} (hx : x ∈ coneK b P) (hy : y ∈ coneK b P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : s • x + t • y ∈ coneK b P := by
  refine ⟨by simp [hx.1, hy.1], ?_⟩
  have : 1 + (s • x + t • y) = s • (1 + x) + t • (1 + y) := by
    have h1 : (1 : A) = (s + t) • (1 : A) := by rw [hst, one_smul]
    nth_rewrite 1 [h1]
    module
  rw [this]
  exact P.toPositiveCone.add_mem (P.smul_mem hs hx.2) (P.smul_mem ht hy.2)

/-- `K ∘ K ⊆ K`（`x ∘ y = x + y + xy`、すなわち `(1+x)(1+y) = 1 + x∘y`）。 -/
theorem coneK_circ (P : RCone A) {x y : A} (hx : x ∈ coneK b P) (hy : y ∈ coneK b P) :
    x + y + x * y ∈ coneK b P := by
  refine ⟨by simp [hx.1, hy.1], ?_⟩
  have : 1 + (x + y + x * y) = (1 + x) * (1 + y) := by noncomm_ring
  rw [this]
  exact P.toPositiveCone.mul_mem hx.2 hy.2

/-- `P₀` は ℝ-cone。 -/
def coneP₀Cone (P : RCone A) : RCone A where
  carrier := coneP₀ b P
  zero_mem' := ⟨P.toPositiveCone.zero_mem, map_zero b⟩
  add_mem' ha hb := ⟨P.toPositiveCone.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  mul_mem' ha hb := ⟨P.toPositiveCone.mul_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  pointed' ha hna := P.toPositiveCone.pointed ha.1 hna.1
  smul_mem' hc _ ha := ⟨P.smul_mem hc ha.1, by simp [ha.2]⟩

/-- 両立条件 `K + P₀ ⊆ K`。 -/
theorem compat_add (P : RCone A) {k z : A} (hk : k ∈ coneK b P) (hz : z ∈ coneP₀ b P) :
    k + z ∈ coneK b P := by
  refine ⟨by simp [hk.1, hz.2], ?_⟩
  rw [← add_assoc]; exact P.toPositiveCone.add_mem hk.2 hz.1

/-- 両立条件 `(1+K)P₀ ⊆ P₀`。 -/
theorem compat_mul_left (P : RCone A) {k z : A} (hk : k ∈ coneK b P) (hz : z ∈ coneP₀ b P) :
    (1 + k) * z ∈ coneP₀ b P :=
  ⟨P.toPositiveCone.mul_mem hk.2 hz.1, by simp [hz.2]⟩

/-- 両立条件 `P₀(1+K) ⊆ P₀`。 -/
theorem compat_mul_right (P : RCone A) {k z : A} (hk : k ∈ coneK b P) (hz : z ∈ coneP₀ b P) :
    z * (1 + k) ∈ coneP₀ b P :=
  ⟨P.toPositiveCone.mul_mem hz.1 hk.2, by simp [hz.2]⟩

/-- 逆向きの構成に必要なデータ `(K, P₀)` と、論文の条件。 -/
structure ConeData (b : A →ₐ[ℝ] ℝ) where
  K : Set A
  P₀ : RCone A
  K_ker : ∀ k ∈ K, b k = 0
  P₀_ker : ∀ z ∈ P₀, b z = 0
  K_convex : ∀ x ∈ K, ∀ y ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → s • x + t • y ∈ K
  K_circ : ∀ x ∈ K, ∀ y ∈ K, x + y + x * y ∈ K
  compat_add : ∀ k ∈ K, ∀ z ∈ P₀, k + z ∈ K
  compat_mul_left : ∀ k ∈ K, ∀ z ∈ P₀, (1 + k) * z ∈ P₀
  compat_mul_right : ∀ k ∈ K, ∀ z ∈ P₀, z * (1 + k) ∈ P₀

variable {b}

/-- `Q` の元は body が非負。 -/
theorem ConeData.body_nonneg_aux (D : ConeData b) {x : A}
    (hx : x = 0 ∨ (∃ a : ℝ, 0 < a ∧ ∃ k ∈ D.K, x = a • (1 + k)) ∨ x ∈ D.P₀) : 0 ≤ b x := by
  rcases hx with rfl | ⟨a, ha, k, hk, rfl⟩ | hx
  · simp
  · simp [D.K_ker k hk, ha.le]
  · rw [D.P₀_ker x hx]

/-- **分解 3（逆向き）**: 条件を満たす `(K, P₀)` から ℝ-cone
`Q = {0} ∪ ℝ_{>0}(1 + K) ∪ P₀` が得られる。 -/
def ConeData.ofData (D : ConeData b) : RCone A where
  carrier := {x | x = 0 ∨ (∃ a : ℝ, 0 < a ∧ ∃ k ∈ D.K, x = a • (1 + k)) ∨ x ∈ D.P₀}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨a, ha, k, hk, rfl⟩ | hx) (rfl | ⟨a', ha', k', hk', rfl⟩ | hy)
    · simp
    · simp only [zero_add]; exact Or.inr (Or.inl ⟨a', ha', k', hk', rfl⟩)
    · simpa using Or.inr (Or.inr hy)
    · simp only [add_zero]; exact Or.inr (Or.inl ⟨a, ha, k, hk, rfl⟩)
    · -- a(1+k) + a'(1+k') = (a+a')(1 + (a k + a' k')/(a+a'))
      refine Or.inr (Or.inl ⟨a + a', by positivity, (a / (a + a')) • k + (a' / (a + a')) • k',
        D.K_convex k hk k' hk' _ _ (by positivity) (by positivity) ?_, ?_⟩)
      · field_simp
      · have hne : a + a' ≠ 0 := by positivity
        have e1 : (a + a') * (a / (a + a')) = a := by field_simp
        have e2 : (a + a') * (a' / (a + a')) = a' := by field_simp
        simp only [smul_add, smul_smul, e1, e2, add_smul]
        abel
    · -- a(1+k) + z = a(1 + (k + z/a))
      refine Or.inr (Or.inl ⟨a, ha, k + a⁻¹ • y,
        D.compat_add k hk _ (D.P₀.smul_mem (inv_nonneg.2 ha.le) hy), ?_⟩)
      simp only [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      abel
    · simpa using Or.inr (Or.inr hx)
    · -- z + a(1+k)
      refine Or.inr (Or.inl ⟨a', ha', k' + a'⁻¹ • x,
        D.compat_add k' hk' _ (D.P₀.smul_mem (inv_nonneg.2 ha'.le) hx), ?_⟩)
      simp only [smul_add, smul_smul, mul_inv_cancel₀ ha'.ne', one_smul]
      abel
    · exact Or.inr (Or.inr (D.P₀.toPositiveCone.add_mem hx hy))
  mul_mem' := by
    rintro x y (rfl | ⟨a, ha, k, hk, rfl⟩ | hx) (rfl | ⟨a', ha', k', hk', rfl⟩ | hy)
    all_goals try (left; simp; done)
    · -- a(1+k) · a'(1+k') = aa'(1 + k∘k')
      refine Or.inr (Or.inl ⟨a * a', by positivity, k + k' + k * k', D.K_circ k hk k' hk', ?_⟩)
      rw [smul_mul_smul_comm]
      congr 1
      noncomm_ring
    · refine Or.inr (Or.inr ?_)
      rw [smul_mul_assoc]
      exact D.P₀.smul_mem ha.le (D.compat_mul_left k hk y hy)
    · refine Or.inr (Or.inr ?_)
      rw [mul_smul_comm]
      exact D.P₀.smul_mem ha'.le (D.compat_mul_right k' hk' x hx)
    · exact Or.inr (Or.inr (D.P₀.toPositiveCone.mul_mem hx hy))
  pointed' := by
    intro x hx hnx
    have h1 := D.body_nonneg_aux hx
    have h2 := D.body_nonneg_aux hnx
    rw [map_neg] at h2
    have hb : b x = 0 := by linarith
    -- どちらも {0} ∪ P₀ に入る
    have hP₀ : ∀ y, (y = 0 ∨ (∃ a : ℝ, 0 < a ∧ ∃ k ∈ D.K, y = a • (1 + k)) ∨ y ∈ D.P₀) →
        b y = 0 → y ∈ D.P₀ := by
      rintro y (rfl | ⟨a, ha, k, hk, rfl⟩ | hy) hby
      · exact D.P₀.toPositiveCone.zero_mem
      · simp [D.K_ker k hk] at hby; linarith
      · exact hy
    exact D.P₀.toPositiveCone.pointed (hP₀ x hx hb) (hP₀ (-x) hnx (by rw [map_neg, hb, neg_zero]))
  smul_mem' := by
    rintro c hc x (rfl | ⟨a, ha, k, hk, rfl⟩ | hx)
    · left; simp
    · rcases hc.lt_or_eq with hc | rfl
      · exact Or.inr (Or.inl ⟨c * a, by positivity, k, hk, by rw [smul_smul]⟩)
      · left; simp
    · exact Or.inr (Or.inr (D.P₀.smul_mem hc hx))

/-- 対応は互いに逆 (1): `Q` から作った `K` は元の `K`。 -/
theorem ConeData.K_ofData (D : ConeData b) : coneK b D.ofData = D.K := by
  ext x
  constructor
  · rintro ⟨hbx, h | ⟨a, ha, k, hk, h⟩ | h⟩
    · have := congrArg b h; simp [hbx] at this
    · have hb := congrArg b h
      simp [hbx, D.K_ker k hk] at hb
      subst hb
      rw [one_smul] at h
      exact (add_left_cancel h) ▸ hk
    · have := D.P₀_ker _ h; simp [hbx] at this
  · intro hx
    exact ⟨D.K_ker x hx, Or.inr (Or.inl ⟨1, one_pos, x, hx, by rw [one_smul]⟩)⟩

/-- 対応は互いに逆 (2): `Q` から作った `P₀` は元の `P₀`。 -/
theorem ConeData.P₀_ofData (D : ConeData b) : coneP₀ b D.ofData = D.P₀ := by
  ext x
  constructor
  · rintro ⟨h | ⟨a, ha, k, hk, rfl⟩ | h, hbx⟩
    · rw [h]; exact D.P₀.toPositiveCone.zero_mem
    · simp [D.K_ker k hk] at hbx; linarith
    · exact h
  · intro hx
    exact ⟨Or.inr (Or.inr hx), D.P₀_ker x hx⟩

end PositiveCones
