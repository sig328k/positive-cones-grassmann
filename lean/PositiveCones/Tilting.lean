/-
# Tilting 構成（論文 Theorem 5.6, Corollary 5.7）

`Λ_n` の生成元を `θ_0, …, θ_{r-1}`（主方向）と `η_1, …, η_{r-1}`（補助方向）に分け
（`2r - 1 ≤ n`）、`z_0 = θ_0`, `z_k = θ_k(1 + η_k)` とおく。

* `coeff T` : 標準基底 `θ_T` の係数（Mathlib の `Basis.ExteriorAlgebra` を使う）。
* `σk j` : 生成元 `θ_j` を `0` に送る代数準同型。鍵は
  `coeff T (σ_j x) = (j ∈ T なら 0, そうでなければ coeff T x)`（`coeff_σk`）。
* `coeff_perm` : 相異なる添字の語 `w = z_{i_1}⋯z_{i_s}` の `θ_{T(S)}` 係数は並べ方によらない。
  隣接互換で `z_y z_x - z_x z_y = 2θ_yθ_x` となり、これは `η` を含まないので係数 0。
* `coeff_W_other` : 他のセクター `T(S')`（`S' ≠ S`）の係数は 0。
* `c_ne_zero` : 係数 `ε_S` は 0 でない（各 `z_k` を先頭項 `θ_kη_k` に置き換えて計算）。
* `tilting_construction` : **Theorem 5.6**。
* `rho_eq`, `nil_index_max` : **Corollary 5.7**（Theorem B）。
-/
import PositiveCones.GrassmannRank
import PositiveCones.GrassmannTwo
import PositiveCones.Construction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

namespace PositiveCones
open ExteriorAlgebra

variable {n : ℕ}

/-! ## 基底と係数 -/

/-- `Λ_n` の標準基底 `θ_S`（`S ⊆ {1,…,n}`）。 -/
noncomputable abbrev Bs (n : ℕ) := (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra

/-- 生成元 `θ_i`。 -/
noncomputable abbrev ι' (i : Fin n) : Grassmann n := ι ℝ (Pi.single i 1 : Fin n → ℝ)

theorem B_eq_prod (s : Finset (Fin n)) :
    Bs n s = ((List.ofFn (s.orderEmbOfFin rfl)).map ι').prod := by
  rw [ExteriorAlgebra.basis_apply]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.map_ofFn]
  congr 1
  simp only [Set.powersetCard.prodEquiv_symm_apply]
  congr 1
  funext i
  simp [Pi.basisFun_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, ι']

theorem exists_oe_iff (s : Finset (Fin n)) (x : Fin n) :
    (∃ i, s.orderEmbOfFin rfl i = x) ↔ x ∈ s := by
  rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]

/-- 単項式 `θ_T` の係数。 -/
noncomputable def coeff (T : Finset (Fin n)) : Grassmann n →ₗ[ℝ] ℝ := (Bs n).coord T

theorem coeff_B (T s : Finset (Fin n)) : coeff T (Bs n s) = if s = T then 1 else 0 := by
  simp [coeff, Finsupp.single_apply]

theorem ι'_anticomm (a b : Fin n) : ι' a * ι' b = -(ι' b * ι' a) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

/-- 生成元の積は並べ替えで符号しか変わらない。 -/
theorem prod_perm_sign {L1 L2 : List (Fin n)} (h : L1.Perm L2) :
    (L1.map ι').prod = (L2.map ι').prod ∨ (L1.map ι').prod = -(L2.map ι').prod := by
  induction h with
  | nil => left; rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases ih with h | h
    · left; rw [h]
    · right; rw [h, mul_neg]
  | swap x y l =>
    right
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, ← mul_assoc, ι'_anticomm, neg_mul]
  | trans _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2]
    · right; rw [h1, h2]
    · left; rw [h1, h2, neg_neg]

/-- 相異なる添字の生成元の積の、対応する単項式の係数は `±1 ≠ 0`。 -/
theorem coeff_prod_ne_zero {L : List (Fin n)} (hL : L.Nodup) :
    coeff L.toFinset (L.map ι').prod ≠ 0 := by
  set s := L.toFinset
  have hperm : L.Perm (List.ofFn (s.orderEmbOfFin rfl)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hL
    · exact List.nodup_ofFn.mpr (s.orderEmbOfFin rfl).injective
    · ext x; simp only [List.mem_toFinset, List.mem_ofFn, exists_oe_iff, s]
  rcases prod_perm_sign hperm with h | h <;> rw [h, ← B_eq_prod] <;> simp [coeff_B]

/-! ## `j` 番目の生成元を消す準同型 -/

/-- `e_j` を `0` に送る射影。 -/
noncomputable def kill (j : Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.id - (LinearMap.single ℝ (fun _ => ℝ) j).comp (LinearMap.proj j)

theorem kill_single (j i : Fin n) :
    kill j (Pi.single i 1) = if i = j then 0 else Pi.single i 1 := by
  ext k
  by_cases hij : i = j
  · subst hij; by_cases hk : k = i
    · subst hk; simp [kill]
    · simp [kill, hk]
  · simp [kill, hij, Pi.single_apply]

/-- `θ_j ↦ 0`, 他の生成元は固定する代数準同型 `σ_j`。 -/
noncomputable def σk (j : Fin n) : Grassmann n →ₐ[ℝ] Grassmann n := ExteriorAlgebra.map (kill j)

theorem σk_ι' (j i : Fin n) : σk j (ι' i) = if i = j then 0 else ι' i := by
  simp only [σk, ι', ExteriorAlgebra.map_apply_ι, kill_single]
  split_ifs <;> simp

theorem σk_B (j : Fin n) (s : Finset (Fin n)) :
    σk j (Bs n s) = if j ∈ s then 0 else Bs n s := by
  rw [B_eq_prod, map_list_prod, List.map_map]
  split_ifs with h
  · apply List.prod_eq_zero
    simp only [List.mem_map, Function.comp_apply]
    exact ⟨j, by simp only [List.mem_ofFn, exists_oe_iff]; exact h, by simp [σk_ι']⟩
  · congr 1
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, σk_ι']
    rw [if_neg]
    rintro rfl
    simp only [List.mem_ofFn, exists_oe_iff] at hi
    exact h hi

/-- 鍵となる関係: `θ_T` の係数は、`j ∈ T` なら `σ_j` で消え、`j ∉ T` なら `σ_j` で不変。 -/
theorem coeff_σk (T : Finset (Fin n)) (j : Fin n) (x : Grassmann n) :
    coeff T (σk j x) = if j ∈ T then 0 else coeff T x := by
  have key : (coeff T).comp (σk j).toLinearMap = if j ∈ T then 0 else coeff T := by
    apply (Bs n).ext
    intro s
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, σk_B]
    by_cases hjT : j ∈ T <;> by_cases hjs : j ∈ s <;>
      simp only [hjT, hjs, if_true, if_false, map_zero, LinearMap.zero_apply, coeff_B]
    · rw [if_neg]; rintro rfl; exact hjs hjT
    · rw [if_neg]; rintro rfl; exact hjT hjs
  have := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
  rw [this]; split_ifs <;> rfl

theorem coeff_eq_zero_of_fixed {T : Finset (Fin n)} {j : Fin n} (hj : j ∈ T) {x : Grassmann n}
    (hx : σk j x = x) : coeff T x = 0 := by
  rw [← hx, coeff_σk, if_pos hj]

theorem coeff_eq_of_not_mem {T : Finset (Fin n)} {j : Fin n} (hj : j ∉ T) (x : Grassmann n) :
    coeff T x = coeff T (σk j x) := by
  rw [coeff_σk, if_neg hj]

/-- `θ_i x θ_i = 0`。 -/
theorem ι'_mul_mul_ι' (i : Fin n) (x : Grassmann n) : ι' i * x * ι' i = 0 := by
  have hlist : ∀ L : List (Fin n), ι' i * (L.map ι').prod * ι' i = 0 := by
    intro L
    induction L with
    | nil => simp [ι', ι_sq_zero]
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, ι'_anticomm, neg_mul, neg_mul, mul_assoc, mul_assoc, ← mul_assoc (ι' i),
        ih, mul_zero, neg_zero]
  have key : (LinearMap.mulRight ℝ (ι' i)).comp (LinearMap.mulLeft ℝ (ι' i)) = 0 := by
    apply (Bs n).ext
    intro s
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.zero_apply, B_eq_prod]
    exact hlist _
  simpa using LinearMap.congr_fun key x

/-- 非可換環での交換の恒等式: `A(1+E)B(1+F) - B(1+F)A(1+E) = 2AB`。 -/
theorem swap_identity {R : Type*} [Ring R] (A B E F : R) (h1 : B * A = -(A * B))
    (h2 : E * B = -(B * E)) (h3 : F * A = -(A * F)) (h4 : F * E = -(E * F)) :
    A * (1 + E) * (B * (1 + F)) - B * (1 + F) * (A * (1 + E)) = 2 * (A * B) := by
  have h2' : ∀ X : R, X * E * B = -(X * B * E) := fun X => by
    rw [mul_assoc, h2, mul_neg, ← mul_assoc]
  have h3' : ∀ X : R, X * F * A = -(X * A * F) := fun X => by
    rw [mul_assoc, h3, mul_neg, ← mul_assoc]
  have h4' : ∀ X : R, X * F * E = -(X * E * F) := fun X => by
    rw [mul_assoc, h4, mul_neg, ← mul_assoc]
  have h1' : ∀ X : R, B * A * X = -(A * B * X) := fun X => by rw [h1, neg_mul]
  simp only [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, h2', h3', h4', h1, neg_mul,
    mul_neg, neg_neg]
  noncomm_ring

/-! ## Tilting のデータ -/

/-- Tilting 構成のデータ。`θi k` が `z_k` の主方向、`t k = true` のとき `ηi k` が傾ける補助方向。 -/
structure TiltData (n r : ℕ) where
  θi : Fin r → Fin n
  ηi : Fin r → Fin n
  t : Fin r → Bool
  θinj : Function.Injective θi
  ηinj : ∀ j k, t j → t k → ηi j = ηi k → j = k
  disj : ∀ k j, t j → θi k ≠ ηi j
  cover : ∀ j k, j ≠ k → t j ∨ t k

namespace TiltData

variable {r : ℕ} (D : TiltData n r)

/-- 補助方向 `E_k`（`t k` のとき `η_k`, そうでなければ `0`）。 -/
noncomputable def E (k : Fin r) : Grassmann n := if D.t k then ι' (D.ηi k) else 0

/-- 生成元 `z_k = θ_k (1 + E_k)`。 -/
noncomputable def z (k : Fin r) : Grassmann n := ι' (D.θi k) * (1 + D.E k)

/-- 先頭項 `z'_k = θ_k η_k`（`t k` のとき）, `θ_k`（そうでないとき）。 -/
noncomputable def z' (k : Fin r) : Grassmann n := ι' (D.θi k) * (if D.t k then ι' (D.ηi k) else 1)

/-- 語 `z_{l_1} ⋯ z_{l_s}`。 -/
noncomputable def W (l : List (Fin r)) : Grassmann n := (l.map D.z).prod

noncomputable def W' (l : List (Fin r)) : Grassmann n := (l.map D.z').prod

/-- 添字集合 `S` に対応する単項式の添字 `T(S) = θ(S) ∪ η(S ∩ {t})`。 -/
def Tset (S : Finset (Fin r)) : Finset (Fin n) :=
  S.image D.θi ∪ (S.filter (fun k => D.t k = true)).image D.ηi

theorem mem_Tset (S : Finset (Fin r)) (x : Fin n) :
    x ∈ D.Tset S ↔ (∃ k ∈ S, D.θi k = x) ∨ (∃ k ∈ S, D.t k = true ∧ D.ηi k = x) := by
  simp [Tset, and_assoc]

theorem θ_mem_Tset {S : Finset (Fin r)} {k : Fin r} (hk : k ∈ S) : D.θi k ∈ D.Tset S :=
  (D.mem_Tset S _).2 (Or.inl ⟨k, hk, rfl⟩)

theorem η_mem_Tset {S : Finset (Fin r)} {k : Fin r} (hk : k ∈ S) (ht : D.t k) :
    D.ηi k ∈ D.Tset S :=
  (D.mem_Tset S _).2 (Or.inr ⟨k, hk, ht, rfl⟩)

theorem W_cons (a : Fin r) (l : List (Fin r)) : D.W (a :: l) = D.z a * D.W l := by
  simp [W]

theorem W_append (l m : List (Fin r)) : D.W (l ++ m) = D.W l * D.W m := by
  simp [W]

theorem W'_append (l m : List (Fin r)) : D.W' (l ++ m) = D.W' l * D.W' m := by
  simp [W']

/-! ### `σ` の作用 -/

theorem σk_E {j : Fin n} {k : Fin r} (h : D.t k → D.ηi k ≠ j) : σk j (D.E k) = D.E k := by
  unfold E; split_ifs with ht
  · rw [σk_ι', if_neg (h ht)]
  · simp

theorem σk_z {j : Fin n} {k : Fin r} (h1 : D.θi k ≠ j) (h2 : D.t k → D.ηi k ≠ j) :
    σk j (D.z k) = D.z k := by
  simp only [z, map_mul, map_add, map_one, σk_ι', if_neg h1, D.σk_E h2]

theorem σk_z' {j : Fin n} {k : Fin r} (h1 : D.θi k ≠ j) (h2 : D.t k → D.ηi k ≠ j) :
    σk j (D.z' k) = D.z' k := by
  unfold z'; split_ifs with ht
  · simp only [map_mul, σk_ι', if_neg h1, if_neg (h2 ht)]
  · simp only [map_mul, map_one, σk_ι', if_neg h1]

theorem σk_z_θ (k : Fin r) : σk (D.θi k) (D.z k) = 0 := by
  simp [z, σk_ι']

theorem σk_z_η {k : Fin r} (ht : D.t k) : σk (D.ηi k) (D.z k) = ι' (D.θi k) := by
  simp only [z, E, if_pos ht, map_mul, map_add, map_one, σk_ι', if_neg (D.disj k k ht),
    if_true, add_zero, mul_one]

/-- `η_u` を消しても、`u` 以外の `z_k` は変わらない。 -/
theorem σk_η_z {u k : Fin r} (hu : D.t u) (hk : k ≠ u) : σk (D.ηi u) (D.z k) = D.z k :=
  D.σk_z (D.disj k u hu) (fun htk h => hk (D.ηinj k u htk hu h))

theorem σk_η_z' {u k : Fin r} (hu : D.t u) (hk : k ≠ u) : σk (D.ηi u) (D.z' k) = D.z' k :=
  D.σk_z' (D.disj k u hu) (fun htk h => hk (D.ηinj k u htk hu h))

theorem σk_θ_z {i k : Fin r} (hk : k ≠ i) : σk (D.θi i) (D.z k) = D.z k :=
  D.σk_z (fun h => hk (D.θinj h)) (fun htk h => D.disj i k htk h.symm)

theorem σk_W {j : Fin n} {l : List (Fin r)} (h : ∀ k ∈ l, σk j (D.z k) = D.z k) :
    σk j (D.W l) = D.W l := by
  unfold W
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left h

theorem σk_W' {j : Fin n} {l : List (Fin r)} (h : ∀ k ∈ l, σk j (D.z' k) = D.z' k) :
    σk j (D.W' l) = D.W' l := by
  unfold W'
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left h

/-! ### 添字が重複する語は `0` -/

theorem z_mul_mul_z (a : Fin r) (X : Grassmann n) : D.z a * X * D.z a = 0 := by
  have : D.z a * X * D.z a = ι' (D.θi a) * ((1 + D.E a) * X) * ι' (D.θi a) * (1 + D.E a) := by
    simp only [z, mul_assoc]
  rw [this, ι'_mul_mul_ι', zero_mul]

theorem W_eq_zero_of_not_nodup {l : List (Fin r)} (h : ¬ l.Nodup) : D.W l = 0 := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [W_cons]
    by_cases ha : a ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      rw [W_append, W_cons, ← mul_assoc, ← mul_assoc, D.z_mul_mul_z, zero_mul]
    · rw [ih (fun hl => h ⟨ha, hl⟩), mul_zero]

/-! ### 語の係数は添字の並べ方によらない -/

theorem E_anticomm_ι' (k : Fin r) (b : Fin n) : D.E k * ι' b = -(ι' b * D.E k) := by
  unfold E; split_ifs
  · exact ι'_anticomm _ _
  · simp

theorem E_anticomm_E (j k : Fin r) : D.E j * D.E k = -(D.E k * D.E j) := by
  unfold E; split_ifs
  · exact ι'_anticomm _ _
  all_goals simp

theorem z_swap (x y : Fin r) :
    D.z y * D.z x - D.z x * D.z y = 2 * (ι' (D.θi y) * ι' (D.θi x)) := by
  unfold z
  exact swap_identity _ _ _ _ (ι'_anticomm _ _) (D.E_anticomm_ι' _ _) (D.E_anticomm_ι' _ _)
    (D.E_anticomm_E _ _)

/-- 隣接互換で係数が変わらないこと（`x ≠ y` で、`t` の立つ方の `η` が `T` に入る場合）。 -/
theorem coeff_swap (T : Finset (Fin n)) (p l : List (Fin r)) (x y : Fin r)
    (hnd : (p ++ y :: x :: l).Nodup) (hT : ∀ u ∈ [x, y], D.t u → D.ηi u ∈ T) :
    coeff T (D.W (p ++ y :: x :: l)) = coeff T (D.W (p ++ x :: y :: l)) := by
  rw [← sub_eq_zero, ← map_sub]
  have hxy : x ≠ y := by
    intro h; subst h; simp [List.nodup_append, List.nodup_cons] at hnd
  have hdiff : D.W (p ++ y :: x :: l) - D.W (p ++ x :: y :: l) =
      D.W p * (2 * (ι' (D.θi y) * ι' (D.θi x))) * D.W l := by
    rw [← D.z_swap]
    simp only [W_append, W_cons, mul_sub, sub_mul, mul_assoc]
  rw [hdiff]
  -- `t u` の立つ `u ∈ {x, y}` を取る
  obtain ⟨u, hu, htu⟩ : ∃ u, (u = x ∨ u = y) ∧ D.t u := by
    rcases D.cover x y hxy with h | h
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr rfl, h⟩
  have huT : D.ηi u ∈ T := hT u (by rcases hu with rfl | rfl <;> simp) htu
  apply coeff_eq_zero_of_fixed huT
  have hnot : ∀ k ∈ p ++ l, k ≠ u := by
    intro k hk hku
    subst hku
    rw [List.nodup_append] at hnd
    obtain ⟨_, hnd2, hnd3⟩ := hnd
    rw [List.mem_append] at hk
    rcases hk with hk | hk
    · rcases hu with rfl | rfl
      · exact hnd3 _ hk _ (by simp) rfl
      · exact hnd3 _ hk _ (by simp) rfl
    · rw [List.nodup_cons, List.nodup_cons] at hnd2
      rcases hu with rfl | rfl
      · exact hnd2.2.1 hk
      · exact hnd2.1 (by simp [hk])
  have hθ : ∀ k, σk (D.ηi u) (ι' (D.θi k)) = ι' (D.θi k) := fun k => by
    rw [σk_ι', if_neg (D.disj k u htu)]
  rw [map_mul, map_mul, map_mul, map_mul, hθ, hθ, map_ofNat,
    D.σk_W (fun k hk => D.σk_η_z htu (hnot k (List.mem_append_left _ hk))),
    D.σk_W (fun k hk => D.σk_η_z htu (hnot k (List.mem_append_right _ hk)))]

theorem coeff_perm (T : Finset (Fin n)) {l1 l2 : List (Fin r)} (h : l1.Perm l2) :
    ∀ p : List (Fin r), (p ++ l1).Nodup → (∀ u ∈ l1, D.t u → D.ηi u ∈ T) →
      coeff T (D.W (p ++ l1)) = coeff T (D.W (p ++ l2)) := by
  induction h with
  | nil => intro p _ _; rfl
  | @cons x l₁ l₂ _ ih =>
    intro p hnd hT
    rw [List.append_cons p x l₁, List.append_cons p x l₂]
    exact ih (p ++ [x]) (by rwa [← List.append_cons]) (fun u hu => hT u (List.mem_cons_of_mem _ hu))
  | swap x y l =>
    intro p hnd hT
    exact D.coeff_swap T p l x y hnd (fun u hu => hT u (by simp at hu ⊢; tauto))
  | trans h12 _ ih1 ih2 =>
    intro p hnd hT
    rw [ih1 p hnd hT]
    exact ih2 p (((h12.append_left p).nodup_iff).1 hnd) (fun u hu => hT u (h12.mem_iff.2 hu))

/-- 符号 `ε_S`（ここでは `S` の標準的な並べ方での係数として定義する）。 -/
noncomputable def c (S : Finset (Fin r)) : ℝ := coeff (D.Tset S) (D.W S.toList)

theorem coeff_W_self {l : List (Fin r)} (hl : l.Nodup) :
    coeff (D.Tset l.toFinset) (D.W l) = D.c l.toFinset := by
  have hperm : l.Perm l.toFinset.toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq hl (Finset.nodup_toList _)
    simp
  have := D.coeff_perm (D.Tset l.toFinset) hperm [] (by simpa using hl)
    (fun u hu ht => D.η_mem_Tset (List.mem_toFinset.2 hu) ht)
  rw [c]; simpa using this

/-- 他のセクターの係数は `0`。 -/
theorem coeff_W_other (l : List (Fin r)) {S : Finset (Fin r)} (hS : S ≠ l.toFinset) :
    coeff (D.Tset S) (D.W l) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ l) ∨ (i ∈ l ∧ i ∉ S) := by
    by_contra hcon
    push Not at hcon
    apply hS
    ext i
    rw [List.mem_toFinset]
    exact ⟨(hcon i).1, (hcon i).2⟩
  rcases hi with ⟨hiS, hil⟩ | ⟨hil, hiS⟩
  · apply coeff_eq_zero_of_fixed (D.θ_mem_Tset hiS)
    exact D.σk_W (fun k hk => D.σk_θ_z (fun h => hil (h ▸ hk)))
  · have hnot : D.θi i ∉ D.Tset S := by
      rw [mem_Tset]
      rintro (⟨k, hk, hki⟩ | ⟨k, hk, htk, hki⟩)
      · exact hiS (D.θinj hki ▸ hk)
      · exact D.disj i k htk hki.symm
    rw [coeff_eq_of_not_mem hnot, W, map_list_prod, List.map_map]
    rw [List.prod_eq_zero, map_zero]
    simp only [List.mem_map, Function.comp_apply]
    exact ⟨i, hil, D.σk_z_θ i⟩

/-! ### `ε_S ≠ 0` -/

/-- `z_k` を先頭項 `z'_k` に置き換えても係数は変わらない。 -/
theorem coeff_reduce (T : Finset (Fin n)) (q : List (Fin r)) :
    ∀ p : List (Fin r), (p ++ q).Nodup → (∀ u ∈ q, D.t u → D.ηi u ∈ T) →
      coeff T (D.W' p * D.W q) = coeff T (D.W' p * D.W' q) := by
  induction q with
  | nil => intro p _ _; simp [W, W']
  | cons a q ih =>
    intro p hnd hT
    have hstep : coeff T (D.W' p * D.z a * D.W q) = coeff T (D.W' p * D.z' a * D.W q) := by
      by_cases hta : D.t a
      · have hnot : ∀ k ∈ p ++ q, k ≠ a := by
          intro k hk hka; subst hka
          rw [List.nodup_append] at hnd
          rcases List.mem_append.1 hk with hk | hk
          · exact hnd.2.2 _ hk _ (by simp) rfl
          · exact (List.nodup_cons.1 hnd.2.1).1 hk
        have hfix : σk (D.ηi a) (D.W' p * D.z a * D.W q) =
            D.W' p * ι' (D.θi a) * D.W q := by
          rw [map_mul, map_mul, D.σk_z_η hta,
            D.σk_W' (fun k hk => D.σk_η_z' hta (hnot k (List.mem_append_left _ hk))),
            D.σk_W (fun k hk => D.σk_η_z hta (hnot k (List.mem_append_right _ hk)))]
        have hzero : coeff T (D.W' p * ι' (D.θi a) * D.W q) = 0 := by
          rw [← hfix, coeff_σk, if_pos (hT a (by simp) hta)]
        have hsplit : D.W' p * D.z a * D.W q =
            D.W' p * D.z' a * D.W q + D.W' p * ι' (D.θi a) * D.W q := by
          simp only [z, z', E, if_pos hta]
          noncomm_ring
        rw [hsplit, map_add, hzero, add_zero]
      · have : D.z a = D.z' a := by simp [z, z', E, hta]
        rw [this]
    have h1 : D.W' p * D.W (a :: q) = D.W' p * D.z a * D.W q := by
      rw [W_cons, mul_assoc]
    have h2 : D.W' p * D.z' a * D.W q = D.W' (p ++ [a]) * D.W q := by
      simp [W']
    have h3 : D.W' (p ++ [a]) * D.W' q = D.W' p * D.W' (a :: q) := by
      simp [W', mul_assoc]
    rw [h1, hstep, h2, ih (p ++ [a]) (by rwa [List.append_assoc]) (fun u hu => hT u
      (List.mem_cons_of_mem _ hu)), h3]

/-- 先頭項の添字の列。 -/
def g (k : Fin r) : List (Fin n) := if D.t k then [D.θi k, D.ηi k] else [D.θi k]

theorem mem_g (k : Fin r) (x : Fin n) : x ∈ D.g k ↔ x = D.θi k ∨ (D.t k ∧ x = D.ηi k) := by
  unfold g; split_ifs with h <;> simp [h]

theorem z'_eq (k : Fin r) : D.z' k = ((D.g k).map ι').prod := by
  unfold z' g; split_ifs <;> simp

theorem W'_eq (L : List (Fin r)) : D.W' L = ((L.flatMap D.g).map ι').prod := by
  induction L with
  | nil => simp [W']
  | cons a L ih =>
    simp only [W', List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
      List.prod_append] at ih ⊢
    rw [ih, z'_eq]

theorem nodup_flatMap_g {L : List (Fin r)} (hL : L.Nodup) : (L.flatMap D.g).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hL.2, ?_⟩
    · unfold g; split_ifs with h
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_false_eq_true]
        exact D.disj a a h
      · simp
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_flatMap] at hy
      obtain ⟨k, hk, hxk⟩ := hy
      have hka : k ≠ a := fun h => hL.1 (h ▸ hk)
      rw [mem_g] at hx hxk
      rcases hx with rfl | ⟨hta, rfl⟩ <;> rcases hxk with h | ⟨htk, h⟩
      · exact hka (D.θinj h.symm)
      · exact D.disj a k htk h
      · exact D.disj k a hta h.symm
      · exact hka (D.ηinj k a htk hta h.symm)

theorem toFinset_flatMap_g (L : List (Fin r)) : (L.flatMap D.g).toFinset = D.Tset L.toFinset := by
  ext x
  rw [List.mem_toFinset, List.mem_flatMap, mem_Tset]
  simp only [mem_g, List.mem_toFinset]
  constructor
  · rintro ⟨k, hk, rfl | ⟨ht, rfl⟩⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k, hk, ht, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, ht, rfl⟩)
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr ⟨ht, rfl⟩⟩

theorem c_ne_zero (S : Finset (Fin r)) : D.c S ≠ 0 := by
  have hred := D.coeff_reduce (D.Tset S) S.toList [] (by simpa using Finset.nodup_toList S)
    (fun u hu ht => D.η_mem_Tset (Finset.mem_toList.1 hu) ht)
  simp only [W', List.map_nil, List.prod_nil, one_mul] at hred
  unfold c
  rw [hred, ← W', W'_eq]
  have h := coeff_prod_ne_zero (D.nodup_flatMap_g (Finset.nodup_toList S))
  rwa [toFinset_flatMap_g, Finset.toList_toFinset] at h

/-! ### 汎関数と錐 -/

/-- 線形汎関数 `f = Σ_S ε_S · [θ_{T(S)} の係数]`。 -/
noncomputable def f : Grassmann n →ₗ[ℝ] ℝ := ∑ S : Finset (Fin r), D.c S • coeff (D.Tset S)

/-- 相異なる添字の語 `w` について `f(w) = ε_S^2`。 -/
theorem f_W {l : List (Fin r)} (hl : l.Nodup) : D.f (D.W l) = D.c l.toFinset ^ 2 := by
  simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l.toFinset]
  · rw [D.coeff_W_self hl, sq]
  · intro S _ hS; rw [D.coeff_W_other l hS, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 相異なる添字の語全体（空の語 `1` を含む）。 -/
def G : Set (Grassmann n) := {x | ∃ l : List (Fin r), l.Nodup ∧ x = D.W l}

theorem G_mul : ∀ g ∈ D.G, ∀ h ∈ D.G, g * h ∈ D.G ∨ g * h = 0 := by
  rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
  rw [← W_append]
  by_cases h : (l ++ m).Nodup
  · exact Or.inl ⟨_, h, rfl⟩
  · exact Or.inr (D.W_eq_zero_of_not_nodup h)

theorem f_pos : ∀ g ∈ D.G, 0 < D.f g := by
  rintro _ ⟨l, hl, rfl⟩
  rw [D.f_W hl]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (D.c_ne_zero _)))

/-- Tilting 構成の ℝ-cone（`G` が生成する凸錐）。 -/
noncomputable def cone : RCone (Grassmann n) := coneOf D.G D.G_mul D.f D.f_pos

theorem z_mem_cone (k : Fin r) : D.z k ∈ D.cone :=
  subset_coneOf _ _ _ _ ⟨[k], List.nodup_singleton k, by simp [W]⟩

theorem one_mem_cone : (1 : Grassmann n) ∈ D.cone :=
  subset_coneOf _ _ _ _ ⟨[], List.nodup_nil, by simp [W]⟩

theorem z_sub_ι (k : Fin r) :
    D.z k - ι ℝ (Pi.single (D.θi k) 1 : Fin n → ℝ) ∈ filt (Fin n → ℝ) 2 := by
  have : D.z k - ι ℝ (Pi.single (D.θi k) 1 : Fin n → ℝ) = ι' (D.θi k) * D.E k := by
    simp [z, mul_add]
  rw [this]
  unfold E; split_ifs
  · have := filt_mul (mem_filt le_rfl (ι_mem_one (Pi.single (D.θi k) (1:ℝ) : Fin n → ℝ)))
      (mem_filt le_rfl (ι_mem_one (Pi.single (D.ηi k) (1:ℝ) : Fin n → ℝ)))
    simpa using this
  · rw [mul_zero]; exact Submodule.zero_mem _

theorem linIndep : LinearIndependent ℝ (fun k => (Pi.single (D.θi k) 1 : Fin n → ℝ)) := by
  have := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp D.θi D.θinj
  convert this using 1
  funext k
  simp

theorem prod_z_ne_zero : (List.ofFn D.z).prod ≠ 0 :=
  prod_ne_zero_of_linearIndependent D.linIndep D.z D.z_sub_ι

theorem z_mem_maxIdeal (k : Fin r) : D.z k ∈ maxIdeal n :=
  mem_maxIdeal_of_filt n (D.z_sub_ι k)

end TiltData

/-- 標準的なデータ: `θ_k = e_k`（`0 ≤ k < r`）, `η_k = e_{r+k-1}`（`1 ≤ k < r`）。
`z_0 = θ_0`, `z_k = θ_k (1 + η_k)` で、論文の `z_1 = θ_1`, `z_k = θ_k(1+η_{k-1})` と同じもの
（添字を 0 始まりにしただけ）。必要な生成元は `2r - 1` 個。 -/
def tiltStd (n r : ℕ) (h : 2 * r ≤ n + 1) : TiltData n r where
  θi k := ⟨k.val, by have := k.isLt; omega⟩
  ηi k := ⟨r + k.val - 1, by have := k.isLt; omega⟩
  t k := decide (k.val ≠ 0)
  θinj a b hab := Fin.ext (by simpa using congrArg Fin.val hab)
  ηinj j k hj hk hjk := by
    simp only [decide_eq_true_eq] at hj hk
    have := congrArg Fin.val hjk
    simp only at this
    exact Fin.ext (by omega)
  disj k j hj hkj := by
    simp only [decide_eq_true_eq] at hj
    have := congrArg Fin.val hkj
    simp only at this
    have := k.isLt
    omega
  cover j k hjk := by
    simp only [decide_eq_true_eq]
    by_contra hc
    push Not at hc
    exact hjk (Fin.ext (by omega))

/-- **論文 Theorem 5.6（tilting 構成）**: `2r - 1 ≤ n` なら、`Λ_n` に `1` を含む ℝ-cone `P` と
`z_1, …, z_r ∈ P ∩ 𝔪` で、線形部分が一次独立かつ `z_1 ⋯ z_r ≠ 0` となるものがある。 -/
theorem tilting_construction (n r : ℕ) (h : 2 * r ≤ n + 1) :
    ∃ (P : RCone (Grassmann n)) (z : Fin r → Grassmann n) (ℓ : Fin r → (Fin n → ℝ)),
      (1 : Grassmann n) ∈ P ∧ (∀ k, z k ∈ P) ∧ (∀ k, z k ∈ maxIdeal n) ∧
      LinearIndependent ℝ ℓ ∧ (∀ k, z k - ι ℝ (ℓ k) ∈ filt (Fin n → ℝ) 2) ∧
      (List.ofFn z).prod ≠ 0 := by
  let D := tiltStd n r h
  exact ⟨D.cone, D.z, _, D.one_mem_cone, D.z_mem_cone, D.z_mem_maxIdeal, D.linIndep, D.z_sub_ι,
    D.prod_z_ne_zero⟩

/-- **論文 Corollary 5.7（前半）**: `ρ(n) = ⌈n/2⌉`。
(i) どんな正錐でも、`P` の元で線形部分が一次独立なものは高々 `⌈n/2⌉` 個（Corollary 5.2）。
(ii) `1` を含む ℝ-cone で、ちょうど `⌈n/2⌉` 個とれるものがある。 -/
theorem rho_eq (n : ℕ) :
    (∀ (P : PositiveCone (Grassmann n)) (r : ℕ) (ℓ : Fin r → (Fin n → ℝ))
        (z : Fin r → Grassmann n), LinearIndependent ℝ ℓ → (∀ i, z i ∈ P) →
        (∀ i, z i - ι ℝ (ℓ i) ∈ filt (Fin n → ℝ) 2) → r ≤ (n + 1) / 2) ∧
    (∃ (P : RCone (Grassmann n)) (z : Fin ((n + 1) / 2) → Grassmann n)
        (ℓ : Fin ((n + 1) / 2) → (Fin n → ℝ)),
        (1 : Grassmann n) ∈ P ∧ (∀ i, z i ∈ P) ∧ LinearIndependent ℝ ℓ ∧
        (∀ i, z i - ι ℝ (ℓ i) ∈ filt (Fin n → ℝ) 2)) := by
  refine ⟨fun P r ℓ z hℓ hP hz => rank_upper n P hℓ z hP hz, ?_⟩
  obtain ⟨P, z, ℓ, h1, hP, -, hℓ, hz, -⟩ := tilting_construction n ((n + 1) / 2) (by omega)
  exact ⟨P, z, ℓ, h1, hP, hℓ, hz⟩

/-- **論文 Corollary 5.7（後半）, Theorem B(ii)**: `max_P min{k : (P ∩ 𝔪)^k = 0} = ⌈n/2⌉ + 1`。
(i) どんな正錐でも、`P ∩ 𝔪` の `⌈n/2⌉ + 1` 個の元の積は `0`（Theorem 5.1）。
(ii) `1` を含む ℝ-cone で、`P ∩ 𝔪` の `⌈n/2⌉` 個の元の積が `0` でないものがある。 -/
theorem nil_index_max (n : ℕ) :
    (∀ (P : PositiveCone (Grassmann n)) (x : Fin ((n + 1) / 2 + 1) → Grassmann n),
        (∀ i, x i ∈ P) → (∀ i, x i ∈ maxIdeal n) → (List.ofFn x).prod = 0) ∧
    (∃ P : RCone (Grassmann n), (1 : Grassmann n) ∈ P ∧
        ∃ x : Fin ((n + 1) / 2) → Grassmann n,
          (∀ i, x i ∈ P) ∧ (∀ i, x i ∈ maxIdeal n) ∧ (List.ofFn x).prod ≠ 0) := by
  refine ⟨fun P x hP hm => ?_, ?_⟩
  · have := grassmann_upper n P x hP hm 1
    simp only [word, Equiv.Perm.coe_one, id] at this
    exact this
  · obtain ⟨P, z, -, h1, hP, hm, -, -, hne⟩ := tilting_construction n ((n + 1) / 2) (by omega)
    exact ⟨P, h1, z, hP, hm, hne⟩

end PositiveCones
