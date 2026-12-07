# 論文「Positive cones on Grassmann algebras」の Lean 4 形式化

Lean 4（v4.36.0）と Mathlib（v4.36.0）で、論文の主要な定理を形式化したプロジェクトです。
`lake build` は **エラーなし・`sorry` なし** で通ります（2026-12-07 確認）。
`AxiomsCheck.lean` を `lake env lean AxiomsCheck.lean` で実行すると、主要定理が Lean 標準の公理
（`propext`, `Classical.choice`, `Quot.sound`）だけに依存し、`sorryAx` を使っていないことを確認できます。

## ビルド方法

```bash
# elan（Lean のバージョン管理ツール）を入れておく
lake exe cache get   # Mathlib のビルド済みファイルを取得（数分）
lake build
```

## 各ファイルの内容

| ファイル | 論文の対応箇所 | 内容 |
|---|---|---|
| `Basic.lean` | §1 式(1), Lemma 2.1, 2.2 | 正錐 `PositiveCone`、ℝ-cone `RCone` の定義。sum-zero 補題、反可換な正の元の積は 0 |
| `NagataHigman.lean` | Theorem 3.1（定理 A） | 包除原理による分極公式と、正の Nagata–Higman 定理 |
| `Symmetrization.lean` | Proposition 3.3 | 超可換代数の対称化恒等式 |
| `Body.lean` | Theorem 4.1 | 局所代数で ℝ-cone の元の body は非負（body は単調） |
| `Decomposition.lean` | Theorem 4.2（定理 C の中心） | ℝ-cone と組 `(K, P₀)` の一対一対応 |
| `DualNumbers.lean` | Theorem 4.4 | 双対数 `ℝ[ε]` の ℝ-cone の完全な分類。全順序はちょうど 2 つ |
| `DivisionAlgebras.lean` | Lemma 6.1 | ℂ と ℍ の ℝ-cone はすべて `ℝ≥0·1` に含まれる |
| `Clifford.lean` | Theorem 6.2 の後半 | Clifford 代数で `±e_i, ±e_j` は同時に正になれない |
| `CliffordClassification.lean` | Theorem 6.2 の前半（定理 D） | `Cl_{p,q}` に非自明な ℝ-cone がある ⟺ `(p,q) ∉ {(0,1),(0,2)}`（分類定理を使わない別証明） |
| `Construction.lean` | Theorem 5.6 の抽象部分 | 積で閉じた生成系と正の線形汎関数があれば ℝ-cone ができる |
| `GrassmannNil.lean` | Lemma 2.3 の部品 | 超可換性、次数フィルトレーション、二項公式 |
| `Grassmann.lean` | Lemma 2.3, Theorem 5.1（定理 B(i)） | `x ∈ 𝔪 ⇒ x^{⌈n/2⌉+1} = 0` と、`P ∩ 𝔪` の `⌈n/2⌉+1` 個の積は 0 |
| `GrassmannRank.lean` | Lemma 2.3 後半, Cor 5.2, 5.3 | 指数が最良であること、rank の上界 `r ≤ ⌈n/2⌉`、全順序 ⟺ `n ≤ 1` |
| `GrassmannTwo.lean` | Corollary 5.4 | `n = 2` で `P ∩ 𝔪` として現れる集合の分類 |
| `NHRemarks.lean` | Remark 3.2 (2)(3) | 指数 `N` の最良性。非負有理数係数の多重線形恒等式の原理 |
| `BodyCone.lean` | Remark 4.3 | `{x : body(x) > 0} ∪ {0}` は常に ℝ-cone（`K = 𝔫`, `P₀ = {0}`） |
| `Example65.lean` | Example 5.5 | `Λ_3` の `z = θ_1 - θ_1θ_3`, `w = θ_2` の張る錐 |
| `Delta.lean` | Problem 7.2 の前置き | `δ(n) = max_P dim span(P ∩ 𝔪) ≤ 2^n - 1 - ⌊n/2⌋` |
| `Tilting.lean` | Theorem 5.6, Corollary 5.7（定理 B(ii)） | tilting 構成。`ρ(n) = ⌈n/2⌉` と `max_P min{k : (P∩𝔪)^k = 0} = ⌈n/2⌉+1` |
| `Hierarchy.lean` | Problem 7.2 への解答（`open_problems/solutions.md` 補題 1.3） | 階層的な汎関数 `g_k` があれば語の生成する凸錐は ℝ-cone（`hierCone`）。`δ(n)` の下界の抽象部分 |
| `WeightFilt.lean` | 同 定理 1 の準備 | 係数の展開、重み付きフィルトレーション `G_w`、生成元を消す準同型、係数の連続性 |
| `DeltaLower.lean` | 同 定理 1 の下界 | `δ(n) ≥ 2^n - n + (n mod 2)`（`n ≥ 2`）を実現する ℝ-cone の構成 |
| `Matching.lean` | 同 補題 1.2 の組合せ論 | 禁止辺が `k - 1` 本以下なら一意性つきの完全マッチングがある（貪欲法） |
| `DeltaUpperCore.lean` | 同 補題 1.2 | 積 `t_0 ⋯ t_{m-1} u_0 ⋯ u_{k-1}` の最高次の係数が `0` でない |
| `DeltaUpper.lean` | 同 定理 1 の上界 | ピボット選択・次元公式・`GL` 座標変換で `δ(n) ≤ 2^n - n + (n mod 2)`。下界と合わせて **`δ(n) = 2^n - n + (n mod 2)`**（`delta_eq`）、`δ(1) = 1`（`delta_one`） |
| `MaxK2.lean` | Problem 7.1 への解答（同 定理 4） | `n = 2` で、与えられた `P₀` と両立する `K` の中に最大のものがあり、`𝔪` か平面 `ℝv ⊕ ℝθ₁θ₂` |
| `K2Classification.lean` | Problem 7.1 への解答（同 定理 3 の一部） | `n = 2` の凸部分半群 `K` は平面型か、線形部分が平行でない 2 元をもちその上のファイバーが直線全体（Heisenberg 型のずれ） |
| `K2ClassificationB.lean` | Problem 7.1 への解答（同 定理 3） | **`n = 2` の `K` の完全な分類**（`classification_n2`）。境界の和は平行（支持汎関数）、内部のファイバーは直線全体、開型 (B) の必要十分条件 |
| `SuperLocalTools.lean` | 同 定理 2 の準備 | 生成元の拡大写像と係数、部分集合の生成元で書ける元の係数の分解、単調な添字の埋め込み |
| `SuperLocalRealize.lean` | 同 定理 2 の準備 | `x_i ↦ Σ θ_{2p}θ_{2p+1}` による実現と、単項式 `x^α θ_S` の線形独立性 |
| `SuperLocal.lean` | Problem 7.3 への解答（同 定理 2） | `A = ℝ[x]/(x_i^{k_i}) ⊗ Λ_n` の冪零指数 `N_A = Σ(k_i-1) + ⌈n/2⌉ + 1`、正の元の積の消滅、`N_A` を実現する ℝ-cone の構成 |
| `Functorial.lean` | Problem 7.4 への解答（同 定理 5） | 符号反転 `θ_j ↦ -θ_j`（特に `GL(V)`）で不変な正錐は `P ∩ 𝔪 = {0}` |

## 論文より一般化された点

* **定理 A**: 論文は「標数 0 の体上の代数、`L` は部分空間」を仮定しているが、
  形式化では「任意の環、`L` は加法で閉じた部分集合」で証明した。
  多項式の係数比較の代わりに、任意の環で成り立つ包除原理の公式
  `∑_{S ⊆ {1..N}} (-1)^{N-|S|} (∑_{i∈S} x_i)^N = ∑_{σ ∈ S_N} x_{σ(1)}⋯x_{σ(N)}` を使ったため。
* **Theorem 4.1**: 有限次元性は不要で、「body の核の元がすべて冪零」だけで成り立つ。
* **Lemma 6.1**: 稠密性や分離定理を使わない初等的な別証明（`z² = 2Re(z)z - |z|²` を使う）。

## 別証明を使った箇所

* **Proposition 3.3**: 置換の符号の平均ではなく、分極公式と二項公式の組合せで証明。
* **Theorem 5.6**: 論文は θ を左へ寄せて係数 `ε_S = ±1` を明示的に計算するが、形式化では
  (1) 隣り合う 2 つの因子の入れ替え `z_y z_x - z_x z_y = 2θ_yθ_x` が係数を変えないこと、
  (2) 生成元 `θ_j` を 0 に送る準同型 `σ_j` を使った係数の消去、の 2 つで
  「係数は語の並べ方によらず、`0` でない」ことだけを示した（値 `±1` は計算しない）。
  汎関数は `f = Σ_S ε_S·[θ_{T(S)} の係数]` で、`f(w) = ε_S² > 0` となる。
* **Theorem 6.2 前半**: 実 Clifford 代数の分類定理（Mathlib にない）の代わりに、`u² = 1` を満たす
  奇数次の元 `u`（`p ≥ 1` なら `e₁`、`p = 0, q ≥ 3` なら `e₁e₂e₃`）から冪等元 `(1+u)/2` を作り、
  `ℝ≥0·(1+u)/2` を非自明な ℝ-cone とした。

## まだ形式化していない部分

論文の定理・系、Remark 3.2・Remark 4.3・Example 5.5・`δ(n)` の上界と、Section 7 の Problem への解答
（`open_problems/solutions.md` の定理 1〜5、論文 Remark 7.5 で言及）は形式化済みです（2026-12-07）。
形式化していないのは次のものだけです。

* Remark 6.3（`ℚ≥0` 倍でしか閉じない錐なら ℂ に非自明な束順序がある）: 文献 [BaoZhang, He] の結果に依存するため。
* Remark 3.2 (2) の Kuzmin・Razmyslov の評価（文献の結果の紹介）、Remark 5.8（解釈）。
* Section 7 の Problem のうち、`open_problems/solutions.md` で解いていない部分（Problem 7.1 の `n ≥ 3` など）。
* `open_problems/solutions.md` 定理 1 の `n ≤ 7` の数値確認（計算機実験。`open_problems/check_delta.py`）。
