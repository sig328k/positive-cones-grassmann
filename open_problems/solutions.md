# 論文 Section 7 の未解決問題への取り組み（2026-12-07）

対象: `paper/positive_cones_grassmann.tex` の Section 7（Open problems）の Problem 1〜4。
記号は論文に合わせる。$\Lambda_n$ は $n$ 個の生成元 $\theta_1,\dots,\theta_n$ をもつ実 Grassmann 代数、
$\mathfrak m=\bigoplus_{k\ge1}\Lambda^k$ は極大イデアル、$r=\lceil n/2\rceil$、$N(n)=r+1$。
「正錐」は論文の式 (1)（$P+P\subseteq P$, $PP\subseteq P$, $P\cap(-P)=\{0\}$）、
「$\mathbb R$-cone」はさらに $\mathbb R_{\ge0}P\subseteq P$ を満たすもの。

## 0. まとめ（結論だけ）

| 問題 | 結果 | 状態 |
|---|---|---|
| Problem 2（$\delta(n)$ の決定） | $\delta(1)=1$、$n\ge2$ で $\delta(n)=2^n-n$（$n$ 偶数）、$2^n-n+1$（$n$ 奇数）。論文の上界 $2^n-1-\lfloor n/2\rfloor$ は $n=2,3$ でだけ最良で、$n\ge4$ では最良でない | **完全に解決**（紙の上の証明＋$n\le7$ の数値確認＋**Lean で完全に検証済み**） |
| Problem 3（偶の冪零元をもつ超可換局所代数） | $A=\Lambda_n\otimes\mathbb R[x_1,\dots,x_m]/(x_1^{k_1},\dots,x_m^{k_m})$ で、極大イデアルの冪零指数は $N_A=K+\lceil n/2\rceil+1$（$K=\sum(k_i-1)$）。これは「線形部分が独立な正の元」の積で実現される | **論文の問いには肯定的に解決**（この族の代数について、Lean で検証済み） |
| Problem 1（$K$ の分類） | $n=2$ で完全に分類。与えられた $P_0$ に対する極大な $K$ は常に一意で、具体的に書ける | **$n=2$ は解決**、$n\ge3$ は未解決（定理 3・4 を Lean で検証済み） |
| Problem 4（関手性） | 座標の符号反転 $\theta_j\mapsto-\theta_j$（特に $GL(V)$）で不変な正錐は $P\cap\mathfrak m=\{0\}$。したがって関手的な順序は「body だけで決まる順序」に限られる | **一つの自然な定式化で解決**（Lean で検証済み） |

---

## 1. Problem 2: $\delta(n)=\max_P\dim\operatorname{span}(P\cap\mathfrak m)$

### 定理 1

$$
\delta(n)=\begin{cases}1 & (n=1)\\ 2^n-n & (n\ge2,\ n\text{ 偶数})\\ 2^n-n+1 & (n\ge3,\ n\text{ 奇数})\end{cases}
$$

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|
| $\delta(n)$ | 2 | 6 | 12 | 28 | 58 | 122 |
| 論文の上界 $2^n-1-\lfloor n/2\rfloor$ | 2 | 6 | 13 | 29 | 60 | 124 |

$\dim\mathfrak m=2^n-1$、$\dim\mathfrak m^2=2^n-1-n$ なので、$\delta(n)=\dim\mathfrak m^2+1$（偶数）または $\dim\mathfrak m^2+2$（奇数）と言い換えられる。
**最大値を実現する錐では、線形部分の次元 $d$ は 1 か 2 で十分**であり、$\rho(n)=\lceil n/2\rceil$ 個の独立な正の方向を同時に持たせることと、全体の次元を大きくすることは両立しない、というのが面白い点。

### 1.1 上界の証明

$T=\operatorname{span}(P\cap\mathfrak m)$ とおく。

**補題 1.1.** $T$ の任意の $N=N(n)$ 個の元の積は $0$。

*証明.* $T$ は $P\cap\mathfrak m$ の元で張られる。定理 B(i)（論文 Thm 5.1）により $P\cap\mathfrak m$ の $N$ 個の積はすべて $0$。積は各因子について線形なので、展開すれば $T$ の $N$ 個の積も $0$。∎

$U=T\cap\mathfrak m^2$、$d=\dim T/U$（＝線形部分の張る空間の次元）とおく。$\dim T=d+\dim U$ で、論文 Cor 5.2 より $d\le r$。

**補題 1.2（組合せ論的補題）.** $k\ge1$ とし、$E\subseteq\Lambda^2(\mathbb R^{2k})$ を部分空間で、余次元が $k-1$ 以下とする。このとき $\omega_1,\dots,\omega_k\in E$ で $\omega_1\wedge\cdots\wedge\omega_k\ne0$ となるものがある。

*証明.* 基底 $\theta_a\theta_b$（$a<b$、「辺 $\{a,b\}$」と呼ぶ）を使う。基底の延長（Steinitz の交換）により、$c=\operatorname{codim}E\le k-1$ 本の辺の集合 $B$（「ピボット」）を選んで $\Lambda^2=E\oplus\operatorname{span}\{\theta_b:b\in B\}$ とできる。するとピボットでない各辺 $e$ について
$$\hat\theta_e:=\theta_e+\sum_{b\in B}a_{eb}\theta_b\in E$$
となる係数 $a_{eb}$ がある。

次に、頂点集合 $\{1,\dots,2k\}$ の完全マッチング $M=\{e_1,\dots,e_k\}$ を、次の性質 (★) を満たすように選ぶ:

> (★) 空でないどんな $I\subseteq\{1,\dots,k\}$ についても、$B$ の辺だけで頂点集合 $\bigcup_{i\in I}e_i$ の完全マッチングを作ることはできない。

選び方（貪欲法）: 残っている頂点が $2k'$ 個、そこに残る $B$ の辺が $k'-1$ 本以下、という状態を保つ。$k'-1$ 本の辺が触れる頂点は $2k'-2$ 個以下なので、$B$ の辺が触れない頂点 $x$ がある。$B$ の辺が残っていればそれに触れている頂点 $y$ を、なければ任意の $y\ne x$ を取り、$\{x,y\}$ を $M$ に加えて $x,y$ を取り除く。$y$ に触れる辺が少なくとも 1 本消えるので不変条件が保たれる。$x$ は $B$ に触れないので $\{x,y\}\notin B$。
(★) の確認: $I$ の中で最初に選んだ辺を $e_j=\{x_j,y_j\}$ とすると、$I$ の辺の頂点はすべて第 $j$ 段階で残っていた頂点であり、そこでは $x_j$ に $B$ の辺が触れていない。よって $B$ で $x_j$ を覆えない。

$\omega_i=\hat\theta_{e_i}$ とおく。$\omega_1\wedge\cdots\wedge\omega_k$ を展開すると、各 $\omega_i$ から辺 $f_i\in\{e_i\}\cup B$ を一つずつ選んだ項の和になり、$\{f_i\}$ が完全マッチングのときだけ $\pm\theta_{1\cdots2k}$ が残る。$I=\{i:f_i\in B\}$ とすると、$\{f_i\}_{i\in I}$ は $B$ の辺による $\bigcup_{i\in I}e_i$ の完全マッチングなので、(★) から $I=\emptyset$。つまり生き残るのは $f_i=e_i$（全部）の項だけで、その係数は $\pm1$。よって積は $\pm\theta_{1\cdots2k}\ne0$。∎

**注（先行研究との関係）.** 補題 1.2 は既知の結果からより強い形で従う。$\Lambda^2(\mathbb R^{2k})$ の元を $2k\times2k$ の交代行列と同一視すると $\omega^k=k!\,\mathrm{Pf}(\omega)\,\theta_1\cdots\theta_{2k}$（$\mathrm{Pf}$ はパフィアン）であり、偶数次の元どうしは可換なので、分極により「$E$ の $k$ 個の積がすべて $0$」は「$E$ の元がすべて階数 $2k-2$ 以下の交代行列」と同値になる。階数 $2s$ 以下の $n\times n$ 交代行列からなる線形空間の最大次元は Meshulam [Me89] により（十分大きな体の上で）求められており、de Seguins Pazzis [SP] は任意の体の上で、その次元が $\max\bigl\{\binom{2s+1}{2},\ \binom{s}{2}+s(n-s)\bigr\}$ 以下であることを示した。$n=2k$、$s=k-1$（$k\ge2$）では最大値は $\binom{2k-1}{2}$、すなわち余次元は $2k-1$ となる。したがって「余次元が $2k-2$ 以下なら $\omega_1\wedge\cdots\wedge\omega_k\ne0$ となる元がある」が成り立ち、補題 1.2（余次元 $k-1$ 以下）はその特別な場合である。定理 1 の上界は補題 1.2 だけで足りるので、ここでは自己完結した初等的な証明（Lean で形式化したもの）を残した。


**定理 1 の上界.**

*$n=2r$ が偶数のとき.* 示すべきは $\dim T\le 2^n-n$。$d\le1$ なら $\dim T\le1+\dim\mathfrak m^2=2^n-n$。$d\ge2$ とする。$GL(V)$ の作用（$\Lambda_n$ の自己同型）で座標を取り替えて、$t_1,t_2\in T$ の線形部分が $\theta_1,\theta_2$ だとしてよい。$u_1,\dots,u_{r-1}\in U$ に対し、積 $t_1t_2u_1\cdots u_{r-1}$ は $N=r+1$ 個の積なので $0$（補題 1.1）。その最低次（$2+2(r-1)=n$ 次）の成分は
$$\theta_1\theta_2\,\bar u_1\cdots\bar u_{r-1}=\theta_1\theta_2\,\pi(\bar u_1)\cdots\pi(\bar u_{r-1})$$
である。ここで $\bar u$ は $u$ の 2 次成分、$\pi$ は $\theta_1,\theta_2$ を含む単項式を落とす射影 $\Lambda^2(V)\to\Lambda^2(\mathbb R^{2(r-1)})$（残りの添字 $3,\dots,n$）。$E=\pi(\bar U)$ とおくと、$E$ の $r-1$ 個の積はすべて $0$。補題 1.2（$k=r-1$）の対偶から $\operatorname{codim}E\ge r-1$。$U\to E$ の核は（$\mathfrak m^2\to\Lambda^2(\mathbb R^{2(r-1)})$ の核に含まれるので）
$\dim U\le\dim E+\dim\mathfrak m^2-\dim\Lambda^2(\mathbb R^{2(r-1)})$、すなわち $\operatorname{codim}_{\mathfrak m^2}U\ge r-1$。よって
$$\dim T=d+\dim U\le r+\dim\mathfrak m^2-(r-1)=2^n-n.$$

*$n=2r-1$ が奇数のとき.* 示すべきは $\dim T\le2^n-n+1$。$d\le2$ なら自明。$d\ge3$ なら $t_1t_2t_3u_1\cdots u_{r-2}$（$3+(r-2)=N$ 個、最低次は $3+2(r-2)=n$ 次）を使い、残りの $n-3=2(r-2)$ 個の添字で同じ議論をすると $\operatorname{codim}U\ge r-2$、よって $\dim T\le r+\dim\mathfrak m^2-(r-2)=2^n-n+1$。∎

### 1.2 下界（構成）の証明

**補題 1.3（階層的な汎関数による構成）.** 実代数 $A$ の集合 $B$ と線形汎関数 $g_1,g_2,\dots$ が次を満たすとする。
1. 長さ $N$ 以上の $B$ の語（$B$ の元の積）は $0$。
2. 長さ $k$（$1\le k<N$）の $0$ でない語 $w$ では $g_k(w)>0$。
3. 長さ $k$ より長い語 $w$ では $g_k(w)=0$。

このとき $B$ の語が生成する凸錐 $C$ は $\mathbb R$-cone で、$B\subseteq C$。

*証明.* 積・和・非負スカラー倍で閉じるのは明らか（語の積は語）。尖っていること: $c,-c\in C$ なら、$0=c+(-c)=\sum\lambda_ww$（$\lambda_w\ge0$、有限和）。長さ $1$ の語の部分に $g_1$ を当てると、長い語は消え（条件 3）、長さ 1 の語は正なので（条件 2）その係数はすべて $0$。次に $g_2$、…と繰り返し、長さ $N$ 以上は $0$（条件 1）。よって $c=0$。∎（**Lean で形式化済み**: `Hierarchy.lean` の `hierCone`）

**定理 1 の下界.** 部分空間
$$S=\begin{cases}\mathbb R\theta_1\oplus\mathfrak m^2 & (n\text{ 偶数})\\ \operatorname{span}(\theta_1,\theta_2)\oplus\mathfrak m^2 & (n\text{ 奇数})\end{cases}$$
を取る。$\dim S$ は定理 1 の値に等しい。$S^{(j)}$ を「$S$ の $j$ 個以上の元の積の張る空間」とする。

*(a) $S^{(j)}$ の次数.* $S$ の $j$ 個の積を展開すると、各因子から「線形部分」か「$\mathfrak m^2$ 部分」を選ぶ項の和になる。超可換性で線形部分を前に集めると、その積は $\Lambda^{\ell}(W)$（$W$ は $S$ の線形部分、$\dim W=1$ または $2$）に入るので、線形部分は高々 1 回（偶数）／2 回（奇数）しか使えない。よって
$$S^{(j)}\subseteq\mathfrak m^{2j-1}\ (n\text{ 偶数}),\qquad S^{(j)}\subseteq\mathfrak m^{2j-2}\ (n\text{ 奇数}).$$
特に $j=N=r+1$ で $S^{(N)}\subseteq\mathfrak m^{n+1}=0$。

*(b) 中心の元 $x_0$.* $n=2r$ なら $x_0=e=\sum_{j=1}^{r}\theta_{2j-1}\theta_{2j}$。$e^k=k!\sum(\text{$k$ 組の積})$ は $2k$ 次で $0$ でない（$k\le r$）が、$S^{(k+1)}\subseteq\mathfrak m^{2k+1}$ には $2k$ 次成分がない。
$n=2r-1$ なら $x_0=\theta_1+e'$、$e'$ は $\{2,\dots,n\}$ の完全マッチングの和。$x_0^k=e'^k+k\,\theta_1e'^{k-1}$ の $2k-1$ 次成分 $k\,\theta_1e'^{k-1}$ は $0$ でない（$k\le r$）が、$S^{(k+1)}\subseteq\mathfrak m^{2k}$ には $2k-1$ 次成分がない。
いずれも $g_k$ として「$x_0^k$ のその次数の単項式の一つの係数」を取れば、$g_k(S^{(k+1)})=0$、$g_k(x_0^k)=k!>0$。

*(c) 連続性.* $(b_1,\dots,b_k)\mapsto g_k(b_1\cdots b_k)$ は多重線形（連続）で、$(x_0,\dots,x_0)$ で正。よって $\varepsilon>0$ を小さく取れば、$S$ 内の $x_0$ の $\varepsilon$ 近傍 $\mathcal B$ の任意の $b_1,\dots,b_k$（$1\le k\le r$）で $g_k(b_1\cdots b_k)>0$。$B=\mathcal B$ とすれば補題 1.3 の条件 1〜3 が満たされる（条件 3 は $g_k(S^{(k+1)})=0$ から）。

得られる $\mathbb R$-cone $C$ は $S$ の開集合 $\mathcal B$ を含むので $\operatorname{span}C\supseteq S$。上界と合わせて $\operatorname{span}(C\cap\mathfrak m)=S$、$\dim=\delta(n)$。∎

*数値確認:* `open_problems/check_delta.py` で $n=2,\dots,7$ について $\dim S$、$S^{(N)}=0$、$x_0^k\notin S^{(k+1)}$ を確認した。

### 1.3 噛み砕いた説明

- 正錐 $P$ に入る「無限小」（$\mathfrak m$ の元）が張る空間の次元を最大にしたい。
- 論文の上界は「線形部分（$\theta_i$ の 1 次の項）は $\lceil n/2\rceil$ 方向まで、2 次以上は全部」という数え方だった。
- 実は「線形部分を $\lceil n/2\rceil$ 方向も使うと、2 次の部分をかなり捨てなければならない」ことがわかった（補題 1.2 のマッチングの議論）。損得を計算すると、**線形部分は 1 方向（$n$ 偶数）か 2 方向（$n$ 奇数）にとどめ、2 次以上を全部入れる**のが最適。
- 構成は「ある元 $x_0$ のまわりの小さな球」を正にしてしまう、というもの。積を取ると長さごとに異なる「主要項」が出るので、長さごとに別の汎関数 $g_k$ で正負を判定する（補題 1.3）。物理でいえば、オーダーごとに主要項の符号を見る摂動論的な判定に近い。

### 1.4 残る問い

- 論文の Problem 2 後半「極大な正錐を自己同型で分類せよ」は未解決。
- 最大値を実現する $S$ の形（$d=1,2$ 以外に、例えば $n=4$ で $d=2$ でも $12$ に届く）を全部決めることも未解決。

---

## 2. Problem 3: 偶の冪零元をもつ超可換局所代数

### 定理 2

$B=\mathbb R[x_1,\dots,x_m]/(x_1^{k_1},\dots,x_m^{k_m})$（$k_i\ge1$）、$A=B\otimes\Lambda_n$、$\mathfrak m_A$ を極大イデアル、$K=\sum_i(k_i-1)$ とする。
1. 任意の $y\in\mathfrak m_A$ で $y^{N_A}=0$、ただし $N_A=K+\lceil n/2\rceil+1$。
2. 任意の正錐 $P\subseteq A$ について、$P\cap\mathfrak m_A$ の $N_A$ 個の積は $0$。
3. 線形部分が線形独立な $m+\lceil n/2\rceil$ 個の元を含む $\mathbb R$-cone $P$（$1\in P$）で、$P\cap\mathfrak m_A$ の $N_A-1$ 個の積で $0$ でないものがあるものが存在する。

よって $\max_P\min\{k:(P\cap\mathfrak m_A)^k=0\}=N_A$ で、**冪零指数は線形部分が独立な正の元で実現される**（論文の問いへの肯定的な答え）。$m=0$ なら論文の定理 B（Cor 5.7）そのもの。

*証明.* (1) 単項式 $x^\alpha\theta_S$ に重み $2|\alpha|+|S|$ を与えると積で重みは足し算になり、$0$ でない単項式の重みは $2K+n$ 以下。$y=o+E$（$o$ 奇、$E$ 偶）と分けると、$E$ は重み $\ge2$、$o$ は重み $\ge1$、$E$ は中心的で $o^2=0$ なので $y^j=E^j+j\,oE^{j-1}$。重みを数えると $j\ge K+\lceil n/2\rceil+1$ で両項とも $0$。
(2) 定理 A（論文 Thm 3.1）を $L=\mathfrak m_A$ に適用。
(3) $r=\lceil n/2\rceil$、$z_1,\dots,z_r\in\Lambda_{2r-1}\subseteq\Lambda_n$ を論文 Thm 5.6 の tilting 元、$f$ をそこで作った汎関数（$f(w)=1$、$w$ は $0$ でない語）に $f(1)=1$ を加えたものとする。$G=\{x^\alpha w\ne0:\ w$ は $z$ の語または $1\}$ は積で閉じる（$x$ は中心的）。$F=\bigl(\sum_\alpha[x^\alpha\text{ の係数}]\bigr)\otimes f$ は $F(x^\alpha w)=1>0$。論文の構成定理（`coneOf`）から $G$ の生成する凸錐は $\mathbb R$-cone。$x_1,\dots,x_m,z_1,\dots,z_r$ は線形部分が独立で、積 $x_1^{k_1-1}\cdots x_m^{k_m-1}z_1\cdots z_r=x^{(k-1)}\otimes z_1\cdots z_r\ne0$ は $K+r=N_A-1$ 個の積。∎

### 噛み砕いた説明

ボソン的（可換）な無限小 $x$ を加えても、tilting 構成はそのまま使える。$x$ はすべてと可換なので、$x$ のべきは「何回掛けても符号の問題を起こさない」。だから正の元の積の長さは、可換部分で $K$、反可換部分で $\lceil n/2\rceil$ 稼げて、ちょうど上限に達する。

### 残る問い

- 一般の超可換局所代数（偶部分が上の形でないもの）での同様の主張。
- $A$ で「線形部分が独立な正の元」の最大個数が $m+\lceil n/2\rceil$ か（上界は未証明。可換部分と反可換部分が線形部分で混ざりうるため、論文 Cor 5.2 の議論がそのままは使えない）。

---

## 3. Problem 1: 単冪群の凸部分半群 $K$（$n=2$ の完全分類）

$n=2$ では $\mathfrak m=V\oplus\mathbb R\theta_{12}$（$V=\operatorname{span}(\theta_1,\theta_2)$）で、$x=(a,c)$ と書くと
$$(a,c)\circ(b,d)=(a+b,\ c+d+\omega(a,b)),\qquad \omega(a,b)=a_1b_2-a_2b_1 .$$
これは **Heisenberg 群**（の指数座標）である。$\pi:\mathfrak m\to V$ を線形部分への射影、$\Pi=\pi(K)$ とする。$\Pi$ は凸で $\Pi+\Pi\subseteq\Pi$（「凸加法半群」）。

### 定理 3（$n=2$ の分類）

空でない凸集合 $K\subseteq\mathfrak m$ が $K\circ K\subseteq K$ を満たすのは、次のどちらかのとき、かつそのときに限る。

**(A) 平面型**: 原点を通る直線 $\ell\subseteq V$ があって $K\subseteq\ell\oplus\mathbb R\theta_{12}$、かつ $K+K\subseteq K$。（この平面上で $\omega=0$ なので $\circ$ はただの和。）

**(B) 開型**: $\Pi$ が内部をもち、
- $K\supseteq\operatorname{int}\Pi\times\mathbb R\theta_{12}$（内部の上のファイバーは直線全体）、
- 境界点 $b\in\Pi\setminus\operatorname{int}\Pi$ の上のファイバーは空でない区間で、$\Pi$ の各辺 $F$ について $K\cap(F\times\mathbb R)$ は凸、
- $\Pi$ の支持直線 $\{\varphi=0\}$ が原点を通るとき、その上の部分 $K\cap((\Pi\cap\{\varphi=0\})\times\mathbb R)$ は和で閉じる。

*証明の要点.*
(i) $\Pi$ が直線に含まれる場合: $a,2a\in\Pi$ よりその直線は原点を通り、$\omega=0$ なので (A)。
(ii) $\Pi$ が内部をもつ場合、**内部のファイバーが直線全体**であること: 平行でない $u,v\in\Pi$ を取り（$\omega(u,v)>0$ とする）、$(u,c),(v,d)\in K$ とする。$p$ 乗を取って掛ける順序を変えると
$$(pu+pv,\ p(c+d)\pm p^2\omega(u,v))\in K .$$
内部の点 $a$ に対し、$a$ のまわりの三角形の頂点の上の $K$ の点の凸結合で、$a$ の近くの点の上に $|c|\le M$ の点が取れる。$t_p=p^{-3/2}$ として上の点との凸結合を取ると、$a$ の上に高さ $\approx\pm p^{1/2}\omega(u,v)\to\pm\infty$ の点が得られる。ファイバーは凸なので $\mathbb R$ 全体。
(iii) 境界どうしの和が境界に落ちる場合: $b,b'\in\Pi\setminus\operatorname{int}\Pi$、$b+b'\in\partial\Pi$ とし、$b+b'$ での支持汎関数 $\varphi$（$\Pi\subseteq\{\varphi\ge\varphi(b+b')\}$）を取ると、$b+y,\ b'+y\in\Pi$ から $\varphi(b)=\varphi(b')=\min_\Pi\varphi=:\mu$、さらに $\mu\ge2\mu$ と $2\mu\ge\mu$ から $\mu=0$。よって $b,b'$ は原点を通る同じ直線上にあり $\omega(b,b')=0$。これで (B) の第 3 条件が必要十分になる。
(iv) 逆: (B) の $K$ について、内部＋何か は内部（$a+\operatorname{int}\Pi$ は開集合）、境界＋境界は内部か、(iii) の状況。凸性は「異なる辺の点を結ぶ開線分は内部を通る」ことから各辺ごとの凸性に帰着。∎

**注（先行研究との関係）.** 定理 3 は、$K$ が原点を頂点とする閉凸錐の場合には既知である。Hilgert–Hofmann [HH85, p. 485] は、3 次元 Heisenberg 代数 $L$ の楔（閉凸錐）$W$ が Lie 半代数になる条件を中心 $[L,L]$ との関係で与えており（$L$ の 2 次元部分代数はすべて中心を含むことによる）、同じ記述は任意の冪零 Lie 代数で成り立つ（Hofmann–Lawson [HL81]）。中心を含む閉凸錐は凸性と和で閉じることから $W=\Pi\times\mathbb R\theta_{12}$ の形になり、これは開型 (B) で $K$ が原点を頂点とする閉錐の場合にちょうど一致する。定理 3 はこれを、錐とは限らず閉とも限らない一般の凸集合 $K$ へ（局所的でなく大域的に）拡張したものである。境界のファイバーが区間になりうること、(B) の第 3 条件、平面型 (A) は、この一般化で初めて現れる。また Abels–Vinberg [AV20] は単連結冪零 Lie 群の閉部分半群を調べており、その Lemma 4.3（Heisenberg 群 $H$ の部分半群 $S$ が $H/Z$ に全射で中心 $Z$ の開集合を含めば $S=H$）は、上の証明 (ii) と同じ「中心方向に広がる」現象を扱っている。定理 4 に対応する結果は見つかっていない。


### 定理 4（$n=2$ で、与えられた $P_0$ に対する極大な $K$）

$P_0\subseteq\ell\oplus\mathbb R\theta_{12}$（論文 Cor 5.4）とする。$P_0$ が**飽和している**とは、線形部分が $0$ でないすべての $z\in P_0$ について $z+\mathbb R\theta_{12}\subseteq P_0$ となること。両立条件（論文の式 (2)） を満たす $K$ のうち最大のものが常に存在し、
$$K_{\max}=\begin{cases}\mathfrak m & (P_0\subseteq\mathbb R\theta_{12}\ \text{または}\ P_0\ \text{が飽和})\\ \ell\oplus\mathbb R\theta_{12} & (\text{それ以外})\end{cases}$$

*証明.* $k=(k_1,\kappa)$、$z=(z_1,\zeta)$ について $(1+k)z=z+\omega(k_1,z_1)\theta_{12}$、$z(1+k)=z-\omega(k_1,z_1)\theta_{12}$。$K$ が $\ell$ の外の線形部分 $k_1$ を含めば、$pk\in K$ を使って $z\pm p\,\omega(k_1,z_1)\theta_{12}\in P_0$（$p=1,2,\dots$）、凸性から $z+\mathbb R\theta_{12}\subseteq P_0$、つまり $P_0$ は飽和。逆に飽和なら $K=\mathfrak m$ が条件を満たす。飽和でなければ $\pi(K)\subseteq\ell$ が必要で、平面 $\ell\oplus\mathbb R\theta_{12}$ 自身が条件を満たす最大のもの。∎

### 噛み砕いた説明

$n=2$ の単冪群は量子力学でおなじみの Heisenberg 群（$[x,p]$ が中心に値をとる群）と同じ形をしている。二つの「平行でない方向」に進むと、掛ける順序の違いで中心方向（$\theta_{12}$）に**面積に比例するずれ**が生じる。長く進むほどずれは 2 乗で大きくなるので、凸性と合わせると中心方向に上下無限に広がってしまう。だから $K$ は「平らな板（A）」か「中心方向に無限に伸びた柱（B）」のどちらかになる。

### 残る問い

$n\ge3$ では単冪群がより複雑な冪零群（3 段以上）になり、同様の「ずれ」の議論は使えるが、分類として書き切るには至っていない。

---

## 4. Problem 4: 関手性

### 定式化

$\Lambda_n$ の自己同型 $\tau_j$ を $\theta_j\mapsto-\theta_j$（他は固定）で定める。これは偶の（パリティを保つ）自己同型で、$GL(V)$ の対角行列 $\operatorname{diag}(1,\dots,-1,\dots,1)$ が誘導するもの。超多様体の関手的記述では $\Lambda_n$ の間の偶準同型すべてに関して自然であることが求められるので、特にこれらの $\tau_j$ で不変であることが必要。

### 定理 5

正錐 $P\subseteq\Lambda_n$（式 (1) のみ仮定）がすべての $\tau_j$ で保たれるなら、$P\cap\mathfrak m=\{0\}$。特に $GL(V)$ 不変な正錐、あるいは偶準同型に関して関手的な正錐の族 $(P_n)_n$ は、無限小の正の元を一つも持たない。

*証明.* 鍵は恒等式 $x+\tau_j(x)=2\sigma_j(x)$（$\sigma_j$ は $\theta_j\mapsto0$）。$x=a+\theta_jb$（$a,b$ は $\theta_j$ を含まない）と書けば $\tau_jx=a-\theta_jb$、$\sigma_jx=a$ だから。
「生成元の集合 $U$ の外の $\theta_j$ を含まない $P\cap\mathfrak m$ の元は $0$」を $U$ の大きさの帰納法で示す。$U=\emptyset$ なら $x$ は定数で body が $0$ なので $x=0$。$U\cup\{a\}$ のとき、$z=x+\tau_ax=2\sigma_ax\in P$ は $U$ の外の生成元を含まないので帰納法の仮定で $z=0$、つまり $\sigma_ax=0$。すると $\tau_ax=2\sigma_ax-x=-x\in P$ で、$P\cap(-P)=\{0\}$ から $x=0$。∎（**Lean で形式化済み**: `Functorial.lean`）

論文 Thm 4.2 と合わせると、そのような正錐は $P=\{0\}\cup\mathbb R_{>0}(1+K)$（$P_0=\{0\}$）の形に限られ、逆に $K=\mathfrak m$（$P=\{x:\mathrm b(x)>0\}\cup\{0\}$）や $K=\mathfrak m^j$、$K=\{0\}$ などは関手的である。

### 噛み砕いた説明

「正の無限小」を作るには、どの生成元をどちら向きに正とするか、という**座標の選び方**が必要だった（tilting 構成も特定の $\theta$ と $\eta$ を使う）。座標の向きを反転しても順序が変わらない、という自然な要請を課すと、正の無限小はすべて消えてしまう。超多様体論の言葉でいえば、「関数の正値性は body（実数部分）にしか宿らない」。論文の標語 *the order lives on the $c$-number part* の、最も強い形といえる。

### 残る問い

関手的な $K_n$ の分類（$\mathfrak m^j$、$\mathfrak m^j\cap\Lambda_{\bar0}$ など多くの例がある）。tilting 構成と超幾何学の関係（論文の問いの前半）は、定理 5 により「tilting は本質的に座標依存」という否定的な形で答えたことになる。

---

## 5. 参考文献（このノートで追加したもの）

- [AV20] H. Abels, E. B. Vinberg, *Subsemigroups of nilpotent Lie groups*, J. Lie Theory **30** (2020), 171–178.
- [HH85] J. Hilgert, K. H. Hofmann, *Semigroups in Lie groups, semialgebras in Lie algebras*, Trans. Amer. Math. Soc. **288** (1985), 481–504.
- [HL81] K. H. Hofmann, J. D. Lawson, *The local theory of semigroups in nilpotent Lie groups*, Semigroup Forum **23** (1981), 343–357.
- [Me89] R. Meshulam, *On two extremal matrix problems*, Linear Algebra Appl. **114/115** (1989), 261–271.
- [SP] C. de Seguins Pazzis, *Affine spaces of symmetric or alternating matrices with bounded rank*, arXiv:1507.06213.

## 6. Lean 4 での検証

| ファイル | 内容 | 状態 |
|---|---|---|
| `lean/PositiveCones/Functorial.lean` | 定理 5（符号反転・$GL(V)$ 不変な正錐は $P\cap\mathfrak m=\{0\}$） | 検証済み |
| `lean/PositiveCones/Hierarchy.lean` | 補題 1.3（階層的な汎関数による $\mathbb R$-cone の構成） | 検証済み |
| `lean/PositiveCones/WeightFilt.lean`, `DeltaLower.lean` | 定理 1 の下界 $\delta(n)\ge2^n-n+(n\bmod2)$（重み付きフィルトレーション、$\varepsilon$ についての連続性を含む） | 検証済み |
| `lean/PositiveCones/Matching.lean`, `DeltaUpperCore.lean` | 補題 1.2（貪欲マッチングと最高次の係数が $0$ でないこと） | 検証済み |
| `lean/PositiveCones/DeltaUpper.lean` | 定理 1 の上界（ピボット選択・次元公式・$GL$ 座標変換）。下界と合わせた $\delta(n)=2^n-n+(n\bmod2)$（`delta_eq`）と $\delta(1)=1$（`delta_one`） | 検証済み |
| `lean/PositiveCones/MaxK2.lean` | 定理 4（$n=2$ で与えられた $P_0$ に対する極大な $K$） | 検証済み |
| `lean/PositiveCones/K2Classification.lean` | 定理 3 の部品: 平面型 (A) の特徴づけ、Heisenberg 型のずれ（線形部分が平行でない $x,y\in K$ なら $x\circ y+\mathbb R\theta_{12}\subseteq K$）、(A) か (B) かの二分法 | 検証済み |
| `lean/PositiveCones/K2ClassificationB.lean` | **定理 3 の完全な形**（`classification_n2`）。境界の補題（支持汎関数による (iii)）、内部のファイバーが直線全体であること (ii)、開型 (B) の必要十分条件 | 検証済み |
| `lean/PositiveCones/SuperLocalTools.lean`, `SuperLocalRealize.lean`, `SuperLocal.lean` | **定理 2**（$A=\mathbb R[x]/(x_i^{k_i})\otimes\Lambda_n$ の (1) 冪零指数、(2) 正の元の積の消滅、(3) $N_A$ を実現する $\mathbb R$-cone）。$A$ を $\Lambda_{2K+n}$ に単射に埋め込んで証明 | 検証済み |

すべて `sorry` なし。`lake build` はプロジェクト全体でエラーなし（6608 ジョブ）、`AxiomsCheck.lean` で新しい定理も標準の公理（`propext`, `Classical.choice`, `Quot.sound`）だけに依存することを確認した（2026-12-07）。

定理 1〜5 はすべて Lean で形式化した。定理 3 の (B) は、論文の「原点を通る支持直線の上の部分は和で閉じる」を「$\pi(x)+\pi(y)$ が $\Pi$ の内部にないとき $x+y\in K$」と言い換えて述べている（境界の補題によりこの二つは同じ条件）。境界のファイバーが区間であることと辺ごとの凸性は $K$ の凸性から自動的に従うので、条件から外した。形式化していないのは、定理 1 で述べた $n\le7$ の数値確認（計算機実験）だけである。
