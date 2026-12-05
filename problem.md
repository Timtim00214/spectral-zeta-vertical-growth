# Problem 9 (CUHK-Shenzhen AI Math Problems)

题目页：https://rybindmitry.github.io/problems/9.html

## 原文

Let $\Delta_g$ be the Laplacian of a closed Riemannian manifold $(M^n,g)$. Its spectrum
can be arranged as a non-decreasing sequence,

$$
\lambda_0(\Delta_g)\le \lambda_1(\Delta_g)\le \lambda_2(\Delta_g)\le \cdots,
$$

where each eigenvalue is repeated according to multiplicity. Its zeta function is defined by

$$
\zeta(\Delta_g;s):=\sum \lambda_j(\Delta_g)^{-s},\qquad \operatorname{Re} s>\frac n2.
$$

It has a meromorphic extension to $\mathbb C$ with at worst simple poles on

$$
\Sigma=\left\{\frac n2-j;\ j=0,1,2,\ldots\right\}.
$$

**Question.** Given any $\delta\in(0,1)$, can we find $\kappa>0$ such that

$$
\left|\zeta\big(\Delta_g;\,n/2-\delta+iy\big)\right|=\operatorname{O}\left(|y|^\kappa\right)
\qquad \text{as } |y|\to\infty?
$$

Source: Prof. Raphael Ponge.

## 与本文证明的对应

- 题目只要求"存在某个 `κ`"，我们给出 `κ = 2δ`，因此更强的形如 `(1+|y|)^{2δ}` 的界也成立。
- 题目允许极点恰在 `n/2 − j`，而所取竖直线 `Re s = n/2 − δ`（`0 < δ < 1`）不经过任何 `n/2 − j`，故线上全纯。
- 题面把 `λ_0 = 0` 也列入谱序列，而 `ζ` 的求和按惯例只取正特征值；这一约定写在 `solution.txt` 与 `notes.txt` 中。
- `n = 0` 时正谱为空，结论平凡；非连通流形按有限个连通分支相加。

## 引用的两条文献

1. H. Lapointe, I. Polterovich, Y. Safarov, *Average growth of the spectral function on a
   Riemannian manifold*, arXiv:0803.4171v2, §7.1：(7.1.2)、(7.1.6)、Lemma 7.1.5、Corollary 7.2.1。
2. L. Li, A. Strohmaier, *The local counting function of operators of Dirac and Laplace type*,
   arXiv:1509.00198v1：(1.18)、(1.19)，以及 (1.21) 之后的留数讨论。
