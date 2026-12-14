# Resolution of Kourovka Notebook Problem 20.108(c) for $p = 2$: Large Multiple Holomorphs of Finite 2-Groups of Class Two

> **Status:** Solved for characteristic $p = 2$ (completing the open $p = 2$ case left by Caranti and Tsang, *J. Algebra* 617 (2023), 476–499).
> **Author:** Gaoli Liu (`heins001@qq.com`)
> **Release Date:** December 14, 2026
> **Paper (PDF):** [paper/kourovka_20_108c_arxiv.pdf](paper/kourovka_20_108c_arxiv.pdf) | **Project Page:** https://He1ns.github.io/kourovka-20-108c-p2-solution/
> **Verification:** Pure algebraic proofs + Exhaustive GAP 4 census (order $\le 32$) + Zero-`sorry` Lean 4 formalization (1,520 lines, Mathlib 4)

---

## Problem Statement (Kourovka Notebook Problem 20.108(c))

**Kourovka Problem 20.108(c)** (attributed to A. Caranti within C. Tsang's Problem 20.108) asks:

> *Does there exist a finite $p$-group $G$ such that $|T(G)| = |N_{S(G)}(\mathrm{Hol}(G)) / \mathrm{Hol}(G)|$ has a prime divisor not dividing $(p-1)p$?*

Caranti and Tsang (*J. Algebra* 617 (2023), 476–499) resolved this problem for every **odd** prime $p > 2$ using class-2 $p$-groups of order $p^{n+\binom{n}{2}}$, while leaving the **even prime $p = 2$** case open because their bilinear decomposition requires inverting $2$.

This work **completely resolves the remaining $p = 2$ case** (showing that $|T(G)|$ can be divisible by odd primes—and in fact contain every finite group—for finite $2$-groups of class $2$ and exponent $4$).

---

## Summary of Main Results

1. **Theorem A (Direct Linear Embedding & Full Structure of $T(G)$ for Special 2-Groups of Exponent 4):**
   For any finite special $2$-group $G$ of exponent $4$ with $|G/G'| = 2^n$, $|G'| = 2^m$, and $\mathrm{Aut}(G) = \mathrm{Aut}_c(G)$, the full direct product $\mathrm{GL}_n(\mathbb{F}_2) \times \mathrm{GL}_m(\mathbb{F}_2)$ embeds linearly into $\mathrm{NHol}(G) = N_{S(G)}(\mathrm{Hol}(G))$ trivially intersecting $\mathrm{Hol}(G)$, and
   $$T(G) \cong \mathbb{F}_2^{m\binom{n}{2}} \rtimes \bigl(\mathrm{GL}_n(\mathbb{F}_2) \times \mathrm{GL}_m(\mathbb{F}_2)\bigr).$$

2. **Theorem 1 & Corollary (Linear-Exponent Path-Graph Family $P_n$ and Universal Embedding):**
   For every integer $n \ge 4$, the explicit path-graph special $2$-group $P_n$ of class $2$, exponent $4$, and order $2^{2n-1}$ satisfies $\mathrm{Aut}(P_n) = \mathrm{Aut}_c(P_n) \cong C_2^{n(n-1)}$ and
   $$T(P_n) \cong \mathbb{F}_2^{(n-1)\binom{n}{2}} \rtimes \bigl(\mathrm{GL}_n(\mathbb{F}_2) \times \mathrm{GL}_{n-1}(\mathbb{F}_2)\bigr).$$
   Consequently, **every finite group $H$ embeds into $T(P_n)$** (and directly into $\mathrm{NHol}(P_n)$) for every $n \ge \max(4, |H|)$, compressing the order exponent from quadratic $n + \binom{n}{2}$ to linear $2n - 1$. In particular, every prime $q$ divides $|T(G)|$ for a finite $2$-group $G$ of class $2$.

3. **Theorem 2 (Unique Minimal Counterexample of Order 32: `SmallGroup(32, 33)`):**
   The order-$32$ group $G_{32} = (\mathbb{Z}[\omega]/(4)) \rtimes C_2 \cong \texttt{SmallGroup(32, 33)}$ satisfies $|\mathrm{Aut}(G_{32})| = 192$ and
   $$T(G_{32}) \cong \mathrm{A}\Gamma\mathrm{L}_1(\mathbb{F}_4) \cong S_4 \quad (|T(G_{32})| = 24,\ 3 \mid |T(G_{32})|).$$
   An exhaustive GAP 4 census over all $73$ nontrivial finite $2$-groups of order $\le 32$ proves that **$32$ is the exact minimum order** and **$G_{32} \cong \texttt{SmallGroup(32, 33)}$ is the unique finite $2$-group of order $\le 32$** whose $|T(G)|$ has an odd prime divisor.

4. **Proposition 3 (2-Group Automorphism Witness of Order 64: `SmallGroup(64, 223)`):**
   The special $2$-group $G_{64} \cong \texttt{SmallGroup(64, 223)}$ has $|\mathrm{Aut}(G_{64})| = 512 = 2^9$ (so $\mathrm{Hol}(G_{64})$ is a $2$-group of order $2^{15}$) while still satisfying $3 \mid |T(G_{64})|$.

---

## Independent Computational & Formal Verification

### 1. GAP 4 Verification (`gap/verify_20_108c.g`, `gap/verify_20_108c.log`)

| Group | Order | GAP `IdSmallGroup` | `|Aut(G)|` | Verified Result |
| :--- | :---: | :---: | :---: | :--- |
| $G_{32}$ | $32$ | `[32, 33]` | $192$ | $T(G_{32}) \cong S_4$ (`|T|=24`); **unique** among all 73 nontrivial 2-groups of order $\le 32$ |
| $G_{64}$ | $64$ | `[64, 223]` | $512 = 2^9$ | Explicit $\theta \in \mathrm{NHol}(G_{64})$ of exact order $3 \bmod \mathrm{Hol}(G_{64})$ |
| $P_4$ | $128$ | `[128, 1151]` | $4096 = 2^{12}$ | Explicit linear witnesses of exact orders $5$ and $7 \bmod \mathrm{Hol}(P_4)$ |
| $P_5$ | $512$ | — | $2^{20}$ (Thm. 1) | Explicit linear witness of exact order $31 \bmod \mathrm{Hol}(P_5)$ |

Run locally: `gap -q gap/verify_20_108c.g`

### 2. Lean 4 Formal Verification (`lean/`)

Machine-checked in **Lean `v4.37.0-rc2`** with **Mathlib** (commit `9f5e3ee2`) across 5 files (1,520 lines, **0 `sorry`**, **0 `admit`**, **0 custom axioms**):

- `Kourovka20108c.BilinGroup.thetaHom_injective_mod_Hol` (Theorem A, Step 1)
- `Kourovka20108c.pathGroup_allAutCentral` (Theorem 1: $\mathrm{Aut}(P_n) = \mathrm{Aut}_c(P_n)$ for all $n \ge 4$)
- `Kourovka20108c.universal_embedding_into_T` (Universal Embedding Corollary)
- `Kourovka20108c.kourovka_20_108c_p2` (Kourovka 20.108(c) for $p = 2$: $\forall q\ \text{prime},\ \exists G\text{ 2-group},\ q \mid |T(G)|$)

All four theorems depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (see `lean/build.log`).

---

## Repository Structure

- `paper/` — Complete `amsart` LaTeX manuscript (`kourovka_20_108c_arxiv.tex`) and compiled PDF (`kourovka_20_108c_arxiv.pdf`).
- `gap/` — Self-contained GAP 4 verification script (`verify_20_108c.g`) and complete execution log (`verify_20_108c.log`).
- `lean/` — Complete zero-`sorry` Lean 4 formalization (`Kourovka20108c/*.lean`), `MIGRATION_NOTES.md`, and `build.log`.
- `docs/` — Crawl-friendly academic landing page (`index.html`), Google Scholar metadata, `sitemap.xml`, and `robots.txt`.
- `SHA256SUMS.txt` — Cryptographic checksums of all release artifacts.

## Citation

```bibtex
@misc{Liu2026Kourovka20108c,
  author = {Gaoli Liu},
  title = {Large multiple holomorphs of finite 2-groups of class two},
  year = {2026},
  month = dec,
  note = {Resolution of Kourovka Notebook Problem 20.108(c) for p = 2; with GAP 4 and Lean 4 formal verification},
  url = {https://github.com/He1ns/kourovka-20-108c-p2-solution}
}
```
