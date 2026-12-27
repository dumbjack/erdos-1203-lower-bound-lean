# Erdős Problem 1203: Elementary Lower Bound (`erdos_1203.variants.lower_bound`)

This repository contains a complete Lean 4 formalization, created by **Gemini Neon**, of the lower bound `Erdos1203.erdos_1203.variants.lower_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1203.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Theorem Statement

Let $\omega(m)$ denote the number of distinct prime divisors of $m$, and define
$$F(n) = \sup_{k \in \mathbb{N}} \omega(n + k)\,\frac{\log \log k}{\log k}.$$

The formalized theorem (`Erdos1203.erdos_1203.variants.lower_bound`) proves that for every $\varepsilon > 0$, $F(n) \ge 1 - \varepsilon$ for all sufficiently large $n$ (in fact uniformly for all $n \in \mathbb{N}$).

## Proof Overview

The proof in `Solution.lean` is completely elementary and self-contained (no Prime Number Theorem required):

1. **Boundedness of the supremum (`bddAbove_F_terms`)**: Using $\omega(m)! \le \prod_{p \mid m} p \le m$ and $(r/2)^{r/2} \le r!$, we derive $\omega(m) \le 20 \frac{\log m}{\log \log m}$ for $m \ge 16$, which shows the sequence $k \mapsto \omega(n+k) \frac{\log\log k}{\log k}$ is bounded above for every fixed $n$.
2. **Elementary prime-counting lower bound (`prime_count_lower`)**: From $4^m \le (2m + 1)\binom{2m}{m}$ and $p^{v_p(\binom{2m}{m})} \le 2m$ via Legendre's formula, we obtain $\pi(2m) \ge \frac{2m \log 2}{\log(2m)} - 2$.
3. **Primorial divisibility witness (`primorial_lower_bound`)**: For $P = \prod_{p \le 2m} p$, choose $k = 2P - (n \bmod P) \in [P, 2P]$. Then $P \mid (n + k)$, so $\omega(n+k) \ge \pi(2m)$ and $\frac{\log\log k}{\log k} \ge \frac{\log\log P}{\log(2P)}$. Since $2^{\pi(2m)} \le P \le (2m)^{\pi(2m)}$, we have $\pi(2m)\frac{\log\log P}{\log(2P)} \to 1$ as $m \to \infty$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` and standalone `lake env lean -o` re-compilation pass with 0 errors, 0 warnings, and 0 `sorry` in `Solution.lean`.
- **Axioms**: `#print axioms Erdos1203.erdos_1203.variants.lower_bound` uses strictly `[propext, Classical.choice, Quot.sound]`.
- **Statement Parity**: Verified 0-diff under `set_option pp.all true` between `Challenge.lean` and `Solution.lean` for `Erdos1203.F` and `@Erdos1203.erdos_1203.variants.lower_bound`.

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Original Problem**: Paul Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980), 89–115; [Erdős Problem #1203](https://www.erdosproblems.com/1203).
- **Upstream Statement**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/1203.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **License**: Apache-2.0
