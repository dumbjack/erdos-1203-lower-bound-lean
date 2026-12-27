/-
Copyright 2026 洪浩淼 (Hong Haomiao). Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 1203: Elementary Lower Bound $F(n) \ge 1 - o(1)$

Lean 4 formalization by **Gemini Neon** of `Erdos1203.erdos_1203.variants.lower_bound` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1203.lean`, commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Proof Outline
1. **Upper bound for `BddAbove`**: For any positive $m$, $\omega(m)! \le \prod_{p \mid m} p \le m$
   and $(r/2)^{r/2} \le r!$, giving $\omega(m) \le 20 \log m / \log \log m$ for $m \ge 16$. Hence
   for fixed $n$, the sequence $k \mapsto \omega(n+k) \frac{\log\log k}{\log k}$ is bounded above.
2. **Elementary prime-counting lower bound**: Using $4^m \le (2m+1)\binom{2m}{m}$ and
   $p^{v_p(\binom{2m}{m})} \le 2m$ for each prime $p \le 2m$, we obtain
   $\pi(2m) \ge \frac{2m \log 2}{\log(2m)} - 2$.
3. **Primorial witness**: Let $P = \prod_{p \le 2m} p$ and $k = 2P - (n \bmod P) \in [P, 2P]$.
   Then $P \mid (n + k)$, so $\omega(n + k) \ge \pi(2m)$, while
   $\log\log k / \log k \ge \log\log P / \log(2P)$. As $m \to \infty$,
   $\pi(2m) \frac{\log\log P}{\log(2P)} \to 1$, yielding $F(n) \ge 1 - \varepsilon$ for all $n$.
-/

@[expose] public section

open Filter Real Finset
open scoped ArithmeticFunction.omega Topology

namespace Erdos1203Proof

/-! ### 1. Upper Bound on `ω(m)` and `BddAbove` -/

private lemma prod_Icc_one (r : ℕ) : (∏ i ∈ Icc 1 r, i) = r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.prod_insert (by simp),
      ih, Nat.factorial_succ]

private lemma factorial_le_of_omega (m : ℕ) (hm : 0 < m) : (ω m).factorial ≤ m := by
  have hω : ω m = m.primeFactors.card := rfl
  rw [hω]
  set S := m.primeFactors
  set r := S.card
  have hprod_dvd : (∏ p ∈ S, p) ∣ m := Nat.prod_primeFactors_dvd m
  have hprod_le : (∏ p ∈ S, p) ≤ m := Nat.le_of_dvd hm hprod_dvd
  let e : Fin r ↪o ℕ := S.orderEmbOfFin rfl
  have he_ge_nat : ∀ k (hk : k < r), k + 1 ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmem : e ⟨0, hk⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩
      have hp : (e ⟨0, hk⟩).Prime := (Nat.mem_primeFactors.mp hmem).1
      have := hp.two_le
      omega
    | succ k ih =>
      intro hk
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ :=
        e.strictMono (by exact Nat.lt_succ_self k)
      have := ih (by omega)
      omega
  have he_ge : ∀ i : Fin r, i.val + 1 ≤ e i := fun i => he_ge_nat i.val i.isLt
  have hfact_eq : r.factorial = ∏ i : Fin r, (i.val + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.factorial_succ, Fin.prod_univ_castSucc]
      simp [ih, mul_comm]
  have hprod_eq : (∏ p ∈ S, p) = ∏ i : Fin r, e i := by
    have hmap : S = Finset.univ.map e.toEmbedding := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hrange := Finset.range_orderEmbOfFin S rfl
        have : x ∈ Set.range e := by rw [hrange]; exact hx
        exact this
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl i
    rw [hmap, Finset.prod_map]
    rfl
  calc r.factorial = ∏ i : Fin r, (i.val + 1) := hfact_eq
    _ ≤ ∏ i : Fin r, e i := Finset.prod_le_prod (fun i _ => he_ge i)
    _ = ∏ p ∈ S, p := hprod_eq.symm
    _ ≤ m := hprod_le

private lemma half_pow_le_factorial (r : ℕ) : (r / 2) ^ (r / 2) ≤ r.factorial := by
  set h := r / 2
  have hsub : Icc (r - h + 1) r ⊆ Icc 1 r := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  have hcard : (Icc (r - h + 1) r).card = h := by
    rw [Nat.card_Icc]
    omega
  calc h ^ h = ∏ _i ∈ Icc (r - h + 1) r, h := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ i ∈ Icc (r - h + 1) r, i := by
        refine Finset.prod_le_prod ?_
        intro i hi
        simp only [Finset.mem_Icc] at hi
        omega
    _ ≤ ∏ i ∈ Icc 1 r, i := by
        refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_
        intro i hi _
        simp only [Finset.mem_Icc] at hi
        omega
    _ = r.factorial := prod_Icc_one r

private lemma omega_le_twenty_log_div_log_log {m : ℕ} (hm : 16 ≤ m) :
    (ω m : ℝ) ≤ 20 * log (m : ℝ) / log (log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_gt1 : (1 : ℝ) < log (m : ℝ) := by
    have h1 : Real.exp 1 < (m : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc (1 : ℝ) = log (Real.exp 1) := (Real.log_exp 1).symm
      _ < log (m : ℝ) := Real.log_lt_log (Real.exp_pos 1) h1
  have hloglog_pos : 0 < log (log (m : ℝ)) := Real.log_pos hlogm_gt1
  have hloglog_le : log (log (m : ℝ)) ≤ log (m : ℝ) := by
    have h := Real.add_one_le_exp (log (log (m : ℝ)))
    rw [Real.exp_log (by linarith)] at h
    linarith
  set r := ω m
  by_cases hr : r ≤ 20
  · have hr' : (r : ℝ) ≤ 20 := by exact_mod_cast hr
    rw [le_div_iff₀ hloglog_pos]
    nlinarith
  · push Not at hr
    by_contra hgt
    push Not at hgt
    set h := r / 2
    have hh_ge10 : 10 ≤ h := by omega
    have hr_le_3h : r ≤ 3 * h := by omega
    have hh_pow : h ^ h ≤ m :=
      (half_pow_le_factorial r).trans (factorial_le_of_omega m (by omega))
    have hh_log_le : (h : ℝ) * log (h : ℝ) ≤ log (m : ℝ) := by
      have hcast : ((h ^ h : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh_pow
      have hpos : (0 : ℝ) < ((h ^ h : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_log hpos hcast
      rw [Nat.cast_pow, Real.log_pow] at hlog
      exact hlog
    set x := log (m : ℝ)
    set y := log x
    have hy_sq : y ^ 2 < 2 * x := by
      have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ y by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      rw [Real.exp_log (by linarith)] at hexp
      linarith
    have hh_gt : 6 * x / y < (h : ℝ) := by
      have h3h : (r : ℝ) ≤ 3 * (h : ℝ) := by exact_mod_cast hr_le_3h
      have : 20 * x / y < 3 * (h : ℝ) := lt_of_lt_of_le hgt h3h
      have hxy_pos : 0 < x / y := div_pos (by linarith) hloglog_pos
      linarith [show 20 * x / y = 20 * (x / y) by ring, show 6 * x / y = 6 * (x / y) by ring]
    have hh_sq_gt : x < (h : ℝ) ^ 2 := by
      have hmul : 6 * x < (h : ℝ) * y := (div_lt_iff₀ hloglog_pos).mp hh_gt
      have hsq : 36 * x ^ 2 < (h : ℝ) ^ 2 * y ^ 2 := by nlinarith
      have hsq2 : (h : ℝ) ^ 2 * y ^ 2 < (h : ℝ) ^ 2 * (2 * x) := by nlinarith
      nlinarith
    have hlogh_gt : y / 2 < log (h : ℝ) := by
      have hlt : log x < log ((h : ℝ) ^ 2) := Real.log_lt_log (by linarith) hh_sq_gt
      rw [Real.log_pow] at hlt
      push_cast at hlt
      linarith
    have hmul_gt : 3 * x < (h : ℝ) * log (h : ℝ) := by
      have h1 : (6 * x / y) * (y / 2) < (h : ℝ) * log (h : ℝ) := by
        refine mul_lt_mul hh_gt hlogh_gt.le (by positivity) (by positivity)
      have h2 : (6 * x / y) * (y / 2) = 3 * x := by
        field_simp [hloglog_pos.ne']
        ring
      linarith
    linarith

private lemma bddAbove_F_terms (n : ℕ) :
    BddAbove (Set.range (fun k : ℕ => (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ)))) := by
  let K := max n 16
  let g : ℕ → ℝ := fun k => (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))
  let B0 : ℝ := (Finset.range K).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ g
  refine ⟨max B0 40, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < K
  · exact le_trans (Finset.le_sup' g (Finset.mem_range.mpr hk)) (le_max_left _ _)
  · push Not at hk
    refine le_trans ?_ (le_max_right _ _)
    have hk16 : 16 ≤ k := le_trans (le_max_right n 16) hk
    have hnk : n + k ≤ 2 * k := by omega
    have hm16 : 16 ≤ n + k := by omega
    have hlogk_gt1 : (1 : ℝ) < log (k : ℝ) := by
      have h1 : Real.exp 1 < (k : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
        linarith
      calc (1 : ℝ) = log (Real.exp 1) := (Real.log_exp 1).symm
        _ < log (k : ℝ) := Real.log_lt_log (Real.exp_pos 1) h1
    have hloglogk_pos : 0 < log (log (k : ℝ)) := Real.log_pos hlogk_gt1
    have hlog_le : log ((n + k : ℕ) : ℝ) ≤ 2 * log (k : ℝ) := by
      have h1 : ((n + k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : n + k ≤ k * k := by nlinarith
        exact_mod_cast (by simpa [sq] using this : n + k ≤ k ^ 2)
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < ((n + k : ℕ) : ℝ)) h1
      rw [Real.log_pow] at h2
      simpa using h2
    have hloglog_le : log (log (k : ℝ)) ≤ log (log ((n + k : ℕ) : ℝ)) := by
      apply Real.log_le_log (by linarith)
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show k ≤ n + k by omega)
    have hω := omega_le_twenty_log_div_log_log hm16
    have hloglogm_pos : 0 < log (log ((n + k : ℕ) : ℝ)) := lt_of_lt_of_le hloglogk_pos hloglog_le
    calc g k = (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ)) := rfl
      _ ≤ (20 * log ((n + k : ℕ) : ℝ) / log (log ((n + k : ℕ) : ℝ))) *
            (log (log (k : ℝ)) / log (k : ℝ)) := by
          gcongr
      _ = 20 * (log ((n + k : ℕ) : ℝ) / log (k : ℝ)) *
            (log (log (k : ℝ)) / log (log ((n + k : ℕ) : ℝ))) := by ring
      _ ≤ 20 * 2 * 1 := by
          have hq1 : log ((n + k : ℕ) : ℝ) / log (k : ℝ) ≤ 2 :=
            (div_le_iff₀ (by linarith)).mpr hlog_le
          have hq2 : log (log (k : ℝ)) / log (log ((n + k : ℕ) : ℝ)) ≤ 1 :=
            (div_le_iff₀ hloglogm_pos).mpr (by linarith)
          have hq1_nn : 0 ≤ log ((n + k : ℕ) : ℝ) / log (k : ℝ) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + k by omega))) (by linarith)
          have hq2_nn : 0 ≤ log (log (k : ℝ)) / log (log ((n + k : ℕ) : ℝ)) :=
            div_nonneg hloglogk_pos.le hloglogm_pos.le
          nlinarith
      _ = 40 := by norm_num

/-! ### 2. Elementary Lower Bound on `π(2m)` via Central Binomial Coefficient -/

private lemma pow_factorization_centralBinom_le {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    p ^ (Nat.centralBinom m).factorization p ≤ 2 * m := by
  have : Fact p.Prime := ⟨hp⟩
  have hval : (Nat.centralBinom m).factorization p ≤ Nat.log p (2 * m) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hcb_ne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hmul : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at this
      linarith
    have hfac : ((2 * m).choose m).factorization p + 2 * m.factorial.factorization p =
        (2 * m).factorial.factorization p := by
      have h1 := congr_arg (fun x => x.factorization p) hmul
      rw [Nat.factorization_mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)),
        Nat.factorization_mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)] at h1
      simp only [Finsupp.coe_add, Pi.add_apply] at h1
      omega
    have hleg1 : (2 * m).factorial.factorization p =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), (2 * m) / p ^ i := by
      rw [Nat.factorization_def _ hp]
      exact multiplicity_factorial (p := p) (n := 2 * m) (b := Nat.log p (2 * m) + 1) (by omega)
    have hleg2 : m.factorial.factorization p =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), m / p ^ i := by
      rw [Nat.factorization_def _ hp]
      exact multiplicity_factorial (p := p) (n := m) (b := Nat.log p (2 * m) + 1)
        (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
    have hdiff : ((2 * m).choose m).factorization p =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), (2 * m / p ^ i - 2 * (m / p ^ i)) := by
      have hsub_le : ∀ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), 2 * (m / p ^ i) ≤ 2 * m / p ^ i := by
        intro i _
        have hpos : 0 < p ^ i := pow_pos hp.pos i
        rw [Nat.le_div_iff_mul_le hpos]
        have := Nat.div_mul_le_self m (p ^ i)
        linarith
      have hsum_add :
          (∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), (2 * m / p ^ i - 2 * (m / p ^ i))) +
          2 * (∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), m / p ^ i) =
          ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), (2 * m / p ^ i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact Nat.sub_add_cancel (hsub_le i hi)
      rw [← hleg1, ← hleg2] at hsum_add
      omega
    rw [hdiff]
    calc ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), (2 * m / p ^ i - 2 * (m / p ^ i))
        ≤ ∑ _i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hpos : 0 < p ^ i := pow_pos hp.pos i
          have hlt : 2 * m / p ^ i < 2 * (m / p ^ i) + 2 := by
            rw [Nat.div_lt_iff_lt_mul hpos]
            have := Nat.lt_mul_div_succ m hpos
            linarith
          omega
      _ = Nat.log p (2 * m) := by simp
  calc p ^ (Nat.centralBinom m).factorization p
      ≤ p ^ Nat.log p (2 * m) := Nat.pow_le_pow_right hp.pos hval
    _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)

private lemma centralBinom_le_pow_primes (m : ℕ) (hm : 1 ≤ m) :
    Nat.centralBinom m ≤ (2 * m) ^ ((Icc 1 (2 * m)).filter Nat.Prime).card := by
  set S := (Icc 1 (2 * m)).filter Nat.Prime
  have hcb_ne : Nat.centralBinom m ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hsub : (Nat.centralBinom m).primeFactors ⊆ S := by
    intro p hp
    have ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, ?_⟩, hpr⟩
    have hdvd_fact : p ∣ (2 * m).factorial := by
      have hmul : Nat.centralBinom m * (m.factorial * m.factorial) = (2 * m).factorial := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        have hsub' : 2 * m - m = m := by omega
        rw [hsub'] at this
        linarith
      exact hdvd.trans ⟨m.factorial * m.factorial, hmul.symm⟩
    exact hpr.dvd_factorial.mp hdvd_fact
  have hfac := Nat.prod_factorization_pow_eq_self hcb_ne
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  calc Nat.centralBinom m
      = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p := hfac.symm
    _ ≤ ∏ _p ∈ (Nat.centralBinom m).primeFactors, (2 * m) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hpr := (Nat.mem_primeFactors.mp hp).1
        exact pow_factorization_centralBinom_le hpr hm
    _ = (2 * m) ^ (Nat.centralBinom m).primeFactors.card := Finset.prod_const _
    _ ≤ (2 * m) ^ S.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

private lemma four_pow_le_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := by
  have hsum : 4 ^ m = ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k := by
    have := Nat.sum_range_choose (2 * m)
    rw [show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num] at this
    exact this.symm
  rw [hsum, Nat.centralBinom_eq_two_mul_choose]
  calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
      ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [Nat.mul_div_cancel_left m (by omega : 0 < 2)] using Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by simp

private lemma prime_count_lower (m : ℕ) (hm : 2 ≤ m) :
    2 * (m : ℝ) * log 2 ≤ (((Icc 1 (2 * m)).filter Nat.Prime).card + 2 : ℝ) * log (2 * m : ℝ) := by
  set S := (Icc 1 (2 * m)).filter Nat.Prime
  have h1 : 4 ^ m ≤ (2 * m) ^ (S.card + 2) := by
    calc 4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := four_pow_le_centralBinom m
      _ ≤ (2 * m) ^ 2 * (2 * m) ^ S.card :=
          Nat.mul_le_mul (by nlinarith) (centralBinom_le_pow_primes m (by omega))
      _ = (2 * m) ^ (S.card + 2) := by rw [← pow_add, add_comm]
  have h2 : ((4 ^ m : ℕ) : ℝ) ≤ (((2 * m) ^ (S.card + 2) : ℕ) : ℝ) := by exact_mod_cast h1
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((4 ^ m : ℕ) : ℝ)) h2
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    ring
  push_cast at hlog
  rw [h4] at hlog
  linarith

/-! ### 3. Main Primorial Witness and Limit -/

private lemma primorial_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 16 ≤ m ∧
      let S := (Icc 1 (2 * m)).filter Nat.Prime
      let P := ∏ p ∈ S, p
      16 ≤ P ∧
      1 - ε ≤ (S.card : ℝ) * (log (log (P : ℝ)) / log (2 * (P : ℝ))) := by
  have htend : Tendsto (fun m : ℕ =>
      (log (2 * (m : ℝ)) - log (4 * log (2 * (m : ℝ)))) /
      (log (2 * (m : ℝ)) + log 2 / ((2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2)))
      atTop (𝓝 1) := by
    have h2m : Tendsto (fun m : ℕ => (2 * (m : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun m : ℕ => log (2 * (m : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp h2m
    have hloglog_div : Tendsto (fun m : ℕ => log (4 * log (2 * (m : ℝ))) / log (2 * (m : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => log (4 * x) / x) atTop (𝓝 0) := by
        have h4x : Tendsto (fun x : ℝ => 4 * x) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num) tendsto_id
        have hcomp := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp h4x
        have h0 : Tendsto (fun x : ℝ => log (4 * x) / (4 * x)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using hcomp
        have hmul := h0.const_mul 4
        simp only [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      exact h1.comp hlog
    have hnum : Tendsto (fun m : ℕ =>
        1 - log (4 * log (2 * (m : ℝ))) / log (2 * (m : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hloglog_div
    have hpi_to_inf : Tendsto (fun m : ℕ =>
        (2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2) atTop atTop := by
      have hdiv : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
        have hinv : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
        have hpos : ∀ᶠ x : ℝ in atTop, 0 < log x / x := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          exact div_pos (Real.log_pos hx) (by linarith)
        have h0' : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hinv, hpos⟩
        have hinv2 := tendsto_inv_nhdsGT_zero.comp h0'
        refine hinv2.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
        simp [inv_div]
      have h1 : Tendsto (fun m : ℕ => (2 * (m : ℝ)) / log (2 * (m : ℝ))) atTop atTop :=
        hdiv.comp h2m
      have h2 : Tendsto (fun m : ℕ => log 2 * ((2 * (m : ℝ)) / log (2 * (m : ℝ)))) atTop atTop :=
        Tendsto.const_mul_atTop (Real.log_pos (by norm_num)) h1
      have h3 := h2.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
      refine h3.congr fun m => by ring
    have hden_term : Tendsto (fun m : ℕ =>
        log 2 / (((2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2) * log (2 * (m : ℝ))))
        atTop (𝓝 0) := by
      have hprod := hpi_to_inf.atTop_mul_atTop₀ hlog
      exact tendsto_const_nhds.div_atTop hprod
    have hden : Tendsto (fun m : ℕ =>
        1 + log 2 / (((2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2) * log (2 * (m : ℝ))))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hden_term
    have hq := hnum.div hden (by norm_num)
    simp only [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 1, hpi_to_inf.eventually_gt_atTop 1] with m hm1 hm2
    have hlog_ne : log (2 * (m : ℝ)) ≠ 0 := by linarith
    have hpi_ne : (2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2 ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp [hlog_ne, hpi_ne]
  have hev_bound : ∀ᶠ m : ℕ in atTop,
      1 - ε ≤ (log (2 * (m : ℝ)) - log (4 * log (2 * (m : ℝ)))) /
      (log (2 * (m : ℝ)) + log 2 / ((2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2)) :=
    (htend.eventually (Ici_mem_nhds (by linarith : 1 - ε < 1)))
  have hlog_big : ∀ᶠ m : ℕ in atTop, (2 * (m : ℝ)) / (4 * log (2 * (m : ℝ))) ≥ 16 ∧
      (2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2 ≥ 100 := by
    have h2m : Tendsto (fun m : ℕ => (2 * (m : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
      have hinv : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      have hpos : ∀ᶠ x : ℝ in atTop, 0 < log x / x := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
      have hinv2 := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hinv, hpos⟩)
      refine hinv2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      simp [inv_div]
    have h1 := (hdiv.comp h2m).eventually_ge_atTop 400
    filter_upwards [h1] with m hm
    dsimp only [Function.comp_apply] at hm
    have hlog2 : (1 / 2 : ℝ) < log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hpos : 0 ≤ (2 * (m : ℝ)) / log (2 * (m : ℝ)) := by linarith
    constructor
    · rw [show (2 * (m : ℝ)) / (4 * log (2 * (m : ℝ))) =
          ((2 * (m : ℝ)) / log (2 * (m : ℝ))) / 4 by ring]
      linarith
    · rw [show (2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) =
          log 2 * ((2 * (m : ℝ)) / log (2 * (m : ℝ))) by ring]
      nlinarith
  obtain ⟨m, hm16, hm_ev, hm_big⟩ :=
    ((eventually_ge_atTop 16).and (hev_bound.and hlog_big)).exists
  refine ⟨m, hm16, ?_⟩
  dsimp only
  set S := (Icc 1 (2 * m)).filter Nat.Prime
  set P := ∏ p ∈ S, p
  have hlog2m_pos : 0 < log (2 * (m : ℝ)) := by
    apply Real.log_pos
    have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    linarith
  have hpi_ge : (2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2 ≤ (S.card : ℝ) := by
    have h := prime_count_lower m (by omega)
    have h' : (2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) ≤ (S.card : ℝ) + 2 :=
      (div_le_iff₀ hlog2m_pos).mpr h
    linarith
  have hpi_ge100 : (100 : ℝ) ≤ (S.card : ℝ) := le_trans hm_big.2 hpi_ge
  have hP_ge_pow : 2 ^ S.card ≤ P := by
    calc 2 ^ S.card = ∏ _p ∈ S, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2.two_le
  have hP_ge16 : 16 ≤ P := by
    have hScard : 4 ≤ S.card := by
      have : (4 : ℝ) ≤ (S.card : ℝ) := by linarith
      exact_mod_cast this
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by omega) hScard
      _ ≤ P := hP_ge_pow
  refine ⟨hP_ge16, ?_⟩
  have hP_le_pow : P ≤ (2 * m) ^ S.card := by
    calc P = ∏ p ∈ S, p := rfl
      _ ≤ ∏ _p ∈ S, (2 * m) :=
          Finset.prod_le_prod fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      _ = (2 * m) ^ S.card := Finset.prod_const _
  have hlog2P_le : log (2 * (P : ℝ)) ≤ log 2 + (S.card : ℝ) * log (2 * (m : ℝ)) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hcast : (P : ℝ) ≤ ((2 * m : ℝ) ^ S.card) := by exact_mod_cast hP_le_pow
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (P : ℝ)) hcast
    rw [Real.log_pow] at hlog
    linarith
  have hlogP_ge : (2 * (m : ℝ)) / (4 * log (2 * (m : ℝ))) ≤ log (P : ℝ) := by
    have hcast : ((2 ^ S.card : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge_pow
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ S.card : ℕ) : ℝ)) hcast
    rw [Nat.cast_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hlog2_ge : (0.69 : ℝ) ≤ log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog2_sq : (0.45 : ℝ) ≤ log 2 * log 2 := by nlinarith
    have h1 : (2 * (m : ℝ) * log 2 / log (2 * (m : ℝ)) - 2) * log 2 ≤ (S.card : ℝ) * log 2 :=
      mul_le_mul_of_nonneg_right hpi_ge (by linarith)
    have h2 : (2 * (m : ℝ)) / (4 * log (2 * (m : ℝ))) ≤
        (2 * (m : ℝ) * log 2 / log (2 * (m : ℝ)) - 2) * log 2 := by
      have hdiv_ge : (64 : ℝ) ≤ (2 * (m : ℝ)) / log (2 * (m : ℝ)) := by
        have := hm_big.1
        rw [show (2 * (m : ℝ)) / (4 * log (2 * (m : ℝ))) =
            ((2 * (m : ℝ)) / log (2 * (m : ℝ))) / 4 by ring] at this
        linarith
      have heq1 : (2 * (m : ℝ)) / (4 * log (2 * (m : ℝ))) =
          (1 / 4 : ℝ) * ((2 * (m : ℝ)) / log (2 * (m : ℝ))) := by ring
      have heq2 : (2 * (m : ℝ) * log 2 / log (2 * (m : ℝ)) - 2) * log 2 =
          (log 2 * log 2) * ((2 * (m : ℝ)) / log (2 * (m : ℝ))) - 2 * log 2 := by ring
      have hlog2_le : log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      rw [heq1, heq2]
      nlinarith
    linarith
  have hloglogP_ge : log (2 * (m : ℝ)) - log (4 * log (2 * (m : ℝ))) ≤ log (log (P : ℝ)) := by
    have hpos1 : 0 < (2 * (m : ℝ)) / (4 * log (2 * (m : ℝ))) := by positivity
    have hlog := Real.log_le_log hpos1 hlogP_ge
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    exact hlog
  have hloglogP_pos : 0 < log (log (P : ℝ)) := by
    apply Real.log_pos
    linarith [hm_big.1]
  have hlog2P_pos : 0 < log (2 * (P : ℝ)) := by
    apply Real.log_pos
    have : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge16
    linarith
  have hnum_nn : 0 ≤ log (2 * (m : ℝ)) - log (4 * log (2 * (m : ℝ))) := by
    have h1 : 4 * log (2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
      have := hm_big.1
      have hmul := (le_div_iff₀ (by positivity : 0 < 4 * log (2 * (m : ℝ)))).mp this
      linarith
    have h2 := Real.log_le_log (by positivity : 0 < 4 * log (2 * (m : ℝ))) h1
    linarith
  have hden_le : log (2 * (P : ℝ)) / (S.card : ℝ) ≤
      log (2 * (m : ℝ)) + log 2 / ((2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2) := by
    calc log (2 * (P : ℝ)) / (S.card : ℝ)
        ≤ (log 2 + (S.card : ℝ) * log (2 * (m : ℝ))) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right hlog2P_le (by linarith)
      _ = log (2 * (m : ℝ)) + log 2 / (S.card : ℝ) := by
          field_simp [(by linarith : (S.card : ℝ) ≠ 0)]
          ring
      _ ≤ log (2 * (m : ℝ)) + log 2 / ((2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2) := by
          have hlog2_nn : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
          exact add_le_add le_rfl (div_le_div_of_nonneg_left hlog2_nn (by linarith [hm_big.2]) hpi_ge)
  have hden_pos : 0 < log (2 * (P : ℝ)) / (S.card : ℝ) := div_pos hlog2P_pos (by linarith)
  calc 1 - ε
      ≤ (log (2 * (m : ℝ)) - log (4 * log (2 * (m : ℝ)))) /
        (log (2 * (m : ℝ)) + log 2 / ((2 * (m : ℝ) * log 2) / log (2 * (m : ℝ)) - 2)) := hm_ev
    _ ≤ (log (2 * (m : ℝ)) - log (4 * log (2 * (m : ℝ)))) /
        (log (2 * (P : ℝ)) / (S.card : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
    _ ≤ log (log (P : ℝ)) / (log (2 * (P : ℝ)) / (S.card : ℝ)) :=
        div_le_div_of_nonneg_right hloglogP_ge hden_pos.le
    _ = (S.card : ℝ) * (log (log (P : ℝ)) / log (2 * (P : ℝ))) := by
        field_simp [hlog2P_pos.ne', (by linarith : (S.card : ℝ) ≠ 0)]

end Erdos1203Proof

namespace Erdos1203

/--
If $\omega(n)$ counts the number of distinct prime divisors of $n$ then let
$F(n)=\max_k \omega(n+k)\frac{\log\log k}{\log k}.$
-/
noncomputable def F (n : ℕ) : ℝ :=
  ⨆ k : ℕ, (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))

/--
It is easy to prove that $F(n)\geq 1-o(1)$.
-/
theorem erdos_1203.variants.lower_bound :
    ∀ ε > 0, ∀ᶠ n in atTop, F n ≥ 1 - ε := by
  intro ε hε
  obtain ⟨m, hm16, hP16, hbound⟩ := Erdos1203Proof.primorial_lower_bound ε hε
  refine Filter.Eventually.of_forall fun n => ?_
  set S := (Icc 1 (2 * m)).filter Nat.Prime
  set P := ∏ p ∈ S, p
  let k : ℕ := 2 * P - n % P
  have hmod_lt : n % P < P := Nat.mod_lt n (by omega)
  have hk_ge : P ≤ k := by omega
  have hk_le : k ≤ 2 * P := by omega
  have hdvd : P ∣ n + k := by
    refine ⟨n / P + 2, ?_⟩
    have hdiv := Nat.div_add_mod n P
    rw [mul_add]
    omega
  have hsub : S ⊆ (n + k).primeFactors := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, by omega⟩
    exact (Finset.dvd_prod_of_mem _ hp).trans hdvd
  have hω_ge : S.card ≤ ω (n + k) := Finset.card_le_card hsub
  have hlogP_gt1 : (1 : ℝ) < log (P : ℝ) := by
    have h1 : Real.exp 1 < (P : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP16
      linarith
    calc (1 : ℝ) = log (Real.exp 1) := (Real.log_exp 1).symm
      _ < log (P : ℝ) := Real.log_lt_log (Real.exp_pos 1) h1
  have hloglogP_pos : 0 < log (log (P : ℝ)) := Real.log_pos hlogP_gt1
  have hlogk_pos : 0 < log (k : ℝ) := by
    have h1 : log (P : ℝ) ≤ log (k : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hk_ge)
    linarith
  have hloglog_le : log (log (P : ℝ)) ≤ log (log (k : ℝ)) := by
    apply Real.log_le_log (by linarith)
    apply Real.log_le_log (by positivity)
    exact_mod_cast hk_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlogk_le : log (k : ℝ) ≤ log (2 * (P : ℝ)) := by
    apply Real.log_le_log hk_pos
    exact_mod_cast hk_le
  have hterm_ge : (S.card : ℝ) * (log (log (P : ℝ)) / log (2 * (P : ℝ))) ≤
      (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ)) := by
    have hfrac : log (log (P : ℝ)) / log (2 * (P : ℝ)) ≤ log (log (k : ℝ)) / log (k : ℝ) := by
      calc log (log (P : ℝ)) / log (2 * (P : ℝ))
          ≤ log (log (P : ℝ)) / log (k : ℝ) :=
            div_le_div_of_nonneg_left hloglogP_pos.le hlogk_pos hlogk_le
        _ ≤ log (log (k : ℝ)) / log (k : ℝ) :=
            div_le_div_of_nonneg_right hloglog_le hlogk_pos.le
    refine mul_le_mul (by exact_mod_cast hω_ge) hfrac ?_ (by positivity)
    exact div_nonneg hloglogP_pos.le (by linarith)
  have hciSup : (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ)) ≤ F n :=
    le_ciSup (Erdos1203Proof.bddAbove_F_terms n) k
  linarith

end Erdos1203
