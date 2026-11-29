import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H2.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H2
-- Credit: @MrSeizy
-- Weighted parent-tree framework adapted from R1.H3.R3 (and R1.H2.R1.H1.R1 by @sanchan / @aroth01).
--
-- Proved unconditionally inside main:
--   1. {5, 7, 11, 13, 19} all divide n (via t-weighted single-child Graham parent-tree bounds
--      on P' = P \ {31, 61, R}), cutting the remaining 3-adic budget outside forced primes from
--      <= 3 down to <= 1.
--   2. 37 | n or 43 | n (Graham bound < 2 when neither divides n).
--   3. Not (37 | n and 43 | n and 47 | n) (exact abundance lower bound > 2).
--   4. In the (not 37 | n) branch (H1): forces {43, 47, 103, 127} | n and not 151 | n,
--      exhausting the entire remaining 3-adic budget (every q in P \ {5, 11, 23, 47, R} satisfies q % 3 = 1).
--   5. In the (37 | n and not 43 | n) branch (H2): forces (47 | n or 73 | n), and rules out
--      (47 | n and 73 | n and 103 | n) and (47 | n and 73 | n and 127 | n).
--   6. In the (37 | n and 43 | n and not 47 | n) branch (H3): proves
--      73 | n -> not 103 | n and not 127 | n and not 191 | n.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_child two_mul_le B_step B_anti
  B_nonneg mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  kernel_balance_one two_dvd_of_isUnitaryPerfect)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 37 ∣ n → ¬ 151 ∣ n → ¬ 5503 ∣ n →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 43, 47, 61, 103, 127, 367} : Finset ℕ), p ∣ n) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 11, 23, 47, R}, q % 3 = 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 43 ∣ n → ¬ 5503 ∣ n → (47 ∣ n ∨ 73 ∣ n) →
    ¬ (47 ∣ n ∧ 73 ∣ n ∧ 103 ∣ n) → ¬ (47 ∣ n ∧ 73 ∣ n ∧ 127 ∣ n) →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 37, 61, 367} : Finset ℕ), p ∣ n) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 13, 19, 23, 31, 37, 61, 367, R},
        (q + 1).factorization 3 ≤ 1) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 47 ∣ n → ¬ 5503 ∣ n →
    (73 ∣ n → ¬ 103 ∣ n ∧ ¬ 127 ∣ n ∧ ¬ 191 ∣ n) →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 367} : Finset ℕ), p ∣ n) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 367, R},
        (q + 1).factorization 3 ≤ 1) →
    padicValNat 2 n ≤ A

section

-- Section 1. Weighted parent-tree and exact lower-bound machinery.

private theorem path_bound_w (g : ℕ → ℕ) (α β : ℕ → ℚ) : ∀ (k : ℕ) (P : Finset ℕ), P.card = k →
    (∀ p ∈ P, 0 < α p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, α p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → α (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, α p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro k
  induction k with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ k ih =>
    intro P hcard hαpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hαpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hαpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ α q := (hαpos q hqP).le
    have key : α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, α p
        = α q * ∏ p ∈ P.erase q, α p := (Finset.mul_prod_erase P α hqP).symm
      _ ≤ α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          Finset.mul_prod_erase (P.filter (fun q => g q ∉ P)) β hqL

private theorem master_gen_t {m K K' r : ℕ} {N P : Finset ℕ} {t : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (ht : 1 ≤ t) (hrem : ∑ p ∈ P, padicValNat 3 (p + 1) ≤ r)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S3, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  let α : ℕ → ℚ := fun p => (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1)
  have hαpos : ∀ p ∈ P, 0 < α p := fun p hp => by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    exact div_pos (by positivity) (pow_pos htpos _)
  have hpath := path_bound_w g α β P.card P rfl hαpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S3 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) =
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ padicValNat 3 (g p + 1)
      · rw [hsp]
        have htp : (1 : ℚ) ≤ t ^ padicValNat 3 (p + 1) := one_le_pow₀ ht
        have hbp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
          (hB p hp).2.trans (div_le_self (B_nonneg (hP p hp).1.one_lt.le) htp)
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        have hstep := (mul_le_mul_of_nonneg_left hbp h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
        have hd0 : (0 : ℚ) < t ^ padicValNat 3 (g p + 1) := pow_pos htpos _
        show ((1 + 1 / ((g p : ℕ) : ℚ)) / t ^ padicValNat 3 (g p + 1)) * β p ≤
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ padicValNat 3 (g p + 1)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hstep hd0.le
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hprod_t : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      t ^ (∑ p ∈ P, padicValNat 3 (p + 1)) * ∏ p ∈ P, α p := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hne : t ^ padicValNat 3 (p + 1) ≠ 0 := (pow_pos htpos _).ne'
    simp only [α]
    field_simp
  have htr : t ^ (∑ p ∈ P, padicValNat 3 (p + 1)) ≤ t ^ r := pow_le_pow_right₀ ht hrem
  have hαprod0 : 0 ≤ ∏ p ∈ P, α p := Finset.prod_nonneg fun p hp => (hαpos p hp).le
  have hmain_prod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
    rw [hprod_t]
    exact mul_le_mul htr hpath hαprod0 (pow_nonneg htpos.le _)
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * (t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q) :=
        mul_le_mul_of_nonneg_left hmain_prod hfac
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
        ring

private theorem subset_lb_contra {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p)
    (hgt : 2 * (243 * ∏ p ∈ F, p) ≤ 244 * ∏ p ∈ F, (p + 1)) : False := by
  have h1 : ∏ p ∈ P, (p + 1) = (∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) := by
    rw [← Finset.prod_sdiff hFP, mul_comm]
  have h2 : ∏ p ∈ P, p = (∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
    rw [← Finset.prod_sdiff hFP, mul_comm]
  rw [h1, h2] at E
  have hposF : 0 < 243 * ∏ p ∈ F, p := by
    refine mul_pos (by norm_num) (Finset.prod_pos fun p hp => (hP p (hFP hp)).1.pos)
  have hposR : 0 < ∏ p ∈ P \ F, p :=
    Finset.prod_pos fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hleR : ∏ p ∈ P \ F, p ≤ ∏ p ∈ P \ F, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_succ p)
  have hpow : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  have hL : 2 ^ (m + 1) * 243 * ((∏ p ∈ F, p) * ∏ p ∈ P \ F, p) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1)) := by
    have ha : 2 ^ (m + 1) * (243 * ∏ p ∈ F, p) ≤ 2 ^ m * (244 * ∏ p ∈ F, (p + 1)) := by
      rw [pow_succ']
      calc 2 * 2 ^ m * (243 * ∏ p ∈ F, p) = 2 ^ m * (2 * (243 * ∏ p ∈ F, p)) := by ring
        _ ≤ 2 ^ m * (244 * ∏ p ∈ F, (p + 1)) := Nat.mul_le_mul_left _ hgt
    have hb : 2 ^ m * (244 * ∏ p ∈ F, (p + 1)) < (2 ^ m + 1) * (244 * ∏ p ∈ F, (p + 1)) := by
      have hpos2 : 0 < 244 * ∏ p ∈ F, (p + 1) := by linarith
      nlinarith
    have hc : 2 ^ (m + 1) * (243 * ∏ p ∈ F, p) < (2 ^ m + 1) * (244 * ∏ p ∈ F, (p + 1)) :=
      lt_of_le_of_lt ha hb
    have hd := Nat.mul_lt_mul_of_pos_right hc hposR
    have he := Nat.mul_le_mul_left ((2 ^ m + 1) * (244 * ∏ p ∈ F, (p + 1))) hleR
    have hf := lt_of_lt_of_le hd he
    linarith
  linarith

private theorem v3_eq {m k r : ℕ} (hr : ¬ 3 ∣ r) (heq : m = 3 ^ k * r) : padicValNat 3 m = k := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero 3)
  rw [heq, padicValNat.mul (by positivity) hr0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hr, add_zero]

private theorem one_le_v3_of_dvd {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) : 1 ≤ padicValNat 3 m := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact one_le_padicValNat_of_dvd hm.ne' h3

private theorem far_step_t {c N p vc : ℕ} {t wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (ht : 1 ≤ t)
    (hwp : wp ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1))
    (hbc : ((1 + 1 / (c : ℚ)) / t ^ vc) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    ((1 + 1 / (c : ℚ)) / t ^ vc) * wp ≤ bc := by
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have h1 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) ≤
      ((N : ℚ) + 1) / ((N : ℚ) - 1) :=
    (div_le_self (B_nonneg (by omega)) (one_le_pow₀ ht)).trans (B_anti hN hNp)
  have hcoef : (0 : ℚ) ≤ (1 + 1 / (c : ℚ)) / t ^ vc :=
    div_nonneg (by positivity) (pow_pos htpos _).le
  exact (mul_le_mul_of_nonneg_left (hwp.trans h1) hcoef).trans hbc

private theorem prod_le_active {S A : Finset ℕ} {β : ℕ → ℚ}
    (hpos : ∀ q ∈ S, 0 ≤ β q)
    (hout : ∀ q ∈ S, q ∉ A → β q ≤ 1)
    (hge1 : ∀ q ∈ A, 1 ≤ β q) :
    ∏ q ∈ S, β q ≤ ∏ q ∈ A, β q := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ∈ A) β]
  have h1 : ∏ q ∈ S.filter (fun q => q ∉ A), β q ≤ 1 :=
    Finset.prod_le_one (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq => hout q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
  have h2 : ∏ q ∈ S.filter (fun q => q ∈ A), β q ≤ ∏ q ∈ A, β q := by
    have hsub : S.filter (fun q => q ∈ A) ⊆ A := fun q hq => (Finset.mem_filter.mp hq).2
    rw [← Finset.prod_sdiff hsub]
    have hsdiff : 1 ≤ ∏ q ∈ A \ S.filter (fun q => q ∈ A), β q :=
      Finset.one_le_prod fun q hq => hge1 q (Finset.mem_sdiff.mp hq).1
    have h0 : 0 ≤ ∏ q ∈ S.filter (fun q => q ∈ A), β q :=
      Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
    nlinarith
  have h3 : 0 ≤ ∏ q ∈ S.filter (fun q => q ∈ A), β q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
  nlinarith

private theorem leaf3_lt_201 {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) (hlt : q < 201) :
    q ∈ ({5, 11, 17, 23, 47, 53, 71, 107, 191} : Finset ℕ) := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 3) (by omega) honly
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hodd : Odd q := hqp.odd_of_ne_two hq2
    have h3o : Odd (3 ^ j) := Odd.pow (by decide)
    rw [hk0, pow_zero, one_mul] at hkj
    rw [← hkj] at h3o
    rcases hodd with ⟨u, hu⟩; rcases h3o with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    rw [hkj] at h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  have hk8 : k < 8 := by
    by_contra hge
    have h2 : 256 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 8 ≤ k))
    have h3p : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    nlinarith
  have hj5 : j < 5 := by
    by_contra hge
    have h2 : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
    have h3p : 243 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ j))
    nlinarith
  have hqeq : q = 2 ^ k * 3 ^ j - 1 := by omega
  rw [hqeq] at hqp hlt ⊢
  interval_cases k <;> interval_cases j <;>
    first | (decide; done) | (norm_num at hqp; done) | omega

private theorem leaf3_tail_le_one {q d : ℕ} (hd : 1 ≤ d) (hqd : 2 * d + 1 ≤ q) (h3 : 3 ∣ q + 1) :
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) / (((d : ℚ) + 1) / (d : ℚ)) ^ padicValNat 3 (q + 1) ≤ 1 := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have ht1 : (1 : ℚ) ≤ ((d : ℚ) + 1) / (d : ℚ) := by
    rw [le_div_iff₀ hdq]; linarith
  have hv1 : 1 ≤ padicValNat 3 (q + 1) := one_le_v3_of_dvd (by omega) h3
  have htpow : ((d : ℚ) + 1) / (d : ℚ) ≤ (((d : ℚ) + 1) / (d : ℚ)) ^ padicValNat 3 (q + 1) := by
    simpa [pow_one] using pow_le_pow_right₀ ht1 hv1
  have hB : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (((2 * d + 1 : ℕ) : ℚ) + 1) / (((2 * d + 1 : ℕ) : ℚ) - 1) :=
    B_anti (by omega) hqd
  have hB_eq : (((2 * d + 1 : ℕ) : ℚ) + 1) / (((2 * d + 1 : ℕ) : ℚ) - 1) = ((d : ℚ) + 1) / (d : ℚ) := by
    push_cast; field_simp; ring
  rw [hB_eq] at hB
  have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := B_nonneg (by omega)
  have htpos : (0 : ℚ) < ((d : ℚ) + 1) / (d : ℚ) := lt_of_lt_of_le (by norm_num) ht1
  calc (((q : ℚ) + 1) / ((q : ℚ) - 1)) / (((d : ℚ) + 1) / (d : ℚ)) ^ padicValNat 3 (q + 1)
      ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)) / (((d : ℚ) + 1) / (d : ℚ)) :=
        div_le_div_of_nonneg_left hB0 htpos htpow
    _ ≤ (((d : ℚ) + 1) / (d : ℚ)) / (((d : ℚ) + 1) / (d : ℚ)) :=
        div_le_div_of_nonneg_right hB htpos.le
    _ = 1 := div_self htpos.ne'

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hlt : d < p) :
    p % d ≠ 0 := by
  intro h
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private theorem not_pow_three_dvd_of_v3_le {m r : ℕ} (hm : 0 < m) (hle : padicValNat 3 m ≤ r) :
    ¬ 3 ^ (r + 1) ∣ m := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hd
  have h1 : r + 1 ≤ padicValNat 3 m := (padicValNat_dvd_iff_le hm.ne').mp hd
  omega

private theorem strip_31_61_R {m R : ℕ} {P : Finset ℕ}
    (h31 : 31 ∈ P) (h61 : 61 ∈ P) (hRP : R ∈ P) (hRbig : 2 ^ 34 + 1 ≤ R)
    (E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p) :
    (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P \ ({31, 61, R} : Finset ℕ), (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P \ ({31, 61, R} : Finset ℕ), p := by
  have hsub : ({31, 61, R} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h31_61 : (31 : ℕ) ≠ 61 := by norm_num
  have h31_R : (31 : ℕ) ≠ R := by omega
  have h61_R : (61 : ℕ) ≠ R := by omega
  have h1 : ∏ p ∈ P, (p + 1) = (32 * 62 * (R + 1)) * ∏ p ∈ P \ {31, 61, R}, (p + 1) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
    congr 1
    simp [h31_61, h31_R, h61_R]; ring
  have h2 : ∏ p ∈ P, p = (31 * 61 * R) * ∏ p ∈ P \ {31, 61, R}, p := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
    congr 1
    simp [h31_61, h31_R, h61_R]; ring
  rw [h1, h2] at E
  linarith

private theorem hK_31_61_R {R : ℕ} (hRp : R.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ 243 * 31 * 61 * R → c ∈ ({3, 31, 61, R} : Finset ℕ) := by
  intro c hc hd
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hc.dvd_mul.mp hd with h1 | hR
  · rcases hc.dvd_mul.mp h1 with h2 | h61
    · rcases hc.dvd_mul.mp h2 with h243 | h31
      · left
        have h35 : c ∣ 3 ^ 5 := by simpa using h243
        exact (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h35)
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h31
    · right; right; left
      exact (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h61
  · right; right; right
    exact (Nat.prime_dvd_prime_iff_eq hc hRp).mp hR

private theorem close_strip {m R : ℕ} {t BM B3 : ℚ}
    (hm : 2 ^ 33 ≤ m) (hRbig : 2 ^ 34 + 1 ≤ R) (ht : 1 ≤ t) (hBM : 0 ≤ BM) (hB3 : 0 ≤ B3)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
        ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (BM * B3))
    (hnum : (1 + 1 / (2 : ℚ) ^ 33) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61)) *
        ((2 ^ 34 + 2 : ℚ) / (2 ^ 34 + 1)) * t ^ 4 * (BM * B3) < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 33 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega : 33 ≤ m))
  have hRpos : (0 : ℚ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRle : (2 ^ 34 + 1 : ℚ) ≤ R := by exact_mod_cast hRbig
  have hRrat : ((R : ℚ) + 1) / (R : ℚ) ≤ (2 ^ 34 + 2 : ℚ) / (2 ^ 34 + 1) := by
    rw [div_le_div_iff₀ hRpos (by norm_num)]
    linarith
  have hKK : (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) / ((243 * 31 * 61 * R : ℕ) : ℚ)) ≤
      ((244 * 32 * 62 : ℚ) / (243 * 31 * 61)) * ((2 ^ 34 + 2 : ℚ) / (2 ^ 34 + 1)) := by
    have heq : (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) / ((243 * 31 * 61 * R : ℕ) : ℚ)) =
        ((244 * 32 * 62 : ℚ) / (243 * 31 * 61)) * (((R : ℚ) + 1) / (R : ℚ)) := by
      push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hRrat (by norm_num)
  have ht4 : (0 : ℚ) ≤ t ^ 4 := pow_nonneg (by linarith) 4
  have hprod0 : (0 : ℚ) ≤ t ^ 4 * (BM * B3) := mul_nonneg ht4 (mul_nonneg hBM hB3)
  have hKK0 : (0 : ℚ) ≤ (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) / ((243 * 31 * 61 * R : ℕ) : ℚ)) := by
    positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 33) * (((244 * 32 * 62 : ℚ) / (243 * 31 * 61)) *
      ((2 ^ 34 + 2 : ℚ) / (2 ^ 34 + 1))) :=
    mul_le_mul (by linarith) hKK hKK0 (by positivity)
  have h2 : (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * (t ^ 4 * (BM * B3)) ≤
      (1 + 1 / (2 : ℚ) ^ 33) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61)) *
      ((2 ^ 34 + 2 : ℚ) / (2 ^ 34 + 1)) * t ^ 4 * (BM * B3) := by
    have := mul_le_mul_of_nonneg_right h1 hprod0
    linarith
  linarith

private theorem budget_sum_erase_le {P' : Finset ℕ} {S : Finset ℕ} {r : ℕ}
    (hSP : S ⊆ P') (hsum : ∑ q ∈ P', padicValNat 3 (q + 1) ≤ r) :
    ∑ q ∈ P' \ S, padicValNat 3 (q + 1) ≤ r - ∑ q ∈ S, padicValNat 3 (q + 1) := by
  have h := Finset.sum_sdiff hSP (f := fun q => padicValNat 3 (q + 1))
  omega

private theorem budget_single_le {P' : Finset ℕ} {S : Finset ℕ} {r p : ℕ}
    (hsum : ∑ q ∈ P' \ S, padicValNat 3 (q + 1) ≤ r) (hp : p ∈ P' \ S) :
    padicValNat 3 (p + 1) ≤ r :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp).trans hsum

-- Section 2. Ten Graham-weight elimination lemmas.

private theorem sieve_kill_no5_7 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 7 * k - 1) < 22 → (∀ d ∈ ([2, 3] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0) → 2 * 7 * k - 1 ∈ ({13} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no5_11 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 11 * k - 1) < 43 → (∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0) → 2 * 11 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no5_13 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 13 * k - 1) < 103 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0) → 2 * 13 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no5_17 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 17 * k - 1) < 67 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 17 * k - 1 → (2 * 17 * k - 1) % d ≠ 0) → 2 * 17 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_no5 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hn5 : 5 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    subst hx; exact hm23
  have hS3sum : ∑ q ∈ ({23} : Finset ℕ), padicValNat 3 (q + 1) = 1 := by
    rw [Finset.sum_singleton]
    exact v3_eq (r := 8) (by decide) (by norm_num)
  have hrem : ∑ q ∈ P' \ ({23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 3 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((27 : ℚ) / 26)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 7 then ((125491 : ℚ) / 100000) else if p = 11 then ((110053 : ℚ) / 100000) else if p = 13 then ((27451 : ℚ) / 25000) else if p = 17 then ((2529 : ℚ) / 2500) else if p = 23 then ((101033 : ℚ) / 100000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({7, 11, 13, 17, 23} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, if_false]
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_17 : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({7, 11, 13, 17, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_17]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({7, 11, 13, 17, 23} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl
    · by_cases hlt : p < 22
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 7 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 7) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 7 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no5_7 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_7]
        refine far_step_t (N := 22) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 43
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 11 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 11) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 11 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no5_11 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_11]
        refine far_step_t (N := 43) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 103
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 13 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 13) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 13 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no5_13 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_13]
        refine far_step_t (N := 103) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 67
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 17 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 17) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 17 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 17 * k - 1 → (2 * 17 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no5_17 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_17]
        refine far_step_t (N := 67) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((125491 : ℚ) / 100000) * ((64 : ℚ) / 63)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((125491 : ℚ) / 100000) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((64 : ℚ) / 63) := by
      simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]
      rw [hβ_def 127 (by decide), v3_eq (k := 0) (r := 128) (by decide) (by norm_num)]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((125491 : ℚ) / 100000) * ((64 : ℚ) / 63)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((40617651288097 : ℚ) / 35937500000000) := by
    have hb_11 : β 11 = ((110053 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_17 : β 17 = ((2529 : ℚ) / 2500) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((101033 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hv_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
    have hb_47 : β 47 = ((208 : ℚ) / 207) := by rw [hβ_def 47 (by decide), hv_47]; dsimp only [t]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({11, 17, 23, 47} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 53
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hqP hn5
          · exact absurd (by decide : 11 ∈ ({11, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 17 ∈ ({11, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 23 ∈ ({11, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 47 ∈ ({11, 17, 23, 47} : Finset ℕ)) hnot
          · omega
          · omega
          · omega
          · omega
        · have hteq : t = ((26 : ℚ) + 1) / (26 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 26) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hb_11]; norm_num
        · rw [hb_17]; norm_num
        · rw [hb_23]; norm_num
        · rw [hb_47]; norm_num
      )
    have heval : ∏ q ∈ ({11, 17, 23, 47} : Finset ℕ), β q = ((40617651288097 : ℚ) / 35937500000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_11, hb_17, hb_23, hb_47]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((125491 : ℚ) / 100000) * ((64 : ℚ) / 63)) * (2048 / 2047)) * ((40617651288097 : ℚ) / 35937500000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((125491 : ℚ) / 100000) * ((64 : ℚ) / 63)) * (2048 / 2047)) * ((40617651288097 : ℚ) / 35937500000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_no7_5 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 5 * k - 1) < 19 → (∀ d ∈ ([2, 3] : List ℕ), d < 2 * 5 * k - 1 → (2 * 5 * k - 1) % d ≠ 0) → 2 * 5 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no7_11 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 11 * k - 1) < 43 → (∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0) → 2 * 11 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_no7 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hn7 : 7 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hm5
    · exact hm23
  have hS3sum : ∑ q ∈ ({5, 23} : Finset ℕ), padicValNat 3 (q + 1) = 2 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv23]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 2 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((27 : ℚ) / 26)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((32099 : ℚ) / 25000) else if p = 11 then ((110053 : ℚ) / 100000) else if p = 23 then ((101033 : ℚ) / 100000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 11, 23} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2⟩ := hp
    simp only [β, h0, h1, h2, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 11, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 11, 23} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl
    · by_cases hlt : p < 19
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 5 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 5) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 5 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3] : List ℕ), d < 2 * 5 * k - 1 → (2 * 5 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no7_5 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_5]
        refine far_step_t (N := 19) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 43
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 11 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 11) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 11 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no7_11 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_11]
        refine far_step_t (N := 43) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ ((1 : ℚ) * ((64 : ℚ) / 63)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31, 7} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31, 7} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP), fun e => hn7 (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31, 7} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31, 7} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = (1 : ℚ) := by simp only [βM, show (7 : ℕ) ∈ ({3, 31, 7} : Finset ℕ) by decide, if_true]
    have hβM127 : βM 127 = ((64 : ℚ) / 63) := by
      simp only [βM, show (127 : ℕ) ∉ ({3, 31, 7} : Finset ℕ) by decide, if_false]
      rw [hβ_def 127 (by decide), v3_eq (k := 0) (r := 128) (by decide) (by norm_num)]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31, 7} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP), fun e => hn7 (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = ((1 : ℚ) * ((64 : ℚ) / 63)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((784127516333557747 : ℚ) / 523968750000000000) := by
    have hb_5 : β 5 = ((32099 : ℚ) / 25000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((110053 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hv_17 : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
    have hb_17 : β 17 = ((169 : ℚ) / 162) := by rw [hβ_def 17 (by decide), hv_17]; dsimp only [t]; norm_num
    have hb_23 : β 23 = ((101033 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hv_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
    have hb_47 : β 47 = ((208 : ℚ) / 207) := by rw [hβ_def 47 (by decide), hv_47]; dsimp only [t]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 17, 23, 47} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 53
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by decide : 5 ∈ ({5, 11, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 11 ∈ ({5, 11, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 17 ∈ ({5, 11, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 23 ∈ ({5, 11, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 47 ∈ ({5, 11, 17, 23, 47} : Finset ℕ)) hnot
          · omega
          · omega
          · omega
          · omega
        · have hteq : t = ((26 : ℚ) + 1) / (26 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 26) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_17]; norm_num
        · rw [hb_23]; norm_num
        · rw [hb_47]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 17, 23, 47} : Finset ℕ), β q = ((784127516333557747 : ℚ) / 523968750000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_17, hb_23, hb_47]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ (((1 : ℚ) * ((64 : ℚ) / 63)) * (2048 / 2047)) * ((784127516333557747 : ℚ) / 523968750000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ((((1 : ℚ) * ((64 : ℚ) / 63)) * (2048 / 2047)) * ((784127516333557747 : ℚ) / 523968750000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_no11_5 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 5 * k - 1) < 21 → (∀ d ∈ ([2, 3] : List ℕ), d < 2 * 5 * k - 1 → (2 * 5 * k - 1) % d ≠ 0) → 2 * 5 * k - 1 ∈ ({19} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_7 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 7 * k - 1) < 23 → (∀ d ∈ ([2, 3] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0) → 2 * 7 * k - 1 ∈ ({13} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_13 :
    ∀ k ∈ Finset.Icc 1 5, (2 * 13 * k - 1) < 147 → (∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0) → 2 * 13 * k - 1 ∈ ({103} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_17 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 17 * k - 1) < 107 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 17 * k - 1 → (2 * 17 * k - 1) % d ≠ 0) → 2 * 17 * k - 1 ∈ ({67, 101} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_19 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 19 * k - 1) < 46 → (∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0) → 2 * 19 * k - 1 ∈ ({37} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_37 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 37 * k - 1) < 114 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 37 * k - 1 → (2 * 37 * k - 1) % d ≠ 0) → 2 * 37 * k - 1 ∈ ({73} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_67 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 67 * k - 1) < 500 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 67 * k - 1 → (2 * 67 * k - 1) % d ≠ 0) → 2 * 67 * k - 1 ∈ ({401} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_73 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 73 * k - 1) < 499 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 73 * k - 1 → (2 * 73 * k - 1) % d ≠ 0) → 2 * 73 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_103 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 103 * k - 1) < 500 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0) → 2 * 103 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no11_127 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 127 * k - 1) < 500 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0) → 2 * 127 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_no11 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hn11 : 11 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hm5
    · exact hm23
  have hS3sum : ∑ q ∈ ({5, 23} : Finset ℕ), padicValNat 3 (q + 1) = 2 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv23]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 2 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((27 : ℚ) / 26)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((63573 : ℚ) / 50000) else if p = 7 then ((31193 : ℚ) / 25000) else if p = 13 then ((4367 : ℚ) / 4000) else if p = 17 then ((2001 : ℚ) / 2000) else if p = 19 then ((11003 : ℚ) / 10000) else if p = 23 then ((101033 : ℚ) / 100000) else if p = 37 then ((6533 : ℚ) / 6250) else if p = 67 then ((1019 : ℚ) / 1000) else if p = 73 then ((101777 : ℚ) / 100000) else if p = 103 then ((3168 : ℚ) / 3125) else if p = 127 then ((12649 : ℚ) / 12500) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 13, 17, 19, 23, 37, 67, 73, 103, 127} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_17 : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_19 : padicValNat 3 (19 + 1) = 0 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_37 : padicValNat 3 (37 + 1) = 0 := v3_eq (r := 38) (by decide) (by norm_num)
  have hv3_67 : padicValNat 3 (67 + 1) = 0 := v3_eq (r := 68) (by decide) (by norm_num)
  have hv3_73 : padicValNat 3 (73 + 1) = 0 := v3_eq (r := 74) (by decide) (by norm_num)
  have hv3_103 : padicValNat 3 (103 + 1) = 0 := v3_eq (r := 104) (by decide) (by norm_num)
  have hv3_127 : padicValNat 3 (127 + 1) = 0 := v3_eq (r := 128) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 13, 17, 19, 23, 37, 67, 73, 103, 127} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_17]; dsimp only [β, t]; norm_num
      · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_37]; dsimp only [β, t]; norm_num
      · rw [hv3_67]; dsimp only [β, t]; norm_num
      · rw [hv3_73]; dsimp only [β, t]; norm_num
      · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_127]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 13, 17, 19, 23, 37, 67, 73, 103, 127} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hlt : p < 21
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 5 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 5) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 5 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3] : List ℕ), d < 2 * 5 * k - 1 → (2 * 5 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_5 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_5]
        refine far_step_t (N := 21) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 23
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 7 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 7) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 7 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_7 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_7]
        refine far_step_t (N := 23) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 147
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 13 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 13) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 13 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 5 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_13 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_13]
        refine far_step_t (N := 147) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 107
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 17 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 17) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 17 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 17 * k - 1 → (2 * 17 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_17 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · rw [hv3_17]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (101 + 1) = 1 := v3_eq (r := 34) (by decide) (by norm_num)
          rw [hv3_17, hβ_def 101 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_17]
        refine far_step_t (N := 107) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 46
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 19 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 19) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 19 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_19 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_19]
        refine far_step_t (N := 46) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 114
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 37 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 37) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 37 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 37 * k - 1 → (2 * 37 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_37 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_37]; dsimp only [β, t]; norm_num
      · rw [hv3_37]
        refine far_step_t (N := 114) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 500
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 67 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 67) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 67 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 67 * k - 1 → (2 * 67 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_67 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (401 + 1) = 1 := v3_eq (r := 134) (by decide) (by norm_num)
        rw [hv3_67, hβ_def 401 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_67]
        refine far_step_t (N := 500) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 499
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 73 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 73) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 73 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 73 * k - 1 → (2 * 73 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_73 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_73]
        refine far_step_t (N := 499) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 500
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 103 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 103) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 103 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_103 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_103]
        refine far_step_t (N := 500) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 500
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 127 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 127) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 127 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no11_127 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_127]
        refine far_step_t (N := 500) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((31193 : ℚ) / 25000) * ((12649 : ℚ) / 12500)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((31193 : ℚ) / 25000) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((12649 : ℚ) / 12500) := by simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((31193 : ℚ) / 25000) * ((12649 : ℚ) / 12500)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((807153344231 : ℚ) / 625000000000) := by
    have hb_5 : β 5 = ((63573 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hb_17 : β 17 = ((2001 : ℚ) / 2000) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((101033 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hv_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
    have hb_47 : β 47 = ((208 : ℚ) / 207) := by rw [hβ_def 47 (by decide), hv_47]; dsimp only [t]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 17, 23, 47} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 53
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by decide : 5 ∈ ({5, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd hqP hn11
          · exact absurd (by decide : 17 ∈ ({5, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 23 ∈ ({5, 17, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 47 ∈ ({5, 17, 23, 47} : Finset ℕ)) hnot
          · omega
          · omega
          · omega
          · omega
        · have hteq : t = ((26 : ℚ) + 1) / (26 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 26) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_17]; norm_num
        · rw [hb_23]; norm_num
        · rw [hb_47]; norm_num
      )
    have heval : ∏ q ∈ ({5, 17, 23, 47} : Finset ℕ), β q = ((807153344231 : ℚ) / 625000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_17, hb_23, hb_47]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((31193 : ℚ) / 25000) * ((12649 : ℚ) / 12500)) * (2048 / 2047)) * ((807153344231 : ℚ) / 625000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((31193 : ℚ) / 25000) * ((12649 : ℚ) / 12500)) * (2048 / 2047)) * ((807153344231 : ℚ) / 625000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_no19_5 :
    ∀ k ∈ Finset.Icc 1 7, (2 * 5 * k - 1) < 79 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 5 * k - 1 → (2 * 5 * k - 1) % d ≠ 0) → 2 * 5 * k - 1 ≠ 19 → 2 * 5 * k - 1 ∈ ({29, 59} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_7 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 7 * k - 1) < 23 → (∀ d ∈ ([2, 3] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0) → 2 * 7 * k - 1 ∈ ({13} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_11 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 11 * k - 1) < 76 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0) → 2 * 11 * k - 1 ∈ ({43} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_13 :
    ∀ k ∈ Finset.Icc 1 5, (2 * 13 * k - 1) < 154 → (∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0) → 2 * 13 * k - 1 ∈ ({103} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_29 :
    ∀ k ∈ Finset.Icc 1 7, (2 * 29 * k - 1) < 463 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 29 * k - 1 → (2 * 29 * k - 1) % d ≠ 0) → 2 * 29 * k - 1 ∈ ({173, 347} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_43 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 43 * k - 1) < 599 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0) → 2 * 43 * k - 1 ∈ ({257} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_47 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 47 * k - 1) < 600 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0) → 2 * 47 * k - 1 ∈ ({281, 563} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_59 :
    ∀ k ∈ Finset.Icc 1 5, (2 * 59 * k - 1) < 599 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 59 * k - 1 → (2 * 59 * k - 1) % d ≠ 0) → 2 * 59 * k - 1 ∈ ({353} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_103 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 103 * k - 1) < 599 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0) → 2 * 103 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no19_127 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 127 * k - 1) < 600 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0) → 2 * 127 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_no19 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hm11 : 11 ∈ P') (hn19 : 19 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 11, 23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm5
    · exact hm11
    · exact hm23
  have hS3sum : ∑ q ∈ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) = 3 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv11, hv23]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 1 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((27 : ℚ) / 26)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((118519 : ℚ) / 100000) else if p = 7 then ((7793 : ℚ) / 6250) else if p = 11 then ((53927 : ℚ) / 50000) else if p = 13 then ((54551 : ℚ) / 50000) else if p = 23 then ((101033 : ℚ) / 100000) else if p = 29 then ((100049 : ℚ) / 100000) else if p = 43 then ((25667 : ℚ) / 25000) else if p = 47 then ((49337 : ℚ) / 50000) else if p = 59 then ((6141 : ℚ) / 6250) else if p = 103 then ((101309 : ℚ) / 100000) else if p = 127 then ((25281 : ℚ) / 25000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 11, 13, 23, 29, 43, 47, 59, 103, 127} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_29 : padicValNat 3 (29 + 1) = 1 := v3_eq (r := 10) (by decide) (by norm_num)
  have hv3_43 : padicValNat 3 (43 + 1) = 0 := v3_eq (r := 44) (by decide) (by norm_num)
  have hv3_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv3_59 : padicValNat 3 (59 + 1) = 1 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_103 : padicValNat 3 (103 + 1) = 0 := v3_eq (r := 104) (by decide) (by norm_num)
  have hv3_127 : padicValNat 3 (127 + 1) = 0 := v3_eq (r := 128) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 11, 13, 23, 29, 43, 47, 59, 103, 127} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_29]; dsimp only [β, t]; norm_num
      · rw [hv3_43]; dsimp only [β, t]; norm_num
      · rw [hv3_47]; dsimp only [β, t]; norm_num
      · rw [hv3_59]; dsimp only [β, t]; norm_num
      · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_127]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 11, 13, 23, 29, 43, 47, 59, 103, 127} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hlt : p < 79
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 5 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 5) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 5 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 7 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 5 * k - 1 → (2 * 5 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_19 : 2 * 5 * k - 1 ≠ 19 := fun he => hn19 (by rwa [hpeq, he] at hp)
        have hsurv := sieve_kill_no19_5 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_19
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · rw [hv3_5]; dsimp only [β, t]; norm_num
        · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_5]
        refine far_step_t (N := 79) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 23
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 7 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 7) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 7 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_7 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_7]
        refine far_step_t (N := 23) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 76
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 11 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 11) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 11 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_11 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_11]
        refine far_step_t (N := 76) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 154
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 13 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 13) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 13 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 5 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_13 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_13]
        refine far_step_t (N := 154) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 463
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 29 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 29) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 29 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 7 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 29 * k - 1 → (2 * 29 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_29 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (173 + 1) = 1 := v3_eq (r := 58) (by decide) (by norm_num)
          rw [hv3_29, hβ_def 173 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (347 + 1) = 1 := v3_eq (r := 116) (by decide) (by norm_num)
          rw [hv3_29, hβ_def 347 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_29]
        refine far_step_t (N := 463) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 599
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 43 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 43) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 43 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_43 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (257 + 1) = 1 := v3_eq (r := 86) (by decide) (by norm_num)
        rw [hv3_43, hβ_def 257 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_43]
        refine far_step_t (N := 599) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 600
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 47 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 47) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 47 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_47 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (281 + 1) = 1 := v3_eq (r := 94) (by decide) (by norm_num)
          rw [hv3_47, hβ_def 281 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (563 + 1) = 1 := v3_eq (r := 188) (by decide) (by norm_num)
          rw [hv3_47, hβ_def 563 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_47]
        refine far_step_t (N := 600) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 599
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 59 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 59) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 59 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 5 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 59 * k - 1 → (2 * 59 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_59 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (353 + 1) = 1 := v3_eq (r := 118) (by decide) (by norm_num)
        rw [hv3_59, hβ_def 353 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_59]
        refine far_step_t (N := 599) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 599
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 103 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 103) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 103 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_103 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_103]
        refine far_step_t (N := 599) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 600
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 127 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 127) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 127 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no19_127 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_127]
        refine far_step_t (N := 600) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((7793 : ℚ) / 6250) * ((25281 : ℚ) / 25000)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((7793 : ℚ) / 6250) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((25281 : ℚ) / 25000) := by simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((7793 : ℚ) / 6250) * ((25281 : ℚ) / 25000)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((645739700758729 : ℚ) / 500000000000000) := by
    have hb_5 : β 5 = ((118519 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((53927 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((101033 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 23} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 53
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by decide : 5 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exact absurd (by decide : 11 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exact absurd (by decide : 23 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · dsimp only [β]; norm_num
          · omega
          · omega
          · omega
          · omega
        · have hteq : t = ((26 : ℚ) + 1) / (26 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 26) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_23]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 23} : Finset ℕ), β q = ((645739700758729 : ℚ) / 500000000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_23]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((7793 : ℚ) / 6250) * ((25281 : ℚ) / 25000)) * (2048 / 2047)) * ((645739700758729 : ℚ) / 500000000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((7793 : ℚ) / 6250) * ((25281 : ℚ) / 25000)) * (2048 / 2047)) * ((645739700758729 : ℚ) / 500000000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_no13_7 :
    ∀ k ∈ Finset.Icc 1 15, (2 * 7 * k - 1) < 223 → (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0) → 2 * 7 * k - 1 ≠ 13 → (2 * 7 * k) % 5 ≠ 0 → (2 * 7 * k) % 13 ≠ 0 → (2 * 7 * k) % 49 ≠ 0 → 2 * 7 * k - 1 ∈ ({41, 83, 167} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_11 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 11 * k - 1) < 76 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0) → 2 * 11 * k - 1 ∈ ({43} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_19 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 19 * k - 1) < 46 → (∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0) → 2 * 19 * k - 1 ∈ ({37} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_37 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 37 * k - 1) < 119 → (∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 37 * k - 1 → (2 * 37 * k - 1) % d ≠ 0) → 2 * 37 * k - 1 ∈ ({73} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_41 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 41 * k - 1) < 163 → (∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 41 * k - 1 → (2 * 41 * k - 1) % d ≠ 0) → 2 * 41 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_43 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 43 * k - 1) < 599 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0) → 2 * 43 * k - 1 ∈ ({257} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_47 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 47 * k - 1) < 600 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0) → 2 * 47 * k - 1 ∈ ({281, 563} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_73 :
    ∀ k ∈ Finset.Icc 1 4, (2 * 73 * k - 1) < 599 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 73 * k - 1 → (2 * 73 * k - 1) % d ≠ 0) → 2 * 73 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_83 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 83 * k - 1) < 331 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < 2 * 83 * k - 1 → (2 * 83 * k - 1) % d ≠ 0) → 2 * 83 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no13_127 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 127 * k - 1) < 600 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0) → 2 * 127 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_no13 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hm11 : 11 ∈ P') (hm19 : 19 ∈ P') (hn13 : 13 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 11, 23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm5
    · exact hm11
    · exact hm23
  have hS3sum : ∑ q ∈ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) = 3 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv11, hv23]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 1 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((27 : ℚ) / 26)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((127061 : ℚ) / 100000) else if p = 7 then ((28829 : ℚ) / 25000) else if p = 11 then ((53927 : ℚ) / 50000) else if p = 19 then ((27489 : ℚ) / 25000) else if p = 23 then ((101033 : ℚ) / 100000) else if p = 37 then ((52229 : ℚ) / 50000) else if p = 41 then ((99863 : ℚ) / 100000) else if p = 43 then ((25667 : ℚ) / 25000) else if p = 47 then ((49337 : ℚ) / 50000) else if p = 73 then ((101709 : ℚ) / 100000) else if p = 83 then ((3064 : ℚ) / 3125) else if p = 127 then ((25281 : ℚ) / 25000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 11, 19, 23, 37, 41, 43, 47, 73, 83, 127} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_19 : padicValNat 3 (19 + 1) = 0 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_37 : padicValNat 3 (37 + 1) = 0 := v3_eq (r := 38) (by decide) (by norm_num)
  have hv3_41 : padicValNat 3 (41 + 1) = 1 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_43 : padicValNat 3 (43 + 1) = 0 := v3_eq (r := 44) (by decide) (by norm_num)
  have hv3_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv3_73 : padicValNat 3 (73 + 1) = 0 := v3_eq (r := 74) (by decide) (by norm_num)
  have hv3_83 : padicValNat 3 (83 + 1) = 1 := v3_eq (r := 28) (by decide) (by norm_num)
  have hv3_127 : padicValNat 3 (127 + 1) = 0 := v3_eq (r := 128) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 11, 19, 23, 37, 41, 43, 47, 73, 83, 127} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_37]; dsimp only [β, t]; norm_num
      · rw [hv3_41]; dsimp only [β, t]; norm_num
      · rw [hv3_43]; dsimp only [β, t]; norm_num
      · rw [hv3_47]; dsimp only [β, t]; norm_num
      · rw [hv3_73]; dsimp only [β, t]; norm_num
      · rw [hv3_83]; dsimp only [β, t]; norm_num
      · rw [hv3_127]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 11, 19, 23, 37, 41, 43, 47, 73, 83, 127} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpeq : p = 19 := S3 5 (by norm_num) (by norm_num) (by simp; omega) p hp 19 hm19 hcd (by decide)
      subst hpeq
      rw [hv3_5]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 223
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 7 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 7) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 7 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 15 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 7 * k - 1 → (2 * 7 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_13 : 2 * 7 * k - 1 ≠ 13 := fun he => hn13 (by rwa [hpeq, he] at hp)
        have hmd_5 : (2 * 7 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 7 * (2 * k) = 2 * 7 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hbr_13 : (2 * 7 * k) % 13 ≠ 0 := by
          intro h; have hdvd : 13 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 7 * (2 * k) = 2 * 7 * k by ring])
          exact hn13 (S1 13 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd)
        have hsq_7 : (2 * 7 * k) % 49 ≠ 0 := by
          intro h; have hdvd : 7 * 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 7 * (2 * k) = 2 * 7 * k by ring])
          exact S6 7 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd
        have hsurv := sieve_kill_no13_7 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_13 hmd_5 hbr_13 hsq_7
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl | rfl
        · rw [hv3_7]; dsimp only [β, t]; norm_num
        · rw [hv3_7]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (167 + 1) = 1 := v3_eq (r := 56) (by decide) (by norm_num)
          rw [hv3_7, hβ_def 167 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_7]
        refine far_step_t (N := 223) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 76
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 11 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 11) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 11 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_11 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_11]
        refine far_step_t (N := 76) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 46
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 19 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 19) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 19 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_19 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_19]
        refine far_step_t (N := 46) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 119
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 37 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 37) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 37 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7] : List ℕ), d < 2 * 37 * k - 1 → (2 * 37 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_37 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_37]; dsimp only [β, t]; norm_num
      · rw [hv3_37]
        refine far_step_t (N := 119) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 163
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 41 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 41) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 41 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 41 * k - 1 → (2 * 41 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_41 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_41]
        refine far_step_t (N := 163) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 599
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 43 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 43) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 43 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_43 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (257 + 1) = 1 := v3_eq (r := 86) (by decide) (by norm_num)
        rw [hv3_43, hβ_def 257 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_43]
        refine far_step_t (N := 599) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 600
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 47 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 47) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 47 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_47 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (281 + 1) = 1 := v3_eq (r := 94) (by decide) (by norm_num)
          rw [hv3_47, hβ_def 281 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (563 + 1) = 1 := v3_eq (r := 188) (by decide) (by norm_num)
          rw [hv3_47, hβ_def 563 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_47]
        refine far_step_t (N := 600) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 599
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 73 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 73) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 73 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 4 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 73 * k - 1 → (2 * 73 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_73 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_73]
        refine far_step_t (N := 599) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 331
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 83 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 83) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 83 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < 2 * 83 * k - 1 → (2 * 83 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_83 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_83]
        refine far_step_t (N := 331) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 600
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 127 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 127) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 127 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no13_127 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_127]
        refine far_step_t (N := 600) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((28829 : ℚ) / 25000) * ((25281 : ℚ) / 25000)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((28829 : ℚ) / 25000) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((25281 : ℚ) / 25000) := by simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((28829 : ℚ) / 25000) * ((25281 : ℚ) / 25000)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((692279989859051 : ℚ) / 500000000000000) := by
    have hb_5 : β 5 = ((127061 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((53927 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((101033 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 23} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 53
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by decide : 5 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exact absurd (by decide : 11 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exact absurd (by decide : 23 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · dsimp only [β]; norm_num
          · omega
          · omega
          · omega
          · omega
        · have hteq : t = ((26 : ℚ) + 1) / (26 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 26) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_23]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 23} : Finset ℕ), β q = ((692279989859051 : ℚ) / 500000000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_23]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((28829 : ℚ) / 25000) * ((25281 : ℚ) / 25000)) * (2048 / 2047)) * ((692279989859051 : ℚ) / 500000000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((28829 : ℚ) / 25000) * ((25281 : ℚ) / 25000)) * (2048 / 2047)) * ((692279989859051 : ℚ) / 500000000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_no37_no43_11 :
    ∀ k ∈ Finset.Icc 1 17, (2 * 11 * k - 1) < 385 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0) → 2 * 11 * k - 1 ≠ 43 → (2 * 11 * k) % 5 ≠ 0 → (2 * 11 * k) % 7 ≠ 0 → (2 * 11 * k) % 121 ≠ 0 → (2 * 11 * k) % 9 ≠ 0 → 2 * 11 * k - 1 ∈ ({131, 263, 373} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_13 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 13 * k - 1) < 165 → (∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0) → 2 * 13 * k - 1 ∈ ({103} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_19 :
    ∀ k ∈ Finset.Icc 1 5, (2 * 19 * k - 1) < 220 → (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0) → 2 * 19 * k - 1 ≠ 37 → 2 * 19 * k - 1 ∈ ({113, 151} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_47 :
    ∀ k ∈ Finset.Icc 1 7, (2 * 47 * k - 1) < 749 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0) → 2 * 47 * k - 1 ∈ ({281, 563} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_103 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 103 * k - 1) < 799 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0) → 2 * 103 * k - 1 ∈ ({617} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_113 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 113 * k - 1) < 799 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 113 * k - 1 → (2 * 113 * k - 1) % d ≠ 0) → 2 * 113 * k - 1 ∈ ({677} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_127 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 127 * k - 1) < 800 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0) → 2 * 127 * k - 1 ∈ ({761} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_151 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 151 * k - 1) < 798 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0) → 2 * 151 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_no37_no43_373 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 373 * k - 1) < 798 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 373 * k - 1 → (2 * 373 * k - 1) % d ≠ 0) → 2 * 373 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_no37_no43 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hm11 : 11 ∈ P') (hm13 : 13 ∈ P') (hm19 : 19 ∈ P') (hn37 : 37 ∉ P') (hn43 : 43 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 11, 23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm5
    · exact hm11
    · exact hm23
  have hS3sum : ∑ q ∈ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) = 3 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv11, hv23]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 1 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((51 : ℚ) / 50)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((124973 : ℚ) / 100000) else if p = 7 then ((15573 : ℚ) / 12500) else if p = 11 then ((107509 : ℚ) / 100000) else if p = 13 then ((109011 : ℚ) / 100000) else if p = 19 then ((106227 : ℚ) / 100000) else if p = 23 then ((102861 : ℚ) / 100000) else if p = 47 then ((100393 : ℚ) / 100000) else if p = 103 then ((12653 : ℚ) / 12500) else if p = 113 then ((19831 : ℚ) / 20000) else if p = 127 then ((1263 : ℚ) / 1250) else if p = 151 then ((20183 : ℚ) / 20000) else if p = 373 then ((2513 : ℚ) / 2500) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 11, 13, 19, 23, 47, 103, 113, 127, 151, 373} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_19 : padicValNat 3 (19 + 1) = 0 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv3_103 : padicValNat 3 (103 + 1) = 0 := v3_eq (r := 104) (by decide) (by norm_num)
  have hv3_113 : padicValNat 3 (113 + 1) = 1 := v3_eq (r := 38) (by decide) (by norm_num)
  have hv3_127 : padicValNat 3 (127 + 1) = 0 := v3_eq (r := 128) (by decide) (by norm_num)
  have hv3_151 : padicValNat 3 (151 + 1) = 0 := v3_eq (r := 152) (by decide) (by norm_num)
  have hv3_373 : padicValNat 3 (373 + 1) = 0 := v3_eq (r := 374) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 11, 13, 19, 23, 47, 103, 113, 127, 151, 373} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_47]; dsimp only [β, t]; norm_num
      · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_113]; dsimp only [β, t]; norm_num
      · rw [hv3_127]; dsimp only [β, t]; norm_num
      · rw [hv3_151]; dsimp only [β, t]; norm_num
      · rw [hv3_373]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 11, 13, 19, 23, 47, 103, 113, 127, 151, 373} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpeq : p = 19 := S3 5 (by norm_num) (by norm_num) (by simp; omega) p hp 19 hm19 hcd (by decide)
      subst hpeq
      rw [hv3_5]; dsimp only [β, t]; norm_num
    · have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (by simp; omega) p hp 13 hm13 hcd (by decide)
      subst hpeq
      rw [hv3_7]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 385
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 11 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 11) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 11 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 17 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_43 : 2 * 11 * k - 1 ≠ 43 := fun he => hn43 (by rwa [hpeq, he] at hp)
        have hmd_5 : (2 * 11 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 11 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsq_11 : (2 * 11 * k) % 121 ≠ 0 := by
          intro h; have hdvd : 11 * 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          exact S6 11 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd
        have hp_notS3 : p ∉ ({5, 11, 23} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 11 * k) % 9 ≠ 0 := by
          intro h; have hdvd : 3 ^ (1 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_no37_no43_11 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_43 hmd_5 hmd_7 hsq_11 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl | rfl
        · have hvsp : padicValNat 3 (131 + 1) = 1 := v3_eq (r := 44) (by decide) (by norm_num)
          rw [hv3_11, hβ_def 131 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (263 + 1) = 1 := v3_eq (r := 88) (by decide) (by norm_num)
          rw [hv3_11, hβ_def 263 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_11]
        refine far_step_t (N := 385) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 165
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 13 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 13) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 13 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no37_no43_13 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_13]
        refine far_step_t (N := 165) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 220
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 19 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 19) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 19 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 5 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_37 : 2 * 19 * k - 1 ≠ 37 := fun he => hn37 (by rwa [hpeq, he] at hp)
        have hsurv := sieve_kill_no37_no43_19 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_37
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · rw [hv3_19]; dsimp only [β, t]; norm_num
        · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_19]
        refine far_step_t (N := 220) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 749
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 47 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 47) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 47 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 7 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no37_no43_47 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (281 + 1) = 1 := v3_eq (r := 94) (by decide) (by norm_num)
          rw [hv3_47, hβ_def 281 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (563 + 1) = 1 := v3_eq (r := 188) (by decide) (by norm_num)
          rw [hv3_47, hβ_def 563 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_47]
        refine far_step_t (N := 749) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 799
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 103 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 103) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 103 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no37_no43_103 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (617 + 1) = 1 := v3_eq (r := 206) (by decide) (by norm_num)
        rw [hv3_103, hβ_def 617 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_103]
        refine far_step_t (N := 799) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 799
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 113 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 113) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 113 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 113 * k - 1 → (2 * 113 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no37_no43_113 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (677 + 1) = 1 := v3_eq (r := 226) (by decide) (by norm_num)
        rw [hv3_113, hβ_def 677 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_113]
        refine far_step_t (N := 799) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 800
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 127 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 127) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 127 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no37_no43_127 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (761 + 1) = 1 := v3_eq (r := 254) (by decide) (by norm_num)
        rw [hv3_127, hβ_def 761 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_127]
        refine far_step_t (N := 800) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 798
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 151 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 151) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 151 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no37_no43_151 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_151]
        refine far_step_t (N := 798) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 798
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 373 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 373) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 373 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), d < 2 * 373 * k - 1 → (2 * 373 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_no37_no43_373 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_373]
        refine far_step_t (N := 798) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((15573 : ℚ) / 12500) * ((1263 : ℚ) / 1250)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((15573 : ℚ) / 12500) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((1263 : ℚ) / 1250) := by simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((15573 : ℚ) / 12500) * ((1263 : ℚ) / 1250)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((138744313355769069861 : ℚ) / 100000000000000000000) := by
    have hb_5 : β 5 = ((124973 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((107509 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((102861 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_47 : β 47 = ((100393 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 23, 47} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 101
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by decide : 5 ∈ ({5, 11, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 11 ∈ ({5, 11, 23, 47} : Finset ℕ)) hnot
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exact absurd (by decide : 23 ∈ ({5, 11, 23, 47} : Finset ℕ)) hnot
          · exact absurd (by decide : 47 ∈ ({5, 11, 23, 47} : Finset ℕ)) hnot
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (53 + 1) = 3 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (71 + 1) = 2 := v3_eq (r := 8) (by decide) (by norm_num)
            omega
          · omega
          · omega
        · have hteq : t = ((50 : ℚ) + 1) / (50 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 50) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_23]; norm_num
        · rw [hb_47]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 23, 47} : Finset ℕ), β q = ((138744313355769069861 : ℚ) / 100000000000000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_23, hb_47]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((15573 : ℚ) / 12500) * ((1263 : ℚ) / 1250)) * (2048 / 2047)) * ((138744313355769069861 : ℚ) / 100000000000000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((15573 : ℚ) / 12500) * ((1263 : ℚ) / 1250)) * (2048 / 2047)) * ((138744313355769069861 : ℚ) / 100000000000000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_43_no37_no47_13 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 13 * k - 1) < 169 → (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0) → 2 * 13 * k - 1 ∈ ({103} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_19 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 19 * k - 1) < 263 → (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0) → 2 * 19 * k - 1 ≠ 37 → 2 * 19 * k - 1 ∈ ({113, 151, 227} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_43 :
    ∀ k ∈ Finset.Icc 1 23, (2 * 43 * k - 1) < 2000 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0) → (2 * 43 * k) % 5 ≠ 0 → (2 * 43 * k) % 7 ≠ 0 → (2 * 43 * k) % 13 ≠ 0 → (2 * 43 * k) % 9 ≠ 0 → 2 * 43 * k - 1 ∈ ({257, 1031} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_103 :
    ∀ k ∈ Finset.Icc 1 4, (2 * 103 * k - 1) < 899 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0) → 2 * 103 * k - 1 ∈ ({617, 823} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_113 :
    ∀ k ∈ Finset.Icc 1 8, (2 * 113 * k - 1) < 1981 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 113 * k - 1 → (2 * 113 * k - 1) % d ≠ 0) → (2 * 113 * k) % 5 ≠ 0 → 2 * 113 * k - 1 ∈ ({677} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_127 :
    ∀ k ∈ Finset.Icc 1 7, (2 * 127 * k - 1) < 1986 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0) → (2 * 127 * k) % 7 ≠ 0 → 2 * 127 * k - 1 ∈ ({761, 1523} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_151 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 151 * k - 1) < 2000 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0) → 2 * 151 * k - 1 ∈ ({1811} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_191 :
    ∀ k ∈ Finset.Icc 1 5, (2 * 191 * k - 1) < 1998 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 191 * k - 1 → (2 * 191 * k - 1) % d ≠ 0) → 2 * 191 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_257 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 257 * k - 1) < 1992 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 257 * k - 1 → (2 * 257 * k - 1) % d ≠ 0) → 2 * 257 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_no37_no47_823 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 823 * k - 1) < 1994 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 823 * k - 1 → (2 * 823 * k - 1) % d ≠ 0) → 2 * 823 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_43_no37_no47 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hm11 : 11 ∈ P') (hm13 : 13 ∈ P') (hm19 : 19 ∈ P') (hm43 : 43 ∈ P') (hn37 : 37 ∉ P') (hn47 : 47 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 11, 23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm5
    · exact hm11
    · exact hm23
  have hS3sum : ∑ q ∈ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) = 3 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv11, hv23]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 1 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((101 : ℚ) / 100)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((126021 : ℚ) / 100000) else if p = 7 then ((2491 : ℚ) / 2000) else if p = 11 then ((55317 : ℚ) / 50000) else if p = 13 then ((108981 : ℚ) / 100000) else if p = 19 then ((106067 : ℚ) / 100000) else if p = 23 then ((2597 : ℚ) / 2500) else if p = 43 then ((25607 : ℚ) / 25000) else if p = 103 then ((25299 : ℚ) / 25000) else if p = 113 then ((99987 : ℚ) / 100000) else if p = 127 then ((100889 : ℚ) / 100000) else if p = 151 then ((100763 : ℚ) / 100000) else if p = 191 then ((24907 : ℚ) / 25000) else if p = 257 then ((19899 : ℚ) / 20000) else if p = 823 then ((50111 : ℚ) / 50000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 11, 13, 19, 23, 43, 103, 113, 127, 151, 191, 257, 823} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_19 : padicValNat 3 (19 + 1) = 0 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_43 : padicValNat 3 (43 + 1) = 0 := v3_eq (r := 44) (by decide) (by norm_num)
  have hv3_103 : padicValNat 3 (103 + 1) = 0 := v3_eq (r := 104) (by decide) (by norm_num)
  have hv3_113 : padicValNat 3 (113 + 1) = 1 := v3_eq (r := 38) (by decide) (by norm_num)
  have hv3_127 : padicValNat 3 (127 + 1) = 0 := v3_eq (r := 128) (by decide) (by norm_num)
  have hv3_151 : padicValNat 3 (151 + 1) = 0 := v3_eq (r := 152) (by decide) (by norm_num)
  have hv3_191 : padicValNat 3 (191 + 1) = 1 := v3_eq (r := 64) (by decide) (by norm_num)
  have hv3_257 : padicValNat 3 (257 + 1) = 1 := v3_eq (r := 86) (by decide) (by norm_num)
  have hv3_823 : padicValNat 3 (823 + 1) = 0 := v3_eq (r := 824) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 11, 13, 19, 23, 43, 103, 113, 127, 151, 191, 257, 823} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_43]; dsimp only [β, t]; norm_num
      · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_113]; dsimp only [β, t]; norm_num
      · rw [hv3_127]; dsimp only [β, t]; norm_num
      · rw [hv3_151]; dsimp only [β, t]; norm_num
      · rw [hv3_191]; dsimp only [β, t]; norm_num
      · rw [hv3_257]; dsimp only [β, t]; norm_num
      · rw [hv3_823]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 11, 13, 19, 23, 43, 103, 113, 127, 151, 191, 257, 823} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpeq : p = 19 := S3 5 (by norm_num) (by norm_num) (by simp; omega) p hp 19 hm19 hcd (by decide)
      subst hpeq
      rw [hv3_5]; dsimp only [β, t]; norm_num
    · have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (by simp; omega) p hp 13 hm13 hcd (by decide)
      subst hpeq
      rw [hv3_7]; dsimp only [β, t]; norm_num
    · have hpeq : p = 43 := S3 11 (by norm_num) (by norm_num) (by simp; omega) p hp 43 hm43 hcd (by decide)
      subst hpeq
      rw [hv3_11]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 169
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 13 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 13) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 13 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_no37_no47_13 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_13]
        refine far_step_t (N := 169) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 263
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 19 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 19) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 19 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_37 : 2 * 19 * k - 1 ≠ 37 := fun he => hn37 (by rwa [hpeq, he] at hp)
        have hsurv := sieve_kill_43_no37_no47_19 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_37
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl | rfl
        · rw [hv3_19]; dsimp only [β, t]; norm_num
        · rw [hv3_19]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (227 + 1) = 1 := v3_eq (r := 76) (by decide) (by norm_num)
          rw [hv3_19, hβ_def 227 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_19]
        refine far_step_t (N := 263) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 2000
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 43 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 43) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 43 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 23 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_5 : (2 * 43 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 43 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_13 : (2 * 43 * k) % 13 ≠ 0 := by
          intro h; have hdvd : 13 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 13 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hp_notS3 : p ∉ ({5, 11, 23} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 43 * k) % 9 ≠ 0 := by
          intro h; have hdvd : 3 ^ (1 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_no37_no47_43 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_5 hmd_7 hmd_13 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · rw [hv3_43]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (1031 + 1) = 1 := v3_eq (r := 344) (by decide) (by norm_num)
          rw [hv3_43, hβ_def 1031 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_43]
        refine far_step_t (N := 2000) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 899
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 103 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 103) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 103 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 4 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_no37_no47_103 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (617 + 1) = 1 := v3_eq (r := 206) (by decide) (by norm_num)
          rw [hv3_103, hβ_def 617 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_103]
        refine far_step_t (N := 899) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1981
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 113 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 113) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 113 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 8 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 113 * k - 1 → (2 * 113 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_5 : (2 * 113 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 113 * (2 * k) = 2 * 113 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsurv := sieve_kill_43_no37_no47_113 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_5
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (677 + 1) = 1 := v3_eq (r := 226) (by decide) (by norm_num)
        rw [hv3_113, hβ_def 677 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_113]
        refine far_step_t (N := 1981) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1986
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 127 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 127) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 127 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 7 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_7 : (2 * 127 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 127 * (2 * k) = 2 * 127 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsurv := sieve_kill_43_no37_no47_127 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_7
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (761 + 1) = 1 := v3_eq (r := 254) (by decide) (by norm_num)
          rw [hv3_127, hβ_def 761 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (1523 + 1) = 1 := v3_eq (r := 508) (by decide) (by norm_num)
          rw [hv3_127, hβ_def 1523 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_127]
        refine far_step_t (N := 1986) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 2000
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 151 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 151) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 151 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_no37_no47_151 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        have hvsp : padicValNat 3 (1811 + 1) = 1 := v3_eq (r := 604) (by decide) (by norm_num)
        rw [hv3_151, hβ_def 1811 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_151]
        refine far_step_t (N := 2000) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1998
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 191 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 191) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 191 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 5 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 191 * k - 1 → (2 * 191 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_no37_no47_191 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_191]
        refine far_step_t (N := 1998) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1992
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 257 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 257) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 257 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 257 * k - 1 → (2 * 257 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_no37_no47_257 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_257]
        refine far_step_t (N := 1992) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1994
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 823 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 823) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 823 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 823 * k - 1 → (2 * 823 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_no37_no47_823 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_823]
        refine far_step_t (N := 1994) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((2491 : ℚ) / 2000) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((100889 : ℚ) / 100000) := by simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((18103956197229 : ℚ) / 12500000000000) := by
    have hb_5 : β 5 = ((126021 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((55317 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((2597 : ℚ) / 2500) := by dsimp only [β]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 23} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 201
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by decide : 5 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exact absurd (by decide : 11 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exact absurd (by decide : 23 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exact absurd hqP hn47
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (53 + 1) = 3 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (71 + 1) = 2 := v3_eq (r := 8) (by decide) (by norm_num)
            omega
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (107 + 1) = 3 := v3_eq (r := 4) (by decide) (by norm_num)
            omega
          · dsimp only [β]; norm_num
        · have hteq : t = ((100 : ℚ) + 1) / (100 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 100) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_23]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 23} : Finset ℕ), β q = ((18103956197229 : ℚ) / 12500000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_23]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047)) * ((18103956197229 : ℚ) / 12500000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047)) * ((18103956197229 : ℚ) / 12500000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_43_47_no37_no103_13 :
    ∀ k ∈ Finset.Icc 1 54, (2 * 13 * k - 1) < 1421 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0) → 2 * 13 * k - 1 ≠ 103 → (2 * 13 * k) % 5 ≠ 0 → (2 * 13 * k) % 7 ≠ 0 → (2 * 13 * k) % 11 ≠ 0 → (2 * 13 * k) % 17 ≠ 0 → (2 * 13 * k) % 169 ≠ 0 → (2 * 13 * k) % 3 ≠ 0 → 2 * 13 * k - 1 ∈ ({1117} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_19 :
    ∀ k ∈ Finset.Icc 1 7, (2 * 19 * k - 1) < 282 → (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0) → 2 * 19 * k - 1 ≠ 37 → (2 * 19 * k) % 3 ≠ 0 → 2 * 19 * k - 1 ∈ ({151} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_43 :
    ∀ k ∈ Finset.Icc 1 46, (2 * 43 * k - 1) < 3982 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0) → (2 * 43 * k) % 5 ≠ 0 → (2 * 43 * k) % 7 ≠ 0 → (2 * 43 * k) % 11 ≠ 0 → (2 * 43 * k) % 13 ≠ 0 → (2 * 43 * k) % 37 ≠ 0 → (2 * 43 * k) % 1849 ≠ 0 → (2 * 43 * k) % 3 ≠ 0 → 2 * 43 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_47 :
    ∀ k ∈ Finset.Icc 1 11, (2 * 47 * k - 1) < 1086 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0) → (2 * 47 * k) % 11 ≠ 0 → (2 * 47 * k) % 3 ≠ 0 → 2 * 47 * k - 1 ∈ ({751} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_127 :
    ∀ k ∈ Finset.Icc 1 15, (2 * 127 * k - 1) < 3985 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0) → (2 * 127 * k) % 5 ≠ 0 → (2 * 127 * k) % 7 ≠ 0 → (2 * 127 * k) % 13 ≠ 0 → (2 * 127 * k) % 3 ≠ 0 → 2 * 127 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_151 :
    ∀ k ∈ Finset.Icc 1 13, (2 * 151 * k - 1) < 3969 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0) → (2 * 151 * k) % 5 ≠ 0 → (2 * 151 * k) % 7 ≠ 0 → (2 * 151 * k) % 3 ≠ 0 → 2 * 151 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_367 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 367 * k - 1) < 1071 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 367 * k - 1 → (2 * 367 * k - 1) % d ≠ 0) → 2 * 367 * k - 1 ∈ ({733} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_733 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 733 * k - 1) < 3961 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 733 * k - 1 → (2 * 733 * k - 1) % d ≠ 0) → 2 * 733 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_751 :
    ∀ k ∈ Finset.Icc 1 2, (2 * 751 * k - 1) < 3940 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 751 * k - 1 → (2 * 751 * k - 1) % d ≠ 0) → 2 * 751 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_no37_no103_1117 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 1117 * k - 1) < 3967 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 1117 * k - 1 → (2 * 1117 * k - 1) % d ≠ 0) → 2 * 1117 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_43_47_no37_no103 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hm11 : 11 ∈ P') (hm13 : 13 ∈ P') (hm19 : 19 ∈ P') (hm43 : 43 ∈ P') (hm47 : 47 ∈ P') (hn37 : 37 ∉ P') (hn103 : 103 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 11, 23, 47} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hm5
    · exact hm11
    · exact hm23
    · exact hm47
  have hS3sum : ∑ q ∈ ({5, 11, 23, 47} : Finset ℕ), padicValNat 3 (q + 1) = 4 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    have hv47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv11, hv23, hv47]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 11, 23, 47} : Finset ℕ), padicValNat 3 (q + 1) ≤ 0 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := (1 : ℚ)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((127217 : ℚ) / 100000) else if p = 7 then ((123251 : ℚ) / 100000) else if p = 11 then ((27921 : ℚ) / 25000) else if p = 13 then ((26961 : ℚ) / 25000) else if p = 19 then ((53007 : ℚ) / 50000) else if p = 23 then ((26207 : ℚ) / 25000) else if p = 43 then ((102377 : ℚ) / 100000) else if p = 47 then ((25579 : ℚ) / 25000) else if p = 127 then ((50419 : ℚ) / 50000) else if p = 151 then ((100713 : ℚ) / 100000) else if p = 367 then ((5023 : ℚ) / 5000) else if p = 733 then ((100187 : ℚ) / 100000) else if p = 751 then ((12523 : ℚ) / 12500) else if p = 1117 then ((5007 : ℚ) / 5000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 11, 13, 19, 23, 43, 47, 127, 151, 367, 733, 751, 1117} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_19 : padicValNat 3 (19 + 1) = 0 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_43 : padicValNat 3 (43 + 1) = 0 := v3_eq (r := 44) (by decide) (by norm_num)
  have hv3_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv3_127 : padicValNat 3 (127 + 1) = 0 := v3_eq (r := 128) (by decide) (by norm_num)
  have hv3_151 : padicValNat 3 (151 + 1) = 0 := v3_eq (r := 152) (by decide) (by norm_num)
  have hv3_367 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
  have hv3_733 : padicValNat 3 (733 + 1) = 0 := v3_eq (r := 734) (by decide) (by norm_num)
  have hv3_751 : padicValNat 3 (751 + 1) = 0 := v3_eq (r := 752) (by decide) (by norm_num)
  have hv3_1117 : padicValNat 3 (1117 + 1) = 0 := v3_eq (r := 1118) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 11, 13, 19, 23, 43, 47, 127, 151, 367, 733, 751, 1117} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_43]; dsimp only [β, t]; norm_num
      · rw [hv3_47]; dsimp only [β, t]; norm_num
      · rw [hv3_127]; dsimp only [β, t]; norm_num
      · rw [hv3_151]; dsimp only [β, t]; norm_num
      · rw [hv3_367]; dsimp only [β, t]; norm_num
      · rw [hv3_733]; dsimp only [β, t]; norm_num
      · rw [hv3_751]; dsimp only [β, t]; norm_num
      · rw [hv3_1117]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 11, 13, 19, 23, 43, 47, 127, 151, 367, 733, 751, 1117} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpeq : p = 19 := S3 5 (by norm_num) (by norm_num) (by simp; omega) p hp 19 hm19 hcd (by decide)
      subst hpeq
      rw [hv3_5]; dsimp only [β, t]; norm_num
    · have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (by simp; omega) p hp 13 hm13 hcd (by decide)
      subst hpeq
      rw [hv3_7]; dsimp only [β, t]; norm_num
    · have hpeq : p = 43 := S3 11 (by norm_num) (by norm_num) (by simp; omega) p hp 43 hm43 hcd (by decide)
      subst hpeq
      rw [hv3_11]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1421
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 13 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 13) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 13 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 54 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_103 : 2 * 13 * k - 1 ≠ 103 := fun he => hn103 (by rwa [hpeq, he] at hp)
        have hmd_5 : (2 * 13 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 13 * (2 * k) = 2 * 13 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 13 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 13 * (2 * k) = 2 * 13 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_11 : (2 * 13 * k) % 11 ≠ 0 := by
          intro h; have hdvd : 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 13 * (2 * k) = 2 * 13 * k by ring])
          have hle := hmin 11 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hbr_17 : (2 * 13 * k) % 17 ≠ 0 := by
          intro h; have hdvd : 17 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 13 * (2 * k) = 2 * 13 * k by ring])
          have hrP : 17 ∈ P' := S1 17 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd
          have hr_not : 17 ∉ ({5, 11, 23, 47} : Finset ℕ) := by decide
          have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hrP, hr_not⟩)
          have hv1 : 1 ≤ padicValNat 3 (17 + 1) := one_le_v3_of_dvd (by omega) (by decide)
          omega
        have hsq_13 : (2 * 13 * k) % 169 ≠ 0 := by
          intro h; have hdvd : 13 * 13 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 13 * (2 * k) = 2 * 13 * k by ring])
          exact S6 13 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 13 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 13 * (2 * k) = 2 * 13 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_no37_no103_13 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_103 hmd_5 hmd_7 hmd_11 hbr_17 hsq_13 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_13]
        refine far_step_t (N := 1421) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 282
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 19 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 19) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 19 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 7 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_37 : 2 * 19 * k - 1 ≠ 37 := fun he => hn37 (by rwa [hpeq, he] at hp)
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 19 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 19 * (2 * k) = 2 * 19 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_no37_no103_19 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_37 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_19]
        refine far_step_t (N := 282) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      rw [hv3_23]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 3982
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 43 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 43) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 43 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 46 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_5 : (2 * 43 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 43 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_11 : (2 * 43 * k) % 11 ≠ 0 := by
          intro h; have hdvd : 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 11 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_13 : (2 * 43 * k) % 13 ≠ 0 := by
          intro h; have hdvd : 13 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 13 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_37 : (2 * 43 * k) % 37 ≠ 0 := by
          intro h; have hdvd : 37 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 37 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsq_43 : (2 * 43 * k) % 1849 ≠ 0 := by
          intro h; have hdvd : 43 * 43 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          exact S6 43 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 43 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_no37_no103_43 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_5 hmd_7 hmd_11 hmd_13 hmd_37 hsq_43 hv3k
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_43]
        refine far_step_t (N := 3982) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1086
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 47 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 47) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 47 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 11 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_11 : (2 * 47 * k) % 11 ≠ 0 := by
          intro h; have hdvd : 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 47 * (2 * k) = 2 * 47 * k by ring])
          have hle := hmin 11 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 47 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 47 * (2 * k) = 2 * 47 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_no37_no103_47 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_11 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_47]; dsimp only [β, t]; norm_num
      · rw [hv3_47]
        refine far_step_t (N := 1086) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 3985
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 127 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 127) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 127 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 15 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_5 : (2 * 127 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 127 * (2 * k) = 2 * 127 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 127 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 127 * (2 * k) = 2 * 127 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_13 : (2 * 127 * k) % 13 ≠ 0 := by
          intro h; have hdvd : 13 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 127 * (2 * k) = 2 * 127 * k by ring])
          have hle := hmin 13 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 127 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 127 * (2 * k) = 2 * 127 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_no37_no103_127 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_5 hmd_7 hmd_13 hv3k
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_127]
        refine far_step_t (N := 3985) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 3969
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 151 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 151) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 151 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 13 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_5 : (2 * 151 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 151 * (2 * k) = 2 * 151 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 151 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 151 * (2 * k) = 2 * 151 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 151 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 151 * (2 * k) = 2 * 151 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_no37_no103_151 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_5 hmd_7 hv3k
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_151]
        refine far_step_t (N := 3969) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1071
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 367 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 367) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 367 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 367 * k - 1 → (2 * 367 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_47_no37_no103_367 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_367]; dsimp only [β, t]; norm_num
      · rw [hv3_367]
        refine far_step_t (N := 1071) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 3961
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 733 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 733) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 733 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 733 * k - 1 → (2 * 733 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_47_no37_no103_733 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_733]
        refine far_step_t (N := 3961) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 3940
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 751 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 751) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 751 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 2 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 751 * k - 1 → (2 * 751 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_47_no37_no103_751 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_751]
        refine far_step_t (N := 3940) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 3967
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 1117 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 1117) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 1117 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ), d < 2 * 1117 * k - 1 → (2 * 1117 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_47_no37_no103_1117 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_1117]
        refine far_step_t (N := 3967) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((123251 : ℚ) / 100000) * ((50419 : ℚ) / 50000)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((123251 : ℚ) / 100000) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((50419 : ℚ) / 50000) := by simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((123251 : ℚ) / 100000) * ((50419 : ℚ) / 50000)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((2381096459066292021 : ℚ) / 1562500000000000000) := by
    have hb_5 : β 5 = ((127217 : ℚ) / 100000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((27921 : ℚ) / 25000) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((26207 : ℚ) / 25000) := by dsimp only [β]; norm_num
    have hb_47 : β 47 = ((25579 : ℚ) / 25000) := by dsimp only [β]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 23, 47} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        exfalso
        have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, hnot⟩)
        have hv1 : 1 ≤ padicValNat 3 (q + 1) := one_le_v3_of_dvd (by omega) hq3
        omega)
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_23]; norm_num
        · rw [hb_47]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 23, 47} : Finset ℕ), β q = ((2381096459066292021 : ℚ) / 1562500000000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_23, hb_47]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((123251 : ℚ) / 100000) * ((50419 : ℚ) / 50000)) * (2048 / 2047)) * ((2381096459066292021 : ℚ) / 1562500000000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((123251 : ℚ) / 100000) * ((50419 : ℚ) / 50000)) * (2048 / 2047)) * ((2381096459066292021 : ℚ) / 1562500000000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_43_47_103_no37_no127_19 :
    ∀ k ∈ Finset.Icc 1 7, (2 * 19 * k - 1) < 285 → (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0) → 2 * 19 * k - 1 ≠ 37 → (2 * 19 * k) % 3 ≠ 0 → 2 * 19 * k - 1 ∈ ({151} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_43 :
    ∀ k ∈ Finset.Icc 1 57, (2 * 43 * k - 1) < 4943 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0) → (2 * 43 * k) % 5 ≠ 0 → (2 * 43 * k) % 7 ≠ 0 → (2 * 43 * k) % 11 ≠ 0 → (2 * 43 * k) % 13 ≠ 0 → (2 * 43 * k) % 37 ≠ 0 → (2 * 43 * k) % 1849 ≠ 0 → (2 * 43 * k) % 3 ≠ 0 → 2 * 43 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_47 :
    ∀ k ∈ Finset.Icc 1 12, (2 * 47 * k - 1) < 1147 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0) → (2 * 47 * k) % 11 ≠ 0 → (2 * 47 * k) % 3 ≠ 0 → 2 * 47 * k - 1 ∈ ({751} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_103 :
    ∀ k ∈ Finset.Icc 1 5, (2 * 103 * k - 1) < 1232 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0) → (2 * 103 * k) % 3 ≠ 0 → 2 * 103 * k - 1 ∈ ({823} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_151 :
    ∀ k ∈ Finset.Icc 1 15, (2 * 151 * k - 1) < 4824 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0) → (2 * 151 * k) % 5 ≠ 0 → (2 * 151 * k) % 7 ≠ 0 → (2 * 151 * k) % 3 ≠ 0 → 2 * 151 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_367 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 367 * k - 1) < 1131 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 367 * k - 1 → (2 * 367 * k - 1) % d ≠ 0) → 2 * 367 * k - 1 ∈ ({733} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_733 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 733 * k - 1) < 4937 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 733 * k - 1 → (2 * 733 * k - 1) % d ≠ 0) → (2 * 733 * k) % 3 ≠ 0 → 2 * 733 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_751 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 751 * k - 1) < 4905 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 751 * k - 1 → (2 * 751 * k - 1) % d ≠ 0) → 2 * 751 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_43_47_103_no37_no127_823 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 823 * k - 1) < 4947 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 823 * k - 1 → (2 * 823 * k - 1) % d ≠ 0) → (2 * 823 * k) % 3 ≠ 0 → 2 * 823 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_43_47_103_no37_no127 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hm11 : 11 ∈ P') (hm13 : 13 ∈ P') (hm19 : 19 ∈ P') (hm43 : 43 ∈ P') (hm47 : 47 ∈ P') (hm103 : 103 ∈ P') (hn37 : 37 ∉ P') (hn127 : 127 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 11, 23, 47} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hm5
    · exact hm11
    · exact hm23
    · exact hm47
  have hS3sum : ∑ q ∈ ({5, 11, 23, 47} : Finset ℕ), padicValNat 3 (q + 1) = 4 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    have hv47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv11, hv23, hv47]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 11, 23, 47} : Finset ℕ), padicValNat 3 (q + 1) ≤ 0 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := (1 : ℚ)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((63603 : ℚ) / 50000) else if p = 7 then ((4979 : ℚ) / 4000) else if p = 11 then ((55837 : ℚ) / 50000) else if p = 13 then ((21783 : ℚ) / 20000) else if p = 19 then ((21201 : ℚ) / 20000) else if p = 23 then ((52409 : ℚ) / 50000) else if p = 43 then ((102367 : ℚ) / 100000) else if p = 47 then ((51153 : ℚ) / 50000) else if p = 103 then ((20227 : ℚ) / 20000) else if p = 151 then ((3147 : ℚ) / 3125) else if p = 367 then ((2009 : ℚ) / 2000) else if p = 733 then ((100177 : ℚ) / 100000) else if p = 751 then ((50087 : ℚ) / 50000) else if p = 823 then ((50081 : ℚ) / 50000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 11, 13, 19, 23, 43, 47, 103, 151, 367, 733, 751, 823} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_19 : padicValNat 3 (19 + 1) = 0 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_43 : padicValNat 3 (43 + 1) = 0 := v3_eq (r := 44) (by decide) (by norm_num)
  have hv3_47 : padicValNat 3 (47 + 1) = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv3_103 : padicValNat 3 (103 + 1) = 0 := v3_eq (r := 104) (by decide) (by norm_num)
  have hv3_151 : padicValNat 3 (151 + 1) = 0 := v3_eq (r := 152) (by decide) (by norm_num)
  have hv3_367 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
  have hv3_733 : padicValNat 3 (733 + 1) = 0 := v3_eq (r := 734) (by decide) (by norm_num)
  have hv3_751 : padicValNat 3 (751 + 1) = 0 := v3_eq (r := 752) (by decide) (by norm_num)
  have hv3_823 : padicValNat 3 (823 + 1) = 0 := v3_eq (r := 824) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 11, 13, 19, 23, 43, 47, 103, 151, 367, 733, 751, 823} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_43]; dsimp only [β, t]; norm_num
      · rw [hv3_47]; dsimp only [β, t]; norm_num
      · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_151]; dsimp only [β, t]; norm_num
      · rw [hv3_367]; dsimp only [β, t]; norm_num
      · rw [hv3_733]; dsimp only [β, t]; norm_num
      · rw [hv3_751]; dsimp only [β, t]; norm_num
      · rw [hv3_823]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 11, 13, 19, 23, 43, 47, 103, 151, 367, 733, 751, 823} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpeq : p = 19 := S3 5 (by norm_num) (by norm_num) (by simp; omega) p hp 19 hm19 hcd (by decide)
      subst hpeq
      rw [hv3_5]; dsimp only [β, t]; norm_num
    · have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (by simp; omega) p hp 13 hm13 hcd (by decide)
      subst hpeq
      rw [hv3_7]; dsimp only [β, t]; norm_num
    · have hpeq : p = 43 := S3 11 (by norm_num) (by norm_num) (by simp; omega) p hp 43 hm43 hcd (by decide)
      subst hpeq
      rw [hv3_11]; dsimp only [β, t]; norm_num
    · have hpeq : p = 103 := S3 13 (by norm_num) (by norm_num) (by simp; omega) p hp 103 hm103 hcd (by decide)
      subst hpeq
      rw [hv3_13]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 285
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 19 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 19) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 19 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 7 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 19 * k - 1 → (2 * 19 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_37 : 2 * 19 * k - 1 ≠ 37 := fun he => hn37 (by rwa [hpeq, he] at hp)
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 19 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 19 * (2 * k) = 2 * 19 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_103_no37_no127_19 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_37 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_19]
        refine far_step_t (N := 285) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      rw [hv3_23]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 4943
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 43 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 43) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 43 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 57 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 43 * k - 1 → (2 * 43 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_5 : (2 * 43 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 43 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_11 : (2 * 43 * k) % 11 ≠ 0 := by
          intro h; have hdvd : 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 11 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_13 : (2 * 43 * k) % 13 ≠ 0 := by
          intro h; have hdvd : 13 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 13 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_37 : (2 * 43 * k) % 37 ≠ 0 := by
          intro h; have hdvd : 37 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          have hle := hmin 37 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsq_43 : (2 * 43 * k) % 1849 ≠ 0 := by
          intro h; have hdvd : 43 * 43 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          exact S6 43 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 43 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 43 * (2 * k) = 2 * 43 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_103_no37_no127_43 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_5 hmd_7 hmd_11 hmd_13 hmd_37 hsq_43 hv3k
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_43]
        refine far_step_t (N := 4943) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1147
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 47 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 47) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 47 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 12 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 47 * k - 1 → (2 * 47 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_11 : (2 * 47 * k) % 11 ≠ 0 := by
          intro h; have hdvd : 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 47 * (2 * k) = 2 * 47 * k by ring])
          have hle := hmin 11 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 47 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 47 * (2 * k) = 2 * 47 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_103_no37_no127_47 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_11 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_47]; dsimp only [β, t]; norm_num
      · rw [hv3_47]
        refine far_step_t (N := 1147) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1232
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 103 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 103) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 103 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 5 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 103 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 103 * (2 * k) = 2 * 103 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_103_no37_no127_103 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_103]
        refine far_step_t (N := 1232) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 4824
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 151 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 151) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 151 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 15 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 151 * k - 1 → (2 * 151 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_5 : (2 * 151 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 151 * (2 * k) = 2 * 151 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 151 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 151 * (2 * k) = 2 * 151 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 151 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 151 * (2 * k) = 2 * 151 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_103_no37_no127_151 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_5 hmd_7 hv3k
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_151]
        refine far_step_t (N := 4824) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1131
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 367 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 367) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 367 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < 2 * 367 * k - 1 → (2 * 367 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_47_103_no37_no127_367 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_367]; dsimp only [β, t]; norm_num
      · rw [hv3_367]
        refine far_step_t (N := 1131) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 4937
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 733 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 733) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 733 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 733 * k - 1 → (2 * 733 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 733 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 733 * (2 * k) = 2 * 733 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_103_no37_no127_733 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hv3k
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_733]
        refine far_step_t (N := 4937) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 4905
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 751 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 751) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 751 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 751 * k - 1 → (2 * 751 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_43_47_103_no37_no127_751 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_751]
        refine far_step_t (N := 4905) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 4947
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 823 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 823) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 823 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ), d < 2 * 823 * k - 1 → (2 * 823 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hp_notS3 : p ∉ ({5, 11, 23, 47} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 823 * k) % 3 ≠ 0 := by
          intro h; have hdvd : 3 ^ (0 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 823 * (2 * k) = 2 * 823 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_43_47_103_no37_no127_823 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hv3k
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_823]
        refine far_step_t (N := 4947) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((4979 : ℚ) / 4000) * (1 : ℚ)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31, 127} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31, 127} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP), fun e => hn127 (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31, 127} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31, 127} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((4979 : ℚ) / 4000) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31, 127} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = (1 : ℚ) := by simp only [βM, show (127 : ℕ) ∈ ({3, 31, 127} : Finset ℕ) by decide, if_true]
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31, 127} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP), fun e => hn127 (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((4979 : ℚ) / 4000) * (1 : ℚ)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((9520870533061757247 : ℚ) / 6250000000000000000) := by
    have hb_5 : β 5 = ((63603 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((55837 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((52409 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hb_47 : β 47 = ((51153 : ℚ) / 50000) := by dsimp only [β]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 23, 47} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        exfalso
        have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, hnot⟩)
        have hv1 : 1 ≤ padicValNat 3 (q + 1) := one_le_v3_of_dvd (by omega) hq3
        omega)
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_23]; norm_num
        · rw [hb_47]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 23, 47} : Finset ℕ), β q = ((9520870533061757247 : ℚ) / 6250000000000000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_23, hb_47]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((4979 : ℚ) / 4000) * (1 : ℚ)) * (2048 / 2047)) * ((9520870533061757247 : ℚ) / 6250000000000000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((4979 : ℚ) / 4000) * (1 : ℚ)) * (2048 / 2047)) * ((9520870533061757247 : ℚ) / 6250000000000000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

private theorem sieve_kill_37_no43_no47_no73_11 :
    ∀ k ∈ Finset.Icc 1 16, (2 * 11 * k - 1) < 373 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0) → 2 * 11 * k - 1 ≠ 43 → (2 * 11 * k) % 5 ≠ 0 → (2 * 11 * k) % 7 ≠ 0 → (2 * 11 * k) % 121 ≠ 0 → (2 * 11 * k) % 9 ≠ 0 → 2 * 11 * k - 1 ∈ ({131, 263} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_13 :
    ∀ k ∈ Finset.Icc 1 6, (2 * 13 * k - 1) < 169 → (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0) → 2 * 13 * k - 1 ∈ ({103} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_37 :
    ∀ k ∈ Finset.Icc 1 26, (2 * 37 * k - 1) < 1990 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 37 * k - 1 → (2 * 37 * k - 1) % d ≠ 0) → 2 * 37 * k - 1 ≠ 73 → (2 * 37 * k) % 5 ≠ 0 → (2 * 37 * k) % 7 ≠ 0 → (2 * 37 * k) % 11 ≠ 0 → 2 * 37 * k - 1 ∈ ({443, 887} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_103 :
    ∀ k ∈ Finset.Icc 1 4, (2 * 103 * k - 1) < 899 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0) → 2 * 103 * k - 1 ∈ ({617, 823} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_127 :
    ∀ k ∈ Finset.Icc 1 7, (2 * 127 * k - 1) < 1986 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0) → (2 * 127 * k) % 7 ≠ 0 → 2 * 127 * k - 1 ∈ ({761, 1523} : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_131 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 131 * k - 1) < 523 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 131 * k - 1 → (2 * 131 * k - 1) % d ≠ 0) → 2 * 131 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_191 :
    ∀ k ∈ Finset.Icc 1 5, (2 * 191 * k - 1) < 1998 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 191 * k - 1 → (2 * 191 * k - 1) % d ≠ 0) → 2 * 191 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_223 :
    ∀ k ∈ Finset.Icc 1 3, (2 * 223 * k - 1) < 1770 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ), d < 2 * 223 * k - 1 → (2 * 223 * k - 1) % d ≠ 0) → 2 * 223 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

private theorem sieve_kill_37_no43_no47_no73_823 :
    ∀ k ∈ Finset.Icc 1 1, (2 * 823 * k - 1) < 1994 → (∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 823 * k - 1 → (2 * 823 * k - 1) % d ≠ 0) → 2 * 823 * k - 1 ∈ (∅ : Finset ℕ) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem kill_37_no43_no47_no73 {m R : ℕ} {P' : Finset ℕ}
    (hm : 2 ^ 33 ≤ m) (hRp : R.Prime) (hRbig : 2 ^ 34 + 1 ≤ R)
    (hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2)
    (E' : (2 ^ m + 1) * (244 * 32 * 62 * (R + 1)) * ∏ p ∈ P', (p + 1) =
      2 ^ (m + 1) * (243 * 31 * 61 * R) * ∏ p ∈ P', p)
    (hno3 : 3 ∉ P') (hno31P : 31 ∉ P') (hno61P : 61 ∉ P') (hno5503 : 5503 ∉ P')
    (hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1) (hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1)
    (hnoR : ∀ p ∈ P', ¬ R ∣ p + 1)
    (hm23 : 23 ∈ P') (hm367 : 367 ∈ P')
    (hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4)
    (hm5 : 5 ∈ P') (hm7 : 7 ∈ P') (hm11 : 11 ∈ P') (hm13 : 13 ∈ P') (hm19 : 19 ∈ P') (hm37 : 37 ∈ P') (hn43 : 43 ∉ P') (hn47 : 47 ∉ P') (hn73 : 73 ∉ P')
    : False := by
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP' (hK_31_61_R hRp) E'
  have hS3sub : ({5, 11, 23} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm5
    · exact hm11
    · exact hm23
  have hS3sum : ∑ q ∈ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) = 3 := by
    have hv5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
    have hv11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hv5, hv11, hv23]
    try norm_num
  have hrem : ∑ q ∈ P' \ ({5, 11, 23} : Finset ℕ), padicValNat 3 (q + 1) ≤ 1 := by
    have h := budget_sum_erase_le hS3sub hsum4; omega
  let t : ℚ := ((101 : ℚ) / 100)
  have ht : (1 : ℚ) ≤ t := by dsimp only [t]; norm_num
  let β : ℕ → ℚ := fun p => if p = 5 then ((5143 : ℚ) / 4000) else if p = 7 then ((2491 : ℚ) / 2000) else if p = 11 then ((6787 : ℚ) / 6250) else if p = 13 then ((108981 : ℚ) / 100000) else if p = 19 then ((108217 : ℚ) / 100000) else if p = 23 then ((2597 : ℚ) / 2500) else if p = 37 then ((51403 : ℚ) / 50000) else if p = 103 then ((25299 : ℚ) / 25000) else if p = 127 then ((100889 : ℚ) / 100000) else if p = 131 then ((25037 : ℚ) / 25000) else if p = 191 then ((24907 : ℚ) / 25000) else if p = 223 then ((50281 : ℚ) / 50000) else if p = 823 then ((50111 : ℚ) / 50000) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1)
  have hβ_def : ∀ p ∉ ({5, 7, 11, 13, 19, 23, 37, 103, 127, 131, 191, 223, 823} : Finset ℕ), β p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hp
    simp only [β, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, if_false]
  have hv3_5 : padicValNat 3 (5 + 1) = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv3_7 : padicValNat 3 (7 + 1) = 0 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_11 : padicValNat 3 (11 + 1) = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv3_13 : padicValNat 3 (13 + 1) = 0 := v3_eq (r := 14) (by decide) (by norm_num)
  have hv3_19 : padicValNat 3 (19 + 1) = 0 := v3_eq (r := 20) (by decide) (by norm_num)
  have hv3_23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv3_37 : padicValNat 3 (37 + 1) = 0 := v3_eq (r := 38) (by decide) (by norm_num)
  have hv3_103 : padicValNat 3 (103 + 1) = 0 := v3_eq (r := 104) (by decide) (by norm_num)
  have hv3_127 : padicValNat 3 (127 + 1) = 0 := v3_eq (r := 128) (by decide) (by norm_num)
  have hv3_131 : padicValNat 3 (131 + 1) = 1 := v3_eq (r := 44) (by decide) (by norm_num)
  have hv3_191 : padicValNat 3 (191 + 1) = 1 := v3_eq (r := 64) (by decide) (by norm_num)
  have hv3_223 : padicValNat 3 (223 + 1) = 0 := v3_eq (r := 224) (by decide) (by norm_num)
  have hv3_823 : padicValNat 3 (823 + 1) = 0 := v3_eq (r := 824) (by decide) (by norm_num)
  have hB : ∀ p ∈ P', (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases hmem : p ∈ ({5, 7, 11, 13, 19, 23, 37, 103, 127, 131, 191, 223, 823} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv3_5]; dsimp only [β, t]; norm_num
      · rw [hv3_7]; dsimp only [β, t]; norm_num
      · rw [hv3_11]; dsimp only [β, t]; norm_num
      · rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_19]; dsimp only [β, t]; norm_num
      · rw [hv3_23]; dsimp only [β, t]; norm_num
      · rw [hv3_37]; dsimp only [β, t]; norm_num
      · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_127]; dsimp only [β, t]; norm_num
      · rw [hv3_131]; dsimp only [β, t]; norm_num
      · rw [hv3_191]; dsimp only [β, t]; norm_num
      · rw [hv3_223]; dsimp only [β, t]; norm_num
      · rw [hv3_823]; dsimp only [β, t]; norm_num
    · rw [hβ_def p hmem]
      refine ⟨?_, le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have htpow : (0 : ℚ) < t ^ padicValNat 3 (p + 1) := pow_pos (by linarith) _
      refine div_le_div_of_nonneg_right ?_ htpow.le
      have hp0 : (0 : ℚ) < p := by linarith
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hp1 (by linarith)
  have h4 : ∀ p ∈ P', ∀ c ∈ P', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 31, 61, R} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hcd hmin hne
    have hcO : c ∈ ({5, 7, 11, 13, 19, 23, 37, 103, 127, 131, 191, 223, 823} : Finset ℕ) := by
      by_contra h; exact hne (hβ_def c h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
    rcases hcO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpeq : p = 19 := S3 5 (by norm_num) (by norm_num) (by simp; omega) p hp 19 hm19 hcd (by decide)
      subst hpeq
      rw [hv3_5]; dsimp only [β, t]; norm_num
    · have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (by simp; omega) p hp 13 hm13 hcd (by decide)
      subst hpeq
      rw [hv3_7]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 373
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 11 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 11) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 11 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 16 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 11 * k - 1 → (2 * 11 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_43 : 2 * 11 * k - 1 ≠ 43 := fun he => hn43 (by rwa [hpeq, he] at hp)
        have hmd_5 : (2 * 11 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 11 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsq_11 : (2 * 11 * k) % 121 ≠ 0 := by
          intro h; have hdvd : 11 * 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          exact S6 11 (by norm_num) (by norm_num) (by simp; omega) p hp hdvd
        have hp_notS3 : p ∉ ({5, 11, 23} : Finset ℕ) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl <;> exact absurd hcd_orig (by decide)
        have hv3k : (2 * 11 * k) % 9 ≠ 0 := by
          intro h; have hdvd : 3 ^ (1 + 1) ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 11 * (2 * k) = 2 * 11 * k by ring])
          exact not_pow_three_dvd_of_v3_le (by omega) (budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hp, hp_notS3⟩)) hdvd
        have hsurv := sieve_kill_37_no43_no47_no73_11 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_43 hmd_5 hmd_7 hsq_11 hv3k
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · rw [hv3_11]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (263 + 1) = 1 := v3_eq (r := 88) (by decide) (by norm_num)
          rw [hv3_11, hβ_def 263 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_11]
        refine far_step_t (N := 373) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 169
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 13 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 13) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 13 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 6 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < 2 * 13 * k - 1 → (2 * 13 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_37_no43_no47_no73_13 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        subst hsurv
        rw [hv3_13]; dsimp only [β, t]; norm_num
      · rw [hv3_13]
        refine far_step_t (N := 169) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · have hpeq : p = 37 := S3 19 (by norm_num) (by norm_num) (by simp; omega) p hp 37 hm37 hcd (by decide)
      subst hpeq
      rw [hv3_19]; dsimp only [β, t]; norm_num
    · have hpeq : p = 367 := S3 23 (by norm_num) (by norm_num) (by simp; omega) p hp 367 hm367 hcd (by decide)
      subst hpeq
      have hvp0 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
      rw [hv3_23, hβ_def 367 (by decide), hvp0]; dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1990
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 37 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 37) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 37 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 26 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 37 * k - 1 → (2 * 37 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hfp_73 : 2 * 37 * k - 1 ≠ 73 := fun he => hn73 (by rwa [hpeq, he] at hp)
        have hmd_5 : (2 * 37 * k) % 5 ≠ 0 := by
          intro h; have hdvd : 5 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 37 * (2 * k) = 2 * 37 * k by ring])
          have hle := hmin 5 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_7 : (2 * 37 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 37 * (2 * k) = 2 * 37 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hmd_11 : (2 * 37 * k) % 11 ≠ 0 := by
          intro h; have hdvd : 11 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 37 * (2 * k) = 2 * 37 * k by ring])
          have hle := hmin 11 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsurv := sieve_kill_37_no43_no47_no73_37 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hfp_73 hmd_5 hmd_7 hmd_11
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (443 + 1) = 1 := v3_eq (r := 148) (by decide) (by norm_num)
          rw [hv3_37, hβ_def 443 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (887 + 1) = 1 := v3_eq (r := 296) (by decide) (by norm_num)
          rw [hv3_37, hβ_def 887 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_37]
        refine far_step_t (N := 1990) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 899
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 103 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 103) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 103 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 4 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), d < 2 * 103 * k - 1 → (2 * 103 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_37_no43_no47_no73_103 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (617 + 1) = 1 := v3_eq (r := 206) (by decide) (by norm_num)
          rw [hv3_103, hβ_def 617 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · rw [hv3_103]; dsimp only [β, t]; norm_num
      · rw [hv3_103]
        refine far_step_t (N := 899) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1986
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 127 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 127) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 127 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 7 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 127 * k - 1 → (2 * 127 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hmd_7 : (2 * 127 * k) % 7 ≠ 0 := by
          intro h; have hdvd : 7 ∣ p + 1 := by rw [hk0]; exact Nat.dvd_of_mod_eq_zero (by rwa [show 127 * (2 * k) = 2 * 127 * k by ring])
          have hle := hmin 7 (by norm_num) (by norm_num) (by simp; omega) hdvd; omega
        have hsurv := sieve_kill_37_no43_no47_no73_127 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp hmd_7
        rw [← hpeq] at hsurv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsurv
        rcases hsurv with rfl | rfl
        · have hvsp : padicValNat 3 (761 + 1) = 1 := v3_eq (r := 254) (by decide) (by norm_num)
          rw [hv3_127, hβ_def 761 (by decide), hvsp]; dsimp only [β, t]; norm_num
        · have hvsp : padicValNat 3 (1523 + 1) = 1 := v3_eq (r := 508) (by decide) (by norm_num)
          rw [hv3_127, hβ_def 1523 (by decide), hvsp]; dsimp only [β, t]; norm_num
      · rw [hv3_127]
        refine far_step_t (N := 1986) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 523
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 131 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 131) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 131 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), d < 2 * 131 * k - 1 → (2 * 131 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_37_no43_no47_no73_131 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_131]
        refine far_step_t (N := 523) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1998
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 191 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 191) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 191 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 5 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 191 * k - 1 → (2 * 191 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_37_no43_no47_no73_191 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_191]
        refine far_step_t (N := 1998) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1770
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 223 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 223) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 223 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 3 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ), d < 2 * 223 * k - 1 → (2 * 223 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_37_no43_no47_no73_223 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_223]
        refine far_step_t (N := 1770) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
    · by_cases hlt : p < 1994
      · have hcd_orig := hcd
        obtain ⟨k0, hk0⟩ := hcd
        have hk_even : 2 ∣ k0 := by
          have hpo : Odd p := (hP' p hp).1.odd_of_ne_two (hP' p hp).2
          rcases hpo with ⟨u, hu⟩
          have : 2 ∣ 823 * k0 := ⟨u + 1, by omega⟩
          exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 823) this)
        obtain ⟨k, rfl⟩ := hk_even
        have hpeq : p = 2 * 823 * k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ 1 := by omega
        have htp : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < 2 * 823 * k - 1 → (2 * 823 * k - 1) % d ≠ 0 := by
          intro d hd hdl
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hpeq] at hdl ⊢
          exact prime_mod_ne_zero (hP' p hp).1 hd1 hdl
        have hsurv := sieve_kill_37_no43_no47_no73_823 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) (by omega) htp
        rw [← hpeq] at hsurv
        exact False.elim (Finset.notMem_empty p hsurv)
      · rw [hv3_823]
        refine far_step_t (N := 1994) (by norm_num) (by omega) ht (hB p hp).2 ?_
        dsimp only [β, t]; norm_num
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen_t (N := {3, 31, 61, R}) hP' (hK_31_61_R hRp)
    (by positivity) E' ht hsum4 β hB h4
  have hL_only3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    have hmem := hLleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hcd (hno31 q (hLP hq))
    · exact absurd hcd (hno61 q (hLP hq))
    · exact absurd hcd (hnoR q (hLP hq))
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP' q (hLP hq)).1.pos
    have htpos : (0 : ℚ) < t := by linarith
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q (hLP hq)).1
  have hLsplit : ∏ q ∈ L, β q = (∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hLM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤ (((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q ∈ ({3, 31} : Finset ℕ) then 1 else β q
    have heq : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q = ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), βM q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqP := hLP (Finset.mem_filter.mp hq).1
      have hnot : q ∉ ({3, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
      simp only [βM, if_neg hnot]
    rw [heq]
    have hβM3 : βM 3 = 1 := by simp only [βM, show (3 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM31 : βM 31 = 1 := by simp only [βM, show (31 : ℕ) ∈ ({3, 31} : Finset ℕ) by decide, if_true]
    have hβM7 : βM 7 = ((2491 : ℚ) / 2000) := by simp only [βM, show (7 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hβM127 : βM 127 = ((100889 : ℚ) / 100000) := by simp only [βM, show (127 : ℕ) ∉ ({3, 31} : Finset ℕ) by decide, if_false]; dsimp only [β]; norm_num
    have hm_raw := mersenne_bound βM (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q hq => (hP' q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd =>
        (Finset.mem_filter.mp hq).2 (hL_only3 q (Finset.mem_filter.mp hq).1 c hc hc2 hcd ▸ hcd)))
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        have hqP := hLP hqL
        have hnot : q ∉ ({3, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hno3 (e ▸ hqP), fun e => hno31P (e ▸ hqP)⟩
        simp only [βM, if_neg hnot]
        refine ⟨hβpos q hqL, (hB q hqP).2.trans (div_le_self (B_nonneg (hP' q hqP).1.one_lt.le) (one_le_pow₀ ht))⟩)
      (by rw [hβM3, hβM7, hβM31, hβM127]; norm_num)
    have hvals : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047) := by
      rw [hβM3, hβM7, hβM31, hβM127]; norm_num
    linarith
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤ ((90649689977 : ℚ) / 62500000000) := by
    have hb_5 : β 5 = ((5143 : ℚ) / 4000) := by dsimp only [β]; norm_num
    have hb_11 : β 11 = ((6787 : ℚ) / 6250) := by dsimp only [β]; norm_num
    have hb_23 : β 23 = ((2597 : ℚ) / 2500) := by dsimp only [β]; norm_num
    have hact := prod_le_active (S := L.filter (fun q => 3 ∣ q + 1)) (A := ({5, 11, 23} : Finset ℕ)) (β := β)
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq hnot => by
        obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
        have hqP := hLP hqL
        by_cases hlt : q < 201
        · have hmem := leaf3_lt_201 (hP' q hqP).1 (hP' q hqP).2 hq3 (hL_only3 q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by decide : 5 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exact absurd (by decide : 11 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exact absurd (by decide : 23 ∈ ({5, 11, 23} : Finset ℕ)) hnot
          · exact absurd hqP hn47
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (53 + 1) = 3 := v3_eq (r := 2) (by decide) (by norm_num)
            omega
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (71 + 1) = 2 := v3_eq (r := 8) (by decide) (by norm_num)
            omega
          · exfalso; have hle := budget_single_le hrem (Finset.mem_sdiff.mpr ⟨hqP, by decide⟩)
            have hv : padicValNat 3 (107 + 1) = 3 := v3_eq (r := 4) (by decide) (by norm_num)
            omega
          · dsimp only [β]; norm_num
        · have hteq : t = ((100 : ℚ) + 1) / (100 : ℚ) := by dsimp only [t]; norm_num
          have hle2 := (hB q hqP).2; rw [hteq] at hle2
          exact hle2.trans (leaf3_tail_le_one (d := 100) (by norm_num) (by omega) hq3))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hb_5]; norm_num
        · rw [hb_11]; norm_num
        · rw [hb_23]; norm_num
      )
    have heval : ∏ q ∈ ({5, 11, 23} : Finset ℕ), β q = ((90649689977 : ℚ) / 62500000000) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hb_5, hb_11, hb_23]
      norm_num
    linarith
  have hLprod : ∏ q ∈ L, β q ≤ ((((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047)) * ((90649689977 : ℚ) / 62500000000) := by
    rw [hLsplit]
    exact mul_le_mul hLM hL3 (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 := by positivity
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
      ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * (((((2491 : ℚ) / 2000) * ((100889 : ℚ) / 100000)) * (2048 / 2047)) * ((90649689977 : ℚ) / 62500000000)) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((244 * 32 * 62 * (R + 1) : ℕ) : ℚ) /
            ((243 * 31 * 61 * R : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hLprod hfac0
  exact close_strip hm hRbig ht (by norm_num) (by norm_num) hmain2 (by dsimp only [t]; norm_num)

end

-- Section 3. Main reduction assembly.

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn hsq hf3 h233 h117 h5503 hforced hsat hR_ex => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3n : 3 ∣ n := by
    have := (hsq 3).mpr rfl
    exact dvd_trans (dvd_pow_self 3 (by decide)) this.2.2
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r := Nat.Prime.factorization_pos_of_dvd hrp hn0 hrd
    have hle : n.factorization r ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ n.factorization r := by omega
      have hsq_r : r ^ 2 ∣ n := (pow_dvd_pow r hge2).trans (Nat.ordProj_dvd n r)
      exact hr3 ((hsq r).mp ⟨hrp, hr2, hsq_r⟩)
    omega
  obtain ⟨hP_raw, E_raw⟩ := kernel_balance_one hn h3mem (by norm_num) hs
  have hPeq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext x; simp [and_comm]
  rw [hPeq] at hP_raw E_raw
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [hf2, hf3] at E_raw
  have E : (2 ^ padicValNat 2 n + 1) * 244 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 243 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p := by
    simpa only [show 1 + 3 ^ 5 = 244 by norm_num, show 3 ^ 5 = 243 by norm_num] using E_raw
  set P := (n.primeFactors.erase 2).erase 3 with hPdef
  set m := padicValNat 2 n with hmdef
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have hm_pos : 0 < m := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact one_le_padicValNat_of_dvd hn0 h2n
  have hm33 : 2 ^ 33 ≤ m := Nat.le_of_dvd hm_pos h233
  obtain ⟨R, hRP, hRmod, hRbig, hRdvd, hRsum⟩ := hR_ex
  have hRp : R.Prime := (hP_raw R hRP).1
  have memP : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (p ∈ P ↔ p ∣ n) := fun p hp hp2 hp3 => by
    simp only [P, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun h => h.2.2.2.1, fun hd => ⟨hp3, hp2, hp, hd, hn0⟩⟩
  have h23P : 23 ∈ P := (memP 23 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 23 (by decide))
  have h31P : 31 ∈ P := (memP 31 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 31 (by decide))
  have h61P : 61 ∈ P := (memP 61 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 61 (by decide))
  have h367P : 367 ∈ P := (memP 367 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 367 (by decide))
  set P' := P \ ({31, 61, R} : Finset ℕ) with hP'def
  have hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2 := fun p hp => hP_raw p (Finset.mem_sdiff.mp hp).1
  have E' := strip_31_61_R h31P h61P hRP hRbig E
  have hno3 : 3 ∉ P' := fun h => by
    have := (Finset.mem_sdiff.mp h).1; simp [P] at this
  have hno31P : 31 ∉ P' := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  have hno61P : 61 ∉ P' := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  have hno5503 : 5503 ∉ P' := fun h =>
    h5503 ((memP 5503 (by norm_num) (by norm_num) (by norm_num)).mp (Finset.mem_sdiff.mp h).1)
  have hno31 : ∀ p ∈ P', ¬ 31 ∣ p + 1 := fun p hp => by
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hp61 : p ≠ 61 := fun e => hno61P (e ▸ hp)
    exact (hsat p hpP).2 hp61
  have hno61 : ∀ p ∈ P', ¬ 61 ∣ p + 1 := fun p hp => (hsat p (Finset.mem_sdiff.mp hp).1).1
  have hnoR : ∀ p ∈ P', ¬ R ∣ p + 1 := by
    have hK3 : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := fun c hc hd => by
      have h35 : c ∣ 3 ^ 5 := by simpa using hd
      exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h35))
    obtain ⟨-, -, -, S4, -, -, -, -⟩ := facts hP_raw hK3 E
    intro p hp
    have hR2 : R ≠ 2 := (hP_raw R hRP).2
    have hR3 : R ∉ ({3} : Finset ℕ) := by simp; omega
    exact S4 R hRp hR2 hR3 hRdvd p (Finset.mem_sdiff.mp hp).1
  have memP' : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 31 → p ≠ 61 → p < 2 ^ 34 + 1 → (p ∈ P' ↔ p ∣ n) := by
    intro p hp hp2 hp3 hp31 hp61 hlt
    rw [hP'def, Finset.mem_sdiff, memP p hp hp2 hp3]
    constructor
    · exact fun h => h.1
    · intro hd; refine ⟨hd, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp31, hp61, by omega⟩
  have hm23 : 23 ∈ P' := (memP' 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 23 (by decide))
  have hm367 : 367 ∈ P' := (memP' 367 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 367 (by decide))
  -- Convert hRsum (factorization 3) to padicValNat 3 on P'!
  have hsum4 : ∑ p ∈ P', padicValNat 3 (p + 1) ≤ 4 := by
    have hsub23 : ({23, 367} : Finset ℕ) ⊆ P' := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hm23; exact hm367
    have hsdiff_eq : P' \ {23, 367} = P \ {23, 31, 61, 367, R} := by
      ext x; simp only [P', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hsum_eq : ∑ q ∈ P' \ {23, 367}, padicValNat 3 (q + 1) =
        ∑ q ∈ P \ {23, 31, 61, 367, R}, (q + 1).factorization 3 := by
      rw [hsdiff_eq]
      refine Finset.sum_congr rfl fun q _ => (Nat.factorization_def (q + 1) Nat.prime_three).symm
    have hsplit := Finset.sum_sdiff hsub23 (f := fun q => padicValNat 3 (q + 1))
    have hv23 : padicValNat 3 (23 + 1) = 1 := v3_eq (r := 8) (by decide) (by norm_num)
    have hv367 : padicValNat 3 (367 + 1) = 0 := v3_eq (r := 368) (by decide) (by norm_num)
    have h23_367 : ∑ q ∈ ({23, 367} : Finset ℕ), padicValNat 3 (q + 1) = 1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton, hv23, hv367]
    omega
  -- Step 1: Unconditionally force 5, 7, 11, 19, 13 in P'!
  have hm5 : 5 ∈ P' := by
    by_contra hn5
    exact kill_no5 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hn5
  have hm7 : 7 ∈ P' := by
    by_contra hn7
    exact kill_no7 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hn7
  have hm11 : 11 ∈ P' := by
    by_contra hn11
    exact kill_no11 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hn11
  have hm19 : 19 ∈ P' := by
    by_contra hn19
    exact kill_no19 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hm11 hn19
  have hm13 : 13 ∈ P' := by
    by_contra hn13
    exact kill_no13 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hm11 hm19 hn13
  -- Helper: small prime in P' implies in P and divides n
  have toDvd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∈ P' → p ∣ n := fun p hp hp2 hp3 h =>
    (memP p hp hp2 hp3).mp (Finset.mem_sdiff.mp h).1
  have toP : ∀ p : ℕ, p ∈ P' → p ∈ P := fun p h => (Finset.mem_sdiff.mp h).1
  -- Branch on 37 ∈ P'!
  by_cases h37 : 37 ∈ P'
  · -- 37 | n: branch on 43 ∈ P'!
    by_cases h43 : 43 ∈ P'
    · -- 37 | n and 43 | n -> H3!
      have hn47 : 47 ∉ P' := by
        intro h47
        refine subset_lb_contra hP_raw (F := {5, 7, 11, 13, 19, 23, 31, 37, 43, 47, 61, 367}) ?_ E (by decide +kernel)
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact toP 5 hm5
        · exact toP 7 hm7
        · exact toP 11 hm11
        · exact toP 13 hm13
        · exact toP 19 hm19
        · exact h23P
        · exact h31P
        · exact toP 37 h37
        · exact toP 43 h43
        · exact toP 47 h47
        · exact h61P
        · exact h367P
      have h47nd : ¬ 47 ∣ n := fun hd => hn47 ((memP' 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr hd)
      have h73_excl : 73 ∣ n → ¬ 103 ∣ n ∧ ¬ 127 ∣ n ∧ ¬ 191 ∣ n := by
        intro h73d
        have h73P : 73 ∈ P := (memP 73 (by norm_num) (by norm_num) (by norm_num)).mpr h73d
        refine ⟨fun h103d => ?_, fun h127d => ?_, fun h191d => ?_⟩
        · have h103P : 103 ∈ P := (memP 103 (by norm_num) (by norm_num) (by norm_num)).mpr h103d
          refine subset_lb_contra hP_raw (F := {5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 103, 367}) ?_ E (by decide +kernel)
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact toP 5 hm5
          · exact toP 7 hm7
          · exact toP 11 hm11
          · exact toP 13 hm13
          · exact toP 19 hm19
          · exact h23P
          · exact h31P
          · exact toP 37 h37
          · exact toP 43 h43
          · exact h61P
          · exact h73P
          · exact h103P
          · exact h367P
        · have h127P : 127 ∈ P := (memP 127 (by norm_num) (by norm_num) (by norm_num)).mpr h127d
          refine subset_lb_contra hP_raw (F := {5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 127, 367}) ?_ E (by decide +kernel)
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact toP 5 hm5
          · exact toP 7 hm7
          · exact toP 11 hm11
          · exact toP 13 hm13
          · exact toP 19 hm19
          · exact h23P
          · exact h31P
          · exact toP 37 h37
          · exact toP 43 h43
          · exact h61P
          · exact h73P
          · exact h127P
          · exact h367P
        · have h191P : 191 ∈ P := (memP 191 (by norm_num) (by norm_num) (by norm_num)).mpr h191d
          refine subset_lb_contra hP_raw (F := {5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 191, 367}) ?_ E (by decide +kernel)
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact toP 5 hm5
          · exact toP 7 hm7
          · exact toP 11 hm11
          · exact toP 13 hm13
          · exact toP 19 hm19
          · exact h23P
          · exact h31P
          · exact toP 37 h37
          · exact toP 43 h43
          · exact h61P
          · exact h73P
          · exact h191P
          · exact h367P
      have hforced3 : ∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 367} : Finset ℕ), p ∣ n := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact toDvd 5 (by norm_num) (by norm_num) (by norm_num) hm5
        · exact toDvd 7 (by norm_num) (by norm_num) (by norm_num) hm7
        · exact toDvd 11 (by norm_num) (by norm_num) (by norm_num) hm11
        · exact toDvd 13 (by norm_num) (by norm_num) (by norm_num) hm13
        · exact toDvd 19 (by norm_num) (by norm_num) (by norm_num) hm19
        · exact hforced 23 (by decide)
        · exact hforced 31 (by decide)
        · exact toDvd 37 (by norm_num) (by norm_num) (by norm_num) h37
        · exact toDvd 43 (by norm_num) (by norm_num) (by norm_num) h43
        · exact hforced 61 (by decide)
        · exact hforced 367 (by decide)
      have hbud3 : ∑ q ∈ P \ {5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 367, R}, (q + 1).factorization 3 ≤ 1 := by
        have hsub : ({5, 11} : Finset ℕ) ⊆ P \ {23, 31, 61, 367, R} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨toP 5 hm5, by simp; omega⟩
          · exact Finset.mem_sdiff.mpr ⟨toP 11 hm11, by simp; omega⟩
        have hle1 : ∑ q ∈ P \ {5, 7, 11, 13, 19, 23, 31, 37, 43, 61, 367, R}, (q + 1).factorization 3 ≤
            ∑ q ∈ (P \ {23, 31, 61, 367, R}) \ {5, 11}, (q + 1).factorization 3 := by
          refine Finset.sum_le_sum_of_subset fun x hx => ?_
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
          obtain ⟨hxP, h5, _, h11, _, _, h23, h31, _, _, h61, h367, hR⟩ := hx
          exact ⟨⟨hxP, h23, h31, h61, h367, hR⟩, h5, h11⟩
        have hsplit := Finset.sum_sdiff hsub (f := fun q => (q + 1).factorization 3)
        have hf5 : (5 + 1).factorization 3 = 1 := by
          rw [Nat.factorization_def _ Nat.prime_three]; exact v3_eq (r := 2) (by decide) (by norm_num)
        have hf11 : (11 + 1).factorization 3 = 1 := by
          rw [Nat.factorization_def _ Nat.prime_three]; exact v3_eq (r := 4) (by decide) (by norm_num)
        have h511 : ∑ q ∈ ({5, 11} : Finset ℕ), (q + 1).factorization 3 = 2 := by
          rw [Finset.sum_insert (by decide), Finset.sum_singleton, hf5, hf11]
        omega
      exact le_trans (hA3 n hn hsq hf3 h233 h117 h47nd h5503 h73_excl hforced3 ⟨R, hRP, hRmod, hRbig, hRdvd, hbud3⟩)
        (le_trans (le_max_right A2 A3) (le_max_right A1 _))
    · -- 37 | n and not 43 | n -> H2!
      have h43nd : ¬ 43 ∣ n := fun hd => h43 ((memP' 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr hd)
      have h47_or_73 : 47 ∣ n ∨ 73 ∣ n := by
        by_contra hcon; push_neg at hcon
        have hn47 : 47 ∉ P' := fun h => hcon.1 (toDvd 47 (by norm_num) (by norm_num) (by norm_num) h)
        have hn73 : 73 ∉ P' := fun h => hcon.2 (toDvd 73 (by norm_num) (by norm_num) (by norm_num) h)
        exact kill_37_no43_no47_no73 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hm11 hm13 hm19 h37 h43 hn47 hn73
      have hno_103 : ¬ (47 ∣ n ∧ 73 ∣ n ∧ 103 ∣ n) := by
        rintro ⟨h47d, h73d, h103d⟩
        have h47P := (memP 47 (by norm_num) (by norm_num) (by norm_num)).mpr h47d
        have h73P := (memP 73 (by norm_num) (by norm_num) (by norm_num)).mpr h73d
        have h103P := (memP 103 (by norm_num) (by norm_num) (by norm_num)).mpr h103d
        refine subset_lb_contra hP_raw (F := {5, 7, 11, 13, 19, 23, 31, 37, 47, 61, 73, 103, 367}) ?_ E (by decide +kernel)
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact toP 5 hm5
        · exact toP 7 hm7
        · exact toP 11 hm11
        · exact toP 13 hm13
        · exact toP 19 hm19
        · exact h23P
        · exact h31P
        · exact toP 37 h37
        · exact h47P
        · exact h61P
        · exact h73P
        · exact h103P
        · exact h367P
      have hno_127 : ¬ (47 ∣ n ∧ 73 ∣ n ∧ 127 ∣ n) := by
        rintro ⟨h47d, h73d, h127d⟩
        have h47P := (memP 47 (by norm_num) (by norm_num) (by norm_num)).mpr h47d
        have h73P := (memP 73 (by norm_num) (by norm_num) (by norm_num)).mpr h73d
        have h127P := (memP 127 (by norm_num) (by norm_num) (by norm_num)).mpr h127d
        refine subset_lb_contra hP_raw (F := {5, 7, 11, 13, 19, 23, 31, 37, 47, 61, 73, 127, 367}) ?_ E (by decide +kernel)
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact toP 5 hm5
        · exact toP 7 hm7
        · exact toP 11 hm11
        · exact toP 13 hm13
        · exact toP 19 hm19
        · exact h23P
        · exact h31P
        · exact toP 37 h37
        · exact h47P
        · exact h61P
        · exact h73P
        · exact h127P
        · exact h367P
      have hforced2 : ∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 37, 61, 367} : Finset ℕ), p ∣ n := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact toDvd 5 (by norm_num) (by norm_num) (by norm_num) hm5
        · exact toDvd 7 (by norm_num) (by norm_num) (by norm_num) hm7
        · exact toDvd 11 (by norm_num) (by norm_num) (by norm_num) hm11
        · exact toDvd 13 (by norm_num) (by norm_num) (by norm_num) hm13
        · exact toDvd 19 (by norm_num) (by norm_num) (by norm_num) hm19
        · exact hforced 23 (by decide)
        · exact hforced 31 (by decide)
        · exact toDvd 37 (by norm_num) (by norm_num) (by norm_num) h37
        · exact hforced 61 (by decide)
        · exact hforced 367 (by decide)
      have hbud2 : ∑ q ∈ P \ {5, 7, 11, 13, 19, 23, 31, 37, 61, 367, R}, (q + 1).factorization 3 ≤ 1 := by
        have hsub : ({5, 11} : Finset ℕ) ⊆ P \ {23, 31, 61, 367, R} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨toP 5 hm5, by simp; omega⟩
          · exact Finset.mem_sdiff.mpr ⟨toP 11 hm11, by simp; omega⟩
        have hle1 : ∑ q ∈ P \ {5, 7, 11, 13, 19, 23, 31, 37, 61, 367, R}, (q + 1).factorization 3 ≤
            ∑ q ∈ (P \ {23, 31, 61, 367, R}) \ {5, 11}, (q + 1).factorization 3 := by
          refine Finset.sum_le_sum_of_subset fun x hx => ?_
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
          obtain ⟨hxP, h5, _, h11, _, _, h23, h31, _, h61, h367, hR⟩ := hx
          exact ⟨⟨hxP, h23, h31, h61, h367, hR⟩, h5, h11⟩
        have hsplit := Finset.sum_sdiff hsub (f := fun q => (q + 1).factorization 3)
        have hf5 : (5 + 1).factorization 3 = 1 := by
          rw [Nat.factorization_def _ Nat.prime_three]; exact v3_eq (r := 2) (by decide) (by norm_num)
        have hf11 : (11 + 1).factorization 3 = 1 := by
          rw [Nat.factorization_def _ Nat.prime_three]; exact v3_eq (r := 4) (by decide) (by norm_num)
        have h511 : ∑ q ∈ ({5, 11} : Finset ℕ), (q + 1).factorization 3 = 2 := by
          rw [Finset.sum_insert (by decide), Finset.sum_singleton, hf5, hf11]
        omega
      exact le_trans (hA2 n hn hsq hf3 h233 h117 h43nd h5503 h47_or_73 hno_103 hno_127 hforced2 ⟨R, hRP, hRmod, hRbig, hRdvd, hbud2⟩)
        (le_trans (le_max_left A2 A3) (le_max_right A1 _))
  · -- not 37 | n -> force 43, 47, 103, 127 and not 151 -> H1!
    have h37nd : ¬ 37 ∣ n := fun hd => h37 ((memP' 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr hd)
    have hm43 : 43 ∈ P' := by
      by_contra hn43
      exact kill_no37_no43 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hm11 hm13 hm19 h37 hn43
    have hm47 : 47 ∈ P' := by
      by_contra hn47
      exact kill_43_no37_no47 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hm11 hm13 hm19 hm43 h37 hn47
    have hm103 : 103 ∈ P' := by
      by_contra hn103
      exact kill_43_47_no37_no103 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hm11 hm13 hm19 hm43 hm47 h37 hn103
    have hm127 : 127 ∈ P' := by
      by_contra hn127
      exact kill_43_47_103_no37_no127 hm33 hRp hRbig hP' E' hno3 hno31P hno61P hno5503 hno31 hno61 hnoR hm23 hm367 hsum4 hm5 hm7 hm11 hm13 hm19 hm43 hm47 hm103 h37 hn127
    have h151nd : ¬ 151 ∣ n := by
      intro h151d
      have h151P := (memP 151 (by norm_num) (by norm_num) (by norm_num)).mpr h151d
      refine subset_lb_contra hP_raw (F := {5, 7, 11, 13, 19, 23, 31, 43, 47, 61, 103, 127, 151, 367}) ?_ E (by decide +kernel)
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact toP 5 hm5
      · exact toP 7 hm7
      · exact toP 11 hm11
      · exact toP 13 hm13
      · exact toP 19 hm19
      · exact h23P
      · exact h31P
      · exact toP 43 hm43
      · exact toP 47 hm47
      · exact h61P
      · exact toP 103 hm103
      · exact toP 127 hm127
      · exact h151P
      · exact h367P
    have hforced1 : ∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 43, 47, 61, 103, 127, 367} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact toDvd 5 (by norm_num) (by norm_num) (by norm_num) hm5
      · exact toDvd 7 (by norm_num) (by norm_num) (by norm_num) hm7
      · exact toDvd 11 (by norm_num) (by norm_num) (by norm_num) hm11
      · exact toDvd 13 (by norm_num) (by norm_num) (by norm_num) hm13
      · exact toDvd 19 (by norm_num) (by norm_num) (by norm_num) hm19
      · exact hforced 23 (by decide)
      · exact hforced 31 (by decide)
      · exact toDvd 43 (by norm_num) (by norm_num) (by norm_num) hm43
      · exact toDvd 47 (by norm_num) (by norm_num) (by norm_num) hm47
      · exact hforced 61 (by decide)
      · exact toDvd 103 (by norm_num) (by norm_num) (by norm_num) hm103
      · exact toDvd 127 (by norm_num) (by norm_num) (by norm_num) hm127
      · exact hforced 367 (by decide)
    have hmod1 : ∀ q ∈ P \ {5, 11, 23, 47, R}, q % 3 = 1 := by
      intro q hq
      obtain ⟨hqP, hqnot⟩ := Finset.mem_sdiff.mp hq
      have hqp := (hP_raw q hqP).1
      have hq3 : q ≠ 3 := by intro e; rw [e] at hqP; simp [P] at hqP
      by_cases hq31 : q = 31
      · subst hq31; norm_num
      by_cases hq61 : q = 61
      · subst hq61; norm_num
      by_cases hq367 : q = 367
      · subst hq367; norm_num
      have hqmem : q ∈ (P \ {23, 31, 61, 367, R}) \ {5, 11, 47} := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot ⊢
        obtain ⟨h5, h11, h23, h47, hR⟩ := hqnot
        exact ⟨⟨hqP, h23, hq31, hq61, hq367, hR⟩, h5, h11, h47⟩
      have hsub : ({5, 11, 47} : Finset ℕ) ⊆ P \ {23, 31, 61, 367, R} := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨toP 5 hm5, by simp; omega⟩
        · exact Finset.mem_sdiff.mpr ⟨toP 11 hm11, by simp; omega⟩
        · exact Finset.mem_sdiff.mpr ⟨toP 47 hm47, by simp; omega⟩
      have hsplit := Finset.sum_sdiff hsub (f := fun x => (x + 1).factorization 3)
      have hf5 : (5 + 1).factorization 3 = 1 := by
        rw [Nat.factorization_def _ Nat.prime_three]; exact v3_eq (r := 2) (by decide) (by norm_num)
      have hf11 : (11 + 1).factorization 3 = 1 := by
        rw [Nat.factorization_def _ Nat.prime_three]; exact v3_eq (r := 4) (by decide) (by norm_num)
      have hf47 : (47 + 1).factorization 3 = 1 := by
        rw [Nat.factorization_def _ Nat.prime_three]; exact v3_eq (r := 16) (by decide) (by norm_num)
      have h51147 : ∑ x ∈ ({5, 11, 47} : Finset ℕ), (x + 1).factorization 3 = 3 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hf5, hf11, hf47]; norm_num
      have hqfac0 : (q + 1).factorization 3 = 0 := by
        have hle := Finset.single_le_sum (f := fun x => (x + 1).factorization 3) (fun _ _ => Nat.zero_le _) hqmem
        omega
      have hnd3 : ¬ 3 ∣ q + 1 := by
        intro hd
        have hv1 : 1 ≤ padicValNat 3 (q + 1) := one_le_v3_of_dvd (by omega) hd
        rw [Nat.factorization_def (q + 1) Nat.prime_three] at hqfac0
        omega
      have hnd3q : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hd).symm
      omega
    exact le_trans (hA1 n hn hsq hf3 h233 h117 h37nd h151nd h5503 hforced1 ⟨R, hRP, hRmod, hRbig, hRdvd, hmod1⟩)
      (le_max_left A1 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1

