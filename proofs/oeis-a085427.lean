import OMAStatements.S_oeis_a085427
import Mathlib

/-!
# Disproof of the A085427 conjecture at n = 624

For n = 624 every k with 0 < k < 1872 = 3n gives a composite k * 2^624 - 1: the list
below holds, for k = 1, ..., 1871 in order, a proper divisor of k * 2^624 - 1, or 0 when
no small divisor is known; in that case 3^(v-1) mod v is not 1 for v = k * 2^624 - 1, so v
is composite by Fermat's little theorem (Nat.ModEq.pow_totient). The modular powers and the
divisibility checks are done by kernel evaluation (decide +kernel; no native code). The least
k with k * 2^624 - 1 prime is 2163 (T. D. Noe, recorded in OEIS A085427).
-/

namespace OMA.P_oeis_a085427

/-- b^e mod m by repeated squaring, with fuel f (enough when e < 2^f). -/
def pmf (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else
      let r := pmf m b f (e / 2)
      let r2 := r * r % m
      if e % 2 = 1 then r2 * b % m else r2

lemma pmf_spec (m b : ℕ) : ∀ f e, e < 2 ^ f → pmf m b f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst he; simp [pmf]
  | succ f ih =>
    intro e he
    rw [pow_succ] at he
    have h2 : e / 2 < 2 ^ f := by omega
    simp only [pmf]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ h2]
      conv_rhs => rw [show e = e / 2 + e / 2 + 1 by omega, pow_succ, pow_add]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    · rw [ih _ h2]
      conv_rhs => rw [show e = e / 2 + e / 2 by omega, pow_add]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

lemma fermat3 (v : ℕ) (hv : v.Prime) (h3 : v % 3 ≠ 0) : 3 ^ (v - 1) % v = 1 := by
  have hc : Nat.Coprime 3 v := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2
    (fun h => h3 (Nat.mod_eq_zero_of_dvd h))
  have := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hv] at this
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hv.one_lt]

/-- A Fermat witness for one multiplier. -/
def good (v : ℕ) : Bool :=
  if v % 3 = 0 then decide (3 < v)
  else decide (v - 1 < 2 ^ 640) && (pmf v 3 640 (v - 1) != 1)

lemma good_spec (v : ℕ) (h : good v = true) : ¬ v.Prime := by
  unfold good at h
  split_ifs at h with h3
  · simp only [decide_eq_true_eq] at h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3) (by omega) h
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨h2, h1⟩ := h
    intro hv
    rw [pmf_spec _ _ _ _ h2] at h1
    exact h1 (fermat3 v hv h3)

/-- Checks the multipliers k, ..., k + n - 1. -/
def ok : ℕ → ℕ → Bool
  | _, 0 => true
  | k, n + 1 => good (k * 2 ^ 624 - 1) && ok (k + 1) n

lemma ok_cert : ok 1 1871 = true := by decide +kernel

lemma ok_spec : ∀ n k i, ok k n = true → i < n →
    ¬ ((k + i) * 2 ^ 624 - 1).Prime := by
  intro n
  induction n with
  | zero => intro k i _ hi; simp at hi
  | succ n ih =>
    intro k i h hi
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨h1, h4⟩ := h
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact good_spec _ h1
    | succ i =>
      have := ih (k + 1) i h4 (by omega)
      rwa [show k + 1 + i = k + (i + 1) by ring] at this

end OMA.P_oeis_a085427

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085427.main) := by
  intro h
  obtain ⟨k, hk0, hk, hp⟩ := h 624 (by norm_num)
  have := OMA.P_oeis_a085427.ok_spec 1871 1 (k - 1) OMA.P_oeis_a085427.ok_cert
    (by omega)
  rw [show 1 + (k - 1) = k by omega] at this
  exact this hp
