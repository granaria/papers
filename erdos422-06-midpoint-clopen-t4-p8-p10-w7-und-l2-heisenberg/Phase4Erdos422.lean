import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Erdős #422 (Hofstadter Q-Folge) — Phase 4: Midpoint-Clopen-Turm `T^4(C)`, `Q^(1)`-Bulk & `V_K`-Reset, Gekoppelte Perioden `P = 8, 10`, Bandbreite `W ≤ 7` und `L²`-Kausal-Analyse

**Fassung vom 6. Dezember 2026**
Vollständig eigenständige, Referee-auditierte und recyclingfreie Lean-4.28.0-Formalisierung
(disjunkt zu Modulen 1–95, Phase 1, beiden Phase-2-Paketen sowie beiden Phase-3-Paketen
`Phase3Erdos422.lean` und `NeueMethodenPhase3.lean`).

## Qualitäts- und Transparenzgarantie
- **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `axiom`, Standard-`maxHeartbeats`**,
  ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.
- **Ehrlicher Forschungsstand zu Erdős #422:** Beide Hauptfragen (globale Existenz von klassischem
  Hofstadter-`Q` sowie unendlich viele Fehlwerte von klassischem `Q`) und der unbedingte Abschluss
  des letzten Bulk-Streifens `(C-Right)` für `Q^(1)` bleiben **offen**. Rein empirische
  C- und Python-Befunde (`T^5..T^10`, `W = 8, 9`, `Q^(1)`-Bulk-Scans, `Var_R → 1,000`) werden hier
  bewusst nicht als Theoreme behauptet.

## Die 12 Referee-freigegebenen Phase-4-Hauptsätze (`namespace Phase4Erdos422`)

### Block I — Vektor 4A: 2-adische Midpoint-Clopen-Engine & `T^4(C)` (`Erdos422Phase4Rolle2`)
1. `satz1_midpoint_clopen_engine_conolly_und_basisverdopplung`
2. `satz2_all_m_schockspitzen_verdopplung_und_positiv_dichter_clopen_zylinder`
3. `satz3_T4_vollbeweis_existenz_fehlwerte_nichtmonotonie_und_scharfe_abweichung`

### Block II — Vektor 4B: `Q^(1) = K_self-L(C)` (`Erdos422Phase4Rolle3`)
4. `satz4_conolly_subadditivitaet_intervallsteigung_und_flachdichte`
5. `satz5_q1_multischritt_hexagon_kontraktion_und_conolly_block_kopplung`
6. `satz6_vk_erste_haelfte_lockin_schalenend_reset_und_driftfreiheit`

### Block III — Vektor 4C-1: Gekoppelte Perioden `P = 8, 10` & Bandbreite `W ≤ 7` (`Erdos422Phase4Rolle1`)
7. `satz7_gekoppelte_periode_8_unmoeglichkeit`
8. `satz8_gekoppelte_periode_10_unmoeglichkeit`
9. `satz9_aperiodisches_bandbreitenverbot_w6_und_w7`

### Block IV — Vektor 4C-2: `L²`-Heisenberg, `256/625`-Kollision & Schwellen-Todeshals (`Erdos422Phase4Rolle4`)
10. `satz10_unbedingte_l2_heisenberg_und_n_viertel_dual_exzess_dichotomie`
11. `satz11_rekursive_zweischritt_kollisions_master_ungleichung_und_pareto_durchbruch`
12. `satz12_allgemeiner_schwellen_todeshals_dQ4_kaskade_kausale_bruecke_und_min_witness_d5`
-/

-- ============================================================================
-- Vektor 4A (Rolle 2 — Algebra & Automaten: Midpoint-Clopen-Engine & T^4(C))
-- ============================================================================

namespace Erdos422Phase4Rolle2

open Finset BigOperators

-- ============================================================================
-- TEIL 0: GRUNDBEGRIFFE, 2-ADISCHE MIDPOINT-GEOMETRIE & KERNEL-BÄUME
-- ============================================================================

/-- Globale Legalität einer Folge mit klassischem Start `u 1 = 1, u 2 = 1`. -/
def IsLegal (u : ℕ → ℕ) : Prop :=
  u 1 = 1 ∧ u 2 = 1 ∧ ∀ n, 3 ≤ n → 1 ≤ u (n - 1) ∧ u (n - 1) < n ∧ 1 ≤ u (n - 2) ∧ u (n - 2) < n

/-- Semi-Picard-Operator `T(u) = v`: beide Außenwerte aus `u`, innere Adressen aus `v`. -/
def IsSemiPicard (u v : ℕ → ℕ) : Prop :=
  IsLegal v ∧ ∀ n, 3 ≤ n → v n = u (n - v (n - 1)) + u (n - v (n - 2))

/-- Binäre Quersumme `s_2(n)`. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      (n + 1) % 2 + popcount ((n + 1) / 2)

/-- Strukturell rekursive Quersumme mit Fuel `t` (für sofortige Kernel-Reduktion in `by decide`). -/
def popcountFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => n % 2 + popcountFuel t (n / 2)

/-- 2-adische Bewertung `ν_2(n)` (`val2 0 = 0`). -/
def val2 : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
        1 + val2 ((n + 1) / 2)
      else 0

/-- Exakte Conolly-Letztindex-Koordinate `L_C(M) = 2M - s_2(M) + 1`. -/
def L_C (M : ℕ) : ℕ := 2 * M - popcount M + 1

/-- Dyadische Midpoint-Koordinate `M_mid r k = 2^(r-1) * (2*k - 1) = B*k - B/2` (`B = 2^r`). -/
def M_mid (r k : ℕ) : ℕ := 2 ^ (r - 1) * (2 * k - 1)

/-- Geschlossene gewichtete dyadische Summe über die `2^d` Restklassen mod `2^d`. -/
def dyadicSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | d + 1, f => 2 ^ d * f 0 + dyadicSum d (fun t => f (t + 1))

private lemma two_pow_succ_eq (g : ℕ) : 2 ^ (g + 1) = 2 * 2 ^ g := by
  rw [pow_succ]; ring

private lemma two_pow_eq_two_mul_pred (g : ℕ) (hg : 1 ≤ g) : 2 ^ g = 2 * 2 ^ (g - 1) := by
  have h := two_pow_succ_eq (g - 1)
  rwa [show g - 1 + 1 = g by omega] at h

private lemma popcount_eq (n : ℕ) (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => omega
  | succ k => simp [popcount]

private lemma popcountFuel_eq (t s : ℕ) (hs : s < 2 ^ t) : popcountFuel t s = popcount s := by
  induction t generalizing s with
  | zero =>
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0; simp [popcountFuel, popcount]
  | succ t ih =>
    have hp : 2 ^ (t + 1) = 2 * 2 ^ t := two_pow_succ_eq t
    by_cases hs0 : s = 0
    · subst hs0
      simp only [popcountFuel, Nat.zero_mod, Nat.zero_div, zero_add]
      exact ih 0 (pow_pos (by decide) t)
    · rw [popcountFuel, popcount_eq s (by omega), ih (s / 2) (by omega)]

private lemma popcount_two_mul (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => simp [popcount]
  | succ k =>
    rw [popcount_eq (2 * (k + 1)) (by omega)]
    have hmod : (2 * (k + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
    rw [hmod, hdiv, zero_add]

private lemma popcount_two_mul_add_one (m : ℕ) : popcount (2 * m + 1) = 1 + popcount m := by
  rw [popcount_eq (2 * m + 1) (by omega)]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv]

private lemma popcount_pow_two_mul (r k : ℕ) : popcount (2 ^ r * k) = popcount k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have : 2 ^ (r + 1) * k = 2 * (2 ^ r * k) := by ring
    rw [this, popcount_two_mul, ih]

private lemma popcount_le (n : ℕ) : popcount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [popcount]
    | succ k =>
      rw [popcount_eq (k + 1) (by omega)]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
      have hle := ih ((k + 1) / 2) hlt
      omega

private lemma popcount_one : popcount 1 = 1 := by
  rw [popcount_eq 1 (by omega)]; simp [popcount]

private lemma popcount_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ popcount k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [popcount_eq k (by omega)]
    by_cases hmod : k % 2 = 0
    · have := ih (k / 2) (by omega) (by omega); omega
    · omega

private lemma popcount_pow_two_mul_add (t k s : ℕ) (hs : s < 2 ^ t) :
    popcount (2 ^ t * k + s) = popcount k + popcount s := by
  induction t generalizing s with
  | zero =>
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0; simp [popcount]
  | succ t ih =>
    have hp : 2 ^ (t + 1) = 2 * 2 ^ t := two_pow_succ_eq t
    rcases Nat.even_or_odd s with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h2q : q + q = 2 * q := by ring
      rw [h2q] at hs ⊢
      have hsum : 2 ^ (t + 1) * k + 2 * q = 2 * (2 ^ t * k + q) := by ring
      rw [hsum, popcount_two_mul, popcount_two_mul]
      exact ih q (by omega)
    · have hsum : 2 ^ (t + 1) * k + (2 * q + 1) = 2 * (2 ^ t * k + q) + 1 := by ring
      rw [hsum, popcount_two_mul_add_one, popcount_two_mul_add_one, ih q (by omega)]
      omega

private lemma popcount_pow_two_add (g k : ℕ) (hk : k < 2 ^ g) :
    popcount (2 ^ g + k) = 1 + popcount k := by
  have := popcount_pow_two_mul_add g 1 k hk
  simpa [popcount_one] using this

private lemma popcount_pow_two_sub_one (g : ℕ) : popcount (2 ^ g - 1) = g := by
  induction g with
  | zero => simp [popcount]
  | succ g ih =>
    have hp : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by decide)
    have hsub : 2 ^ (g + 1) - 1 = 2 * (2 ^ g - 1) + 1 := by omega
    rw [hsub, popcount_two_mul_add_one, ih]; omega

private lemma val2_odd (m : ℕ) : val2 (2 * m + 1) = 0 := by
  simp [val2]

private lemma val2_two_mul (m : ℕ) (hm : 0 < m) : val2 (2 * m) = 1 + val2 m := by
  cases m with
  | zero => omega
  | succ k =>
    have hpos : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hpos]
    conv_lhs => rw [val2]
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    simp only [hmod, ↓reduceIte, hdiv]

private lemma val2_pow_two_mul (r k : ℕ) (hk : 0 < k) : val2 (2 ^ r * k) = r + val2 k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : 0 < 2 ^ r * k := Nat.mul_pos (pow_pos (by decide) r) hk
    have heq : 2 ^ (r + 1) * k = 2 * (2 ^ r * k) := by ring
    rw [heq, val2_two_mul _ hpos, ih]; omega

private lemma val2_pow_two_mul_add_lt (d q r : ℕ) (hr1 : 1 ≤ r) (hrlt : r < 2 ^ d) :
    val2 (2 ^ d * q + r) = val2 r := by
  induction d generalizing q r with
  | zero => simp at hrlt; omega
  | succ d ih =>
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by ring
      rw [h2m] at hr1 hrlt ⊢
      have heq : 2 ^ (d + 1) * q + 2 * m = 2 * (2 ^ d * q + m) := by rw [hp]; ring
      rw [heq, val2_two_mul _ (by omega), val2_two_mul m (by omega), ih q m (by omega) (by omega)]
    · have heq : 2 ^ (d + 1) * q + (2 * m + 1) = 2 * (2 ^ d * q + m) + 1 := by rw [hp]; ring
      rw [heq, val2_odd, val2_odd]

private lemma popcount_succ_add_val2 (m : ℕ) : popcount (m + 1) + val2 (m + 1) = popcount m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by ring
      rw [h2k, popcount_two_mul_add_one, val2_odd, popcount_two_mul]; omega
    · have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [hsucc, popcount_two_mul, val2_two_mul (k + 1) (by omega), popcount_two_mul_add_one]
      have hih := ih k (by omega); omega

private lemma L_C_eq_fuel (t M : ℕ) (hM : M < 2 ^ t) : L_C M = 2 * M - popcountFuel t M + 1 := by
  unfold L_C; rw [popcountFuel_eq t M hM]

lemma L_C_double (M : ℕ) : L_C (2 * M) = 2 * M + L_C M := by
  unfold L_C; rw [popcount_two_mul]; have := popcount_le M; omega

lemma L_C_succ (M : ℕ) : L_C (M + 1) = L_C M + val2 (M + 1) + 1 := by
  unfold L_C
  have h1 := popcount_succ_add_val2 M
  have hle1 := popcount_le M; have hle2 := popcount_le (M + 1); omega

lemma L_C_pow_two (r : ℕ) : L_C (2 ^ r) = 2 ^ (r + 1) := by
  unfold L_C
  have hpc : popcount (2 ^ r) = 1 := by
    have := popcount_pow_two_mul r 1; simpa [popcount_one] using this
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := two_pow_succ_eq r
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  rw [hpc]; omega

lemma M_mid_eq_mul_add (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    M_mid r k = 2 ^ r * (k - 1) + 2 ^ (r - 1) := by
  unfold M_mid
  have hp : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred r hr
  rw [hp, show 2 * k - 1 = 2 * (k - 1) + 1 by omega]; ring

lemma M_mid_double (r k : ℕ) (hr : 1 ≤ r) : M_mid (r + 1) k = 2 * M_mid r k := by
  unfold M_mid
  have hp : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred r hr
  simp only [Nat.add_sub_cancel]; rw [hp]; ring

lemma popcount_M_mid (r k : ℕ) (hk : 1 ≤ k) : popcount (M_mid r k) = 1 + popcount (k - 1) := by
  unfold M_mid
  rw [popcount_pow_two_mul, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, popcount_two_mul_add_one]

lemma L_C_M_mid_double (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    L_C (M_mid (r + 1) k) = 2 ^ (r + 1) * (k - 1) + 2 ^ r + L_C (M_mid r k) := by
  rw [M_mid_double r k hr, L_C_double, M_mid_eq_mul_add r k hr hk, two_pow_succ_eq r]
  have hp : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred r hr
  rw [hp]; ring

private lemma mul_eq_mul_pred_add (a k : ℕ) (hk : 1 ≤ k) : a * k = a * (k - 1) + a := by
  cases k with
  | zero => omega
  | succ m => simp [Nat.mul_succ]

/-- Exakte Midpoint-Blocklänge: `L_C (M_mid r (k + 1)) = L_C (M_mid r k) + (2 * 2^r - 1) + val2 k`. -/
lemma L_C_M_mid_succ (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    L_C (M_mid r (k + 1)) = L_C (M_mid r k) + (2 * 2 ^ r - 1) + val2 k := by
  unfold L_C
  rw [popcount_M_mid r (k + 1) (by omega), popcount_M_mid r k hk, show k + 1 - 1 = k by omega]
  have hM1 := M_mid_eq_mul_add r k hr hk
  have hM2 := M_mid_eq_mul_add r (k + 1) hr (by omega)
  rw [show k + 1 - 1 = k by omega] at hM2
  have hMdiff : M_mid r (k + 1) = M_mid r k + 2 ^ r := by
    rw [hM1, hM2, mul_eq_mul_pred_add (2 ^ r) k hk]; omega
  have hpc := popcount_succ_add_val2 (k - 1)
  rw [show k - 1 + 1 = k by omega] at hpc
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h2rm1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by decide)
  have hle_km1 : popcount (k - 1) ≤ k - 1 := popcount_le (k - 1)
  have hle_k : popcount k ≤ k := popcount_le k
  have hle1 : 1 + popcount (k - 1) ≤ 2 * M_mid r k := by rw [hM1]; nlinarith
  have hle2 : 1 + popcount k ≤ 2 * M_mid r (k + 1) := by rw [hM2]; nlinarith
  omega

lemma L_C_M_mid_ge (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    2 ^ r * (k - 1) + 2 ^ r ≤ L_C (M_mid r k) := by
  unfold L_C
  rw [popcount_M_mid r k hk, M_mid_eq_mul_add r k hr hk]
  have hp : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred r hr
  have hpc : popcount (k - 1) ≤ k - 1 := popcount_le (k - 1)
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hmul : k - 1 ≤ 2 ^ r * (k - 1) := Nat.le_mul_of_pos_left (k - 1) h2r
  omega

/-- Exakte Halb-Verschiebung bei Basisverdopplung: `L_C (M_mid (r+1) K) = L_C (M_mid r (2*K - 1)) + 2^r`. -/
lemma L_C_M_mid_half_offset (r K : ℕ) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    L_C (M_mid (r + 1) K) = L_C (M_mid r (2 * K - 1)) + 2 ^ r := by
  unfold L_C
  rw [popcount_M_mid (r + 1) K hK, popcount_M_mid r (2 * K - 1) (by omega)]
  have hpc_eq : popcount (2 * K - 1 - 1) = popcount (K - 1) := by
    rw [show 2 * K - 1 - 1 = 2 * (K - 1) by omega, popcount_two_mul]
  rw [hpc_eq]
  have hp : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred r hr
  set q := K - 1
  have hKeq : K = q + 1 := by omega
  have hM1 : M_mid (r + 1) K = 2 * 2 ^ (r - 1) * (2 * q + 1) := by
    unfold M_mid; simp only [Nat.add_sub_cancel]; rw [hp, hKeq, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]
  have hM2 : M_mid r (2 * K - 1) = 2 ^ (r - 1) * (4 * q + 1) := by
    unfold M_mid; rw [hKeq, show 2 * (2 * (q + 1) - 1) - 1 = 4 * q + 1 by omega]
  have hM_rel : 2 * M_mid (r + 1) K = 2 * M_mid r (2 * K - 1) + 2 ^ r := by
    rw [hM1, hM2, hp]; ring
  have h2rm1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by decide)
  have hle_q : popcount q ≤ q := popcount_le q
  have hle2 : 1 + popcount q ≤ 2 * M_mid r (2 * K - 1) := by rw [hM2]; nlinarith
  have hle1 : 1 + popcount q ≤ 2 * M_mid (r + 1) K := by omega
  omega

/-- Exakte Position des zentralen Plateaus `2^r * k` im Midpoint-Block `k`. -/
lemma L_C_mul_eq_M_mid (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    L_C (2 ^ r * k) = L_C (M_mid r k) + 2 ^ r + val2 k := by
  unfold L_C
  rw [popcount_pow_two_mul, popcount_M_mid r k hk, M_mid_eq_mul_add r k hr hk]
  have hp : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred r hr
  have hpc := popcount_succ_add_val2 (k - 1)
  rw [show k - 1 + 1 = k by omega] at hpc
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h2rm1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by decide)
  have hle_k : popcount k ≤ k := popcount_le k
  have hle_km1 : popcount (k - 1) ≤ k - 1 := popcount_le (k - 1)
  have hmul : 2 * (2 ^ r * k) = 2 * (2 ^ r * (k - 1) + 2 ^ (r - 1)) + 2 ^ r := by
    rw [mul_eq_mul_pred_add (2 ^ r) k hk, hp]; ring
  have hle1 : popcount k ≤ 2 * (2 ^ r * k) := by nlinarith
  have hle2 : 1 + popcount (k - 1) ≤ 2 * (2 ^ r * (k - 1) + 2 ^ (r - 1)) := by nlinarith
  omega

private lemma L_C_pow_two_mul_add_small (t k s : ℕ) (hs : s < 2 ^ t) :
    L_C (2 ^ t * k + s) = L_C (2 ^ t * k) + (2 * s - popcount s) := by
  unfold L_C
  rw [popcount_pow_two_mul_add t k s hs, popcount_pow_two_mul]
  have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have hpk : popcount k ≤ 2 * (2 ^ t * k) := by have := popcount_le k; nlinarith
  have hps : popcount s ≤ 2 * s := by have := popcount_le s; omega
  omega

/-- Exakte Endpunktformel der 1024-Block-Superperiode von `T_4`. -/
lemma L_C_M_mid_7_superperiod (Q : ℕ) :
    L_C (M_mid 7 (2 + 1024 * Q)) = 383 + 262144 * Q - popcount Q := by
  unfold L_C
  have hM : M_mid 7 (2 + 1024 * Q) = 192 + 131072 * Q := by
    unfold M_mid; norm_num; omega
  have hpc : popcount (M_mid 7 (2 + 1024 * Q)) = 2 + popcount Q := by
    rw [popcount_M_mid 7 (2 + 1024 * Q) (by omega)]
    rw [show 2 + 1024 * Q - 1 = 2 ^ 10 * Q + 1 by norm_num; omega]
    rw [popcount_pow_two_mul_add 10 Q 1 (by norm_num), popcount_one]; omega
  rw [hpc, hM]
  have hle : popcount Q ≤ Q := popcount_le Q
  omega

/-- Exakte Conolly-Inversion: `∀ M ≥ 2, L_C (M - 1) < n ≤ L_C M → C n = M`. -/
lemma conolly_inversion (C : ℕ → ℕ) (h1 : C 1 = 1) (h2 : C 2 = 1)
    (hrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) :
    ∀ M, 2 ≤ M → ∀ n, L_C (M - 1) < n → n ≤ L_C M → C n = M := by
  have h3 : C 3 = 2 := by have := hrec 3 le_rfl; simp [h1, h2] at this; exact this
  have h4 : C 4 = 2 := by have := hrec 4 (by omega); simp [h2, h3] at this; exact this
  have hmain : ∀ g, 1 ≤ g →
      (∀ j, 1 ≤ j → j ≤ g → C (2 ^ j) = 2 ^ (j - 1)) ∧
      (∀ j r, 1 ≤ j → j < g → 1 ≤ r → r < 2 ^ j → C (2 ^ j + r) = 2 ^ (j - 1) + C (r + 1)) ∧
      (∀ n, 2 ≤ n → n ≤ 2 ^ g → C (n - 1) ≤ C n ∧ C n ≤ C (n - 1) + 1) ∧
      (∀ k, 1 ≤ k → k ≤ 2 ^ g → k ≤ 2 * C k ∧ C k ≤ k) := by
    intro g hg
    induction g, hg using Nat.le_induction with
    | base =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2; have : j = 1 := by omega
        subst this; simpa using h2
      · intro j r hj1 hj2; omega
      · intro n hn1 hn2; have : n = 2 := by omega
        subst this; simp [h1, h2]
      · intro k hk1 hk2
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl <;> simp [h1, h2]
    | succ g hg ih =>
      rcases ih with ⟨ih_pow, ih_shift, ih_step, ih_bnd⟩
      have h_prev_end : C (2 ^ g - 1) = 2 ^ (g - 1) := by
        by_cases hg1 : g = 1
        · subst hg1; simpa using h1
        · have hp : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
          have h2gm1 : 2 ≤ 2 ^ (g - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [show 2 ^ g - 1 = 2 ^ (g - 1) + (2 ^ (g - 1) - 1) by omega,
              ih_shift (g - 1) (2 ^ (g - 1) - 1) (by omega) (by omega) (by omega) (by omega),
              show 2 ^ (g - 1) - 1 + 1 = 2 ^ (g - 1) by omega,
              ih_pow (g - 1) (by omega) (by omega)]
          have hp2 : 2 ^ (g - 1) = 2 * 2 ^ (g - 1 - 1) := two_pow_eq_two_mul_pred (g - 1) (by omega)
          omega
      have h_pow_g : C (2 ^ g) = 2 ^ (g - 1) := ih_pow g hg le_rfl
      have hshift_g : ∀ r, 1 ≤ r → r < 2 ^ g → C (2 ^ g + r) = 2 ^ (g - 1) + C (r + 1) := by
        intro r
        induction r using Nat.strong_induction_on with
        | h r ihr =>
          intro hr1 hrlt
          by_cases hg1 : g = 1
          · subst hg1; have : r = 1 := by omega
            subst this; simpa [h2] using h3
          have hp : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
          have hp2 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
            simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_eq_two_mul_pred (g - 1) (by omega)
          have h2gm1 : 2 ≤ 2 ^ (g - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          by_cases hr_eq1 : r = 1
          · subst hr_eq1
            have hn := hrec (2 ^ g + 1) (by omega)
            rw [show 2 ^ g + 1 - 1 = 2 ^ g by omega,
                show 2 ^ g + 1 - 2 = 2 ^ g - 1 by omega, h_pow_g, h_prev_end] at hn
            rw [show 2 ^ g + 1 - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 by omega,
                show 2 ^ g - 2 ^ (g - 1) = 2 ^ (g - 1) by omega,
                ih_shift (g - 1) 1 (by omega) (by omega) le_rfl (by omega),
                ih_pow (g - 1) (by omega) (by omega), show 1 + 1 = 2 by omega, h2] at hn
            rw [hn, show 1 + 1 = 2 by omega, h2, show g - 1 - 1 = g - 2 by omega]; omega
          · by_cases hr_eq2 : r = 2
            · subst hr_eq2
              have h1step : C (2 ^ g + 1) = 2 ^ (g - 1) + 1 := by
                have := ihr 1 (by omega) le_rfl (by omega); simpa [h2] using this
              have hn := hrec (2 ^ g + 2) (by omega)
              rw [show 2 ^ g + 2 - 1 = 2 ^ g + 1 by omega,
                  show 2 ^ g + 2 - 2 = 2 ^ g by omega, h1step, h_pow_g] at hn
              rw [show 2 ^ g + 2 - (2 ^ (g - 1) + 1) = 2 ^ (g - 1) + 1 by omega,
                  show 2 ^ g + 1 - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 by omega,
                  ih_shift (g - 1) 1 (by omega) (by omega) le_rfl (by omega),
                  show 1 + 1 = 2 by omega, h2] at hn
              rw [hn, show 2 + 1 = 3 by omega, h3, show g - 1 - 1 = g - 2 by omega]; omega
            · have hrm1 := ihr (r - 1) (by omega) (by omega) (by omega)
              have hrm2 := ihr (r - 2) (by omega) (by omega) (by omega)
              rw [show r - 1 + 1 = r by omega] at hrm1
              rw [show r - 2 + 1 = r - 1 by omega] at hrm2
              have hn := hrec (2 ^ g + r) (by omega)
              rw [show 2 ^ g + r - 1 = 2 ^ g + (r - 1) by omega,
                  show 2 ^ g + r - 2 = 2 ^ g + (r - 2) by omega, hrm1, hrm2] at hn
              have hdiff_le : ∀ a b, 2 ≤ a → a ≤ b → b ≤ 2 ^ g → a - C a ≤ b - C b := by
                intro a b ha hab hb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
                induction t with
                | zero => simp
                | succ t iht =>
                  have h1' := iht (by omega) (by omega)
                  have hs := ih_step (a + t + 1) (by omega) (by omega)
                  have hb1 := ih_bnd (a + t) (by omega) (by omega)
                  have hb2 := ih_bnd (a + t + 1) (by omega) (by omega)
                  rw [show a + t + 1 - 1 = a + t by omega] at hs
                  rw [show a + (t + 1) = a + t + 1 by omega]; omega
              have h_sa_lo : 1 ≤ r - C r := by
                have := hdiff_le 2 r le_rfl (by omega) (by omega); rw [h2] at this; omega
              have h_sa_hi : r - C r < 2 ^ (g - 1) := by
                have := hdiff_le r (2 ^ g - 1) (by omega) (by omega) (by omega)
                rw [h_prev_end] at this; omega
              have h_sb_lo : 1 ≤ r - 1 - C (r - 1) := by
                have := hdiff_le 2 (r - 1) le_rfl (by omega) (by omega); rw [h2] at this; omega
              have h_sb_hi : r - 1 - C (r - 1) < 2 ^ (g - 1) := by
                have := hdiff_le (r - 1) (2 ^ g - 1) (by omega) (by omega) (by omega)
                rw [h_prev_end] at this; omega
              have hCr_le : C r ≤ r := (ih_bnd r (by omega) (by omega)).2
              have hCrm1_le : C (r - 1) ≤ r - 1 := (ih_bnd (r - 1) (by omega) (by omega)).2
              rw [show 2 ^ g + r - (2 ^ (g - 1) + C r) = 2 ^ (g - 1) + (r - C r) by omega,
                  show 2 ^ g + (r - 1) - (2 ^ (g - 1) + C (r - 1)) =
                    2 ^ (g - 1) + (r - 1 - C (r - 1)) by omega] at hn
              rw [ih_shift (g - 1) (r - C r) (by omega) (by omega) h_sa_lo h_sa_hi,
                  ih_shift (g - 1) (r - 1 - C (r - 1)) (by omega) (by omega) h_sb_lo h_sb_hi] at hn
              have hCrp1 := hrec (r + 1) (by omega)
              rw [show r + 1 - 1 = r by omega, show r + 1 - 2 = r - 1 by omega] at hCrp1
              rw [show r - C r + 1 = r + 1 - C r by omega,
                  show r - 1 - C (r - 1) + 1 = r - C (r - 1) by omega,
                  show g - 1 - 1 = g - 2 by omega] at hn
              omega
      have h_pow_succ : C (2 ^ (g + 1)) = 2 ^ g := by
        by_cases hg1 : g = 1
        · subst hg1; simpa using h4
        have hp : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
        have hp1 : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
        have h4g : 4 ≤ 2 ^ g := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hm1 : C (2 ^ (g + 1) - 1) = 2 ^ g := by
          rw [show 2 ^ (g + 1) - 1 = 2 ^ g + (2 ^ g - 1) by omega,
              hshift_g (2 ^ g - 1) (by omega) (by omega),
              show 2 ^ g - 1 + 1 = 2 ^ g by omega, h_pow_g]; omega
        have hm2 : C (2 ^ (g + 1) - 2) = 2 ^ g := by
          rw [show 2 ^ (g + 1) - 2 = 2 ^ g + (2 ^ g - 2) by omega,
              hshift_g (2 ^ g - 2) (by omega) (by omega),
              show 2 ^ g - 2 + 1 = 2 ^ g - 1 by omega, h_prev_end]; omega
        have hn := hrec (2 ^ (g + 1)) (by omega)
        rw [hm1, hm2, show 2 ^ (g + 1) - 2 ^ g = 2 ^ g by omega,
            show 2 ^ (g + 1) - 1 - 2 ^ g = 2 ^ g - 1 by omega, h_pow_g, h_prev_end] at hn
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = g + 1
        · subst hjeq; simpa using h_pow_succ
        · exact ih_pow j hj1 (by omega)
      · intro j r hj1 hj2 hr1 hrlt
        by_cases hjeq : j = g
        · subst hjeq; exact hshift_g r hr1 hrlt
        · exact ih_shift j r hj1 (by omega) hr1 hrlt
      · intro n hn1 hn2
        by_cases hle : n ≤ 2 ^ g
        · exact ih_step n hn1 hle
        · have hp : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
          have hp1 : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g hg
          have h2g : 2 ≤ 2 ^ g := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
          by_cases hne : n = 2 ^ (g + 1)
          · subst hne
            have hm1 : C (2 ^ (g + 1) - 1) = 2 ^ g := by
              rw [show 2 ^ (g + 1) - 1 = 2 ^ g + (2 ^ g - 1) by omega,
                  hshift_g (2 ^ g - 1) (by omega) (by omega),
                  show 2 ^ g - 1 + 1 = 2 ^ g by omega, h_pow_g]; omega
            rw [h_pow_succ, hm1]; omega
          · by_cases hn_first : n = 2 ^ g + 1
            · subst hn_first
              rw [show 2 ^ g + 1 - 1 = 2 ^ g by omega,
                  hshift_g 1 le_rfl (by omega), h_pow_g, show 1 + 1 = 2 by omega, h2]; omega
            · let r := n - 2 ^ g
              rw [show n = 2 ^ g + r by omega, show 2 ^ g + r - 1 = 2 ^ g + (r - 1) by omega,
                  hshift_g r (by omega) (by omega), hshift_g (r - 1) (by omega) (by omega),
                  show r - 1 + 1 = r by omega]
              have hs := ih_step (r + 1) (by omega) (by omega)
              rw [show r + 1 - 1 = r by omega] at hs; omega
      · intro k hk1 hk2
        by_cases hle : k ≤ 2 ^ g
        · exact ih_bnd k hk1 hle
        · have hp : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
          have hp1 : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g hg
          by_cases hke : k = 2 ^ (g + 1)
          · subst hke; rw [h_pow_succ]; omega
          · let r := k - 2 ^ g
            rw [show k = 2 ^ g + r by omega, hshift_g r (by omega) (by omega)]
            have hb := ih_bnd (r + 1) (by omega) (by omega); omega
  have hpow : ∀ g, 1 ≤ g → C (2 ^ g) = 2 ^ (g - 1) := fun g hg => (hmain g hg).1 g hg le_rfl
  have hshift : ∀ g r, 1 ≤ g → 1 ≤ r → r < 2 ^ g → C (2 ^ g + r) = 2 ^ (g - 1) + C (r + 1) :=
    fun g r hg hr1 hrlt => (hmain (g + 1) (by omega)).2.1 g r hg (by omega) hr1 hrlt
  have hplat : ∀ g k, 1 ≤ g → k < g → C (2 ^ g - k) = 2 ^ (g - 1) := by
    intro g
    induction g with
    | zero => intro k hg; omega
    | succ g ih =>
      intro k _ hk
      by_cases hk0 : k = 0
      · subst hk0; simpa using hpow (g + 1) (by omega)
      · have hg1 : 1 ≤ g := by omega
        have hp : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
        have hkg : g < 2 ^ g := Nat.lt_two_pow_self
        rw [show 2 ^ (g + 1) - k = 2 ^ g + (2 ^ g - k) by omega,
            hshift g (2 ^ g - k) hg1 (by omega) (by omega),
            show 2 ^ g - k + 1 = 2 ^ g - (k - 1) by omega, ih (k - 1) hg1 (by omega)]
        have hp1 : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g hg1
        simp only [Nat.add_sub_cancel]; omega
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM2 n hlo hhi
    let j := Nat.log 2 M
    have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hj_lo : 2 ^ j ≤ M := Nat.pow_log_le_self 2 (by omega)
    have hj_hi : M < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    have hp_j1 : 2 ^ (j + 1) = 2 * 2 ^ j := two_pow_succ_eq j
    by_cases hpowM : M = 2 ^ j
    · rw [hpowM] at hlo hhi ⊢
      have hLC_M : L_C (2 ^ j) = 2 ^ (j + 1) := L_C_pow_two j
      have hLC_Mm1 : L_C (2 ^ j - 1) = 2 ^ (j + 1) - j - 1 := by
        unfold L_C; rw [popcount_pow_two_sub_one j]
        have hlt : j < 2 ^ j := Nat.lt_two_pow_self; omega
      rw [hLC_Mm1] at hlo; rw [hLC_M] at hhi
      have hlt : j < 2 ^ j := Nat.lt_two_pow_self
      rw [show n = 2 ^ (j + 1) - (2 ^ (j + 1) - n) by omega]
      simpa using hplat (j + 1) (2 ^ (j + 1) - n) (by omega) (by omega)
    · let k := M - 2 ^ j
      have hk1 : 1 ≤ k := by omega
      have hklt : k < 2 ^ j := by omega
      have hM_eq : M = 2 ^ j + k := by omega
      have hLC_M : L_C M = 2 ^ (j + 1) + L_C k - 1 := by
        rw [hM_eq]; unfold L_C; rw [popcount_pow_two_add j k hklt]
        have hpk := popcount_le k; omega
      have hLC_Mm1 : L_C (M - 1) = 2 ^ (j + 1) + L_C (k - 1) - 1 := by
        by_cases hk_eq1 : k = 1
        · rw [show M - 1 = 2 ^ j by omega, hk_eq1]; unfold L_C
          have hpc : popcount (2 ^ j) = 1 := by
            have := popcount_pow_two_mul j 1; simpa [popcount_one] using this
          rw [hpc]; simp [popcount]; omega
        · rw [show M - 1 = 2 ^ j + (k - 1) by omega]; unfold L_C
          rw [popcount_pow_two_add j (k - 1) (by omega)]
          have hpk := popcount_le (k - 1); omega
      rw [hLC_Mm1] at hlo; rw [hLC_M] at hhi
      have hLCk_le : L_C k ≤ 2 ^ (j + 1) := by
        unfold L_C; have := popcount_le k; have hpk1 := popcount_pos k hk1; omega
      let r := n - 2 ^ (j + 1)
      have hLCkm1_pos : 1 ≤ L_C (k - 1) := by unfold L_C; omega
      rw [show n = 2 ^ (j + 1) + r by omega,
          hshift (j + 1) r (by omega) (by omega) (by omega), Nat.add_sub_cancel]
      by_cases hk_eq1 : k = 1
      · rw [hk_eq1] at hlo hhi hM_eq
        have hLC0 : L_C 0 = 1 := by unfold L_C; simp [popcount]
        have hLC1 : L_C 1 = 2 := by unfold L_C; rw [popcount_one]
        rw [hLC1] at hhi; rw [show 1 - 1 = 0 by rfl, hLC0] at hlo
        have hr_eq1 : r = 1 := by omega
        rw [hr_eq1, show 1 + 1 = 2 by omega, h2]; omega
      · have hCk := ih k (by omega) (by omega) (r + 1) (by omega) (by omega)
        rw [hCk]; omega

/-- Geschlossene 2-adische Summenformel über `1..2^d`. -/
lemma sum_Ico_val2_cap (d : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ Finset.Ico 1 (2 ^ d + 1), f (Nat.min (val2 r) d)) = dyadicSum d f := by
  induction d generalizing f with
  | zero =>
    have hsing : Finset.Ico 1 (2 ^ 0 + 1) = {1} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; norm_num; omega
    rw [hsing, Finset.sum_singleton]
    have hv1 : val2 1 = 0 := val2_odd 0
    simp [hv1, dyadicSum]
  | succ d ih =>
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    have hsplit : Finset.Ico 1 (2 ^ (d + 1) + 1) =
        (Finset.Ico 1 (2 ^ (d + 1) + 1)).filter (fun r => r % 2 = 1) ∪
        (Finset.Ico 1 (2 ^ (d + 1) + 1)).filter (fun r => r % 2 = 0) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]; omega
    have hdisj : Disjoint
        ((Finset.Ico 1 (2 ^ (d + 1) + 1)).filter (fun r => r % 2 = 1))
        ((Finset.Ico 1 (2 ^ (d + 1) + 1)).filter (fun r => r % 2 = 0)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, dyadicSum]
    have hodd : (∑ r ∈ (Finset.Ico 1 (2 ^ (d + 1) + 1)).filter (fun r => r % 2 = 1),
        f (Nat.min (val2 r) (d + 1))) = 2 ^ d * f 0 := by
      have hbij : (∑ r ∈ (Finset.Ico 1 (2 ^ (d + 1) + 1)).filter (fun r => r % 2 = 1),
          f (Nat.min (val2 r) (d + 1))) = ∑ _j ∈ Finset.range (2 ^ d), f 0 := by
        refine Finset.sum_bij (fun r _ => (r - 1) / 2) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ico] at hr
          simp only [Finset.mem_range]; omega
        · intro a ha b hb hab; dsimp only at hab
          simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          refine ⟨2 * j + 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ico] at hr
          have hr_odd : r = 2 * ((r - 1) / 2) + 1 := by omega
          rw [hr_odd, val2_odd]; simp
      rw [hbij, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have heven : (∑ r ∈ (Finset.Ico 1 (2 ^ (d + 1) + 1)).filter (fun r => r % 2 = 0),
        f (Nat.min (val2 r) (d + 1))) = dyadicSum d (fun t => f (t + 1)) := by
      rw [← ih (fun t => f (t + 1))]
      refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ico] at hr
        simp only [Finset.mem_Ico]; omega
      · intro a ha b hb hab; dsimp only at hab
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm
        refine ⟨2 * m, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ico] at hr
        dsimp only
        have hr_even : r = 2 * (r / 2) := by omega
        have hm_pos : 0 < r / 2 := by omega
        conv_lhs => rw [hr_even, val2_two_mul (r / 2) hm_pos]
        have hmin : Nat.min (1 + val2 (r / 2)) (d + 1) = Nat.min (val2 (r / 2)) d + 1 := by
          simp only [Nat.min_def]; split_ifs <;> omega
        rw [hmin]
    rw [hodd, heven]

/-- Verschiebungs-Invarianz der gekappten 2-adischen Summe über beliebige `2^d` aufeinanderfolgende positive Indizes. -/
lemma sum_Ico_shift_val2_cap (d a : ℕ) (ha : 1 ≤ a) (f : ℕ → ℕ) :
    (∑ s ∈ Finset.Ico 0 (2 ^ d), f (Nat.min (val2 (a + s)) d)) = dyadicSum d f := by
  rw [← sum_Ico_val2_cap d f]
  have h2d : 0 < 2 ^ d := pow_pos (by decide) d
  refine Finset.sum_bij (fun s _ => if (a + s) % 2 ^ d = 0 then 2 ^ d else (a + s) % 2 ^ d) ?_ ?_ ?_ ?_
  · intro s _; simp only [Finset.mem_Ico]
    split_ifs with h
    · omega
    · have hlt := Nat.mod_lt (a + s) h2d; omega
  · intro s1 hs1 s2 hs2 heq
    dsimp only at heq
    simp only [Finset.mem_Ico] at hs1 hs2
    have hlt1 := Nat.mod_lt (a + s1) h2d
    have hlt2 := Nat.mod_lt (a + s2) h2d
    have hmod_eq : (a + s1) % 2 ^ d = (a + s2) % 2 ^ d := by
      split_ifs at heq with h1 h2
      · rw [h1, h2]
      · omega
      · omega
      · exact heq
    have hdiv1 := Nat.div_add_mod (a + s1) (2 ^ d)
    have hdiv2 := Nat.div_add_mod (a + s2) (2 ^ d)
    set q1 := (a + s1) / 2 ^ d
    set q2 := (a + s2) / 2 ^ d
    have hq_eq : q1 = q2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 ^ d * (q1 + 1) ≤ 2 ^ d * q2 := Nat.mul_le_mul_left (2 ^ d) (by omega)
        have h2 : 2 ^ d * (q1 + 1) = 2 ^ d * q1 + 2 ^ d := by ring
        omega
      · have h1 : 2 ^ d * (q2 + 1) ≤ 2 ^ d * q1 := Nat.mul_le_mul_left (2 ^ d) (by omega)
        have h2 : 2 ^ d * (q2 + 1) = 2 ^ d * q2 + 2 ^ d := by ring
        omega
    rw [hq_eq] at hdiv1; omega
  · intro r hr; simp only [Finset.mem_Ico] at hr
    set r0 := r % 2 ^ d
    set a0 := a % 2 ^ d
    have hr0 : r0 < 2 ^ d := Nat.mod_lt r h2d
    have ha0 : a0 < 2 ^ d := Nat.mod_lt a h2d
    let s := if a0 ≤ r0 then r0 - a0 else 2 ^ d + r0 - a0
    refine ⟨s, Finset.mem_Ico.mpr (by dsimp [s]; split_ifs <;> omega), ?_⟩
    dsimp only
    have hmod_as : (a + s) % 2 ^ d = r0 := by
      have ha_div := Nat.div_add_mod a (2 ^ d)
      dsimp only [s]
      split_ifs with hle
      · have heq : a + (r0 - a0) = r0 + 2 ^ d * (a / 2 ^ d) := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
      · have heq : a + (2 ^ d + r0 - a0) = r0 + 2 ^ d * (a / 2 ^ d + 1) := by
          have : 2 ^ d * (a / 2 ^ d + 1) = 2 ^ d * (a / 2 ^ d) + 2 ^ d := by ring
          omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
    rw [hmod_as]
    by_cases hr_eq : r = 2 ^ d
    · have hr0_zero : r0 = 0 := by dsimp [r0]; rw [hr_eq, Nat.mod_self]
      rw [if_pos hr0_zero, hr_eq]
    · have hr0_eq : r0 = r := Nat.mod_eq_of_lt (by omega)
      rw [if_neg (by omega), hr0_eq]
  · intro s _; dsimp only
    split_ifs with hzero
    · have hdiv := Nat.div_add_mod (a + s) (2 ^ d)
      rw [hzero, add_zero] at hdiv
      have hq_pos : 0 < (a + s) / 2 ^ d := by
        refine Nat.div_pos ?_ h2d
        by_contra hlt; push_neg at hlt
        have hmod := Nat.mod_eq_of_lt hlt
        omega
      have hv_lhs : val2 (a + s) = d + val2 ((a + s) / 2 ^ d) := by
        conv_lhs => rw [← hdiv]
        exact val2_pow_two_mul d _ hq_pos
      have hv_rhs : val2 (2 ^ d) = d := by
        have := val2_pow_two_mul d 1 (by omega)
        rw [mul_one, val2_odd 0, add_zero] at this; exact this
      rw [hv_lhs, hv_rhs]
      congr 1
      simp only [Nat.min_def]; split_ifs <;> omega
    · have hdiv := Nat.div_add_mod (a + s) (2 ^ d)
      have hlt := Nat.mod_lt (a + s) h2d
      have hv_eq : val2 (a + s) = val2 ((a + s) % 2 ^ d) := by
        conv_lhs => rw [← hdiv]
        exact val2_pow_two_mul_add_lt d ((a + s) / 2 ^ d) ((a + s) % 2 ^ d) (by omega) hlt
      rw [hv_eq]

-- Balancierte Binärbäume und Divide-and-Conquer-Quantoren (reines `by decide`, 0 `native_decide`)

/-- Balancierter Binärbaum über `ℕ` für `O(log N)`-Lookup direkt im Lean-4-Kernel. -/
inductive BTree where
  | L (v : ℕ) : BTree
  | N (l r : BTree) : BTree

open BTree

private def z2 : BTree := N (L 0) (L 0)
private def z4 : BTree := N z2 z2
private def z8 : BTree := N z4 z4
private def z16 : BTree := N z8 z8
private def z32 : BTree := N z16 z16
private def z64 : BTree := N z32 z32
private def z128 : BTree := N z64 z64
private def z256 : BTree := N z128 z128

/-- Strukturell rekursiver MSB-Lookup: `t.get (2^(d-1)) i` liest Eintrag `i` in `d` Schritten. -/
def BTree.get : BTree → ℕ → ℕ → ℕ
  | L v, _, _ => v
  | N l r, half, i =>
      if i < half then l.get (half / 2) i
      else r.get (half / 2) (i - half)

/-- Divide-and-Conquer-Allquantor auf `[lo, lo + 2^d)`: Rekursionstiefe exakt `d`. -/
def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

lemma allPow2_spec (d lo : ℕ) (p : ℕ → Bool) :
    allPow2 d lo p = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → p i = true := by
  induction d generalizing lo with
  | zero =>
    intro h i hlo hhi
    have hi : i = lo := by simp at hhi; omega
    subst hi; exact h
  | succ d ih =>
    intro h i hlo hhi
    simp only [allPow2, Bool.and_eq_true] at h
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    by_cases hmid : i < lo + 2 ^ d
    · exact ih lo h.1 i hlo hmid
    · exact ih (lo + 2 ^ d) h.2 i (by omega) (by omega)

/-- Divide-and-Conquer-Summe auf `[lo, lo + 2^d)`: Rekursionstiefe exakt `d`. -/
def sumPow2 : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, f => f lo
  | d + 1, lo, f => sumPow2 d lo f + sumPow2 d (lo + 2 ^ d) f

lemma sumPow2_eq_finset_sum (d lo : ℕ) (f : ℕ → ℕ) :
    sumPow2 d lo f = ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i := by
  induction d generalizing lo with
  | zero => simp [sumPow2]
  | succ d ih =>
    simp only [sumPow2, ih]
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    have hle1 : lo ≤ lo + 2 ^ d := by omega
    have hle2 : lo + 2 ^ d ≤ lo + 2 ^ (d + 1) := by omega
    rw [show lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) by omega]
    exact Finset.sum_Ico_consecutive f hle1 hle2

/-- Kernel-Checker für den Conolly-Basisblock `[1, nMax]`. -/
def checkBaseConolly (d nMax : ℕ) (cTab : ℕ → ℕ) : Bool :=
  (cTab 1 == 1) && (cTab 2 == 1) &&
  allPow2 d 0 (fun n =>
    if n < 3 then true
    else if nMax < n then true
    else
      let c1 := cTab (n - 1)
      let c2 := cTab (n - 2)
      decide (1 ≤ c1) && decide (c1 < n) && decide (1 ≤ c2) && decide (c2 < n - 1) &&
      (cTab n == cTab (n - c1) + cTab (n - 1 - c2)))

lemma certified_base_conolly {C : ℕ → ℕ} {d nMax : ℕ} {cTab : ℕ → ℕ}
    (h1 : C 1 = 1) (h2 : C 2 = 1)
    (hrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hn : nMax < 2 ^ d) (hchk : checkBaseConolly d nMax cTab = true) :
    ∀ n, 1 ≤ n → n ≤ nMax → C n = cTab n := by
  unfold checkBaseConolly at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnmax
    by_cases h_1 : n = 1
    · subst h_1; rw [h1, hchk.1.1]
    · by_cases h_2 : n = 2
      · subst h_2; rw [h2, hchk.1.2]
      · have h3 : 3 ≤ n := by omega
        have hall := allPow2_spec d 0 _ hchk.2 n (Nat.zero_le n) (by omega)
        rw [if_neg (by omega), if_neg (by omega)] at hall
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
        have hc1 := ih (n - 1) (by omega) (by omega) (by omega)
        have hc2 := ih (n - 2) (by omega) (by omega) (by omega)
        rw [hrec n h3, hc1, hc2]
        have ha := ih (n - cTab (n - 1)) (by omega) (by omega) (by omega)
        have hb := ih (n - 1 - cTab (n - 2)) (by omega) (by omega) (by omega)
        rw [ha, hb, hall.2]

/-- Kernel-Checker für den Semi-Picard-Basisblock `[1, nMax]`. -/
def checkBaseSP (d nMax : ℕ) (uTab vTab : ℕ → ℕ) : Bool :=
  (vTab 1 == 1) && (vTab 2 == 1) &&
  allPow2 d 0 (fun n =>
    if n < 3 then true
    else if nMax < n then true
    else
      let v1 := vTab (n - 1)
      let v2 := vTab (n - 2)
      decide (1 ≤ v1) && decide (v1 < n) && decide (1 ≤ v2) && decide (v2 < n) &&
      (vTab n == uTab (n - v1) + uTab (n - v2)))

lemma certified_base_semipicard {u v : ℕ → ℕ} {d nMax : ℕ} {uTab vTab : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → n ≤ nMax → u n = uTab n)
    (h1 : v 1 = 1) (h2 : v 2 = 1)
    (hrec : ∀ n, 3 ≤ n → v n = u (n - v (n - 1)) + u (n - v (n - 2)))
    (hn : nMax < 2 ^ d) (hchk : checkBaseSP d nMax uTab vTab = true) :
    ∀ n, 1 ≤ n → n ≤ nMax → v n = vTab n := by
  unfold checkBaseSP at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnmax
    by_cases h_1 : n = 1
    · subst h_1; rw [h1, hchk.1.1]
    · by_cases h_2 : n = 2
      · subst h_2; rw [h2, hchk.1.2]
      · have h3 : 3 ≤ n := by omega
        have hall := allPow2_spec d 0 _ hchk.2 n (Nat.zero_le n) (by omega)
        rw [if_neg (by omega), if_neg (by omega)] at hall
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
        have hv1 := ih (n - 1) (by omega) (by omega) (by omega)
        have hv2 := ih (n - 2) (by omega) (by omega) (by omega)
        rw [hrec n h3, hv1, hv2,
            hu (n - vTab (n - 1)) (by omega) (by omega),
            hu (n - vTab (n - 2)) (by omega) (by omega), hall.2]

-- ============================================================================
-- TEIL 1 (ZIEL 4A-2): ALLGEMEINE MIDPOINT-CLOPEN-ENGINE & ALL-m-HEBUNG
-- ============================================================================

/-- Rein-natürliche 2-adische Midpoint-Clopen-Automaten-Spezifikation auf Skala `B = 2^r` (`r ≥ 2`).
Für Block `k ≥ k0` mit Mittelpunkt `M_mid r k = 2^(r-1) * (2*k - 1)` und Länge
`L_k = (2 * 2^r - 1) + val2 k` gilt
`u (L_C (M_mid r k) + j) = 2^r * (k - 1) + S.evalBlock (val2 k) j` (`0 ≤ j ≤ L_k`).
Die `D` endlichen Clopen-Blätter (`vk < D`) sind `finLeaf vk j`; das unendliche `0`-Zylinder-Blatt
(`vk ≥ D`) besteht aus `infLeft` (Länge `lenL`), zentralem unendlichem Plateau `2^r`
(Länge `vk + midShift`) und `infRight` (Länge `lenR`) mit `lenL + midShift + lenR = 2 * 2^r`. -/
structure MidpointSpec where
  r        : ℕ
  D        : ℕ
  ym1      : ℕ
  y0       : ℕ
  lenL     : ℕ
  midShift : ℕ
  lenR     : ℕ
  finLeaf  : ℕ → ℕ → ℕ
  infLeft  : ℕ → ℕ
  infRight : ℕ → ℕ

/-- Auswertung der Midpoint-Spezifikation bei Bewertung `vk = val2 k` und Blockoffset `j`. -/
def MidpointSpec.evalBlock (S : MidpointSpec) (vk j : ℕ) : ℕ :=
  if vk < S.D then
    S.finLeaf vk j
  else if j < S.lenL then
    S.infLeft j
  else if j < S.lenL + vk + S.midShift then
    2 ^ S.r
  else
    S.infRight (j - (S.lenL + vk + S.midShift))

/-- Ein global wohldefinierter 2-adischer Midpoint-Clopen-Automat ab Block `k0 ≥ 1`. -/
structure IsMidpointAutomaton (u : ℕ → ℕ) (S : MidpointSpec) (k0 : ℕ) : Prop where
  hr      : 2 ≤ S.r
  hk0     : 1 ≤ k0
  hlenL   : 1 ≤ S.lenL
  hmid    : 2 ≤ S.midShift
  hlenR   : 2 ≤ S.lenR
  hsum    : S.lenL + S.midShift + S.lenR = 2 * 2 ^ S.r
  profile : ∀ k, k0 ≤ k → ∀ j, j ≤ (2 * 2 ^ S.r - 1) + val2 k →
    u (L_C (M_mid S.r k) + j) = 2 ^ S.r * (k - 1) + S.evalBlock (val2 k) j

/-- Kernel-Checker für die Conolly-Midpoint-Spezifikation auf beliebiger Skala `r ≥ 2`. -/
def checkConollyMid (r : ℕ) (patL patR : ℕ → ℕ) : Bool :=
  let B := 2 ^ r
  let half := 2 ^ (r - 1)
  (patL 0 == half) &&
  allPow2 r 0 (fun j =>
    if j = 0 then true
    else if B - r ≤ j then true
    else
      let v := patL j
      let t := v - half
      decide (half < v) && decide (v < B) &&
      decide (2 * (t - 1) - popcountFuel r (t - 1) < j) &&
      decide (j ≤ 2 * t - popcountFuel r t)) &&
  allPow2 r 0 (fun i =>
    if B - 1 ≤ i then true
    else
      let v := patR i
      let t := v - B
      decide (B < v) && decide (v ≤ B + half) &&
      decide (2 * (t - 1) - popcountFuel r (t - 1) < i + 1) &&
      decide (i + 1 ≤ 2 * t - popcountFuel r t))

/-- **Satz 4A-0 (All-`r` Midpoint-Clopen-Charakterisierung von Conolly `C`):**
    Auf jeder dyadischen Skala `B = 2^r` (`r ≥ 2`) ist `C` ein 1-Blatt-Midpoint-Clopen-Automat
    (`D = 0`, `lenL = B - r`, `midShift = r + 1`, `lenR = B - 1`, zentrales Plateau `B`). -/
theorem conolly_isMidpointAutomaton
    {C : ℕ → ℕ} {S : MidpointSpec}
    (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hr : 2 ≤ S.r) (hD : S.D = 0)
    (hlenL : S.lenL = 2 ^ S.r - S.r) (hmid : S.midShift = S.r + 1) (hlenR : S.lenR = 2 ^ S.r - 1)
    (hchk : checkConollyMid S.r S.infLeft S.infRight = true) :
    IsMidpointAutomaton C S 1 := by
  have hinv := conolly_inversion C hC1 hC2 hCrec
  have h2r : 4 ≤ 2 ^ S.r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ S.r := Nat.pow_le_pow_right (by norm_num) hr
  have hp : 2 ^ S.r = 2 * 2 ^ (S.r - 1) := two_pow_eq_two_mul_pred S.r (by omega)
  have hrlt : S.r < 2 ^ S.r := Nat.lt_two_pow_self
  unfold checkConollyMid at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hL0, hChkL⟩, hChkR⟩
  refine ⟨hr, le_rfl, by omega, by omega, by omega, by omega, ?_⟩
  intro k hk j hj
  unfold MidpointSpec.evalBlock
  rw [hD, hlenL, hmid, if_neg (Nat.not_lt_zero _)]
  by_cases hjL : j < 2 ^ S.r - S.r
  · rw [if_pos hjL]
    by_cases hj0 : j = 0
    · subst hj0
      rw [add_zero, hL0]
      have hM_ge2 : 2 ≤ M_mid S.r k := by
        rw [M_mid_eq_mul_add S.r k (by omega) hk]; omega
      have hlt : L_C (M_mid S.r k - 1) < L_C (M_mid S.r k) := by
        have hs := L_C_succ (M_mid S.r k - 1)
        rw [show M_mid S.r k - 1 + 1 = M_mid S.r k by omega] at hs; omega
      rw [hinv (M_mid S.r k) hM_ge2 (L_C (M_mid S.r k)) hlt le_rfl, M_mid_eq_mul_add S.r k (by omega) hk]
    · have hall := allPow2_spec S.r 0 _ hChkL j (Nat.zero_le j) (by omega)
      rw [if_neg hj0, if_neg (by omega)] at hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨⟨⟨hv_lo, hv_hi⟩, hlo⟩, hhi⟩
      set t := S.infLeft j - 2 ^ (S.r - 1)
      have ht_lo : 1 ≤ t := by omega
      have ht_hi : t < 2 ^ (S.r - 1) := by omega
      have hpc1 : popcountFuel S.r (t - 1) = popcount (t - 1) := popcountFuel_eq S.r (t - 1) (by omega)
      have hpc2 : popcountFuel S.r t = popcount t := popcountFuel_eq S.r t (by omega)
      rw [hpc1] at hlo; rw [hpc2] at hhi
      have hM_ge2 : 2 ≤ M_mid S.r k + t := by
        rw [M_mid_eq_mul_add S.r k (by omega) hk]; omega
      have hLC_hi : L_C (M_mid S.r k + t) = L_C (M_mid S.r k) + (2 * t - popcount t) := by
        simpa [M_mid] using L_C_pow_two_mul_add_small (S.r - 1) (2 * k - 1) t ht_hi
      have hLC_lo : L_C (M_mid S.r k + t - 1) = L_C (M_mid S.r k) + (2 * (t - 1) - popcount (t - 1)) := by
        rw [show M_mid S.r k + t - 1 = M_mid S.r k + (t - 1) by omega]
        simpa [M_mid] using L_C_pow_two_mul_add_small (S.r - 1) (2 * k - 1) (t - 1) (by omega)
      have hC := hinv (M_mid S.r k + t) hM_ge2 (L_C (M_mid S.r k) + j) (by omega) (by omega)
      rw [hC, M_mid_eq_mul_add S.r k (by omega) hk]; omega
  · rw [if_neg hjL]
    by_cases hjM : j < 2 ^ S.r - S.r + val2 k + (S.r + 1)
    · rw [if_pos hjM]
      have hM_ge2 : 2 ≤ 2 ^ S.r * k := by nlinarith
      have hLC_hi : L_C (2 ^ S.r * k) = L_C (M_mid S.r k) + 2 ^ S.r + val2 k :=
        L_C_mul_eq_M_mid S.r k (by omega) hk
      have hLC_lo : L_C (2 ^ S.r * k - 1) = L_C (M_mid S.r k) + (2 ^ S.r - S.r - 1) := by
        have hsub : 2 ^ S.r * k - 1 = M_mid S.r k + (2 ^ (S.r - 1) - 1) := by
          rw [M_mid_eq_mul_add S.r k (by omega) hk, mul_eq_mul_pred_add (2 ^ S.r) k hk]
          omega
        rw [hsub]
        have h1 := L_C_pow_two_mul_add_small (S.r - 1) (2 * k - 1) (2 ^ (S.r - 1) - 1) (by omega)
        rw [popcount_pow_two_sub_one (S.r - 1)] at h1
        have hr1 : S.r - 1 < 2 ^ (S.r - 1) := Nat.lt_two_pow_self
        simpa [M_mid] using (by omega : L_C (2 ^ (S.r - 1) * (2 * k - 1) + (2 ^ (S.r - 1) - 1)) =
            L_C (2 ^ (S.r - 1) * (2 * k - 1)) + (2 ^ S.r - S.r - 1))
      have hC := hinv (2 ^ S.r * k) hM_ge2 (L_C (M_mid S.r k) + j) (by omega) (by omega)
      rw [hC, mul_eq_mul_pred_add (2 ^ S.r) k hk]
    · rw [if_neg hjM]
      set i := j - (2 ^ S.r - S.r + val2 k + (S.r + 1))
      have hi_lt : i < 2 ^ S.r - 1 := by omega
      have hall := allPow2_spec S.r 0 _ hChkR i (Nat.zero_le i) (by omega)
      rw [if_neg (by omega)] at hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨⟨⟨hv_lo, hv_hi⟩, hlo⟩, hhi⟩
      set t := S.infRight i - 2 ^ S.r
      have ht_lo : 1 ≤ t := by omega
      have ht_hi : t < 2 ^ S.r := by omega
      have hpc1 : popcountFuel S.r (t - 1) = popcount (t - 1) := popcountFuel_eq S.r (t - 1) (by omega)
      have hpc2 : popcountFuel S.r t = popcount t := popcountFuel_eq S.r t (by omega)
      rw [hpc1] at hlo; rw [hpc2] at hhi
      have hLC_Bk : L_C (2 ^ S.r * k) = L_C (M_mid S.r k) + 2 ^ S.r + val2 k :=
        L_C_mul_eq_M_mid S.r k (by omega) hk
      have hLC_hi : L_C (2 ^ S.r * k + t) = L_C (2 ^ S.r * k) + (2 * t - popcount t) :=
        L_C_pow_two_mul_add_small S.r k t ht_hi
      have hLC_lo : L_C (2 ^ S.r * k + t - 1) = L_C (2 ^ S.r * k) + (2 * (t - 1) - popcount (t - 1)) := by
        rw [show 2 ^ S.r * k + t - 1 = 2 ^ S.r * k + (t - 1) by omega]
        exact L_C_pow_two_mul_add_small S.r k (t - 1) (by omega)
      have hpos : L_C (M_mid S.r k) + j = L_C (2 ^ S.r * k) + (i + 1) := by omega
      have hM_ge2 : 2 ≤ 2 ^ S.r * k + t :=
        le_trans (by omega : 2 ≤ 2 ^ S.r) (Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ hk))
      have hC := hinv (2 ^ S.r * k + t) hM_ge2 (L_C (M_mid S.r k) + j) (by omega) (by omega)
      rw [hC, mul_eq_mul_pred_add (2 ^ S.r) k hk]
      omega

/-- Exakte 3-teilige Auswertung der Basisverdopplung `B ↦ 2B` auf einem endlichen Blatt `vk`. -/
def doubleBaseEvalFin (S : MidpointSpec) (vk j : ℕ) : ℕ :=
  let B := 2 ^ S.r
  if j < B then S.evalBlock 0 (B + j)
  else if j ≤ 3 * B - 1 + vk then B + S.evalBlock (1 + vk) (j - (B - 1))
  else 2 * B + S.evalBlock 0 (j - (3 * B - 1 + vk))

/-- Kernel-Checker für ein endliches Blatt `vk` unter Basisverdopplung `S ↦ S2`. -/
def checkDoubleBaseFinLeaf (S S2 : MidpointSpec) (vk : ℕ) : Bool :=
  let B := 2 ^ S.r
  allPow2 (S.r + 3) 0 (fun j =>
    if 4 * B - 1 + vk < j then true
    else S2.finLeaf vk j == doubleBaseEvalFin S vk j)

/-- Kernel-Checker für den linken Flügel des unendlichen Blattes unter Basisverdopplung `S ↦ S2`. -/
def checkDoubleBaseInfLeft (S S2 : MidpointSpec) : Bool :=
  let B := 2 ^ S.r
  allPow2 (S.r + 1) 0 (fun j =>
    if S2.lenL ≤ j then true
    else if j < B then S2.infLeft j == S.evalBlock 0 (B + j)
    else S2.infLeft j == B + S.infLeft (j - (B - 1)))

/-- Kernel-Checker für den rechten Flügel des unendlichen Blattes unter Basisverdopplung `S ↦ S2`. -/
def checkDoubleBaseInfRight (S S2 : MidpointSpec) : Bool :=
  let B := 2 ^ S.r
  allPow2 (S.r + 1) 0 (fun i =>
    if S2.lenR ≤ i then true
    else if i < S.lenR then S2.infRight i == B + S.infRight i
    else S2.infRight i == 2 * B + S.evalBlock 0 (i - S.lenR + 1))

/-- **Satz 4A-1 (Allgemeine Midpoint-Basisverdopplung `B ↦ 2B`):**
    Jeder Midpoint-Clopen-Automat `S` auf Skala `B = 2^r` (Tiefe `S.D ≥ 1`) verfeinert sich exakt
    zu einem Midpoint-Clopen-Automaten `S2` auf Skala `2B = 2^(r+1)` (Tiefe `S.D - 1`) ab `k0'`
    mit `k0 ≤ 2 * k0' - 1`, unter exakter Bewahrung des zentralen Plateaus `B + B = 2B`. -/
theorem IsMidpointAutomaton.doubleBase
    {u : ℕ → ℕ} {S S2 : MidpointSpec} {k0 k0' : ℕ}
    (hu : IsMidpointAutomaton u S k0)
    (hk0' : 1 ≤ k0') (hreach : k0 ≤ 2 * k0' - 1)
    (hr2 : S2.r = S.r + 1) (hD_pos : 1 ≤ S.D) (hD2 : S2.D = S.D - 1)
    (hlenL2 : S2.lenL = (2 ^ S.r - 1) + S.lenL)
    (hmid2 : S2.midShift = S.midShift + 1)
    (hlenR2 : S2.lenR = S.lenR + 2 ^ S.r)
    (hD_small : S2.D ≤ 4 * 2 ^ S.r)
    (hL_le : S.lenL ≤ 2 ^ S.r) (hR_le : S.lenR ≤ 2 ^ S.r)
    (hfin : ∀ vk, vk < S2.D → checkDoubleBaseFinLeaf S S2 vk = true)
    (hinfL : checkDoubleBaseInfLeft S S2 = true)
    (hinfR : checkDoubleBaseInfRight S S2 = true) :
    IsMidpointAutomaton u S2 k0' := by
  have hB : 4 ≤ 2 ^ S.r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ S.r := Nat.pow_le_pow_right (by norm_num) hu.hr
  have hp1 : 2 ^ S2.r = 2 * 2 ^ S.r := by rw [hr2, two_pow_succ_eq]
  have hp3 : 2 ^ (S.r + 3) = 8 * 2 ^ S.r := by rw [pow_add]; ring
  have hp1' : 2 ^ (S.r + 1) = 2 * 2 ^ S.r := two_pow_succ_eq S.r
  have hsum2 : S2.lenL + S2.midShift + S2.lenR = 2 * 2 ^ S2.r := by
    have := hu.hsum; omega
  refine ⟨by have := hu.hr; omega, hk0', by have := hu.hlenL; omega, by have := hu.hmid; omega,
    by have := hu.hlenR; omega, hsum2, ?_⟩
  intro K hK j hj
  rw [hr2] at hj ⊢
  have hp_r1 : 2 ^ (S.r + 1) = 2 * 2 ^ S.r := two_pow_succ_eq S.r
  have hK_ge1 : 1 ≤ K := by omega
  have h2Km1 : k0 ≤ 2 * K - 1 := by omega
  have h2K : k0 ≤ 2 * K := by omega
  have h2Kp1 : k0 ≤ 2 * K + 1 := by omega
  have hv_odd1 : val2 (2 * K - 1) = 0 := by
    rw [show 2 * K - 1 = 2 * (K - 1) + 1 by omega]; exact val2_odd (K - 1)
  have hv_even : val2 (2 * K) = 1 + val2 K := val2_two_mul K (by omega)
  have hv_odd2 : val2 (2 * K + 1) = 0 := val2_odd K
  have hoff1 : L_C (M_mid (S.r + 1) K) = L_C (M_mid S.r (2 * K - 1)) + 2 ^ S.r :=
    L_C_M_mid_half_offset S.r K (by have := hu.hr; omega) hK_ge1
  have hstep1 : L_C (M_mid S.r (2 * K)) = L_C (M_mid S.r (2 * K - 1)) + (2 * 2 ^ S.r - 1) := by
    have h := L_C_M_mid_succ S.r (2 * K - 1) (by have := hu.hr; omega) (by omega)
    rw [show 2 * K - 1 + 1 = 2 * K by omega, hv_odd1, add_zero] at h; exact h
  have hstep2 : L_C (M_mid S.r (2 * K + 1)) = L_C (M_mid S.r (2 * K)) + 2 * 2 ^ S.r + val2 K := by
    have h := L_C_M_mid_succ S.r (2 * K) (by have := hu.hr; omega) (by omega)
    rw [hv_even] at h; omega
  have hu_part1 : j < 2 ^ S.r →
      u (L_C (M_mid (S.r + 1) K) + j) = 2 ^ (S.r + 1) * (K - 1) + S.evalBlock 0 (2 ^ S.r + j) := by
    intro hjB
    have hidx : L_C (M_mid (S.r + 1) K) + j = L_C (M_mid S.r (2 * K - 1)) + (2 ^ S.r + j) := by omega
    rw [hidx, hu.profile (2 * K - 1) h2Km1 (2 ^ S.r + j) (by rw [hv_odd1]; omega), hv_odd1]
    rw [hp_r1, show 2 * K - 1 - 1 = 2 * (K - 1) by omega]; ring
  have hu_part2 : 2 ^ S.r ≤ j → j ≤ 3 * 2 ^ S.r - 1 + val2 K →
      u (L_C (M_mid (S.r + 1) K) + j) =
        2 ^ (S.r + 1) * (K - 1) + (2 ^ S.r + S.evalBlock (1 + val2 K) (j - (2 ^ S.r - 1))) := by
    intro hjlo hjhi
    have hidx : L_C (M_mid (S.r + 1) K) + j = L_C (M_mid S.r (2 * K)) + (j - (2 ^ S.r - 1)) := by omega
    rw [hidx, hu.profile (2 * K) h2K (j - (2 ^ S.r - 1)) (by rw [hv_even]; omega), hv_even]
    rw [hp_r1, show 2 * K - 1 = 2 * (K - 1) + 1 by omega]; ring
  have hu_part3 : 3 * 2 ^ S.r - 1 + val2 K < j →
      u (L_C (M_mid (S.r + 1) K) + j) =
        2 ^ (S.r + 1) * (K - 1) + (2 * 2 ^ S.r + S.evalBlock 0 (j - (3 * 2 ^ S.r - 1 + val2 K))) := by
    intro hjgt
    have hidx : L_C (M_mid (S.r + 1) K) + j =
        L_C (M_mid S.r (2 * K + 1)) + (j - (3 * 2 ^ S.r - 1 + val2 K)) := by omega
    rw [hidx, hu.profile (2 * K + 1) h2Kp1 (j - (3 * 2 ^ S.r - 1 + val2 K)) (by rw [hv_odd2]; omega), hv_odd2]
    rw [hp_r1, show 2 * K + 1 - 1 = 2 * (K - 1) + 2 by omega]; ring
  by_cases hfin_vk : val2 K < S2.D
  · rw [MidpointSpec.evalBlock, if_pos hfin_vk]
    have hchk := hfin (val2 K) hfin_vk
    unfold checkDoubleBaseFinLeaf at hchk
    have hall := allPow2_spec (S.r + 3) 0 _ hchk j (Nat.zero_le j) (by omega)
    rw [if_neg (by omega), beq_iff_eq] at hall
    rw [hall]; unfold doubleBaseEvalFin
    by_cases h1 : j < 2 ^ S.r
    · rw [if_pos h1]; exact hu_part1 h1
    · rw [if_neg h1]
      by_cases h2 : j ≤ 3 * 2 ^ S.r - 1 + val2 K
      · rw [if_pos h2]; exact hu_part2 (by omega) h2
      · rw [if_neg h2]; exact hu_part3 (by omega)
  · have hvk_S : ¬ (1 + val2 K < S.D) := by omega
    rw [MidpointSpec.evalBlock, if_neg hfin_vk]
    by_cases hjL : j < S2.lenL
    · rw [if_pos hjL]
      unfold checkDoubleBaseInfLeft at hinfL
      have hall := allPow2_spec (S.r + 1) 0 _ hinfL j (Nat.zero_le j) (by have := hu.hsum; omega)
      rw [if_neg (by omega)] at hall
      by_cases hjB : j < 2 ^ S.r
      · rw [if_pos hjB, beq_iff_eq] at hall
        rw [hall]; exact hu_part1 hjB
      · rw [if_neg hjB, beq_iff_eq] at hall
        rw [hall, hu_part2 (by omega) (by have := hu.hsum; omega)]
        rw [MidpointSpec.evalBlock, if_neg hvk_S, if_pos (by omega)]
    · rw [if_neg hjL]
      by_cases hjM : j < S2.lenL + val2 K + S2.midShift
      · rw [if_pos hjM, hp1]
        have hlenL_pos : 1 ≤ S.lenL := hu.hlenL
        rw [hu_part2 (by omega) (by have := hu.hsum; omega)]
        rw [MidpointSpec.evalBlock, if_neg hvk_S, if_neg (by omega), if_pos (by omega)]
        ring
      · rw [if_neg hjM]
        set i := j - (S2.lenL + val2 K + S2.midShift)
        have hi_lt : i < S2.lenR := by omega
        unfold checkDoubleBaseInfRight at hinfR
        have hall := allPow2_spec (S.r + 1) 0 _ hinfR i (Nat.zero_le i) (by have := hu.hsum; omega)
        rw [if_neg (by omega)] at hall
        by_cases hiR : i < S.lenR
        · rw [if_pos hiR, beq_iff_eq] at hall
          have h3B : j ≤ 3 * 2 ^ S.r - 1 + val2 K := by have := hu.hsum; omega
          rw [hall, hu_part2 (by have := hu.hlenL; omega) h3B]
          rw [MidpointSpec.evalBlock, if_neg hvk_S, if_neg (by have := hu.hsum; omega),
              if_neg (by have := hu.hsum; omega)]
          rw [show j - (2 ^ S.r - 1) - (S.lenL + (1 + val2 K) + S.midShift) = i by omega]
        · rw [if_neg hiR, beq_iff_eq] at hall
          have h3B : 3 * 2 ^ S.r - 1 + val2 K < j := by have := hu.hsum; omega
          rw [hall, hu_part3 h3B]
          rw [show j - (3 * 2 ^ S.r - 1 + val2 K) = i - S.lenR + 1 by have := hu.hsum; omega]

-- Universelle geteilte Ränder & rein-natürliche Nachschlagefunktionen für den Lift `v = T(u)`

/-- Prüft, dass alle Blätter von `Su` die ersten `ovR` Einträge (`infLeft`) und die letzten `ovL`
    Einträge (`infRight`, alle `≥ 2^Su.r`) teilen. -/
def checkSharedBoundaries (Su : MidpointSpec) (ovL ovR : ℕ) : Bool :=
  let Bu := 2 ^ Su.r
  decide (ovL ≤ Su.lenR) && decide (ovR ≤ Su.lenL) && decide (ovL < Bu) && decide (ovR < Bu) &&
  allPow2 Su.r 0 (fun back =>
    if ovL ≤ back then true
    else decide (Bu ≤ Su.infRight (Su.lenR - 1 - back))) &&
  allPow2 4 0 (fun vk =>
    if Su.D ≤ vk then true
    else
      let Lu := 2 * Bu - 1 + vk
      allPow2 Su.r 0 (fun rem =>
        if ovR ≤ rem then true else Su.finLeaf vk rem == Su.infLeft rem) &&
      allPow2 Su.r 0 (fun back =>
        if ovL ≤ back then true
        else Su.finLeaf vk (Lu - back) == Su.infRight (Su.lenR - 1 - back)))

/-- Nachschlagefunktion für `u (L_C (M_mid Su.r k) + 2^Su.r + j - p) - 2^Su.r * (k - 1)`
    auf einem endlichen Blatt `vk` von `Sv`. -/
def lookupFinU (Su : MidpointSpec) (ovL ovR vk j p : ℕ) : Option ℕ :=
  let Bu := 2 ^ Su.r
  let Lu := 2 * Bu - 1 + vk
  if Bu + j < p then
    let back := p - (Bu + j)
    if back < ovL then
      let rv := Su.infRight (Su.lenR - 1 - back)
      if Bu ≤ rv then some (rv - Bu) else none
    else none
  else
    let off := Bu + j - p
    if off ≤ Lu then
      some (Su.evalBlock vk off)
    else
      let rem := off - Lu
      if rem < ovR then
        some (Bu + Su.infLeft rem)
      else none

/-- Nachschlagefunktion für den linken Flügel + Lock-in (`1 ≤ j ≤ Sv.lenL + 1`) des unendlichen Blattes. -/
def lookupInfLeftU (Su : MidpointSpec) (ovL Dv j p : ℕ) : Option ℕ :=
  let Bu := 2 ^ Su.r
  if Bu + j < p then
    let back := p - (Bu + j)
    if back < ovL then
      let rv := Su.infRight (Su.lenR - 1 - back)
      if Bu ≤ rv then some (rv - Bu) else none
    else none
  else
    let off := Bu + j - p
    if off < Su.lenL then
      some (Su.infLeft off)
    else if off < Su.lenL + Dv + Su.midShift then
      some Bu
    else none

/-- Nachschlagefunktion für den rechten Flügel (`0 ≤ i < Sv.lenR`, `r_off = Sv.lenR - 1 - i`)
    des unendlichen Blattes (`vk` kürzt sich identisch heraus!). -/
def lookupInfRightU (Su : MidpointSpec) (ovR Dv r_off p : ℕ) : Option ℕ :=
  let Bu := 2 ^ Su.r
  if 3 * Bu < r_off then none
  else
    let shift := 3 * Bu - r_off
    if p < shift then
      let rem := shift - p
      if rem < ovR then some (Bu + Su.infLeft rem) else none
    else
      let u_back := p - shift
      if u_back < Su.lenR then
        some (Su.infRight (Su.lenR - 1 - u_back))
      else if u_back < Su.lenR + Dv + Su.midShift then
        some Bu
      else none

/-- Kernel-Checker für ein einzelnes endliches Blatt `vk < Sv.D` beim Midpoint-Lift `u ↦ v = T(u)`. -/
def checkMidFinLeaf (Su Sv : MidpointSpec) (ovL ovR vk : ℕ) : Bool :=
  let Bv := 2 ^ Sv.r
  let Lv := 2 * Bv - 1 + vk
  (Sv.finLeaf vk 0 == Sv.y0) &&
  (Sv.finLeaf vk (Lv - 1) == Bv + Sv.ym1) &&
  (Sv.finLeaf vk Lv == Bv + Sv.y0) &&
  allPow2 (Sv.r + 2) 0 (fun j =>
    if j = 0 then true
    else if Lv < j then true
    else
      let p1 := Sv.finLeaf vk (j - 1)
      let p2 := if j = 1 then Sv.ym1 else Sv.finLeaf vk (j - 2)
      match lookupFinU Su ovL ovR vk j p1, lookupFinU Su ovL ovR vk j p2 with
      | some u1, some u2 => Sv.finLeaf vk j == u1 + u2
      | _, _ => false)

/-- Kernel-Checker für Zone 1 (linker Flügel + Lock-in `(2B, 2B)` bei `lenL, lenL+1`) des unendlichen Blattes. -/
def checkMidInfLeft (Su Sv : MidpointSpec) (ovL : ℕ) : Bool :=
  let Bv := 2 ^ Sv.r
  (Sv.infLeft 0 == Sv.y0) &&
  allPow2 (Sv.r + 1) 0 (fun j =>
    if j = 0 then true
    else if Sv.lenL + 1 < j then true
    else
      let p1 := if j = Sv.lenL + 1 then Bv else Sv.infLeft (j - 1)
      let p2 := if j = 1 then Sv.ym1 else Sv.infLeft (j - 2)
      let tgt := if Sv.lenL ≤ j then Bv else Sv.infLeft j
      match lookupInfLeftU Su ovL Sv.D j p1, lookupInfLeftU Su ovL Sv.D j p2 with
      | some u1, some u2 => tgt == u1 + u2
      | _, _ => false)

/-- Kernel-Checker für Zone 3 (rechter Flügel `0 ≤ i < Sv.lenR` + Randabschluss `(ym1, y0)`) des unendlichen Blattes. -/
def checkMidInfRight (Su Sv : MidpointSpec) (ovR : ℕ) : Bool :=
  let Bv := 2 ^ Sv.r
  (Sv.infRight (Sv.lenR - 2) == Bv + Sv.ym1) &&
  (Sv.infRight (Sv.lenR - 1) == Bv + Sv.y0) &&
  allPow2 (Sv.r + 1) 0 (fun i =>
    if Sv.lenR ≤ i then true
    else
      let r_off := Sv.lenR - 1 - i
      let p1 := if i = 0 then Bv else Sv.infRight (i - 1)
      let p2 := if i ≤ 1 then Bv else Sv.infRight (i - 2)
      match lookupInfRightU Su ovR Sv.D r_off p1, lookupInfRightU Su ovR Sv.D r_off p2 with
      | some u1, some u2 => Sv.infRight i == u1 + u2
      | _, _ => false)

private lemma shared_boundaries_spec {u : ℕ → ℕ} {Su : MidpointSpec} {k0 ovL ovR : ℕ}
    (hu : IsMidpointAutomaton u Su k0)
    (hD_lt : Su.D < 16)
    (hsh : checkSharedBoundaries Su ovL ovR = true) :
    ovL ≤ Su.lenR ∧ ovR ≤ Su.lenL ∧ ovL < 2 ^ Su.r ∧
    (∀ back, back < ovL → 2 ^ Su.r ≤ Su.infRight (Su.lenR - 1 - back)) ∧
    (∀ vk rem, rem < ovR → Su.evalBlock vk rem = Su.infLeft rem) ∧
    (∀ vk back, back < ovL →
      Su.evalBlock vk ((2 * 2 ^ Su.r - 1) + vk - back) = Su.infRight (Su.lenR - 1 - back)) := by
  unfold checkSharedBoundaries at hsh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
  rcases hsh with ⟨⟨⟨⟨⟨hovL_R, hovR_L⟩, hovL_B⟩, hovR_B⟩, hTailGe⟩, hFinSh⟩
  have hB_pos : 4 ≤ 2 ^ Su.r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Su.r := Nat.pow_le_pow_right (by norm_num) hu.hr
  refine ⟨hovL_R, hovR_L, hovL_B, ?_, ?_, ?_⟩
  · intro back hb
    have h := allPow2_spec Su.r 0 _ hTailGe back (Nat.zero_le back) (by omega)
    rw [if_neg (by omega), decide_eq_true_eq] at h; exact h
  · intro vk rem hrem
    by_cases hvk : vk < Su.D
    · rw [MidpointSpec.evalBlock, if_pos hvk]
      have h1 := allPow2_spec 4 0 _ hFinSh vk (Nat.zero_le vk) (by omega)
      rw [if_neg (by omega), Bool.and_eq_true] at h1
      have h2 := allPow2_spec Su.r 0 _ h1.1 rem (Nat.zero_le rem) (by have := hu.hsum; omega)
      rw [if_neg (by omega), beq_iff_eq] at h2; exact h2
    · rw [MidpointSpec.evalBlock, if_neg hvk, if_pos (by omega)]
  · intro vk back hback
    by_cases hvk : vk < Su.D
    · rw [MidpointSpec.evalBlock, if_pos hvk]
      have h1 := allPow2_spec 4 0 _ hFinSh vk (Nat.zero_le vk) (by omega)
      rw [if_neg (by omega), Bool.and_eq_true] at h1
      have h2 := allPow2_spec Su.r 0 _ h1.2 back (Nat.zero_le back) (by omega)
      rw [if_neg (by omega), beq_iff_eq] at h2; exact h2
    · rw [MidpointSpec.evalBlock, if_neg hvk]
      have hsum := hu.hsum
      rw [if_neg (by omega), if_neg (by omega)]
      rw [show (2 * 2 ^ Su.r - 1) + vk - back - (Su.lenL + vk + Su.midShift) =
          Su.lenR - 1 - back by omega]

private lemma eval_u_left_overhang {u : ℕ → ℕ} {Su : MidpointSpec} {k0 k1 ovL k back : ℕ}
    (hu : IsMidpointAutomaton u Su k0)
    (hk1 : k0 ≤ k1) (hk : k1 ≤ k) (hb1 : 1 ≤ back) (hblt : back < ovL)
    (hovL_R : ovL ≤ Su.lenR)
    (hTailGe : ∀ b, b < ovL → 2 ^ Su.r ≤ Su.infRight (Su.lenR - 1 - b))
    (hShR : ∀ vk b, b < ovL →
      Su.evalBlock vk ((2 * 2 ^ Su.r - 1) + vk - b) = Su.infRight (Su.lenR - 1 - b))
    (hseed_u : ∀ b, 1 ≤ b → b < ovL →
      u (L_C (M_mid Su.r k1) - b) = 2 ^ Su.r * (k1 - 1) + (Su.infRight (Su.lenR - 1 - b) - 2 ^ Su.r)) :
    u (L_C (M_mid Su.r k) - back) =
      2 ^ Su.r * (k - 1) + (Su.infRight (Su.lenR - 1 - back) - 2 ^ Su.r) := by
  by_cases hkeq : k = k1
  · subst hkeq; exact hseed_u back hb1 hblt
  · have hkm1_ge : k0 ≤ k - 1 := by omega
    have hstep := L_C_M_mid_succ Su.r (k - 1) (by have := hu.hr; omega) (by have := hu.hk0; omega)
    rw [show k - 1 + 1 = k by omega] at hstep
    have hsum := hu.hsum
    have hidx : L_C (M_mid Su.r k) - back =
        L_C (M_mid Su.r (k - 1)) + ((2 * 2 ^ Su.r - 1) + val2 (k - 1) - back) := by omega
    rw [hidx, hu.profile (k - 1) hkm1_ge _ (by omega), hShR (val2 (k - 1)) back hblt]
    have hge := hTailGe back hblt
    have hmul : 2 ^ Su.r * (k - 1) = 2 ^ Su.r * (k - 1 - 1) + 2 ^ Su.r :=
      mul_eq_mul_pred_add (2 ^ Su.r) (k - 1) (by have := hu.hk0; omega)
    omega

private lemma eval_u_right_overhang {u : ℕ → ℕ} {Su : MidpointSpec} {k0 k rem : ℕ}
    (hu : IsMidpointAutomaton u Su k0) (hk : k0 ≤ k)
    {ovR : ℕ} (hrem : rem < ovR) (hovR_L : ovR ≤ Su.lenL)
    (hShL : ∀ vk r, r < ovR → Su.evalBlock vk r = Su.infLeft r) :
    u (L_C (M_mid Su.r (k + 1)) + rem) = 2 ^ Su.r * (k - 1) + (2 ^ Su.r + Su.infLeft rem) := by
  have hsum := hu.hsum
  rw [hu.profile (k + 1) (by omega) rem (by omega), hShL (val2 (k + 1)) rem hrem]
  have hmul : 2 ^ Su.r * (k + 1 - 1) = 2 ^ Su.r * (k - 1) + 2 ^ Su.r := by
    have : k + 1 - 1 = (k - 1) + 1 := by have := hu.hk0; omega
    rw [this]; ring
  omega

private lemma midpoint_lift_inf_step
    {u v : ℕ → ℕ} {Su Sv : MidpointSpec} {k0 k1 ovL ovR k : ℕ}
    (hu : IsMidpointAutomaton u Su k0)
    (hv_rec : ∀ n, 3 ≤ n → v n = u (n - v (n - 1)) + u (n - v (n - 2)))
    (hk1 : k0 ≤ k1) (hk : k1 ≤ k) (hrv : Sv.r = Su.r + 1)
    (hD_le : Su.D ≤ Sv.D)
    (hlenL_v : 1 ≤ Sv.lenL) (hmid_v : 2 ≤ Sv.midShift) (hlenR_v : 2 ≤ Sv.lenR)
    (hsum_v : Sv.lenL + Sv.midShift + Sv.lenR = 2 * 2 ^ Sv.r)
    (hovL_R : ovL ≤ Su.lenR) (hovR_L : ovR ≤ Su.lenL)
    (hTailGe : ∀ back, back < ovL → 2 ^ Su.r ≤ Su.infRight (Su.lenR - 1 - back))
    (hShL : ∀ vk rem, rem < ovR → Su.evalBlock vk rem = Su.infLeft rem)
    (hShR : ∀ vk back, back < ovL →
      Su.evalBlock vk ((2 * 2 ^ Su.r - 1) + vk - back) = Su.infRight (Su.lenR - 1 - back))
    (hseed_u : ∀ back, 1 ≤ back → back < ovL →
      u (L_C (M_mid Su.r k1) - back) =
        2 ^ Su.r * (k1 - 1) + (Su.infRight (Su.lenR - 1 - back) - 2 ^ Su.r))
    (hinfL : checkMidInfLeft Su Sv ovL = true)
    (hzone2_lo : Su.lenL + 2 ^ Su.r ≤ Sv.lenL + 2)
    (hzone2_hi : Sv.lenL + Sv.midShift ≤ Su.lenL + Su.midShift + 2 ^ Su.r)
    (hinfR : checkMidInfRight Su Sv ovR = true)
    (hvm1 : v (L_C (M_mid Sv.r k) - 1) = 2 ^ Sv.r * (k - 1) + Sv.ym1)
    (hv0  : v (L_C (M_mid Sv.r k))     = 2 ^ Sv.r * (k - 1) + Sv.y0)
    (hvk : ¬ (val2 k < Sv.D)) :
    (∀ j, j ≤ (2 * 2 ^ Sv.r - 1) + val2 k →
      v (L_C (M_mid Sv.r k) + j) = 2 ^ Sv.r * (k - 1) + Sv.evalBlock (val2 k) j) ∧
    v (L_C (M_mid Sv.r (k + 1)) - 1) = 2 ^ Sv.r * k + Sv.ym1 ∧
    v (L_C (M_mid Sv.r (k + 1)))     = 2 ^ Sv.r * k + Sv.y0 := by
  have hBu : 4 ≤ 2 ^ Su.r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Su.r := Nat.pow_le_pow_right (by norm_num) hu.hr
  have hBv : 2 ^ Sv.r = 2 * 2 ^ Su.r := by rw [hrv, two_pow_succ_eq]
  have hpow1 : 2 ^ (Sv.r + 1) = 2 * 2 ^ Sv.r := two_pow_succ_eq Sv.r
  have hk_pos : 1 ≤ k := by have := hu.hk0; omega
  have hLC_doub : L_C (M_mid Sv.r k) = 2 ^ Sv.r * (k - 1) + 2 ^ Su.r + L_C (M_mid Su.r k) := by
    rw [hrv]; exact L_C_M_mid_double Su.r k (by have := hu.hr; omega) hk_pos
  have hLC_u_ge : 2 ^ Su.r * (k - 1) + 2 ^ Su.r ≤ L_C (M_mid Su.r k) :=
    L_C_M_mid_ge Su.r k (by have := hu.hr; omega) hk_pos
  have hLC_v_ge : 4 ≤ L_C (M_mid Sv.r k) := by omega
  have hstep_u : L_C (M_mid Su.r (k + 1)) = L_C (M_mid Su.r k) + (2 * 2 ^ Su.r - 1) + val2 k :=
    L_C_M_mid_succ Su.r k (by have := hu.hr; omega) hk_pos
  have hstep_v : L_C (M_mid Sv.r (k + 1)) = L_C (M_mid Sv.r k) + (2 * 2 ^ Sv.r - 1) + val2 k :=
    L_C_M_mid_succ Sv.r k (by have := hu.hr; omega) hk_pos
  have hadr : ∀ j p, (L_C (M_mid Sv.r k) + j) - (2 ^ Sv.r * (k - 1) + p) =
      L_C (M_mid Su.r k) + 2 ^ Su.r + j - p := by
    intro j p; rw [hLC_doub]; omega
  have hvk_u : ¬ (val2 k < Su.D) := by omega
  unfold checkMidInfLeft at hinfL
  simp only [Bool.and_eq_true, beq_iff_eq] at hinfL
  rcases hinfL with ⟨hL0_eq, hAllL⟩
  unfold checkMidInfRight at hinfR
  simp only [Bool.and_eq_true, beq_iff_eq] at hinfR
  rcases hinfR with ⟨⟨hRm2_eq, hRm1_eq⟩, hAllR⟩
  have hlookup_infL : ∀ j p res, lookupInfLeftU Su ovL Sv.D j p = some res →
      u (L_C (M_mid Su.r k) + 2 ^ Su.r + j - p) = 2 ^ Su.r * (k - 1) + res := by
    intro j p res hlk
    unfold lookupInfLeftU at hlk; dsimp only at hlk
    by_cases hlt : 2 ^ Su.r + j < p
    · rw [if_pos hlt] at hlk
      by_cases hback : p - (2 ^ Su.r + j) < ovL
      · rw [if_pos hback] at hlk
        by_cases hrv' : 2 ^ Su.r ≤ Su.infRight (Su.lenR - 1 - (p - (2 ^ Su.r + j)))
        · rw [if_pos hrv'] at hlk
          injection hlk with hlk
          rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + j - p =
              L_C (M_mid Su.r k) - (p - (2 ^ Su.r + j)) by omega]
          rw [eval_u_left_overhang hu hk1 hk (by omega) hback hovL_R hTailGe hShR hseed_u, hlk]
        · rw [if_neg hrv'] at hlk; cases hlk
      · rw [if_neg hback] at hlk; cases hlk
    · rw [if_neg hlt] at hlk
      by_cases hoffL : 2 ^ Su.r + j - p < Su.lenL
      · rw [if_pos hoffL] at hlk
        injection hlk with hlk
        rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + j - p =
            L_C (M_mid Su.r k) + (2 ^ Su.r + j - p) by omega]
        rw [hu.profile k (by omega) (2 ^ Su.r + j - p) (by have := hu.hsum; omega)]
        rw [MidpointSpec.evalBlock, if_neg hvk_u, if_pos hoffL, hlk]
      · rw [if_neg hoffL] at hlk
        by_cases hoffM : 2 ^ Su.r + j - p < Su.lenL + Sv.D + Su.midShift
        · rw [if_pos hoffM] at hlk
          injection hlk with hlk
          rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + j - p =
              L_C (M_mid Su.r k) + (2 ^ Su.r + j - p) by omega]
          rw [hu.profile k (by omega) (2 ^ Su.r + j - p) (by have := hu.hsum; omega)]
          rw [MidpointSpec.evalBlock, if_neg hvk_u, if_neg hoffL, if_pos (by omega), hlk]
        · rw [if_neg hoffM] at hlk; cases hlk
  have hlookup_infR : ∀ i p res, i < Sv.lenR →
      lookupInfRightU Su ovR Sv.D (Sv.lenR - 1 - i) p = some res →
      u (L_C (M_mid Su.r k) + 2 ^ Su.r + (Sv.lenL + val2 k + Sv.midShift + i) - p) =
        2 ^ Su.r * (k - 1) + res := by
    intro i p res hi hlk
    unfold lookupInfRightU at hlk; dsimp only at hlk
    set r_off := Sv.lenR - 1 - i
    have hj_eq : 2 ^ Su.r + (Sv.lenL + val2 k + Sv.midShift + i) =
        (2 * 2 ^ Su.r - 1 + val2 k) + (3 * 2 ^ Su.r - r_off) := by omega
    by_cases h3B : 3 * 2 ^ Su.r < r_off
    · rw [if_pos h3B] at hlk; cases hlk
    · rw [if_neg h3B] at hlk
      by_cases hlt : p < 3 * 2 ^ Su.r - r_off
      · rw [if_pos hlt] at hlk
        by_cases hrem : 3 * 2 ^ Su.r - r_off - p < ovR
        · rw [if_pos hrem] at hlk
          injection hlk with hlk
          rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + (Sv.lenL + val2 k + Sv.midShift + i) - p =
              L_C (M_mid Su.r (k + 1)) + (3 * 2 ^ Su.r - r_off - p) by omega]
          rw [eval_u_right_overhang hu (by omega) hrem hovR_L hShL, hlk]
        · rw [if_neg hrem] at hlk; cases hlk
      · rw [if_neg hlt] at hlk
        set u_back := p - (3 * 2 ^ Su.r - r_off)
        by_cases hubR : u_back < Su.lenR
        · rw [if_pos hubR] at hlk
          injection hlk with hlk
          set off := (2 * 2 ^ Su.r - 1 + val2 k) - u_back
          rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + (Sv.lenL + val2 k + Sv.midShift + i) - p =
              L_C (M_mid Su.r k) + off by have := hu.hsum; omega]
          rw [hu.profile k (by omega) off (by omega)]
          rw [MidpointSpec.evalBlock, if_neg hvk_u,
              if_neg (by have := hu.hsum; omega), if_neg (by have := hu.hsum; omega)]
          rw [show off - (Su.lenL + val2 k + Su.midShift) = Su.lenR - 1 - u_back by have := hu.hsum; omega, hlk]
        · rw [if_neg hubR] at hlk
          by_cases hubM : u_back < Su.lenR + Sv.D + Su.midShift
          · rw [if_pos hubM] at hlk
            injection hlk with hlk
            set off := (2 * 2 ^ Su.r - 1 + val2 k) - u_back
            rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + (Sv.lenL + val2 k + Sv.midShift + i) - p =
                L_C (M_mid Su.r k) + off by have := hu.hsum; omega]
            rw [hu.profile k (by omega) off (by omega)]
            rw [MidpointSpec.evalBlock, if_neg hvk_u,
                if_neg (by have := hu.hsum; omega), if_pos (by have := hu.hsum; omega), hlk]
          · rw [if_neg hubM] at hlk; cases hlk
  have hZone1 : ∀ j, j ≤ Sv.lenL + 1 →
      v (L_C (M_mid Sv.r k) + j) =
        2 ^ Sv.r * (k - 1) + (if Sv.lenL ≤ j then 2 ^ Sv.r else Sv.infLeft j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; rw [add_zero, hv0, if_neg (by omega), hL0_eq]
      · have hall := allPow2_spec (Sv.r + 1) 0 _ hAllL j (Nat.zero_le j) (by omega)
        rw [if_neg hj0, if_neg (by omega)] at hall
        have hv1 : v (L_C (M_mid Sv.r k) + j - 1) =
            2 ^ Sv.r * (k - 1) + (if j = Sv.lenL + 1 then 2 ^ Sv.r else Sv.infLeft (j - 1)) := by
          rw [show L_C (M_mid Sv.r k) + j - 1 = L_C (M_mid Sv.r k) + (j - 1) by omega]
          rw [ih (j - 1) (by omega) (by omega)]
          by_cases hje : j = Sv.lenL + 1
          · rw [if_pos hje, if_pos (by omega)]
          · rw [if_neg hje, if_neg (by omega)]
        have hv2 : v (L_C (M_mid Sv.r k) + j - 2) =
            2 ^ Sv.r * (k - 1) + (if j = 1 then Sv.ym1 else Sv.infLeft (j - 2)) := by
          by_cases hj1 : j = 1
          · subst hj1; rw [if_pos rfl]; simpa using hvm1
          · rw [if_neg hj1, show L_C (M_mid Sv.r k) + j - 2 = L_C (M_mid Sv.r k) + (j - 2) by omega]
            rw [ih (j - 2) (by omega) (by omega), if_neg (by omega)]
        cases hl1 : lookupInfLeftU Su ovL Sv.D j
            (if j = Sv.lenL + 1 then 2 ^ Sv.r else Sv.infLeft (j - 1)) with
        | none => rw [hl1] at hall; cases hall
        | some u1 =>
          cases hl2 : lookupInfLeftU Su ovL Sv.D j
              (if j = 1 then Sv.ym1 else Sv.infLeft (j - 2)) with
          | none => rw [hl1, hl2] at hall; cases hall
          | some u2 =>
            rw [hl1, hl2] at hall
            simp only [beq_iff_eq] at hall
            rw [hv_rec (L_C (M_mid Sv.r k) + j) (by omega), hv1, hv2, hadr, hadr,
                hlookup_infL _ _ _ hl1, hlookup_infL _ _ _ hl2, hall, hBv]; ring
  have hZone2 : ∀ j, Sv.lenL ≤ j → j < Sv.lenL + val2 k + Sv.midShift →
      v (L_C (M_mid Sv.r k) + j) = 2 ^ Sv.r * (k - 1) + 2 ^ Sv.r := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjlo hjhi
      by_cases hbase : j ≤ Sv.lenL + 1
      · have h1 := hZone1 j hbase; rwa [if_pos hjlo] at h1
      · have hv1 : v (L_C (M_mid Sv.r k) + j - 1) = 2 ^ Sv.r * (k - 1) + 2 ^ Sv.r := by
          rw [show L_C (M_mid Sv.r k) + j - 1 = L_C (M_mid Sv.r k) + (j - 1) by omega]
          exact ih (j - 1) (by omega) (by omega) (by omega)
        have hv2 : v (L_C (M_mid Sv.r k) + j - 2) = 2 ^ Sv.r * (k - 1) + 2 ^ Sv.r := by
          rw [show L_C (M_mid Sv.r k) + j - 2 = L_C (M_mid Sv.r k) + (j - 2) by omega]
          exact ih (j - 2) (by omega) (by omega) (by omega)
        have hoff : L_C (M_mid Su.r k) + 2 ^ Su.r + j - 2 ^ Sv.r =
            L_C (M_mid Su.r k) + (j - 2 ^ Su.r) := by omega
        have hu_mid : u (L_C (M_mid Su.r k) + (j - 2 ^ Su.r)) = 2 ^ Su.r * (k - 1) + 2 ^ Su.r := by
          rw [hu.profile k (by omega) (j - 2 ^ Su.r) (by have := hu.hsum; omega)]
          rw [MidpointSpec.evalBlock, if_neg hvk_u, if_neg (by omega), if_pos (by omega)]
        rw [hv_rec (L_C (M_mid Sv.r k) + j) (by omega), hv1, hv2, hadr, hoff, hu_mid, hBv]; ring
  have hZone3 : ∀ i, i < Sv.lenR →
      v (L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i)) =
        2 ^ Sv.r * (k - 1) + Sv.infRight i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hall := allPow2_spec (Sv.r + 1) 0 _ hAllR i (Nat.zero_le i) (by omega)
      rw [if_neg (by omega)] at hall
      have hv1 : v (L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i) - 1) =
          2 ^ Sv.r * (k - 1) + (if i = 0 then 2 ^ Sv.r else Sv.infRight (i - 1)) := by
        by_cases hi0 : i = 0
        · subst hi0; rw [if_pos rfl]
          rw [show L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + 0) - 1 =
              L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift - 1) by omega]
          exact hZone2 _ (by omega) (by omega)
        · rw [if_neg hi0]
          rw [show L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i) - 1 =
              L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + (i - 1)) by omega]
          exact ih (i - 1) (by omega) (by omega)
      have hv2 : v (L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i) - 2) =
          2 ^ Sv.r * (k - 1) + (if i ≤ 1 then 2 ^ Sv.r else Sv.infRight (i - 2)) := by
        by_cases hi1 : i ≤ 1
        · rw [if_pos hi1]
          rw [show L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i) - 2 =
              L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i - 2) by omega]
          exact hZone2 _ (by omega) (by omega)
        · rw [if_neg hi1]
          rw [show L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i) - 2 =
              L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + (i - 2)) by omega]
          exact ih (i - 2) (by omega) (by omega)
      cases hl1 : lookupInfRightU Su ovR Sv.D (Sv.lenR - 1 - i)
          (if i = 0 then 2 ^ Sv.r else Sv.infRight (i - 1)) with
      | none => rw [hl1] at hall; cases hall
      | some u1 =>
        cases hl2 : lookupInfRightU Su ovR Sv.D (Sv.lenR - 1 - i)
            (if i ≤ 1 then 2 ^ Sv.r else Sv.infRight (i - 2)) with
        | none => rw [hl1, hl2] at hall; cases hall
        | some u2 =>
          rw [hl1, hl2] at hall
          simp only [beq_iff_eq] at hall
          rw [hv_rec (L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + i)) (by omega),
              hv1, hv2, hadr, hadr,
              hlookup_infR i _ _ hi hl1, hlookup_infR i _ _ hi hl2, hall, hBv]; ring
  have hprof : ∀ j, j ≤ (2 * 2 ^ Sv.r - 1) + val2 k →
      v (L_C (M_mid Sv.r k) + j) = 2 ^ Sv.r * (k - 1) + Sv.evalBlock (val2 k) j := by
    intro j hj
    rw [MidpointSpec.evalBlock, if_neg hvk]
    by_cases hjL : j < Sv.lenL
    · rw [if_pos hjL]; have h1 := hZone1 j (by omega); rwa [if_neg (by omega)] at h1
    · rw [if_neg hjL]
      by_cases hjM : j < Sv.lenL + val2 k + Sv.midShift
      · rw [if_pos hjM]; exact hZone2 j (by omega) hjM
      · rw [if_neg hjM]
        set i := j - (Sv.lenL + val2 k + Sv.midShift)
        rw [show j = Sv.lenL + val2 k + Sv.midShift + i by omega]
        exact hZone3 i (by omega)
  refine ⟨hprof, ?_, ?_⟩
  · rw [show L_C (M_mid Sv.r (k + 1)) - 1 =
        L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + (Sv.lenR - 2)) by omega]
    rw [hZone3 (Sv.lenR - 2) (by omega), hRm2_eq, mul_eq_mul_pred_add (2 ^ Sv.r) k hk_pos]; ring
  · rw [show L_C (M_mid Sv.r (k + 1)) =
        L_C (M_mid Sv.r k) + (Sv.lenL + val2 k + Sv.midShift + (Sv.lenR - 1)) by omega]
    rw [hZone3 (Sv.lenR - 1) (by omega), hRm1_eq, mul_eq_mul_pred_add (2 ^ Sv.r) k hk_pos]; ring

/-- **Hauptsatz 4A-2 (Allgemeines funktorielles Midpoint-Clopen-Hebungstheorem):**
    Überführt jeden wohlgeformten Midpoint-Clopen-Automaten `u` auf Skala `B = 2^r` (mit zentralem
    unendlichem Plateau `B` auf dem `0`-Zylinder) unter der Semi-Picard-Rekurrenz `v = T(u)` bei
    konstantem Randzustand `(Sv.ym1, Sv.y0)`, endlicher Blatt-Zertifizierung (`vk < Sv.D`) und
    unendlichem Lock-in `(2B, 2B)` (Zonen 1–3) in einen global wohldefinierten Midpoint-Clopen-Automaten
    `IsMidpointAutomaton v Sv k1` auf Skala `2B = 2^(r+1)` mit exakter Bewahrung des zentralen Plateaus! -/
theorem thm_4A_midpoint_clopen_lift
    {u v : ℕ → ℕ} {Su Sv : MidpointSpec} {k0 k1 ovL ovR : ℕ}
    (hu : IsMidpointAutomaton u Su k0)
    (hv_rec : ∀ n, 3 ≤ n → v n = u (n - v (n - 1)) + u (n - v (n - 2)))
    (hk1 : k0 ≤ k1)
    (hrv : Sv.r = Su.r + 1)
    (hDu_lt : Su.D < 16)
    (hD_le : Su.D ≤ Sv.D)
    (hDv_small : Sv.D ≤ 2 * 2 ^ Sv.r)
    (hlenL_v : 1 ≤ Sv.lenL) (hmid_v : 2 ≤ Sv.midShift) (hlenR_v : 2 ≤ Sv.lenR)
    (hsum_v : Sv.lenL + Sv.midShift + Sv.lenR = 2 * 2 ^ Sv.r)
    (hsh_u : checkSharedBoundaries Su ovL ovR = true)
    (hseed_u : ∀ back, 1 ≤ back → back < ovL →
      u (L_C (M_mid Su.r k1) - back) =
        2 ^ Su.r * (k1 - 1) + (Su.infRight (Su.lenR - 1 - back) - 2 ^ Su.r))
    (hseed_v_m1 : v (L_C (M_mid Sv.r k1) - 1) = 2 ^ Sv.r * (k1 - 1) + Sv.ym1)
    (hseed_v_0  : v (L_C (M_mid Sv.r k1))     = 2 ^ Sv.r * (k1 - 1) + Sv.y0)
    (hfin : ∀ vk, vk < Sv.D → checkMidFinLeaf Su Sv ovL ovR vk = true)
    (hinfL : checkMidInfLeft Su Sv ovL = true)
    (hzone2_lo : Su.lenL + 2 ^ Su.r ≤ Sv.lenL + 2)
    (hzone2_hi : Sv.lenL + Sv.midShift ≤ Su.lenL + Su.midShift + 2 ^ Su.r)
    (hinfR : checkMidInfRight Su Sv ovR = true) :
    IsMidpointAutomaton v Sv k1 := by
  obtain ⟨hovL_R, hovR_L, _, hTailGe, hShL, hShR⟩ := shared_boundaries_spec hu hDu_lt hsh_u
  have hBu : 4 ≤ 2 ^ Su.r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Su.r := Nat.pow_le_pow_right (by norm_num) hu.hr
  have hBv : 2 ^ Sv.r = 2 * 2 ^ Su.r := by rw [hrv, two_pow_succ_eq]
  have hpow2 : 2 ^ (Sv.r + 2) = 4 * 2 ^ Sv.r := by rw [pow_add]; ring
  have hpow1 : 2 ^ (Sv.r + 1) = 2 * 2 ^ Sv.r := two_pow_succ_eq Sv.r
  have hk1_pos : 1 ≤ k1 := by have := hu.hk0; omega
  have hblock : ∀ k, k1 ≤ k →
      v (L_C (M_mid Sv.r k) - 1) = 2 ^ Sv.r * (k - 1) + Sv.ym1 →
      v (L_C (M_mid Sv.r k))     = 2 ^ Sv.r * (k - 1) + Sv.y0 →
      (∀ j, j ≤ (2 * 2 ^ Sv.r - 1) + val2 k →
        v (L_C (M_mid Sv.r k) + j) = 2 ^ Sv.r * (k - 1) + Sv.evalBlock (val2 k) j) ∧
      v (L_C (M_mid Sv.r (k + 1)) - 1) = 2 ^ Sv.r * k + Sv.ym1 ∧
      v (L_C (M_mid Sv.r (k + 1)))     = 2 ^ Sv.r * k + Sv.y0 := by
    intro k hk hvm1 hv0
    have hk_pos : 1 ≤ k := by omega
    have hLC_doub : L_C (M_mid Sv.r k) = 2 ^ Sv.r * (k - 1) + 2 ^ Su.r + L_C (M_mid Su.r k) := by
      rw [hrv]; exact L_C_M_mid_double Su.r k (by have := hu.hr; omega) hk_pos
    have hLC_u_ge : 2 ^ Su.r * (k - 1) + 2 ^ Su.r ≤ L_C (M_mid Su.r k) :=
      L_C_M_mid_ge Su.r k (by have := hu.hr; omega) hk_pos
    have hLC_v_ge : 4 ≤ L_C (M_mid Sv.r k) := by omega
    have hstep_u : L_C (M_mid Su.r (k + 1)) = L_C (M_mid Su.r k) + (2 * 2 ^ Su.r - 1) + val2 k :=
      L_C_M_mid_succ Su.r k (by have := hu.hr; omega) hk_pos
    have hstep_v : L_C (M_mid Sv.r (k + 1)) = L_C (M_mid Sv.r k) + (2 * 2 ^ Sv.r - 1) + val2 k :=
      L_C_M_mid_succ Sv.r k (by have := hu.hr; omega) hk_pos
    have hadr : ∀ j p, (L_C (M_mid Sv.r k) + j) - (2 ^ Sv.r * (k - 1) + p) =
        L_C (M_mid Su.r k) + 2 ^ Su.r + j - p := by
      intro j p; rw [hLC_doub]; omega
    by_cases hvk : val2 k < Sv.D
    · have hchk := hfin (val2 k) hvk
      unfold checkMidFinLeaf at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨h0_eq, hm1_end⟩, h0_end⟩, hAll⟩
      have hlookup_fin : ∀ j p res, lookupFinU Su ovL ovR (val2 k) j p = some res →
          u (L_C (M_mid Su.r k) + 2 ^ Su.r + j - p) = 2 ^ Su.r * (k - 1) + res := by
        intro j p res hlk
        unfold lookupFinU at hlk; dsimp only at hlk
        by_cases hlt : 2 ^ Su.r + j < p
        · rw [if_pos hlt] at hlk
          by_cases hback : p - (2 ^ Su.r + j) < ovL
          · rw [if_pos hback] at hlk
            by_cases hrv' : 2 ^ Su.r ≤ Su.infRight (Su.lenR - 1 - (p - (2 ^ Su.r + j)))
            · rw [if_pos hrv'] at hlk
              injection hlk with hlk
              rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + j - p =
                  L_C (M_mid Su.r k) - (p - (2 ^ Su.r + j)) by omega]
              rw [eval_u_left_overhang hu hk1 hk (by omega) hback hovL_R hTailGe hShR hseed_u, hlk]
            · rw [if_neg hrv'] at hlk; cases hlk
          · rw [if_neg hback] at hlk; cases hlk
        · rw [if_neg hlt] at hlk
          by_cases hoff : 2 ^ Su.r + j - p ≤ 2 * 2 ^ Su.r - 1 + val2 k
          · rw [if_pos hoff] at hlk
            injection hlk with hlk
            rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + j - p =
                L_C (M_mid Su.r k) + (2 ^ Su.r + j - p) by omega]
            rw [hu.profile k (by omega) (2 ^ Su.r + j - p) hoff, hlk]
          · rw [if_neg hoff] at hlk
            by_cases hrem : 2 ^ Su.r + j - p - (2 * 2 ^ Su.r - 1 + val2 k) < ovR
            · rw [if_pos hrem] at hlk
              injection hlk with hlk
              rw [show L_C (M_mid Su.r k) + 2 ^ Su.r + j - p =
                  L_C (M_mid Su.r (k + 1)) + (2 ^ Su.r + j - p - (2 * 2 ^ Su.r - 1 + val2 k)) by omega]
              rw [eval_u_right_overhang hu (by omega) hrem hovR_L hShL, hlk]
            · rw [if_neg hrem] at hlk; cases hlk
      have hprof : ∀ j, j ≤ (2 * 2 ^ Sv.r - 1) + val2 k →
          v (L_C (M_mid Sv.r k) + j) = 2 ^ Sv.r * (k - 1) + Sv.finLeaf (val2 k) j := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          by_cases hj0 : j = 0
          · subst hj0; rw [add_zero, hv0, h0_eq]
          · have hall := allPow2_spec (Sv.r + 2) 0 _ hAll j (Nat.zero_le j) (by omega)
            rw [if_neg hj0, if_neg (by omega)] at hall
            have hv1 : v (L_C (M_mid Sv.r k) + j - 1) =
                2 ^ Sv.r * (k - 1) + Sv.finLeaf (val2 k) (j - 1) := by
              rw [show L_C (M_mid Sv.r k) + j - 1 = L_C (M_mid Sv.r k) + (j - 1) by omega]
              exact ih (j - 1) (by omega) (by omega)
            have hv2 : v (L_C (M_mid Sv.r k) + j - 2) =
                2 ^ Sv.r * (k - 1) + (if j = 1 then Sv.ym1 else Sv.finLeaf (val2 k) (j - 2)) := by
              by_cases hj1 : j = 1
              · subst hj1; rw [if_pos rfl]; simpa using hvm1
              · rw [if_neg hj1, show L_C (M_mid Sv.r k) + j - 2 = L_C (M_mid Sv.r k) + (j - 2) by omega]
                exact ih (j - 2) (by omega) (by omega)
            cases hl1 : lookupFinU Su ovL ovR (val2 k) j (Sv.finLeaf (val2 k) (j - 1)) with
            | none => rw [hl1] at hall; cases hall
            | some u1 =>
              cases hl2 : lookupFinU Su ovL ovR (val2 k) j
                  (if j = 1 then Sv.ym1 else Sv.finLeaf (val2 k) (j - 2)) with
              | none => rw [hl1, hl2] at hall; cases hall
              | some u2 =>
                rw [hl1, hl2] at hall
                simp only [beq_iff_eq] at hall
                rw [hv_rec (L_C (M_mid Sv.r k) + j) (by omega), hv1, hv2, hadr, hadr,
                    hlookup_fin _ _ _ hl1, hlookup_fin _ _ _ hl2, hall, hBv]; ring
      refine ⟨?_, ?_, ?_⟩
      · intro j hj; rw [MidpointSpec.evalBlock, if_pos hvk]; exact hprof j hj
      · rw [show L_C (M_mid Sv.r (k + 1)) - 1 = L_C (M_mid Sv.r k) + ((2 * 2 ^ Sv.r - 1) + val2 k - 1) by omega]
        rw [hprof _ (by omega), hm1_end, mul_eq_mul_pred_add (2 ^ Sv.r) k hk_pos]; ring
      · rw [show L_C (M_mid Sv.r (k + 1)) = L_C (M_mid Sv.r k) + ((2 * 2 ^ Sv.r - 1) + val2 k) by omega]
        rw [hprof _ le_rfl, h0_end, mul_eq_mul_pred_add (2 ^ Sv.r) k hk_pos]; ring
    · exact midpoint_lift_inf_step hu hv_rec hk1 hk hrv hD_le hlenL_v hmid_v hlenR_v
        hsum_v hovL_R hovR_L hTailGe hShL hShR hseed_u hinfL hzone2_lo hzone2_hi hinfR hvm1 hv0 hvk
  have hseeds : ∀ k, k1 ≤ k →
      v (L_C (M_mid Sv.r k) - 1) = 2 ^ Sv.r * (k - 1) + Sv.ym1 ∧
      v (L_C (M_mid Sv.r k))     = 2 ^ Sv.r * (k - 1) + Sv.y0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hseed_v_m1, hseed_v_0⟩
    | succ k hk ih =>
      have hst := hblock k hk ih.1 ih.2
      exact ⟨by simpa using hst.2.1, by simpa using hst.2.2⟩
  refine ⟨by have := hu.hr; omega, hk1_pos, hlenL_v, hmid_v, hlenR_v, hsum_v, ?_⟩
  intro k hk j hj
  exact (hblock k hk (hseeds k hk).1 (hseeds k hk).2).1 j hj

/-- **Hauptsatz 4A-3 (All-`m` Schockspitzen-Verdopplungsgesetz):**
    Für jeden Semi-Picard-Turm `T 0 = C`, `T (j+1) = T(T j)`, jedes `m : ℕ` und jedes `q ≥ 1` gilt
    unter der exakten lokalen dyadischen Plateau-Voraussetzung an den `m` Stellen `2^(j+1) * q`:
      `T m (L_C (2^m * q) + 1) = 2^m * q + 2^m`  und
      `T m (L_C (2^m * q) + 1) - C (L_C (2^m * q) + 1) = 2^m - 1`. -/
theorem thm_4A_all_m_shockwave_doubling
    (T : ℕ → ℕ → ℕ)
    (hC1 : T 0 1 = 1) (hC2 : T 0 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → T 0 n = T 0 (n - T 0 (n - 1)) + T 0 (n - 1 - T 0 (n - 2)))
    (hTrec : ∀ j n, 3 ≤ n → T (j + 1) n = T j (n - T (j + 1) (n - 1)) + T j (n - T (j + 1) (n - 2)))
    (m q : ℕ) (hq : 1 ≤ q)
    (hplat : ∀ j, j < m →
      T (j + 1) (L_C (2 ^ (j + 1) * q) - 1) = 2 ^ (j + 1) * q ∧
      T (j + 1) (L_C (2 ^ (j + 1) * q))     = 2 ^ (j + 1) * q) :
    T m (L_C (2 ^ m * q) + 1) = 2 ^ m * q + 2 ^ m ∧
    T m (L_C (2 ^ m * q) + 1) - T 0 (L_C (2 ^ m * q) + 1) = 2 ^ m - 1 := by
  have hinv := conolly_inversion (T 0) hC1 hC2 hCrec
  have hC_succ : ∀ M, 1 ≤ M → T 0 (L_C M + 1) = M + 1 := by
    intro M hM
    have hs := L_C_succ M
    exact hinv (M + 1) (by omega) (L_C M + 1) (by simp) (by omega)
  have hmain : T m (L_C (2 ^ m * q) + 1) = 2 ^ m * q + 2 ^ m := by
    induction m with
    | zero => simpa using hC_succ q hq
    | succ m ih =>
      have hp_prev := ih (fun j hj => hplat j (by omega))
      obtain ⟨hpm1, hp0⟩ := hplat m (Nat.lt_succ_self m)
      have hdoub : L_C (2 ^ (m + 1) * q) = 2 ^ (m + 1) * q + L_C (2 ^ m * q) := by
        have h := L_C_double (2 ^ m * q)
        rwa [show 2 * (2 ^ m * q) = 2 ^ (m + 1) * q by rw [two_pow_succ_eq]; ring] at h
      have hge3 : 3 ≤ L_C (2 ^ (m + 1) * q) + 1 := by
        have h2m : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hLC1 : 1 ≤ L_C (2 ^ m * q) := by unfold L_C; omega
        nlinarith
      have hstep := hTrec m (L_C (2 ^ (m + 1) * q) + 1) hge3
      rw [show L_C (2 ^ (m + 1) * q) + 1 - 1 = L_C (2 ^ (m + 1) * q) by omega,
          show L_C (2 ^ (m + 1) * q) + 1 - 2 = L_C (2 ^ (m + 1) * q) - 1 by omega,
          hp0, hpm1, hdoub,
          show 2 ^ (m + 1) * q + L_C (2 ^ m * q) + 1 - 2 ^ (m + 1) * q = L_C (2 ^ m * q) + 1 by omega,
          hp_prev] at hstep
      rw [hdoub, hstep, two_pow_succ_eq]; ring
  refine ⟨hmain, ?_⟩
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  rw [hmain, hC_succ (2 ^ m * q) (by nlinarith)]; omega

/-- **Korollar 4A-3b (Midpoint-Clopen-Turm impliziert All-`m`-Schockspitze auf Clopen-Zylinder):**
    Wird jede Stufe `T (j+1)` (`j < m`) durch einen Midpoint-Clopen-Automaten `S (j+1)` auf Skala
    `r_j = r0 + j` mit `lenR = 2^r_j - 1` beschrieben, so folgt die Schockspitze `2^m - 1`
    automatisch für ALLE `k ≥ k0_max` auf dem positiv dichten 2-adischen Zylinder `val2 k ≥ D_max`! -/
theorem thm_4A_midpoint_tower_shockwave_clopen
    (T : ℕ → ℕ → ℕ) (S : ℕ → MidpointSpec) (k0 : ℕ → ℕ) (r0 m k Dmax : ℕ)
    (hC1 : T 0 1 = 1) (hC2 : T 0 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → T 0 n = T 0 (n - T 0 (n - 1)) + T 0 (n - 1 - T 0 (n - 2)))
    (hTrec : ∀ j n, 3 ≤ n → T (j + 1) n = T j (n - T (j + 1) (n - 1)) + T j (n - T (j + 1) (n - 2)))
    (hm : 1 ≤ m) (hr0 : 2 ≤ r0) (hk_pos : 1 ≤ k)
    (hAuto : ∀ j, j < m → IsMidpointAutomaton (T (j + 1)) (S (j + 1)) (k0 (j + 1)))
    (hr_eq : ∀ j, j < m → (S (j + 1)).r = r0 + j)
    (hlenR_eq : ∀ j, j < m → (S (j + 1)).lenR = 2 ^ (S (j + 1)).r - 1)
    (hk_ge : ∀ j, j < m → k0 (j + 1) ≤ k)
    (hD_le : ∀ j, j < m → (S (j + 1)).D ≤ Dmax)
    (hvk : Dmax ≤ val2 k) :
    T m (L_C (2 ^ (r0 + m - 1) * k) + 1) = 2 ^ (r0 + m - 1) * k + 2 ^ m ∧
    T m (L_C (2 ^ (r0 + m - 1) * k) + 1) - T 0 (L_C (2 ^ (r0 + m - 1) * k) + 1) = 2 ^ m - 1 := by
  set q := 2 ^ (r0 - 1) * k
  have hq : 1 ≤ q := Nat.mul_pos (pow_pos (by decide) (r0 - 1)) hk_pos
  have hpow_q : ∀ j, 2 ^ (j + 1) * q = 2 ^ (r0 + j) * k := by
    intro j
    have : 2 ^ (j + 1) * 2 ^ (r0 - 1) = 2 ^ (r0 + j) := by
      rw [← pow_add, show j + 1 + (r0 - 1) = r0 + j by omega]
    dsimp [q]; rw [← mul_assoc, this]
  have hmain := thm_4A_all_m_shockwave_doubling T hC1 hC2 hCrec hTrec m q hq ?_
  · have hm_eq : 2 ^ m * q = 2 ^ (r0 + m - 1) * k := by
      have := hpow_q (m - 1)
      rwa [show m - 1 + 1 = m by omega, show r0 + (m - 1) = r0 + m - 1 by omega] at this
    rwa [hm_eq] at hmain
  · intro j hj
    have hA := hAuto j hj
    have hrj := hr_eq j hj
    have hRj := hlenR_eq j hj
    have hsum := hA.hsum
    have hmid := hA.hmid
    have hB_ge : 4 ≤ 2 ^ (S (j + 1)).r := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (S (j + 1)).r := Nat.pow_le_pow_right (by norm_num) hA.hr
    have hLC_eq : L_C (2 ^ (S (j + 1)).r * k) =
        L_C (M_mid (S (j + 1)).r k) + (2 ^ (S (j + 1)).r + val2 k) := by
      have h := L_C_mul_eq_M_mid (S (j + 1)).r k (by omega) hk_pos; omega
    have hDj : ¬ (val2 k < (S (j + 1)).D) := by have := hD_le j hj; omega
    have hM_eq : 2 ^ (j + 1) * q = 2 ^ (S (j + 1)).r * k := by rw [hpow_q j, hrj]
    rw [hM_eq]
    constructor
    · rw [show L_C (2 ^ (S (j + 1)).r * k) - 1 =
          L_C (M_mid (S (j + 1)).r k) + (2 ^ (S (j + 1)).r + val2 k - 1) by omega]
      rw [hA.profile k (hk_ge j hj) _ (by omega), MidpointSpec.evalBlock, if_neg hDj,
          if_neg (by omega), if_pos (by omega)]
      rw [mul_eq_mul_pred_add (2 ^ (S (j + 1)).r) k hk_pos]
    · rw [hLC_eq, hA.profile k (hk_ge j hj) _ (by omega), MidpointSpec.evalBlock, if_neg hDj,
          if_neg (by omega), if_pos (by omega)]
      rw [mul_eq_mul_pred_add (2 ^ (S (j + 1)).r) k hk_pos]

-- ============================================================================
-- TEIL 2: ZERTIFIZIERTE BTree-DATEN FÜR BASIS [1..385] & MIDPOINT-KETTE C..T4
-- ============================================================================

def initCTree  : BTree := N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 2) (L 3)) (N (L 4) (L 4)))) (N (N (N (L 4) (L 5)) (N (L 6) (L 6))) (N (N (L 7) (L 8)) (N (L 8) (L 8))))) (N (N (N (N (L 8) (L 9)) (N (L 10) (L 10))) (N (N (L 11) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 13) (L 14)) (N (L 14) (L 15))) (N (N (L 16) (L 16)) (N (L 16) (L 16)))))) (N (N (N (N (N (L 16) (L 17)) (N (L 18) (L 18))) (N (N (L 19) (L 20)) (N (L 20) (L 20)))) (N (N (N (L 21) (L 22)) (N (L 22) (L 23))) (N (N (L 24) (L 24)) (N (L 24) (L 24))))) (N (N (N (N (L 25) (L 26)) (N (L 26) (L 27))) (N (N (L 28) (L 28)) (N (L 28) (L 29)))) (N (N (N (L 30) (L 30)) (N (L 31) (L 32))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 32) (L 33)) (N (L 34) (L 34))) (N (N (L 35) (L 36)) (N (L 36) (L 36)))) (N (N (N (L 37) (L 38)) (N (L 38) (L 39))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 41) (L 42)) (N (L 42) (L 43))) (N (N (L 44) (L 44)) (N (L 44) (L 45)))) (N (N (N (L 46) (L 46)) (N (L 47) (L 48))) (N (N (L 48) (L 48)) (N (L 48) (L 48)))))) (N (N (N (N (N (L 49) (L 50)) (N (L 50) (L 51))) (N (N (L 52) (L 52)) (N (L 52) (L 53)))) (N (N (N (L 54) (L 54)) (N (L 55) (L 56))) (N (N (L 56) (L 56)) (N (L 56) (L 57))))) (N (N (N (N (L 58) (L 58)) (N (L 59) (L 60))) (N (N (L 60) (L 60)) (N (L 61) (L 62)))) (N (N (N (L 62) (L 63)) (N (L 64) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 65)) (N (L 66) (L 66))) (N (N (L 67) (L 68)) (N (L 68) (L 68)))) (N (N (N (L 69) (L 70)) (N (L 70) (L 71))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 73) (L 74)) (N (L 74) (L 75))) (N (N (L 76) (L 76)) (N (L 76) (L 77)))) (N (N (N (L 78) (L 78)) (N (L 79) (L 80))) (N (N (L 80) (L 80)) (N (L 80) (L 80)))))) (N (N (N (N (N (L 81) (L 82)) (N (L 82) (L 83))) (N (N (L 84) (L 84)) (N (L 84) (L 85)))) (N (N (N (L 86) (L 86)) (N (L 87) (L 88))) (N (N (L 88) (L 88)) (N (L 88) (L 89))))) (N (N (N (N (L 90) (L 90)) (N (L 91) (L 92))) (N (N (L 92) (L 92)) (N (L 93) (L 94)))) (N (N (N (L 94) (L 95)) (N (L 96) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 97) (L 98)) (N (L 98) (L 99))) (N (N (L 100) (L 100)) (N (L 100) (L 101)))) (N (N (N (L 102) (L 102)) (N (L 103) (L 104))) (N (N (L 104) (L 104)) (N (L 104) (L 105))))) (N (N (N (N (L 106) (L 106)) (N (L 107) (L 108))) (N (N (L 108) (L 108)) (N (L 109) (L 110)))) (N (N (N (L 110) (L 111)) (N (L 112) (L 112))) (N (N (L 112) (L 112)) (N (L 112) (L 113)))))) (N (N (N (N (N (L 114) (L 114)) (N (L 115) (L 116))) (N (N (L 116) (L 116)) (N (L 117) (L 118)))) (N (N (N (L 118) (L 119)) (N (L 120) (L 120))) (N (N (L 120) (L 120)) (N (L 121) (L 122))))) (N (N (N (N (L 122) (L 123)) (N (L 124) (L 124))) (N (N (L 124) (L 125)) (N (L 126) (L 126)))) (N (N (N (L 127) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 129)) (N (L 130) (L 130))) (N (N (L 131) (L 132)) (N (L 132) (L 132)))) (N (N (N (L 133) (L 134)) (N (L 134) (L 135))) (N (N (L 136) (L 136)) (N (L 136) (L 136))))) (N (N (N (N (L 137) (L 138)) (N (L 138) (L 139))) (N (N (L 140) (L 140)) (N (L 140) (L 141)))) (N (N (N (L 142) (L 142)) (N (L 143) (L 144))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 145) (L 146)) (N (L 146) (L 147))) (N (N (L 148) (L 148)) (N (L 148) (L 149)))) (N (N (N (L 150) (L 150)) (N (L 151) (L 152))) (N (N (L 152) (L 152)) (N (L 152) (L 153))))) (N (N (N (N (L 154) (L 154)) (N (L 155) (L 156))) (N (N (L 156) (L 156)) (N (L 157) (L 158)))) (N (N (N (L 158) (L 159)) (N (L 160) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 161) (L 162)) (N (L 162) (L 163))) (N (N (L 164) (L 164)) (N (L 164) (L 165)))) (N (N (N (L 166) (L 166)) (N (L 167) (L 168))) (N (N (L 168) (L 168)) (N (L 168) (L 169))))) (N (N (N (N (L 170) (L 170)) (N (L 171) (L 172))) (N (N (L 172) (L 172)) (N (L 173) (L 174)))) (N (N (N (L 174) (L 175)) (N (L 176) (L 176))) (N (N (L 176) (L 176)) (N (L 176) (L 177)))))) (N (N (N (N (N (L 178) (L 178)) (N (L 179) (L 180))) (N (N (L 180) (L 180)) (N (L 181) (L 182)))) (N (N (N (L 182) (L 183)) (N (L 184) (L 184))) (N (N (L 184) (L 184)) (N (L 185) (L 186))))) (N (N (N (N (L 186) (L 187)) (N (L 188) (L 188))) (N (N (L 188) (L 189)) (N (L 190) (L 190)))) (N (N (N (L 191) (L 192)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 193) (L 194)) z2) z4) z8) z16) z32) z64))
def initT1Tree : BTree := N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 3) (L 3)) (N (L 4) (L 4)))) (N (N (N (L 4) (L 6)) (N (L 6) (L 6))) (N (N (L 8) (L 7)) (N (L 8) (L 8))))) (N (N (N (N (L 8) (L 10)) (N (L 10) (L 10))) (N (N (L 12) (L 11)) (N (L 12) (L 13)))) (N (N (N (L 13) (L 14)) (N (L 15) (L 15))) (N (N (L 16) (L 16)) (N (L 16) (L 16)))))) (N (N (N (N (N (L 16) (L 18)) (N (L 18) (L 18))) (N (N (L 20) (L 19)) (N (L 20) (L 21)))) (N (N (N (L 21) (L 22)) (N (L 23) (L 23))) (N (N (L 24) (L 24)) (N (L 24) (L 24))))) (N (N (N (N (L 26) (L 26)) (N (L 26) (L 28))) (N (N (L 27) (L 28)) (N (L 29) (L 29)))) (N (N (N (L 30) (L 31)) (N (L 31) (L 32))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 32) (L 34)) (N (L 34) (L 34))) (N (N (L 36) (L 35)) (N (L 36) (L 37)))) (N (N (N (L 37) (L 38)) (N (L 39) (L 39))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 42) (L 42)) (N (L 42) (L 44))) (N (N (L 43) (L 44)) (N (L 45) (L 45)))) (N (N (N (L 46) (L 47)) (N (L 47) (L 48))) (N (N (L 48) (L 48)) (N (L 48) (L 48)))))) (N (N (N (N (N (L 50) (L 50)) (N (L 50) (L 52))) (N (N (L 51) (L 52)) (N (L 53) (L 53)))) (N (N (N (L 54) (L 55)) (N (L 55) (L 56))) (N (N (L 56) (L 56)) (N (L 56) (L 58))))) (N (N (N (N (L 58) (L 58)) (N (L 60) (L 59))) (N (N (L 60) (L 61)) (N (L 61) (L 62)))) (N (N (N (L 63) (L 63)) (N (L 64) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 66)) (N (L 66) (L 66))) (N (N (L 68) (L 67)) (N (L 68) (L 69)))) (N (N (N (L 69) (L 70)) (N (L 71) (L 71))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 74) (L 74)) (N (L 74) (L 76))) (N (N (L 75) (L 76)) (N (L 77) (L 77)))) (N (N (N (L 78) (L 79)) (N (L 79) (L 80))) (N (N (L 80) (L 80)) (N (L 80) (L 80)))))) (N (N (N (N (N (L 82) (L 82)) (N (L 82) (L 84))) (N (N (L 83) (L 84)) (N (L 85) (L 85)))) (N (N (N (L 86) (L 87)) (N (L 87) (L 88))) (N (N (L 88) (L 88)) (N (L 88) (L 90))))) (N (N (N (N (L 90) (L 90)) (N (L 92) (L 91))) (N (N (L 92) (L 93)) (N (L 93) (L 94)))) (N (N (N (L 95) (L 95)) (N (L 96) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 100))) (N (N (L 99) (L 100)) (N (L 101) (L 101)))) (N (N (N (L 102) (L 103)) (N (L 103) (L 104))) (N (N (L 104) (L 104)) (N (L 104) (L 106))))) (N (N (N (N (L 106) (L 106)) (N (L 108) (L 107))) (N (N (L 108) (L 109)) (N (L 109) (L 110)))) (N (N (N (L 111) (L 111)) (N (L 112) (L 112))) (N (N (L 112) (L 112)) (N (L 112) (L 114)))))) (N (N (N (N (N (L 114) (L 114)) (N (L 116) (L 115))) (N (N (L 116) (L 117)) (N (L 117) (L 118)))) (N (N (N (L 119) (L 119)) (N (L 120) (L 120))) (N (N (L 120) (L 120)) (N (L 122) (L 122))))) (N (N (N (N (L 122) (L 124)) (N (L 123) (L 124))) (N (N (L 125) (L 125)) (N (L 126) (L 127)))) (N (N (N (L 127) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 130)) (N (L 130) (L 130))) (N (N (L 132) (L 131)) (N (L 132) (L 133)))) (N (N (N (L 133) (L 134)) (N (L 135) (L 135))) (N (N (L 136) (L 136)) (N (L 136) (L 136))))) (N (N (N (N (L 138) (L 138)) (N (L 138) (L 140))) (N (N (L 139) (L 140)) (N (L 141) (L 141)))) (N (N (N (L 142) (L 143)) (N (L 143) (L 144))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 146) (L 146)) (N (L 146) (L 148))) (N (N (L 147) (L 148)) (N (L 149) (L 149)))) (N (N (N (L 150) (L 151)) (N (L 151) (L 152))) (N (N (L 152) (L 152)) (N (L 152) (L 154))))) (N (N (N (N (L 154) (L 154)) (N (L 156) (L 155))) (N (N (L 156) (L 157)) (N (L 157) (L 158)))) (N (N (N (L 159) (L 159)) (N (L 160) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 162) (L 162)) (N (L 162) (L 164))) (N (N (L 163) (L 164)) (N (L 165) (L 165)))) (N (N (N (L 166) (L 167)) (N (L 167) (L 168))) (N (N (L 168) (L 168)) (N (L 168) (L 170))))) (N (N (N (N (L 170) (L 170)) (N (L 172) (L 171))) (N (N (L 172) (L 173)) (N (L 173) (L 174)))) (N (N (N (L 175) (L 175)) (N (L 176) (L 176))) (N (N (L 176) (L 176)) (N (L 176) (L 178)))))) (N (N (N (N (N (L 178) (L 178)) (N (L 180) (L 179))) (N (N (L 180) (L 181)) (N (L 181) (L 182)))) (N (N (N (L 183) (L 183)) (N (L 184) (L 184))) (N (N (L 184) (L 184)) (N (L 186) (L 186))))) (N (N (N (N (L 186) (L 188)) (N (L 187) (L 188))) (N (N (L 189) (L 189)) (N (L 190) (L 191)))) (N (N (N (L 191) (L 192)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 194) (L 194)) z2) z4) z8) z16) z32) z64))
def initT2Tree : BTree := N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 3) (L 3)) (N (L 4) (L 5)))) (N (N (N (L 5) (L 6)) (N (L 6) (L 6))) (N (N (L 8) (L 7)) (N (L 8) (L 8))))) (N (N (N (N (L 8) (L 12)) (N (L 10) (L 10))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 16) (L 13)) (N (L 13) (L 16))) (N (N (L 16) (L 14)) (N (L 16) (L 18)))))) (N (N (N (N (N (L 16) (L 18)) (N (L 18) (L 20))) (N (N (L 18) (L 20)) (N (L 22) (L 20)))) (N (N (N (L 22) (L 21)) (N (L 23) (L 24))) (N (N (L 23) (L 23)) (N (L 26) (L 24))))) (N (N (N (N (L 25) (L 27)) (N (L 27) (L 26))) (N (N (L 29) (L 28)) (N (L 29) (L 30)))) (N (N (N (L 30) (L 30)) (N (L 32) (L 31))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 32) (L 36)) (N (L 34) (L 34))) (N (N (L 36) (L 36)) (N (L 36) (L 36)))) (N (N (N (L 40) (L 37)) (N (L 37) (L 40))) (N (N (L 41) (L 39)) (N (L 40) (L 42))))) (N (N (N (N (L 41) (L 42)) (N (L 43) (L 43))) (N (N (L 44) (L 45)) (N (L 45) (L 46)))) (N (N (N (L 46) (L 46)) (N (L 48) (L 47))) (N (N (L 48) (L 48)) (N (L 48) (L 48)))))) (N (N (N (N (N (L 52) (L 50)) (N (L 50) (L 52))) (N (N (L 52) (L 52)) (N (L 52) (L 56)))) (N (N (N (L 53) (L 53)) (N (L 56) (L 57))) (N (N (L 55) (L 56)) (N (L 58) (L 57))))) (N (N (N (N (L 58) (L 59)) (N (L 59) (L 60))) (N (N (L 61) (L 61)) (N (L 62) (L 62)))) (N (N (N (L 62) (L 64)) (N (L 63) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 68)) (N (L 66) (L 66))) (N (N (L 68) (L 68)) (N (L 68) (L 68)))) (N (N (N (L 72) (L 69)) (N (L 69) (L 72))) (N (N (L 73) (L 71)) (N (L 72) (L 74))))) (N (N (N (N (L 73) (L 74)) (N (L 75) (L 75))) (N (N (L 76) (L 77)) (N (L 77) (L 78)))) (N (N (N (L 78) (L 78)) (N (L 80) (L 79))) (N (N (L 80) (L 80)) (N (L 80) (L 80)))))) (N (N (N (N (N (L 84) (L 82)) (N (L 82) (L 84))) (N (N (L 84) (L 84)) (N (L 84) (L 88)))) (N (N (N (L 85) (L 85)) (N (L 88) (L 89))) (N (N (L 87) (L 88)) (N (L 90) (L 89))))) (N (N (N (N (L 90) (L 91)) (N (L 91) (L 92))) (N (N (L 93) (L 93)) (N (L 94) (L 94)))) (N (N (N (L 94) (L 96)) (N (L 95) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 100) (L 98)) (N (L 98) (L 100))) (N (N (L 100) (L 100)) (N (L 100) (L 104)))) (N (N (N (L 101) (L 101)) (N (L 104) (L 105))) (N (N (L 103) (L 104)) (N (L 106) (L 105))))) (N (N (N (N (L 106) (L 107)) (N (L 107) (L 108))) (N (N (L 109) (L 109)) (N (L 110) (L 110)))) (N (N (N (L 110) (L 112)) (N (L 111) (L 112))) (N (N (L 112) (L 112)) (N (L 112) (L 116)))))) (N (N (N (N (N (L 114) (L 114)) (N (L 116) (L 116))) (N (N (L 116) (L 116)) (N (L 120) (L 117)))) (N (N (N (L 117) (L 120)) (N (L 121) (L 119))) (N (N (L 120) (L 122)) (N (L 121) (L 122))))) (N (N (N (N (L 123) (L 123)) (N (L 124) (L 125))) (N (N (L 125) (L 126)) (N (L 126) (L 126)))) (N (N (N (L 128) (L 127)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 132)) (N (L 130) (L 130))) (N (N (L 132) (L 132)) (N (L 132) (L 132)))) (N (N (N (L 136) (L 133)) (N (L 133) (L 136))) (N (N (L 137) (L 135)) (N (L 136) (L 138))))) (N (N (N (N (L 137) (L 138)) (N (L 139) (L 139))) (N (N (L 140) (L 141)) (N (L 141) (L 142)))) (N (N (N (L 142) (L 142)) (N (L 144) (L 143))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 148) (L 146)) (N (L 146) (L 148))) (N (N (L 148) (L 148)) (N (L 148) (L 152)))) (N (N (N (L 149) (L 149)) (N (L 152) (L 153))) (N (N (L 151) (L 152)) (N (L 154) (L 153))))) (N (N (N (N (L 154) (L 155)) (N (L 155) (L 156))) (N (N (L 157) (L 157)) (N (L 158) (L 158)))) (N (N (N (L 158) (L 160)) (N (L 159) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 164) (L 162)) (N (L 162) (L 164))) (N (N (L 164) (L 164)) (N (L 164) (L 168)))) (N (N (N (L 165) (L 165)) (N (L 168) (L 169))) (N (N (L 167) (L 168)) (N (L 170) (L 169))))) (N (N (N (N (L 170) (L 171)) (N (L 171) (L 172))) (N (N (L 173) (L 173)) (N (L 174) (L 174)))) (N (N (N (L 174) (L 176)) (N (L 175) (L 176))) (N (N (L 176) (L 176)) (N (L 176) (L 180)))))) (N (N (N (N (N (L 178) (L 178)) (N (L 180) (L 180))) (N (N (L 180) (L 180)) (N (L 184) (L 181)))) (N (N (N (L 181) (L 184)) (N (L 185) (L 183))) (N (N (L 184) (L 186)) (N (L 185) (L 186))))) (N (N (N (N (L 187) (L 187)) (N (L 188) (L 189))) (N (N (L 189) (L 190)) (N (L 190) (L 190)))) (N (N (N (L 192) (L 191)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 196) (L 194)) z2) z4) z8) z16) z32) z64))
def initT3Tree : BTree := N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 3) (L 3)) (N (L 4) (L 5)))) (N (N (N (L 5) (L 6)) (N (L 6) (L 6))) (N (N (L 8) (L 8)) (N (L 8) (L 10))))) (N (N (N (N (L 9) (L 10)) (N (L 11) (L 11))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 16) (L 13)) (N (L 13) (L 16))) (N (N (L 16) (L 14)) (N (L 16) (L 20)))))) (N (N (N (N (N (L 16) (L 19)) (N (L 18) (L 20))) (N (N (L 18) (L 22)) (N (L 20) (L 22)))) (N (N (N (L 22) (L 20)) (N (L 24) (L 22))) (N (N (L 24) (L 24)) (N (L 24) (L 24))))) (N (N (N (N (L 32) (L 25)) (N (L 23) (L 29))) (N (N (L 26) (L 32)) (N (L 28) (L 28)))) (N (N (N (L 32) (L 27)) (N (L 31) (L 32))) (N (N (L 30) (L 32)) (N (L 32) (L 36))))))) (N (N (N (N (N (N (L 32) (L 32)) (N (L 36) (L 38))) (N (N (L 32) (L 38)) (N (L 38) (L 36)))) (N (N (N (L 36) (L 40)) (N (L 40) (L 40))) (N (N (L 36) (L 41)) (N (L 43) (L 40))))) (N (N (N (N (L 42) (L 41)) (N (L 43) (L 45))) (N (N (L 41) (L 45)) (N (L 44) (L 47)))) (N (N (N (L 44) (L 46)) (N (L 49) (L 46))) (N (N (L 50) (L 48)) (N (L 49) (L 50)))))) (N (N (N (N (N (L 50) (L 48)) (N (L 52) (L 50))) (N (N (L 52) (L 53)) (N (L 54) (L 54)))) (N (N (N (L 54) (L 52)) (N (L 58) (L 57))) (N (N (L 53) (L 59)) (N (L 56) (L 59))))) (N (N (N (N (L 58) (L 59)) (N (L 60) (L 60))) (N (N (L 60) (L 60)) (N (L 64) (L 61)))) (N (N (N (L 61) (L 64)) (N (L 64) (L 62))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 72)) (N (L 66) (L 67))) (N (N (L 70) (L 66)) (N (L 68) (L 70)))) (N (N (N (L 70) (L 68)) (N (L 72) (L 70))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 80) (L 73)) (N (L 71) (L 78))) (N (N (L 75) (L 73)) (N (L 79) (L 80)))) (N (N (N (L 77) (L 78)) (N (L 80) (L 79))) (N (N (L 80) (L 79)) (N (L 82) (L 80)))))) (N (N (N (N (N (L 81) (L 83)) (N (L 84) (L 83))) (N (N (L 83) (L 86)) (N (L 84) (L 85)))) (N (N (N (L 87) (L 87)) (N (L 86) (L 89))) (N (N (L 88) (L 89)) (N (L 90) (L 90))))) (N (N (N (N (L 90) (L 92)) (N (L 91) (L 92))) (N (N (L 92) (L 92)) (N (L 96) (L 93)))) (N (N (N (L 93) (L 96)) (N (L 96) (L 94))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 104) (L 96)) (N (L 98) (L 102))) (N (N (L 98) (L 100)) (N (L 102) (L 102)))) (N (N (N (L 100) (L 104)) (N (L 102) (L 104))) (N (N (L 104) (L 104)) (N (L 104) (L 112))))) (N (N (N (N (L 105) (L 103)) (N (L 110) (L 107))) (N (N (L 105) (L 111)) (N (L 112) (L 109)))) (N (N (N (L 110) (L 112)) (N (L 111) (L 112))) (N (N (L 111) (L 114)) (N (L 112) (L 113)))))) (N (N (N (N (N (L 115) (L 116)) (N (L 115) (L 115))) (N (N (L 118) (L 116)) (N (L 117) (L 119)))) (N (N (N (L 119) (L 118)) (N (L 121) (L 120))) (N (N (L 121) (L 122)) (N (L 122) (L 122))))) (N (N (N (N (L 124) (L 123)) (N (L 124) (L 124))) (N (N (L 124) (L 128)) (N (L 125) (L 125)))) (N (N (N (L 128) (L 128)) (N (L 126) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 136)) (N (L 129) (L 130))) (N (N (L 132) (L 134)) (N (L 130) (L 136)))) (N (N (N (L 132) (L 136)) (N (L 134) (L 134))) (N (N (L 136) (L 136)) (N (L 136) (L 136))))) (N (N (N (N (L 144) (L 137)) (N (L 135) (L 142))) (N (N (L 139) (L 137)) (N (L 143) (L 144)))) (N (N (N (L 141) (L 142)) (N (L 144) (L 143))) (N (N (L 144) (L 143)) (N (L 146) (L 144)))))) (N (N (N (N (N (L 145) (L 147)) (N (L 148) (L 147))) (N (N (L 147) (L 150)) (N (L 148) (L 149)))) (N (N (N (L 151) (L 151)) (N (L 150) (L 153))) (N (N (L 152) (L 153)) (N (L 154) (L 154))))) (N (N (N (N (L 154) (L 156)) (N (L 155) (L 156))) (N (N (L 156) (L 156)) (N (L 160) (L 157)))) (N (N (N (L 157) (L 160)) (N (L 160) (L 158))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 168) (L 160)) (N (L 162) (L 166))) (N (N (L 162) (L 164)) (N (L 166) (L 166)))) (N (N (N (L 164) (L 168)) (N (L 166) (L 168))) (N (N (L 168) (L 168)) (N (L 168) (L 176))))) (N (N (N (N (L 169) (L 167)) (N (L 174) (L 171))) (N (N (L 169) (L 175)) (N (L 176) (L 173)))) (N (N (N (L 174) (L 176)) (N (L 175) (L 176))) (N (N (L 175) (L 178)) (N (L 176) (L 177)))))) (N (N (N (N (N (L 179) (L 180)) (N (L 179) (L 179))) (N (N (L 182) (L 180)) (N (L 181) (L 183)))) (N (N (N (L 183) (L 182)) (N (L 185) (L 184))) (N (N (L 185) (L 186)) (N (L 186) (L 186))))) (N (N (N (N (L 188) (L 187)) (N (L 188) (L 188))) (N (N (L 188) (L 192)) (N (L 189) (L 189)))) (N (N (N (L 192) (L 192)) (N (L 190) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 200) (L 194)) z2) z4) z8) z16) z32) z64))
def initT4Tree : BTree := N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 3) (L 3)) (N (L 4) (L 5)))) (N (N (N (L 5) (L 6)) (N (L 6) (L 6))) (N (N (L 8) (L 8)) (N (L 8) (L 10))))) (N (N (N (N (L 9) (L 10)) (N (L 11) (L 11))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 16) (L 14)) (N (L 14) (L 16))) (N (N (L 16) (L 16)) (N (L 16) (L 20)))))) (N (N (N (N (N (L 17) (L 17)) (N (L 20) (L 21))) (N (N (L 19) (L 20)) (N (L 22) (L 21)))) (N (N (N (L 22) (L 23)) (N (L 23) (L 24))) (N (N (L 24) (L 24)) (N (L 24) (L 24))))) (N (N (N (N (L 32) (L 23)) (N (L 27) (L 32))) (N (N (L 25) (L 28)) (N (L 27) (L 32)))) (N (N (N (L 30) (L 29)) (N (L 30) (L 30))) (N (N (L 32) (L 34)) (N (L 32) (L 34))))))) (N (N (N (N (N (N (L 32) (L 39)) (N (L 34) (L 35))) (N (N (L 37) (L 34)) (N (L 37) (L 40)))) (N (N (N (L 36) (L 41)) (N (L 39) (L 36))) (N (N (L 44) (L 39)) (N (L 40) (L 44))))) (N (N (N (N (L 40) (L 42)) (N (L 46) (L 42))) (N (N (L 44) (L 42)) (N (L 48) (L 46)))) (N (N (N (L 46) (L 44)) (N (L 48) (L 46))) (N (N (L 48) (L 48)) (N (L 48) (L 48)))))) (N (N (N (N (N (L 64) (L 44)) (N (L 46) (L 60))) (N (N (L 50) (L 49)) (N (L 58) (L 52)))) (N (N (N (L 50) (L 60)) (N (L 56) (L 53))) (N (N (L 54) (L 60)) (N (L 55) (L 61))))) (N (N (N (N (L 56) (L 53)) (N (L 63) (L 58))) (N (N (L 63) (L 60)) (N (L 59) (L 62)))) (N (N (N (L 63) (L 63)) (N (L 64) (L 62))) (N (N (L 62) (L 72)) (N (L 60) (L 66)))))))) (N (N (N (N (N (N (N (L 64) (L 68)) (N (L 68) (L 72))) (N (N (L 62) (L 68)) (N (L 72) (L 74)))) (N (N (N (L 64) (L 76)) (N (L 72) (L 74))) (N (N (L 68) (L 78)) (N (L 72) (L 68))))) (N (N (N (N (L 72) (L 81)) (N (L 72) (L 76))) (N (N (L 72) (L 81)) (N (L 81) (L 76)))) (N (N (N (L 72) (L 82)) (N (L 79) (L 76))) (N (N (L 83) (L 81)) (N (L 81) (L 86)))))) (N (N (N (N (N (L 80) (L 81)) (N (L 84) (L 83))) (N (N (L 83) (L 86)) (N (L 87) (L 83)))) (N (N (N (L 86) (L 89)) (N (L 82) (L 89))) (N (N (L 94) (L 81)) (N (L 90) (L 94))))) (N (N (N (N (L 87) (L 94)) (N (L 87) (L 95))) (N (N (L 93) (L 88)) (N (L 95) (L 94)))) (N (N (N (L 95) (L 95)) (N (L 92) (L 100))) (N (N (L 94) (L 96)) (N (L 99) (L 100))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 100) (L 98))) (N (N (L 102) (L 100)) (N (L 102) (L 98)))) (N (N (N (L 106) (L 104)) (N (L 102) (L 103))) (N (N (L 107) (L 106)) (N (L 102) (L 105))))) (N (N (N (N (L 112) (L 102)) (N (L 105) (L 117))) (N (N (L 107) (L 108)) (N (L 115) (L 109)))) (N (N (N (L 110) (L 110)) (N (L 106) (L 118))) (N (N (L 114) (L 111)) (N (L 112) (L 117)))))) (N (N (N (N (N (L 115) (L 109)) (N (L 119) (L 117))) (N (N (L 118) (L 117)) (N (L 117) (L 120)))) (N (N (N (L 118) (L 119)) (N (L 120) (L 120))) (N (N (L 120) (L 120)) (N (L 128) (L 120))))) (N (N (N (N (L 119) (L 128)) (N (L 122) (L 124))) (N (N (L 125) (L 125)) (N (L 128) (L 125)))) (N (N (N (L 123) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 136)) (N (L 128) (L 125))))))))) (N (N (N (N (N (N (N (N (L 131) (L 134)) (N (L 128) (L 131))) (N (N (L 142) (L 127)) (N (L 131) (L 140)))) (N (N (N (L 130) (L 134)) (N (L 140) (L 130))) (N (N (L 136) (L 136)) (N (L 136) (L 140))))) (N (N (N (N (L 140) (L 132)) (N (L 140) (L 142))) (N (N (L 138) (L 140)) (N (L 144) (L 140)))) (N (N (N (L 142) (L 142)) (N (L 144) (L 142))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 160) (L 145)) (N (L 139) (L 148))) (N (N (L 158) (L 143)) (N (L 150) (L 150)))) (N (N (N (L 142) (L 157)) (N (L 152) (L 150))) (N (N (L 154) (L 158)) (N (L 155) (L 148))))) (N (N (N (N (L 153) (L 156)) (N (L 157) (L 159))) (N (N (L 153) (L 159)) (N (L 159) (L 154)))) (N (N (N (L 160) (L 158)) (N (L 160) (L 158))) (N (N (L 162) (L 159)) (N (L 160) (L 161))))))) (N (N (N (N (N (N (L 161) (L 162)) (N (L 164) (L 163))) (N (N (L 164) (L 167)) (N (L 164) (L 164)))) (N (N (N (L 166) (L 169)) (N (L 166) (L 170))) (N (N (L 168) (L 169)) (N (L 170) (L 170))))) (N (N (N (N (L 168) (L 172)) (N (L 170) (L 172))) (N (N (L 173) (L 174)) (N (L 174) (L 174)))) (N (N (N (L 172) (L 178)) (N (L 177) (L 173))) (N (N (L 179) (L 176)) (N (L 179) (L 178)))))) (N (N (N (N (N (L 179) (L 180)) (N (L 180) (L 180))) (N (N (L 180) (L 184)) (N (L 181) (L 181)))) (N (N (N (L 184) (L 184)) (N (L 182) (L 184))) (N (N (L 188) (L 184)) (N (L 187) (L 185))))) (N (N (N (N (L 185) (L 186)) (N (L 189) (L 192))) (N (N (L 185) (L 188)) (N (L 192) (L 187)))) (N (N (N (L 189) (L 192)) (N (L 192) (L 188))) (N (N (L 200) (L 188)) (N (L 194) (L 198)))))))) (N (N (N (N (N (N (N (L 192) (L 190)) z2) z4) z8) z16) z32) z64))

def initC  (n : ℕ) : ℕ := initCTree.get 256 n
def initT1 (n : ℕ) : ℕ := initT1Tree.get 256 n
def initT2 (n : ℕ) : ℕ := initT2Tree.get 256 n
def initT3 (n : ℕ) : ℕ := initT3Tree.get 256 n
def initT4 (n : ℕ) : ℕ := initT4Tree.get 256 n

def C4InfLTree : BTree := N (N (L 2) (L 3)) z2
def C4InfRTree : BTree := N (N (L 5) (L 6)) (N (L 6) (L 0))
def specC4 : MidpointSpec where
  r := 2
  D := 0
  ym1 := 2
  y0 := 2
  lenL := 2
  midShift := 3
  lenR := 3
  finLeaf := fun _ _ => 0
  infLeft := fun j => C4InfLTree.get 2 j
  infRight := fun i => C4InfRTree.get 2 i

def T1InfLTree : BTree := N (N (N (L 5) (L 5)) (N (L 6) (L 7))) (N (N (L 7) (L 0)) z2)
def T1InfRTree : BTree := N (N (N (L 10) (L 10)) (N (L 10) (L 12))) (N (N (L 11) (L 12)) (N (L 13) (L 0)))
def specT1 : MidpointSpec where
  r := 3
  D := 0
  ym1 := 4
  y0 := 5
  lenL := 5
  midShift := 4
  lenR := 7
  finLeaf := fun _ _ => 0
  infLeft := fun j => T1InfLTree.get 4 j
  infRight := fun i => T1InfRTree.get 4 i

def T2InfLTree : BTree := N (N (N (N (L 10) (L 9)) (N (L 10) (L 11))) (N (N (L 11) (L 12)) (N (L 13) (L 13)))) (N (N (N (L 14) (L 14)) (N (L 14) (L 16))) (N (N (L 15) (L 0)) z2))
def T2InfRTree : BTree := N (N (N (N (L 20) (L 18)) (N (L 18) (L 20))) (N (N (L 20) (L 20)) (N (L 20) (L 24)))) (N (N (N (L 21) (L 21)) (N (L 24) (L 25))) (N (N (L 23) (L 24)) (N (L 26) (L 0))))
def specT2 : MidpointSpec where
  r := 4
  D := 0
  ym1 := 8
  y0 := 10
  lenL := 13
  midShift := 4
  lenR := 15
  finLeaf := fun _ _ => 0
  infLeft := fun j => T2InfLTree.get 8 j
  infRight := fun i => T2InfRTree.get 8 i

def T3_32Fin0Tree : BTree := N (N (N (N (N (N (N (L 16) (L 17)) (N (L 19) (L 20))) (N (N (L 19) (L 19)) (N (L 22) (L 20)))) (N (N (N (L 21) (L 23)) (N (L 23) (L 22))) (N (N (L 25) (L 24)) (N (L 25) (L 26))))) (N (N (N (N (L 26) (L 26)) (N (L 28) (L 27))) (N (N (L 28) (L 28)) (N (L 28) (L 32)))) (N (N (N (L 29) (L 29)) (N (L 32) (L 32))) (N (N (L 30) (L 32)) (N (L 32) (L 32)))))) (N (N (N (N (N (L 32) (L 40)) (N (L 32) (L 34))) (N (N (L 38) (L 34)) (N (L 36) (L 38)))) (N (N (N (L 38) (L 36)) (N (L 40) (L 38))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 48) (L 41)) (N (L 39) (L 46))) (N (N (L 43) (L 41)) (N (L 47) (L 48)))) (N (N (N (L 45) (L 46)) (N (L 48) (L 47))) (N (N (L 48) (L 47)) (N (L 50) (L 48))))))) z64
def T3_32Fin1Tree : BTree := N (N (N (N (N (N (N (L 16) (L 17)) (N (L 19) (L 20))) (N (N (L 19) (L 19)) (N (L 22) (L 20)))) (N (N (N (L 21) (L 23)) (N (L 23) (L 22))) (N (N (L 25) (L 24)) (N (L 25) (L 26))))) (N (N (N (N (L 26) (L 26)) (N (L 28) (L 27))) (N (N (L 28) (L 28)) (N (L 28) (L 32)))) (N (N (N (L 29) (L 29)) (N (L 32) (L 32))) (N (N (L 30) (L 32)) (N (L 32) (L 32)))))) (N (N (N (N (N (L 32) (L 32)) (N (L 40) (L 34))) (N (N (L 35) (L 38)) (N (L 34) (L 36)))) (N (N (N (L 38) (L 38)) (N (L 36) (L 40))) (N (N (L 38) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 40) (L 48)) (N (L 41) (L 39))) (N (N (L 46) (L 43)) (N (L 41) (L 47)))) (N (N (N (L 48) (L 45)) (N (L 46) (L 48))) (N (N (L 47) (L 48)) (N (L 47) (L 50))))))) (N (N (N (N (N (N (L 48) (L 0)) z2) z4) z8) z16) z32)
def T3_32Fin2Tree : BTree := N (N (N (N (N (N (N (L 16) (L 17)) (N (L 19) (L 20))) (N (N (L 19) (L 19)) (N (L 22) (L 20)))) (N (N (N (L 21) (L 23)) (N (L 23) (L 22))) (N (N (L 25) (L 24)) (N (L 25) (L 26))))) (N (N (N (N (L 26) (L 26)) (N (L 28) (L 27))) (N (N (L 28) (L 28)) (N (L 28) (L 32)))) (N (N (N (L 29) (L 29)) (N (L 32) (L 32))) (N (N (L 30) (L 32)) (N (L 32) (L 32)))))) (N (N (N (N (N (L 32) (L 32)) (N (L 32) (L 40))) (N (N (L 33) (L 34)) (N (L 36) (L 38)))) (N (N (N (L 34) (L 40)) (N (L 36) (L 40))) (N (N (L 38) (L 38)) (N (L 40) (L 40))))) (N (N (N (N (L 40) (L 40)) (N (L 48) (L 41))) (N (N (L 39) (L 46)) (N (L 43) (L 41)))) (N (N (N (L 47) (L 48)) (N (L 45) (L 46))) (N (N (L 48) (L 47)) (N (L 48) (L 47))))))) (N (N (N (N (N (N (L 50) (L 48)) z2) z4) z8) z16) z32)
def T3_32FinLeaf (vk j : ℕ) : ℕ :=
  match vk with
  | 0 => T3_32Fin0Tree.get 64 j
  | 1 => T3_32Fin1Tree.get 64 j
  | 2 => T3_32Fin2Tree.get 64 j
  | _ => 0
def T3_32InfLTree : BTree := N (N (N (N (N (L 16) (L 17)) (N (L 19) (L 20))) (N (N (L 19) (L 19)) (N (L 22) (L 20)))) (N (N (N (L 21) (L 23)) (N (L 23) (L 22))) (N (N (L 25) (L 24)) (N (L 25) (L 26))))) (N (N (N (N (L 26) (L 26)) (N (L 28) (L 27))) (N (N (L 28) (L 28)) (N (L 28) (L 32)))) (N (N (N (L 29) (L 29)) (N (L 32) (L 32))) (N (N (L 30) (L 0)) z2)))
def T3_32InfRTree : BTree := N (N (N (N (N (L 40) (L 34)) (N (L 36) (L 34))) (N (N (L 38) (L 36)) (N (L 38) (L 38)))) (N (N (N (L 36) (L 40)) (N (L 38) (L 40))) (N (N (L 40) (L 40)) (N (L 40) (L 48))))) (N (N (N (N (L 41) (L 39)) (N (L 46) (L 43))) (N (N (L 41) (L 47)) (N (L 48) (L 45)))) (N (N (N (L 46) (L 48)) (N (L 47) (L 48))) (N (N (L 47) (L 50)) (N (L 48) (L 0)))))
def specT3_32 : MidpointSpec where
  r := 5
  D := 3
  ym1 := 18
  y0 := 16
  lenL := 29
  midShift := 4
  lenR := 31
  finLeaf := T3_32FinLeaf
  infLeft := fun j => T3_32InfLTree.get 16 j
  infRight := fun i => T3_32InfRTree.get 16 i

def T3_64Fin0Tree : BTree := N (N (N (N (N (N (N (N (L 32) (L 40)) (N (L 32) (L 34))) (N (N (L 38) (L 34)) (N (L 36) (L 38)))) (N (N (N (L 38) (L 36)) (N (L 40) (L 38))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 48) (L 41)) (N (L 39) (L 46))) (N (N (L 43) (L 41)) (N (L 47) (L 48)))) (N (N (N (L 45) (L 46)) (N (L 48) (L 47))) (N (N (L 48) (L 47)) (N (L 50) (L 48)))))) (N (N (N (N (N (L 49) (L 51)) (N (L 52) (L 51))) (N (N (L 51) (L 54)) (N (L 52) (L 53)))) (N (N (N (L 55) (L 55)) (N (L 54) (L 57))) (N (N (L 56) (L 57)) (N (L 58) (L 58))))) (N (N (N (N (L 58) (L 60)) (N (L 59) (L 60))) (N (N (L 60) (L 60)) (N (L 64) (L 61)))) (N (N (N (L 61) (L 64)) (N (L 64) (L 62))) (N (N (L 64) (L 64)) (N (L 64) (L 64))))))) (N (N (N (N (N (N (L 64) (L 72)) (N (L 66) (L 67))) (N (N (L 70) (L 66)) (N (L 68) (L 70)))) (N (N (N (L 70) (L 68)) (N (L 72) (L 70))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 80) (L 73)) (N (L 71) (L 78))) (N (N (L 75) (L 73)) (N (L 79) (L 80)))) (N (N (N (L 77) (L 78)) (N (L 80) (L 79))) (N (N (L 80) (L 79)) (N (L 82) (L 80)))))) (N (N (N (N (N (L 81) (L 83)) (N (L 84) (L 83))) (N (N (L 83) (L 86)) (N (L 84) (L 85)))) (N (N (N (L 87) (L 87)) (N (L 86) (L 89))) (N (N (L 88) (L 89)) (N (L 90) (L 90))))) (N (N (N (N (L 90) (L 92)) (N (L 91) (L 92))) (N (N (L 92) (L 92)) (N (L 96) (L 93)))) (N (N (N (L 93) (L 96)) (N (L 96) (L 94))) (N (N (L 96) (L 96)) (N (L 96) (L 96)))))))) z128
def T3_64Fin1Tree : BTree := N (N (N (N (N (N (N (N (L 32) (L 40)) (N (L 32) (L 34))) (N (N (L 38) (L 34)) (N (L 36) (L 38)))) (N (N (N (L 38) (L 36)) (N (L 40) (L 38))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 48) (L 41)) (N (L 39) (L 46))) (N (N (L 43) (L 41)) (N (L 47) (L 48)))) (N (N (N (L 45) (L 46)) (N (L 48) (L 47))) (N (N (L 48) (L 47)) (N (L 50) (L 48)))))) (N (N (N (N (N (L 49) (L 51)) (N (L 52) (L 51))) (N (N (L 51) (L 54)) (N (L 52) (L 53)))) (N (N (N (L 55) (L 55)) (N (L 54) (L 57))) (N (N (L 56) (L 57)) (N (L 58) (L 58))))) (N (N (N (N (L 58) (L 60)) (N (L 59) (L 60))) (N (N (L 60) (L 60)) (N (L 64) (L 61)))) (N (N (N (L 61) (L 64)) (N (L 64) (L 62))) (N (N (L 64) (L 64)) (N (L 64) (L 64))))))) (N (N (N (N (N (N (L 64) (L 64)) (N (L 72) (L 65))) (N (N (L 66) (L 68)) (N (L 70) (L 66)))) (N (N (N (L 72) (L 68)) (N (L 72) (L 70))) (N (N (L 70) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 72) (L 80)) (N (L 73) (L 71))) (N (N (L 78) (L 75)) (N (L 73) (L 79)))) (N (N (N (L 80) (L 77)) (N (L 78) (L 80))) (N (N (L 79) (L 80)) (N (L 79) (L 82)))))) (N (N (N (N (N (L 80) (L 81)) (N (L 83) (L 84))) (N (N (L 83) (L 83)) (N (L 86) (L 84)))) (N (N (N (L 85) (L 87)) (N (L 87) (L 86))) (N (N (L 89) (L 88)) (N (L 89) (L 90))))) (N (N (N (N (L 90) (L 90)) (N (L 92) (L 91))) (N (N (L 92) (L 92)) (N (L 92) (L 96)))) (N (N (N (L 93) (L 93)) (N (L 96) (L 96))) (N (N (L 94) (L 96)) (N (L 96) (L 96)))))))) (N (N (N (N (N (N (N (L 96) (L 0)) z2) z4) z8) z16) z32) z64)
def T3_64FinLeaf (vk j : ℕ) : ℕ :=
  match vk with
  | 0 => T3_64Fin0Tree.get 128 j
  | 1 => T3_64Fin1Tree.get 128 j
  | _ => 0
def T3_64InfLTree : BTree := N (N (N (N (N (N (L 32) (L 40)) (N (L 32) (L 34))) (N (N (L 38) (L 34)) (N (L 36) (L 38)))) (N (N (N (L 38) (L 36)) (N (L 40) (L 38))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 48) (L 41)) (N (L 39) (L 46))) (N (N (L 43) (L 41)) (N (L 47) (L 48)))) (N (N (N (L 45) (L 46)) (N (L 48) (L 47))) (N (N (L 48) (L 47)) (N (L 50) (L 48)))))) (N (N (N (N (N (L 49) (L 51)) (N (L 52) (L 51))) (N (N (L 51) (L 54)) (N (L 52) (L 53)))) (N (N (N (L 55) (L 55)) (N (L 54) (L 57))) (N (N (L 56) (L 57)) (N (L 58) (L 58))))) (N (N (N (N (L 58) (L 60)) (N (L 59) (L 60))) (N (N (L 60) (L 60)) (N (L 64) (L 61)))) (N (N (N (L 61) (L 64)) (N (L 64) (L 62))) z4)))
def T3_64InfRTree : BTree := N (N (N (N (N (N (L 72) (L 66)) (N (L 68) (L 66))) (N (N (L 70) (L 68)) (N (L 70) (L 70)))) (N (N (N (L 68) (L 72)) (N (L 70) (L 72))) (N (N (L 72) (L 72)) (N (L 72) (L 80))))) (N (N (N (N (L 73) (L 71)) (N (L 78) (L 75))) (N (N (L 73) (L 79)) (N (L 80) (L 77)))) (N (N (N (L 78) (L 80)) (N (L 79) (L 80))) (N (N (L 79) (L 82)) (N (L 80) (L 81)))))) (N (N (N (N (N (L 83) (L 84)) (N (L 83) (L 83))) (N (N (L 86) (L 84)) (N (L 85) (L 87)))) (N (N (N (L 87) (L 86)) (N (L 89) (L 88))) (N (N (L 89) (L 90)) (N (L 90) (L 90))))) (N (N (N (N (L 92) (L 91)) (N (L 92) (L 92))) (N (N (L 92) (L 96)) (N (L 93) (L 93)))) (N (N (N (L 96) (L 96)) (N (L 94) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 0))))))
def specT3_64 : MidpointSpec where
  r := 6
  D := 2
  ym1 := 32
  y0 := 32
  lenL := 60
  midShift := 5
  lenR := 63
  finLeaf := T3_64FinLeaf
  infLeft := fun j => T3_64InfLTree.get 32 j
  infRight := fun i => T3_64InfRTree.get 32 i

def T4Fin0Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 136)) (N (L 128) (L 125)))))))) (N (N (N (N (N (N (N (L 131) (L 134)) (N (L 128) (L 131))) (N (N (L 142) (L 127)) (N (L 131) (L 140)))) (N (N (N (L 130) (L 134)) (N (L 140) (L 130))) (N (N (L 136) (L 136)) (N (L 136) (L 140))))) (N (N (N (N (L 140) (L 132)) (N (L 140) (L 142))) (N (N (L 138) (L 140)) (N (L 144) (L 140)))) (N (N (N (L 142) (L 142)) (N (L 144) (L 142))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 160) (L 145)) (N (L 139) (L 148))) (N (N (L 158) (L 143)) (N (L 150) (L 150)))) (N (N (N (L 142) (L 157)) (N (L 152) (L 150))) (N (N (L 154) (L 158)) (N (L 155) (L 148))))) (N (N (N (N (L 153) (L 156)) (N (L 157) (L 159))) (N (N (L 153) (L 159)) (N (L 159) (L 154)))) (N (N (N (L 160) (L 158)) (N (L 160) (L 158))) (N (N (L 162) (L 159)) (N (L 160) (L 161))))))) (N (N (N (N (N (N (L 161) (L 162)) (N (L 164) (L 163))) (N (N (L 164) (L 167)) (N (L 164) (L 164)))) (N (N (N (L 166) (L 169)) (N (L 166) (L 170))) (N (N (L 168) (L 169)) (N (L 170) (L 170))))) (N (N (N (N (L 168) (L 172)) (N (L 170) (L 172))) (N (N (L 173) (L 174)) (N (L 174) (L 174)))) (N (N (N (L 172) (L 178)) (N (L 177) (L 173))) (N (N (L 179) (L 176)) (N (L 179) (L 178)))))) (N (N (N (N (N (L 179) (L 180)) (N (L 180) (L 180))) (N (N (L 180) (L 184)) (N (L 181) (L 181)))) (N (N (N (L 184) (L 184)) (N (L 182) (L 184))) (N (N (L 188) (L 184)) (N (L 187) (L 185))))) (N (N (N (N (L 185) (L 186)) (N (L 189) (L 192))) (N (N (L 185) (L 188)) (N (L 192) (L 187)))) (N (N (N (L 189) (L 192)) (N (L 192) (L 188))) (N (N (L 200) (L 188)) (N (L 194) (L 198))))))))) z256
def T4Fin1Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 144) (L 125))) (N (N (L 126) (L 138)) (N (L 136) (L 128)))) (N (N (N (L 136) (L 132)) (N (L 142) (L 130))) (N (N (L 136) (L 138)) (N (L 136) (L 134))))) (N (N (N (N (L 144) (L 134)) (N (L 142) (L 140))) (N (N (L 142) (L 134)) (N (L 144) (L 146)))) (N (N (N (L 142) (L 136)) (N (L 143) (L 141))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 144) (L 160)) (N (L 145) (L 138))) (N (N (L 149) (L 152)) (N (L 152) (L 144)))) (N (N (N (L 152) (L 157)) (N (L 145) (L 150))) (N (N (L 153) (L 157)) (N (L 155) (L 151))))) (N (N (N (N (L 152) (L 155)) (N (L 157) (L 153))) (N (N (L 159) (L 152)) (N (L 158) (L 159)))) (N (N (N (L 155) (L 157)) (N (L 162) (L 156))) (N (N (L 158) (L 163)) (N (L 160) (L 161))))))) (N (N (N (N (N (N (L 162) (L 162)) (N (L 160) (L 165))) (N (N (L 165) (L 160)) (N (L 167) (L 164)))) (N (N (N (L 164) (L 166)) (N (L 169) (L 166))) (N (N (L 170) (L 168)) (N (L 169) (L 170))))) (N (N (N (N (L 170) (L 168)) (N (L 172) (L 170))) (N (N (L 172) (L 173)) (N (L 174) (L 174)))) (N (N (N (L 174) (L 172)) (N (L 178) (L 177))) (N (N (L 173) (L 179)) (N (L 176) (L 179)))))) (N (N (N (N (N (L 178) (L 179)) (N (L 180) (L 180))) (N (N (L 180) (L 180)) (N (L 184) (L 181)))) (N (N (N (L 181) (L 184)) (N (L 184) (L 182))) (N (N (L 184) (L 188)) (N (L 184) (L 187))))) (N (N (N (N (L 185) (L 185)) (N (L 186) (L 189))) (N (N (L 192) (L 185)) (N (L 188) (L 192)))) (N (N (N (L 187) (L 189)) (N (L 192) (L 192))) (N (N (L 188) (L 200)) (N (L 188) (L 194))))))))) (N (N (N (N (N (N (N (N (L 198) (L 0)) z2) z4) z8) z16) z32) z64) z128)
def T4Fin2Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 144))) (N (N (L 126) (L 130)) (N (L 134) (L 132)))) (N (N (N (L 130) (L 138)) (N (L 132) (L 134))) (N (N (L 134) (L 140)) (N (L 132) (L 140))))) (N (N (N (N (L 138) (L 138)) (N (L 136) (L 138))) (N (N (L 142) (L 138)) (N (L 140) (L 138)))) (N (N (N (L 144) (L 142)) (N (L 142) (L 140))) (N (N (L 144) (L 142)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 144) (L 144)) (N (L 160) (L 145))) (N (N (L 139) (L 148)) (N (L 158) (L 143)))) (N (N (N (L 150) (L 150)) (N (L 142) (L 157))) (N (N (L 152) (L 150)) (N (L 154) (L 158))))) (N (N (N (N (L 155) (L 148)) (N (L 153) (L 156))) (N (N (L 157) (L 159)) (N (L 153) (L 159)))) (N (N (N (L 159) (L 154)) (N (L 160) (L 158))) (N (N (L 160) (L 158)) (N (L 162) (L 159))))))) (N (N (N (N (N (N (L 160) (L 161)) (N (L 161) (L 162))) (N (N (L 164) (L 163)) (N (L 164) (L 167)))) (N (N (N (L 164) (L 164)) (N (L 166) (L 169))) (N (N (L 166) (L 170)) (N (L 168) (L 169))))) (N (N (N (N (L 170) (L 170)) (N (L 168) (L 172))) (N (N (L 170) (L 172)) (N (L 173) (L 174)))) (N (N (N (L 174) (L 174)) (N (L 172) (L 178))) (N (N (L 177) (L 173)) (N (L 179) (L 176)))))) (N (N (N (N (N (L 179) (L 178)) (N (L 179) (L 180))) (N (N (L 180) (L 180)) (N (L 180) (L 184)))) (N (N (N (L 181) (L 181)) (N (L 184) (L 184))) (N (N (L 182) (L 184)) (N (L 188) (L 184))))) (N (N (N (N (L 187) (L 185)) (N (L 185) (L 186))) (N (N (L 189) (L 192)) (N (L 185) (L 188)))) (N (N (N (L 192) (L 187)) (N (L 189) (L 192))) (N (N (L 192) (L 188)) (N (L 200) (L 188))))))))) (N (N (N (N (N (N (N (N (L 194) (L 198)) z2) z4) z8) z16) z32) z64) z128)
def T4Fin3Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 128))) (N (N (L 144) (L 126)) (N (L 134) (L 132)))) (N (N (N (L 136) (L 130)) (N (L 134) (L 134))) (N (N (L 136) (L 132)) (N (L 138) (L 136))))) (N (N (N (N (L 138) (L 134)) (N (L 138) (L 140))) (N (N (L 140) (L 136)) (N (L 140) (L 142)))) (N (N (N (L 138) (L 142)) (N (L 140) (L 144))) (N (N (L 140) (L 144)) (N (L 142) (L 144)))))) (N (N (N (N (N (L 144) (L 144)) (N (L 144) (L 160))) (N (N (L 145) (L 139)) (N (L 148) (L 158)))) (N (N (N (L 143) (L 150)) (N (L 150) (L 142))) (N (N (L 157) (L 152)) (N (L 150) (L 154))))) (N (N (N (N (L 158) (L 155)) (N (L 148) (L 153))) (N (N (L 156) (L 157)) (N (L 159) (L 153)))) (N (N (N (L 159) (L 159)) (N (L 154) (L 160))) (N (N (L 158) (L 160)) (N (L 158) (L 162))))))) (N (N (N (N (N (N (L 159) (L 160)) (N (L 161) (L 161))) (N (N (L 162) (L 164)) (N (L 163) (L 164)))) (N (N (N (L 167) (L 164)) (N (L 164) (L 166))) (N (N (L 169) (L 166)) (N (L 170) (L 168))))) (N (N (N (N (L 169) (L 170)) (N (L 170) (L 168))) (N (N (L 172) (L 170)) (N (L 172) (L 173)))) (N (N (N (L 174) (L 174)) (N (L 174) (L 172))) (N (N (L 178) (L 177)) (N (L 173) (L 179)))))) (N (N (N (N (N (L 176) (L 179)) (N (L 178) (L 179))) (N (N (L 180) (L 180)) (N (L 180) (L 180)))) (N (N (N (L 184) (L 181)) (N (L 181) (L 184))) (N (N (L 184) (L 182)) (N (L 184) (L 188))))) (N (N (N (N (L 184) (L 187)) (N (L 185) (L 185))) (N (N (L 186) (L 189)) (N (L 192) (L 185)))) (N (N (N (L 188) (L 192)) (N (L 187) (L 189))) (N (N (L 192) (L 192)) (N (L 188) (L 200))))))))) (N (N (N (N (N (N (N (N (L 188) (L 194)) (N (L 198) (L 0))) z4) z8) z16) z32) z64) z128)
def T4Fin4Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 144)) (N (L 130) (L 133)))) (N (N (N (L 130) (L 132)) (N (L 132) (L 136))) (N (N (L 130) (L 142)) (N (L 134) (L 134))))) (N (N (N (N (L 136) (L 140)) (N (L 134) (L 136))) (N (N (L 142) (L 136)) (N (L 138) (L 138)))) (N (N (N (L 144) (L 140)) (N (L 140) (L 140))) (N (N (L 144) (L 140)) (N (L 144) (L 142)))))) (N (N (N (N (N (L 144) (L 144)) (N (L 144) (L 144))) (N (N (L 160) (L 145)) (N (L 139) (L 148)))) (N (N (N (L 158) (L 143)) (N (L 150) (L 150))) (N (N (L 142) (L 157)) (N (L 152) (L 150))))) (N (N (N (N (L 154) (L 158)) (N (L 155) (L 148))) (N (N (L 153) (L 156)) (N (L 157) (L 159)))) (N (N (N (L 153) (L 159)) (N (L 159) (L 154))) (N (N (L 160) (L 158)) (N (L 160) (L 158))))))) (N (N (N (N (N (N (L 162) (L 159)) (N (L 160) (L 161))) (N (N (L 161) (L 162)) (N (L 164) (L 163)))) (N (N (N (L 164) (L 167)) (N (L 164) (L 164))) (N (N (L 166) (L 169)) (N (L 166) (L 170))))) (N (N (N (N (L 168) (L 169)) (N (L 170) (L 170))) (N (N (L 168) (L 172)) (N (L 170) (L 172)))) (N (N (N (L 173) (L 174)) (N (L 174) (L 174))) (N (N (L 172) (L 178)) (N (L 177) (L 173)))))) (N (N (N (N (N (L 179) (L 176)) (N (L 179) (L 178))) (N (N (L 179) (L 180)) (N (L 180) (L 180)))) (N (N (N (L 180) (L 184)) (N (L 181) (L 181))) (N (N (L 184) (L 184)) (N (L 182) (L 184))))) (N (N (N (N (L 188) (L 184)) (N (L 187) (L 185))) (N (N (L 185) (L 186)) (N (L 189) (L 192)))) (N (N (N (L 185) (L 188)) (N (L 192) (L 187))) (N (N (L 189) (L 192)) (N (L 192) (L 188))))))))) (N (N (N (N (N (N (N (N (L 200) (L 188)) (N (L 194) (L 198))) z4) z8) z16) z32) z64) z128)
def T4Fin5Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 144) (L 127)))) (N (N (N (L 127) (L 140)) (N (L 132) (L 130))) (N (N (L 138) (L 132)) (N (L 134) (L 134))))) (N (N (N (N (L 140) (L 132)) (N (L 140) (L 138))) (N (N (L 138) (L 136)) (N (L 138) (L 142)))) (N (N (N (L 138) (L 140)) (N (L 138) (L 144))) (N (N (L 142) (L 142)) (N (L 140) (L 144)))))) (N (N (N (N (N (L 142) (L 144)) (N (L 144) (L 144))) (N (N (L 144) (L 160)) (N (L 145) (L 139)))) (N (N (N (L 148) (L 158)) (N (L 143) (L 150))) (N (N (L 150) (L 142)) (N (L 157) (L 152))))) (N (N (N (N (L 150) (L 154)) (N (L 158) (L 155))) (N (N (L 148) (L 153)) (N (L 156) (L 157)))) (N (N (N (L 159) (L 153)) (N (L 159) (L 159))) (N (N (L 154) (L 160)) (N (L 158) (L 160))))))) (N (N (N (N (N (N (L 158) (L 162)) (N (L 159) (L 160))) (N (N (L 161) (L 161)) (N (L 162) (L 164)))) (N (N (N (L 163) (L 164)) (N (L 167) (L 164))) (N (N (L 164) (L 166)) (N (L 169) (L 166))))) (N (N (N (N (L 170) (L 168)) (N (L 169) (L 170))) (N (N (L 170) (L 168)) (N (L 172) (L 170)))) (N (N (N (L 172) (L 173)) (N (L 174) (L 174))) (N (N (L 174) (L 172)) (N (L 178) (L 177)))))) (N (N (N (N (N (L 173) (L 179)) (N (L 176) (L 179))) (N (N (L 178) (L 179)) (N (L 180) (L 180)))) (N (N (N (L 180) (L 180)) (N (L 184) (L 181))) (N (N (L 181) (L 184)) (N (L 184) (L 182))))) (N (N (N (N (L 184) (L 188)) (N (L 184) (L 187))) (N (N (L 185) (L 185)) (N (L 186) (L 189)))) (N (N (N (L 192) (L 185)) (N (L 188) (L 192))) (N (N (L 187) (L 189)) (N (L 192) (L 192))))))))) (N (N (N (N (N (N (N (N (L 188) (L 200)) (N (L 188) (L 194))) (N (N (L 198) (L 0)) z2)) z8) z16) z32) z64) z128)
def T4Fin6Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 144)))) (N (N (N (L 127) (L 130)) (N (L 136) (L 132))) (N (N (L 130) (L 138)) (N (L 132) (L 134))))) (N (N (N (N (L 134) (L 140)) (N (L 132) (L 140))) (N (N (L 138) (L 138)) (N (L 136) (L 138)))) (N (N (N (L 142) (L 138)) (N (L 140) (L 138))) (N (N (L 144) (L 142)) (N (L 142) (L 140)))))) (N (N (N (N (N (L 144) (L 142)) (N (L 144) (L 144))) (N (N (L 144) (L 144)) (N (L 160) (L 145)))) (N (N (N (L 139) (L 148)) (N (L 158) (L 143))) (N (N (L 150) (L 150)) (N (L 142) (L 157))))) (N (N (N (N (L 152) (L 150)) (N (L 154) (L 158))) (N (N (L 155) (L 148)) (N (L 153) (L 156)))) (N (N (N (L 157) (L 159)) (N (L 153) (L 159))) (N (N (L 159) (L 154)) (N (L 160) (L 158))))))) (N (N (N (N (N (N (L 160) (L 158)) (N (L 162) (L 159))) (N (N (L 160) (L 161)) (N (L 161) (L 162)))) (N (N (N (L 164) (L 163)) (N (L 164) (L 167))) (N (N (L 164) (L 164)) (N (L 166) (L 169))))) (N (N (N (N (L 166) (L 170)) (N (L 168) (L 169))) (N (N (L 170) (L 170)) (N (L 168) (L 172)))) (N (N (N (L 170) (L 172)) (N (L 173) (L 174))) (N (N (L 174) (L 174)) (N (L 172) (L 178)))))) (N (N (N (N (N (L 177) (L 173)) (N (L 179) (L 176))) (N (N (L 179) (L 178)) (N (L 179) (L 180)))) (N (N (N (L 180) (L 180)) (N (L 180) (L 184))) (N (N (L 181) (L 181)) (N (L 184) (L 184))))) (N (N (N (N (L 182) (L 184)) (N (L 188) (L 184))) (N (N (L 187) (L 185)) (N (L 185) (L 186)))) (N (N (N (L 189) (L 192)) (N (L 185) (L 188))) (N (N (L 192) (L 187)) (N (L 189) (L 192))))))))) (N (N (N (N (N (N (N (N (L 192) (L 188)) (N (L 200) (L 188))) (N (N (L 194) (L 198)) z2)) z8) z16) z32) z64) z128)
def T4Fin7Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))) (N (N (N (L 144) (L 130)) (N (L 136) (L 130))) (N (N (L 132) (L 132)) (N (L 136) (L 130))))) (N (N (N (N (L 142) (L 134)) (N (L 134) (L 136))) (N (N (L 140) (L 134)) (N (L 136) (L 142)))) (N (N (N (L 136) (L 138)) (N (L 138) (L 144))) (N (N (L 140) (L 140)) (N (L 140) (L 144)))))) (N (N (N (N (N (L 140) (L 144)) (N (L 142) (L 144))) (N (N (L 144) (L 144)) (N (L 144) (L 160)))) (N (N (N (L 145) (L 139)) (N (L 148) (L 158))) (N (N (L 143) (L 150)) (N (L 150) (L 142))))) (N (N (N (N (L 157) (L 152)) (N (L 150) (L 154))) (N (N (L 158) (L 155)) (N (L 148) (L 153)))) (N (N (N (L 156) (L 157)) (N (L 159) (L 153))) (N (N (L 159) (L 159)) (N (L 154) (L 160))))))) (N (N (N (N (N (N (L 158) (L 160)) (N (L 158) (L 162))) (N (N (L 159) (L 160)) (N (L 161) (L 161)))) (N (N (N (L 162) (L 164)) (N (L 163) (L 164))) (N (N (L 167) (L 164)) (N (L 164) (L 166))))) (N (N (N (N (L 169) (L 166)) (N (L 170) (L 168))) (N (N (L 169) (L 170)) (N (L 170) (L 168)))) (N (N (N (L 172) (L 170)) (N (L 172) (L 173))) (N (N (L 174) (L 174)) (N (L 174) (L 172)))))) (N (N (N (N (N (L 178) (L 177)) (N (L 173) (L 179))) (N (N (L 176) (L 179)) (N (L 178) (L 179)))) (N (N (N (L 180) (L 180)) (N (L 180) (L 180))) (N (N (L 184) (L 181)) (N (L 181) (L 184))))) (N (N (N (N (L 184) (L 182)) (N (L 184) (L 188))) (N (N (L 184) (L 187)) (N (L 185) (L 185)))) (N (N (N (L 186) (L 189)) (N (L 192) (L 185))) (N (N (L 188) (L 192)) (N (L 187) (L 189))))))))) (N (N (N (N (N (N (N (N (L 192) (L 192)) (N (L 188) (L 200))) (N (N (L 188) (L 194)) (N (L 198) (L 0)))) z8) z16) z32) z64) z128)
def T4Fin8Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))) (N (N (N (L 128) (L 144)) (N (L 130) (L 134))) (N (N (L 130) (L 132)) (N (L 132) (L 136))))) (N (N (N (N (L 130) (L 142)) (N (L 134) (L 134))) (N (N (L 136) (L 140)) (N (L 134) (L 136)))) (N (N (N (L 142) (L 136)) (N (L 138) (L 138))) (N (N (L 144) (L 140)) (N (L 140) (L 140)))))) (N (N (N (N (N (L 144) (L 140)) (N (L 144) (L 142))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))) (N (N (N (L 160) (L 145)) (N (L 139) (L 148))) (N (N (L 158) (L 143)) (N (L 150) (L 150))))) (N (N (N (N (L 142) (L 157)) (N (L 152) (L 150))) (N (N (L 154) (L 158)) (N (L 155) (L 148)))) (N (N (N (L 153) (L 156)) (N (L 157) (L 159))) (N (N (L 153) (L 159)) (N (L 159) (L 154))))))) (N (N (N (N (N (N (L 160) (L 158)) (N (L 160) (L 158))) (N (N (L 162) (L 159)) (N (L 160) (L 161)))) (N (N (N (L 161) (L 162)) (N (L 164) (L 163))) (N (N (L 164) (L 167)) (N (L 164) (L 164))))) (N (N (N (N (L 166) (L 169)) (N (L 166) (L 170))) (N (N (L 168) (L 169)) (N (L 170) (L 170)))) (N (N (N (L 168) (L 172)) (N (L 170) (L 172))) (N (N (L 173) (L 174)) (N (L 174) (L 174)))))) (N (N (N (N (N (L 172) (L 178)) (N (L 177) (L 173))) (N (N (L 179) (L 176)) (N (L 179) (L 178)))) (N (N (N (L 179) (L 180)) (N (L 180) (L 180))) (N (N (L 180) (L 184)) (N (L 181) (L 181))))) (N (N (N (N (L 184) (L 184)) (N (L 182) (L 184))) (N (N (L 188) (L 184)) (N (L 187) (L 185)))) (N (N (N (L 185) (L 186)) (N (L 189) (L 192))) (N (N (L 185) (L 188)) (N (L 192) (L 187))))))))) (N (N (N (N (N (N (N (N (L 189) (L 192)) (N (L 192) (L 188))) (N (N (L 200) (L 188)) (N (L 194) (L 198)))) z8) z16) z32) z64) z128)
def T4Fin9Tree : BTree := N (N (N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))))))) (N (N (N (N (N (N (N (L 128) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128)))) (N (N (N (L 128) (L 128)) (N (L 144) (L 128))) (N (N (L 132) (L 130)) (N (L 140) (L 130))))) (N (N (N (N (L 134) (L 134)) (N (L 136) (L 132))) (N (N (L 138) (L 136)) (N (L 138) (L 134)))) (N (N (N (L 138) (L 140)) (N (L 140) (L 136))) (N (N (L 140) (L 142)) (N (L 138) (L 142)))))) (N (N (N (N (N (L 140) (L 144)) (N (L 140) (L 144))) (N (N (L 142) (L 144)) (N (L 144) (L 144)))) (N (N (N (L 144) (L 160)) (N (L 145) (L 139))) (N (N (L 148) (L 158)) (N (L 143) (L 150))))) (N (N (N (N (L 150) (L 142)) (N (L 157) (L 152))) (N (N (L 150) (L 154)) (N (L 158) (L 155)))) (N (N (N (L 148) (L 153)) (N (L 156) (L 157))) (N (N (L 159) (L 153)) (N (L 159) (L 159))))))) (N (N (N (N (N (N (L 154) (L 160)) (N (L 158) (L 160))) (N (N (L 158) (L 162)) (N (L 159) (L 160)))) (N (N (N (L 161) (L 161)) (N (L 162) (L 164))) (N (N (L 163) (L 164)) (N (L 167) (L 164))))) (N (N (N (N (L 164) (L 166)) (N (L 169) (L 166))) (N (N (L 170) (L 168)) (N (L 169) (L 170)))) (N (N (N (L 170) (L 168)) (N (L 172) (L 170))) (N (N (L 172) (L 173)) (N (L 174) (L 174)))))) (N (N (N (N (N (L 174) (L 172)) (N (L 178) (L 177))) (N (N (L 173) (L 179)) (N (L 176) (L 179)))) (N (N (N (L 178) (L 179)) (N (L 180) (L 180))) (N (N (L 180) (L 180)) (N (L 184) (L 181))))) (N (N (N (N (L 181) (L 184)) (N (L 184) (L 182))) (N (N (L 184) (L 188)) (N (L 184) (L 187)))) (N (N (N (L 185) (L 185)) (N (L 186) (L 189))) (N (N (L 192) (L 185)) (N (L 188) (L 192))))))))) (N (N (N (N (N (N (N (N (L 187) (L 189)) (N (L 192) (L 192))) (N (N (L 188) (L 200)) (N (L 188) (L 194)))) (N (N (N (L 198) (L 0)) z2) z4)) z16) z32) z64) z128)
def T4FinLeaf (vk j : ℕ) : ℕ :=
  match vk with
  | 0 => T4Fin0Tree.get 256 j
  | 1 => T4Fin1Tree.get 256 j
  | 2 => T4Fin2Tree.get 256 j
  | 3 => T4Fin3Tree.get 256 j
  | 4 => T4Fin4Tree.get 256 j
  | 5 => T4Fin5Tree.get 256 j
  | 6 => T4Fin6Tree.get 256 j
  | 7 => T4Fin7Tree.get 256 j
  | 8 => T4Fin8Tree.get 256 j
  | 9 => T4Fin9Tree.get 256 j
  | _ => 0
def T4InfLTree : BTree := N (N (N (N (N (N (N (L 70) (L 64)) (N (L 62) (L 68))) (N (N (L 68) (L 80)) (N (L 60) (L 70)))) (N (N (N (L 72) (L 74)) (N (L 64) (L 78))) (N (N (L 72) (L 66)) (N (L 76) (L 74))))) (N (N (N (N (L 74) (L 76)) (N (L 74) (L 74))) (N (N (L 80) (L 72)) (N (L 76) (L 78)))) (N (N (N (L 80) (L 74)) (N (L 88) (L 75))) (N (N (L 79) (L 79)) (N (L 80) (L 88)))))) (N (N (N (N (N (L 86) (L 74)) (N (L 85) (L 86))) (N (N (L 80) (L 81)) (N (L 88) (L 87)))) (N (N (N (L 89) (L 87)) (N (L 87) (L 86))) (N (N (L 88) (L 89)) (N (L 88) (L 95))))) (N (N (N (N (L 86) (L 86)) (N (L 96) (L 93))) (N (N (L 91) (L 93)) (N (L 93) (L 96)))) (N (N (N (L 92) (L 93)) (N (L 97) (L 98))) (N (N (L 95) (L 97)) (N (L 95) (L 99))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 102))) (N (N (L 102) (L 96)) (N (L 101) (L 105)))) (N (N (N (L 99) (L 101)) (N (L 107) (L 101))) (N (N (L 104) (L 109)) (N (L 103) (L 107))))) (N (N (N (N (L 109) (L 103)) (N (L 111) (L 107))) (N (N (L 109) (L 109)) (N (L 110) (L 109)))) (N (N (N (L 111) (L 110)) (N (L 113) (L 111))) (N (N (L 114) (L 115)) (N (L 113) (L 114)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 120)) (N (L 118) (L 120))) (N (N (L 124) (L 120)) (N (L 123) (L 121))))) (N (N (N (N (L 121) (L 122)) (N (L 125) (L 128))) (N (N (L 121) (L 124)) (N (L 128) (L 123)))) (N (N (N (L 125) (L 128)) (N (L 128) (L 124))) z4))))
def T4InfRTree : BTree := N (N (N (N (N (N (N (L 144) (L 130)) (N (L 136) (L 130))) (N (N (L 132) (L 132)) (N (L 136) (L 130)))) (N (N (N (L 142) (L 134)) (N (L 134) (L 136))) (N (N (L 140) (L 134)) (N (L 136) (L 142))))) (N (N (N (N (L 136) (L 138)) (N (L 138) (L 144))) (N (N (L 140) (L 140)) (N (L 140) (L 144)))) (N (N (N (L 140) (L 144)) (N (L 142) (L 144))) (N (N (L 144) (L 144)) (N (L 144) (L 160)))))) (N (N (N (N (N (L 145) (L 139)) (N (L 148) (L 158))) (N (N (L 143) (L 150)) (N (L 150) (L 142)))) (N (N (N (L 157) (L 152)) (N (L 150) (L 154))) (N (N (L 158) (L 155)) (N (L 148) (L 153))))) (N (N (N (N (L 156) (L 157)) (N (L 159) (L 153))) (N (N (L 159) (L 159)) (N (L 154) (L 160)))) (N (N (N (L 158) (L 160)) (N (L 158) (L 162))) (N (N (L 159) (L 160)) (N (L 161) (L 161))))))) (N (N (N (N (N (N (L 162) (L 164)) (N (L 163) (L 164))) (N (N (L 167) (L 164)) (N (L 164) (L 166)))) (N (N (N (L 169) (L 166)) (N (L 170) (L 168))) (N (N (L 169) (L 170)) (N (L 170) (L 168))))) (N (N (N (N (L 172) (L 170)) (N (L 172) (L 173))) (N (N (L 174) (L 174)) (N (L 174) (L 172)))) (N (N (N (L 178) (L 177)) (N (L 173) (L 179))) (N (N (L 176) (L 179)) (N (L 178) (L 179)))))) (N (N (N (N (N (L 180) (L 180)) (N (L 180) (L 180))) (N (N (L 184) (L 181)) (N (L 181) (L 184)))) (N (N (N (L 184) (L 182)) (N (L 184) (L 188))) (N (N (L 184) (L 187)) (N (L 185) (L 185))))) (N (N (N (N (L 186) (L 189)) (N (L 192) (L 185))) (N (N (L 188) (L 192)) (N (L 187) (L 189)))) (N (N (N (L 192) (L 192)) (N (L 188) (L 200))) (N (N (L 188) (L 194)) (N (L 198) (L 0)))))))
def specT4 : MidpointSpec where
  r := 7
  D := 10
  ym1 := 66
  y0 := 70
  lenL := 124
  midShift := 5
  lenR := 127
  finLeaf := T4FinLeaf
  infLeft := fun j => T4InfLTree.get 64 j
  infRight := fun i => T4InfRTree.get 64 i

def C128InfLTree : BTree := N (N (N (N (N (N (N (L 64) (L 65)) (N (L 66) (L 66))) (N (N (L 67) (L 68)) (N (L 68) (L 68)))) (N (N (N (L 69) (L 70)) (N (L 70) (L 71))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 73) (L 74)) (N (L 74) (L 75))) (N (N (L 76) (L 76)) (N (L 76) (L 77)))) (N (N (N (L 78) (L 78)) (N (L 79) (L 80))) (N (N (L 80) (L 80)) (N (L 80) (L 80)))))) (N (N (N (N (N (L 81) (L 82)) (N (L 82) (L 83))) (N (N (L 84) (L 84)) (N (L 84) (L 85)))) (N (N (N (L 86) (L 86)) (N (L 87) (L 88))) (N (N (L 88) (L 88)) (N (L 88) (L 89))))) (N (N (N (N (L 90) (L 90)) (N (L 91) (L 92))) (N (N (L 92) (L 92)) (N (L 93) (L 94)))) (N (N (N (L 94) (L 95)) (N (L 96) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 97) (L 98)) (N (L 98) (L 99))) (N (N (L 100) (L 100)) (N (L 100) (L 101)))) (N (N (N (L 102) (L 102)) (N (L 103) (L 104))) (N (N (L 104) (L 104)) (N (L 104) (L 105))))) (N (N (N (N (L 106) (L 106)) (N (L 107) (L 108))) (N (N (L 108) (L 108)) (N (L 109) (L 110)))) (N (N (N (L 110) (L 111)) (N (L 112) (L 112))) (N (N (L 112) (L 112)) (N (L 112) (L 113)))))) (N (N (N (N (N (L 114) (L 114)) (N (L 115) (L 116))) (N (N (L 116) (L 116)) (N (L 117) (L 118)))) (N (N (N (L 118) (L 119)) (N (L 120) (L 120))) (N (N (L 120) (L 120)) (N (L 121) (L 122))))) (N (N (N (N (L 122) (L 123)) (N (L 124) (L 124))) (N (N (L 124) (L 125)) (N (L 126) (L 126)))) (N (N (N (L 127) (L 0)) z2) z4))))
def C128InfRTree : BTree := N (N (N (N (N (N (N (L 129) (L 130)) (N (L 130) (L 131))) (N (N (L 132) (L 132)) (N (L 132) (L 133)))) (N (N (N (L 134) (L 134)) (N (L 135) (L 136))) (N (N (L 136) (L 136)) (N (L 136) (L 137))))) (N (N (N (N (L 138) (L 138)) (N (L 139) (L 140))) (N (N (L 140) (L 140)) (N (L 141) (L 142)))) (N (N (N (L 142) (L 143)) (N (L 144) (L 144))) (N (N (L 144) (L 144)) (N (L 144) (L 145)))))) (N (N (N (N (N (L 146) (L 146)) (N (L 147) (L 148))) (N (N (L 148) (L 148)) (N (L 149) (L 150)))) (N (N (N (L 150) (L 151)) (N (L 152) (L 152))) (N (N (L 152) (L 152)) (N (L 153) (L 154))))) (N (N (N (N (L 154) (L 155)) (N (L 156) (L 156))) (N (N (L 156) (L 157)) (N (L 158) (L 158)))) (N (N (N (L 159) (L 160)) (N (L 160) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 161))))))) (N (N (N (N (N (N (L 162) (L 162)) (N (L 163) (L 164))) (N (N (L 164) (L 164)) (N (L 165) (L 166)))) (N (N (N (L 166) (L 167)) (N (L 168) (L 168))) (N (N (L 168) (L 168)) (N (L 169) (L 170))))) (N (N (N (N (L 170) (L 171)) (N (L 172) (L 172))) (N (N (L 172) (L 173)) (N (L 174) (L 174)))) (N (N (N (L 175) (L 176)) (N (L 176) (L 176))) (N (N (L 176) (L 176)) (N (L 177) (L 178)))))) (N (N (N (N (N (L 178) (L 179)) (N (L 180) (L 180))) (N (N (L 180) (L 181)) (N (L 182) (L 182)))) (N (N (N (L 183) (L 184)) (N (L 184) (L 184))) (N (N (L 184) (L 185)) (N (L 186) (L 186))))) (N (N (N (N (L 187) (L 188)) (N (L 188) (L 188))) (N (N (L 189) (L 190)) (N (L 190) (L 191)))) (N (N (N (L 192) (L 192)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 0)))))))
def specC128 : MidpointSpec where
  r := 7
  D := 0
  ym1 := 64
  y0 := 64
  lenL := 121
  midShift := 8
  lenR := 127
  finLeaf := fun _ _ => 0
  infLeft := fun j => C128InfLTree.get 64 j
  infRight := fun i => C128InfRTree.get 64 i

-- Zertifizierte Fehlwert- & Zeugen-Bäume für T_4
def missInitT4Tree : BTree := N (N (N (N (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 1) (L 0)) (N (L 1) (L 0))))) (N (N (N (N (L 0) (L 1)) z2) z4) (N (N (N (L 0) (L 1)) z2) (N z2 (N (L 1) (L 0)))))) (N (N (N (N (N (L 1) (L 0)) z2) (N (N (L 0) (L 1)) z2)) (N (N z2 (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0))))) (N (N (N z2 (N (L 1) (L 0))) z4) (N (N (N (L 1) (L 0)) z2) z4)))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 1)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) z2))) (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) z4))) (N (N (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2)) z8) (N (N (N (N (L 1) (L 0)) (N (L 0) (L 1))) z4) (N (N (N (L 1) (L 0)) z2) (N (N (L 0) (L 1)) z2)))))) (N (N (N (N (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0))))))) z64)
def hitInitT4Tree  : BTree := N (N (N (N (N (N (N (N (L 1) (L 3)) (N (L 4) (L 6))) (N (N (L 7) (L 9)) (N (L 0) (L 12)))) (N (N (N (L 16) (L 15)) (N (L 18) (L 20))) (N (N (L 0) (L 25)) (N (L 0) (L 24))))) (N (N (N (N (L 32) (L 0)) (N (L 36) (L 31))) (N (N (L 35) (L 38)) (N (L 41) (L 43)))) (N (N (N (L 52) (L 0)) (N (L 50) (L 53))) (N (N (L 57) (L 56)) (N (L 0) (L 48)))))) (N (N (N (N (N (L 0) (L 61)) (N (L 67) (L 72))) (N (N (L 68) (L 0)) (N (L 65) (L 71)))) (N (N (N (L 73) (L 81)) (N (L 0) (L 76))) (N (N (L 0) (L 82)) (N (L 0) (L 86))))) (N (N (N (N (L 101) (L 100)) (N (L 0) (L 103))) (N (N (L 107) (L 108)) (N (L 110) (L 106)))) (N (N (N (L 0) (L 102)) (N (L 118) (L 99))) (N (N (L 111) (L 119)) (N (L 114) (L 96))))))) (N (N (N (N (N (N (L 0) (L 127)) (N (L 0) (L 129))) (N z2 (N (L 0) (L 125)))) (N (N (N (L 0) (L 135)) (N (L 0) (L 137))) (N (N (L 0) (L 141)) (N (L 154) (L 160))))) (N (N (N (N (L 145) (L 153)) (N (L 156) (L 162))) (N (N (L 0) (L 159)) (N (L 166) (L 181)))) (N (N (N (L 169) (L 174)) (N (L 0) (L 186))) (N (N (L 180) (L 172)) (N (L 179) (L 189)))))) (N (N (N (N (N (L 0) (L 192)) (N (L 190) (L 187))) (N (N (L 0) (L 196)) (N (L 203) (L 201)))) (N (N (N (L 207) (L 200)) (N (L 204) (L 213))) (N (N (L 215) (L 216)) (N (L 221) (L 208))))) (N (N (N (N (L 0) (L 220)) (N (L 214) (L 0))) (N (N (L 211) (L 219)) (N (L 226) (L 231)))) (N (N (N (L 0) (L 242)) (N (L 248) (L 243))) (N (N (L 244) (L 0)) (N (L 261) (L 238)))))))) (N (N (N (N (N (N (N (L 0) (L 264)) (N (L 256) (L 273))) (N (N (L 0) (L 257)) (N (L 0) (L 253)))) (N (N (N (L 0) (L 276)) (N (L 290) (L 263))) (N (N (L 0) (L 260)) (N (L 293) (L 278))))) (N (N (N (N (L 289) (L 0)) (N (L 0) (L 291))) (N (N (L 0) (L 294)) (N (L 0) (L 298)))) (N (N (N (L 304) (L 300)) (N (L 302) (L 305))) (N (N (L 297) (L 292)) (N (L 307) (L 288)))))) (N (N (N (N (N (L 319) (L 316)) (N (L 323) (L 322))) (N (N (L 0) (L 328)) (N (L 325) (L 332)))) (N (N (N (L 329) (L 331)) (N (L 0) (L 337))) (N (N (L 340) (L 341)) (N (L 0) (L 349))))) (N (N (N (N (L 346) (L 345)) (N (L 348) (L 353))) (N (N (L 358) (L 362)) (N (L 0) (L 357)))) (N (N (N (L 367) (L 369)) (N (L 366) (L 364))) (N (N (L 370) (L 385)) (N (L 0) (L 371))))))) z64)
def isMissInitT4 (val : ℕ) : Bool := missInitT4Tree.get 128 (val - 1) == 1
def hitInitT4    (idx : ℕ) : ℕ := hitInitT4Tree.get 128 idx

def missLeafT4_0Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) z2))))) (N (N (N (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_1Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) z4)) (N (N (N z2 (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) z4))) (N (N z8 (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_2Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_3Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_4Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N z2 (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_5Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) z2))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_6Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) z2))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_7Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_8Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_9Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def missLeafT4_10Tree : BTree := N (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 1))) z4) (N (N (N (L 0) (L 1)) z2) (N (N (L 0) (L 1)) z2)))) (N (N (N (N z2 (N (L 0) (L 1))) z4) (N (N (N (L 0) (L 1)) (N (L 0) (L 1))) (N z2 (N (L 0) (L 1))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N (N (L 0) (L 1)) (N (L 1) (L 0))))))) (N (N (N (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 1) (L 0)) z2) (N (N (L 1) (L 0)) z2))) (N (N (N (N (L 0) (L 1)) (N (L 1) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) z8)) (N (N (N z4 (N (N (L 1) (L 0)) z2)) (N (N z2 (N (L 1) (L 0))) (N z2 (N (L 1) (L 0))))) (N (N z4 (N z2 (N (L 1) (L 0)))) (N z4 (N z2 (N (L 1) (L 0)))))))
def isMissT4Leaf (c rem : ℕ) : Bool :=
  match c with
  | 0 => missLeafT4_0Tree.get 64 (rem - 1) == 1
  | 1 => missLeafT4_1Tree.get 64 (rem - 1) == 1
  | 2 => missLeafT4_2Tree.get 64 (rem - 1) == 1
  | 3 => missLeafT4_3Tree.get 64 (rem - 1) == 1
  | 4 => missLeafT4_4Tree.get 64 (rem - 1) == 1
  | 5 => missLeafT4_5Tree.get 64 (rem - 1) == 1
  | 6 => missLeafT4_6Tree.get 64 (rem - 1) == 1
  | 7 => missLeafT4_7Tree.get 64 (rem - 1) == 1
  | 8 => missLeafT4_8Tree.get 64 (rem - 1) == 1
  | 9 => missLeafT4_9Tree.get 64 (rem - 1) == 1
  | _ => missLeafT4_10Tree.get 64 (rem - 1) == 1

def hitFinT4_0Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 133) (L 115))))))) (N (N (N (N (N (N (L 0) (L 136)) (N (L 128) (L 145))) (N (N (L 0) (L 129)) (N (L 0) (L 125)))) (N (N (N (L 0) (L 148)) (N (L 162) (L 135))) (N (N (L 0) (L 132)) (N (L 165) (L 150))))) (N (N (N (N (L 161) (L 0)) (N (L 0) (L 163))) (N (N (L 0) (L 166)) (N (L 0) (L 170)))) (N (N (N (L 176) (L 172)) (N (L 174) (L 177))) (N (N (L 169) (L 164)) (N (L 179) (L 160)))))) (N (N (N (N (N (L 191) (L 188)) (N (L 195) (L 194))) (N (N (L 0) (L 200)) (N (L 197) (L 204)))) (N (N (N (L 201) (L 203)) (N (L 0) (L 209))) (N (N (L 212) (L 213)) (N (L 0) (L 221))))) (N (N (N (N (L 218) (L 217)) (N (L 220) (L 225))) (N (N (L 230) (L 234)) (N (L 0) (L 229)))) (N (N (N (L 239) (L 241)) (N (L 238) (L 0))) (N (N (L 242) (L 0)) z2)))))
def hitFinT4_1Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 132)) (N (L 0) (L 115))))))) (N (N (N (N (N (N (L 0) (L 139)) (N (L 0) (L 137))) (N (N (L 0) (L 143)) (N (L 0) (L 134)))) (N (N (N (L 0) (L 133)) (N (L 0) (L 147))) (N (N (L 155) (L 138)) (N (L 154) (L 130))))) (N (N (N (N (L 162) (L 151)) z2) (N (N (L 164) (L 171)) (N (L 175) (L 165)))) (N (N (N (L 172) (L 0)) (N (L 174) (L 187))) (N (N (L 169) (L 182)) (N (L 180) (L 161)))))) (N (N (N (N (N (L 191) (L 186)) (N (L 189) (L 199))) (N (N (L 195) (L 201)) (N (L 198) (L 205)))) (N (N (N (L 202) (L 204)) (N (L 0) (L 210))) (N (N (L 213) (L 214)) (N (L 0) (L 222))))) (N (N (N (N (L 219) (L 218)) (N (L 221) (L 226))) (N (N (L 231) (L 235)) (N (L 0) (L 230)))) (N (N (N (L 240) (L 242)) (N (L 239) (L 0))) (N (N (L 243) (L 0)) z2)))))
def hitFinT4_2Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 132)) (N (L 0) (L 115))))))) (N (N (N (N (N (N (L 0) (L 133)) (N (L 0) (L 135))) (N (N (L 0) (L 134)) (N (L 0) (L 146)))) (N (N (N (L 0) (L 137)) (N (L 164) (L 141))) (N (N (L 0) (L 148)) (N (L 167) (L 131))))) (N (N (N (N (L 163) (L 0)) (N (L 0) (L 165))) (N (N (L 0) (L 168)) (N (L 0) (L 172)))) (N (N (N (L 178) (L 174)) (N (L 176) (L 179))) (N (N (L 171) (L 166)) (N (L 181) (L 162)))))) (N (N (N (N (N (L 193) (L 190)) (N (L 197) (L 196))) (N (N (L 0) (L 202)) (N (L 199) (L 206)))) (N (N (N (L 203) (L 205)) (N (L 0) (L 211))) (N (N (L 214) (L 215)) (N (L 0) (L 223))))) (N (N (N (N (L 220) (L 219)) (N (L 222) (L 227))) (N (N (L 232) (L 236)) (N (L 0) (L 231)))) (N (N (N (L 241) (L 243)) (N (L 240) (L 0))) (N (N (L 244) (L 0)) z2)))))
def hitFinT4_3Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 133)) (N (L 0) (L 115))))))) (N (N (N (N (N (N (L 0) (L 137)) (N (L 0) (L 135))) (N (N (L 0) (L 134)) (N (L 0) (L 136)))) (N (N (N (L 0) (L 142)) (N (L 165) (L 147))) (N (N (L 0) (L 151)) (N (L 168) (L 132))))) (N (N (N (N (L 164) (L 0)) (N (L 0) (L 166))) (N (N (L 0) (L 169)) (N (L 0) (L 173)))) (N (N (N (L 179) (L 175)) (N (L 177) (L 180))) (N (N (L 172) (L 167)) (N (L 182) (L 163)))))) (N (N (N (N (N (L 194) (L 191)) (N (L 198) (L 197))) (N (N (L 0) (L 203)) (N (L 200) (L 207)))) (N (N (N (L 204) (L 206)) (N (L 0) (L 212))) (N (N (L 215) (L 216)) (N (L 0) (L 224))))) (N (N (N (N (L 221) (L 220)) (N (L 223) (L 228))) (N (N (L 233) (L 237)) (N (L 0) (L 232)))) (N (N (N (L 242) (L 244)) (N (L 241) (L 0))) (N (N (L 245) (L 0)) z2)))))
def hitFinT4_4Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 0) (L 115))))))) (N (N (N (N (N (N (L 0) (L 134)) (N (L 0) (L 137))) (N (N (L 135) (L 142)) (N (L 0) (L 139)))) (N (N (N (L 0) (L 150)) (N (L 166) (L 145))) (N (N (L 0) (L 141)) (N (L 169) (L 133))))) (N (N (N (N (L 165) (L 0)) (N (L 0) (L 167))) (N (N (L 0) (L 170)) (N (L 0) (L 174)))) (N (N (N (L 180) (L 176)) (N (L 178) (L 181))) (N (N (L 173) (L 168)) (N (L 183) (L 164)))))) (N (N (N (N (N (L 195) (L 192)) (N (L 199) (L 198))) (N (N (L 0) (L 204)) (N (L 201) (L 208)))) (N (N (N (L 205) (L 207)) (N (L 0) (L 213))) (N (N (L 216) (L 217)) (N (L 0) (L 225))))) (N (N (N (N (L 222) (L 221)) (N (L 224) (L 229))) (N (N (L 234) (L 238)) (N (L 0) (L 233)))) (N (N (N (L 243) (L 245)) (N (L 242) (L 0))) (N (N (L 246) (L 0)) z2)))))
def hitFinT4_5Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 135) (L 115))))))) (N (N (N (N (N (N (L 0) (L 139)) (N (L 0) (L 138))) (N (N (L 0) (L 142)) (N (L 0) (L 149)))) (N (N (N (L 0) (L 140)) (N (L 167) (L 137))) (N (N (L 0) (L 151)) (N (L 170) (L 134))))) (N (N (N (N (L 166) (L 0)) (N (L 0) (L 168))) (N (N (L 0) (L 171)) (N (L 0) (L 175)))) (N (N (N (L 181) (L 177)) (N (L 179) (L 182))) (N (N (L 174) (L 169)) (N (L 184) (L 165)))))) (N (N (N (N (N (L 196) (L 193)) (N (L 200) (L 199))) (N (N (L 0) (L 205)) (N (L 202) (L 209)))) (N (N (N (L 206) (L 208)) (N (L 0) (L 214))) (N (N (L 217) (L 218)) (N (L 0) (L 226))))) (N (N (N (N (L 223) (L 222)) (N (L 225) (L 230))) (N (N (L 235) (L 239)) (N (L 0) (L 234)))) (N (N (N (L 244) (L 246)) (N (L 243) (L 0))) (N (N (L 247) (L 0)) z2)))))
def hitFinT4_6Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 136) (L 115))))))) (N (N (N (N (N (N (L 0) (L 137)) (N (L 0) (L 139))) (N (N (L 0) (L 143)) (N (L 0) (L 138)))) (N (N (N (L 0) (L 141)) (N (L 168) (L 145))) (N (N (L 0) (L 152)) (N (L 171) (L 135))))) (N (N (N (N (L 167) (L 0)) (N (L 0) (L 169))) (N (N (L 0) (L 172)) (N (L 0) (L 176)))) (N (N (N (L 182) (L 178)) (N (L 180) (L 183))) (N (N (L 175) (L 170)) (N (L 185) (L 166)))))) (N (N (N (N (N (L 197) (L 194)) (N (L 201) (L 200))) (N (N (L 0) (L 206)) (N (L 203) (L 210)))) (N (N (N (L 207) (L 209)) (N (L 0) (L 215))) (N (N (L 218) (L 219)) (N (L 0) (L 227))))) (N (N (N (N (L 224) (L 223)) (N (L 226) (L 231))) (N (N (L 236) (L 240)) (N (L 0) (L 235)))) (N (N (N (L 245) (L 247)) (N (L 244) (L 0))) (N (N (L 248) (L 0)) z2)))))
def hitFinT4_7Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 0) (L 115))))))) (N (N (N (N (N (N (L 0) (L 137)) (N (L 0) (L 140))) (N (N (L 0) (L 145)) (N (L 0) (L 138)))) (N (N (N (L 0) (L 153)) (N (L 169) (L 148))) (N (N (L 0) (L 144)) (N (L 172) (L 136))))) (N (N (N (N (L 168) (L 0)) (N (L 0) (L 170))) (N (N (L 0) (L 173)) (N (L 0) (L 177)))) (N (N (N (L 183) (L 179)) (N (L 181) (L 184))) (N (N (L 176) (L 171)) (N (L 186) (L 167)))))) (N (N (N (N (N (L 198) (L 195)) (N (L 202) (L 201))) (N (N (L 0) (L 207)) (N (L 204) (L 211)))) (N (N (N (L 208) (L 210)) (N (L 0) (L 216))) (N (N (L 219) (L 220)) (N (L 0) (L 228))))) (N (N (N (N (L 225) (L 224)) (N (L 227) (L 232))) (N (N (L 237) (L 241)) (N (L 0) (L 236)))) (N (N (N (L 246) (L 248)) (N (L 245) (L 0))) (N (N (L 249) (L 0)) z2)))))
def hitFinT4_8Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 0) (L 115))))))) (N (N (N (N (N (N (L 0) (L 138)) (N (L 0) (L 141))) (N (N (L 0) (L 139)) (N (L 0) (L 143)))) (N (N (N (L 0) (L 154)) (N (L 170) (L 149))) (N (N (L 0) (L 145)) (N (L 173) (L 137))))) (N (N (N (N (L 169) (L 0)) (N (L 0) (L 171))) (N (N (L 0) (L 174)) (N (L 0) (L 178)))) (N (N (N (L 184) (L 180)) (N (L 182) (L 185))) (N (N (L 177) (L 172)) (N (L 187) (L 168)))))) (N (N (N (N (N (L 199) (L 196)) (N (L 203) (L 202))) (N (N (L 0) (L 208)) (N (L 205) (L 212)))) (N (N (N (L 209) (L 211)) (N (L 0) (L 217))) (N (N (L 220) (L 221)) (N (L 0) (L 229))))) (N (N (N (N (L 226) (L 225)) (N (L 228) (L 233))) (N (N (L 238) (L 242)) (N (L 0) (L 237)))) (N (N (N (L 247) (L 249)) (N (L 246) (L 0))) (N (N (L 250) (L 0)) z2)))))
def hitFinT4_9Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 0) (L 115))))))) (N (N (N (N (N (N (L 0) (L 141)) (N (L 0) (L 140))) (N (N (L 0) (L 144)) (N (L 0) (L 146)))) (N (N (N (L 0) (L 148)) (N (L 171) (L 142))) (N (N (L 0) (L 157)) (N (L 174) (L 138))))) (N (N (N (N (L 170) (L 0)) (N (L 0) (L 172))) (N (N (L 0) (L 175)) (N (L 0) (L 179)))) (N (N (N (L 185) (L 181)) (N (L 183) (L 186))) (N (N (L 178) (L 173)) (N (L 188) (L 169)))))) (N (N (N (N (N (L 200) (L 197)) (N (L 204) (L 203))) (N (N (L 0) (L 209)) (N (L 206) (L 213)))) (N (N (N (L 210) (L 212)) (N (L 0) (L 218))) (N (N (L 221) (L 222)) (N (L 0) (L 230))))) (N (N (N (N (L 227) (L 226)) (N (L 229) (L 234))) (N (N (L 239) (L 243)) (N (L 0) (L 238)))) (N (N (N (L 248) (L 250)) (N (L 247) (L 0))) (N (N (L 251) (L 0)) z2)))))
def hitFinT4 (vk idx : ℕ) : ℕ :=
  match vk with
  | 0 => hitFinT4_0Tree.get 64 idx
  | 1 => hitFinT4_1Tree.get 64 idx
  | 2 => hitFinT4_2Tree.get 64 idx
  | 3 => hitFinT4_3Tree.get 64 idx
  | 4 => hitFinT4_4Tree.get 64 idx
  | 5 => hitFinT4_5Tree.get 64 idx
  | 6 => hitFinT4_6Tree.get 64 idx
  | 7 => hitFinT4_7Tree.get 64 idx
  | 8 => hitFinT4_8Tree.get 64 idx
  | 9 => hitFinT4_9Tree.get 64 idx
  | _ => 0

def hitInfT4Tree : BTree := N (N (N (N (N (N z2 (N (L 0) (L 3))) z4) (N (N (N (L 0) (L 9)) (N (L 27) (L 14))) (N (N (L 0) (L 11)) (N (L 28) (L 5))))) (N (N (N (N (L 37) (L 0)) z2) (N (N (L 34) (L 32)) (N (L 39) (L 26)))) (N (N (N (L 40) (L 0)) (N (L 52) (L 56))) (N (N (L 51) (L 0)) (N (L 47) (L 50)))))) (N (N (N (N (N (L 58) (L 59)) (N (L 63) (L 0))) (N (N (L 70) (L 67)) (N (L 78) (L 76)))) (N (N (N (L 71) (L 0)) (N (L 74) (L 0))) (N (N (L 77) (L 86)) (N (L 82) (L 0))))) (N (N (N (N (L 90) (L 92)) (N (L 93) (L 96))) (N (N (L 102) (L 106)) (N (L 0) (L 101)))) (N (N (N (L 111) (L 113)) (N (L 110) (L 108))) (N (N (L 114) (L 0)) (N (L 0) (L 124))))))) (N (N (N (N (N (N (L 0) (L 129)) (N (L 0) (L 132))) (N (N (L 0) (L 137)) (N (L 0) (L 130)))) (N (N (N (L 0) (L 145)) (N (L 161) (L 140))) (N (N (L 0) (L 136)) (N (L 164) (L 128))))) (N (N (N (N (L 160) (L 0)) (N (L 0) (L 162))) (N (N (L 0) (L 165)) (N (L 0) (L 169)))) (N (N (N (L 175) (L 171)) (N (L 173) (L 176))) (N (N (L 168) (L 163)) (N (L 178) (L 159)))))) (N (N (N (N (N (L 190) (L 187)) (N (L 194) (L 193))) (N (N (L 0) (L 199)) (N (L 196) (L 203)))) (N (N (N (L 200) (L 202)) (N (L 0) (L 208))) (N (N (L 211) (L 212)) (N (L 0) (L 220))))) (N (N (N (N (L 217) (L 216)) (N (L 219) (L 224))) (N (N (L 229) (L 233)) (N (L 0) (L 228)))) (N (N (N (L 238) (L 240)) (N (L 237) (L 0))) (N (N (L 241) (L 0)) z2)))))
def hitInfT4 (idx : ℕ) : ℕ := hitInfT4Tree.get 64 idx

def missCountT4 : ℕ → ℕ
  | 0 => 31
  | 1 => 30
  | 2 => 32
  | 3 => 32
  | 4 => 32
  | 5 => 32
  | 6 => 32
  | 7 => 33
  | 8 => 33
  | 9 => 33
  | _ => 33

def descCountT4 : ℕ → ℕ
  | 0 => 85
  | 1 => 87
  | 2 => 87
  | 3 => 86
  | 4 => 84
  | 5 => 87
  | 6 => 87
  | 7 => 84
  | 8 => 84
  | 9 => 86
  | _ => 84

-- ============================================================================
-- TEIL 2B: ATOMARE KERNEL-CHECKER & SCHLANKE `by decide`-ZERTIFIKATE
-- ============================================================================

def isLeftSpillVal (p : ℕ) : Bool :=
  if p = 60 then true else if p = 62 then true else if p = 64 then true else false

def isRightSpillVal (p : ℕ) : Bool :=
  if p = 194 then true else if p = 198 then true else if p = 200 then true else false

def isUnivSpillT4 (rem : ℕ) : Bool :=
  if rem = 2 then true
  else if rem = 6 then true
  else if rem = 8 then true
  else if rem = 124 then true
  else if rem = 126 then true
  else if rem = 128 then true
  else false

private lemma isLeftSpillVal_eq_true {p : ℕ} (h : isLeftSpillVal p = true) :
    p = 60 ∨ p = 62 ∨ p = 64 := by
  unfold isLeftSpillVal at h
  by_cases h1 : p = 60
  · exact Or.inl h1
  · rw [if_neg h1] at h
    by_cases h2 : p = 62
    · exact Or.inr (Or.inl h2)
    · rw [if_neg h2] at h
      by_cases h3 : p = 64
      · exact Or.inr (Or.inr h3)
      · rw [if_neg h3] at h; exact Bool.noConfusion h

private lemma isRightSpillVal_eq_true {p : ℕ} (h : isRightSpillVal p = true) :
    p = 194 ∨ p = 198 ∨ p = 200 := by
  unfold isRightSpillVal at h
  by_cases h1 : p = 194
  · exact Or.inl h1
  · rw [if_neg h1] at h
    by_cases h2 : p = 198
    · exact Or.inr (Or.inl h2)
    · rw [if_neg h2] at h
      by_cases h3 : p = 200
      · exact Or.inr (Or.inr h3)
      · rw [if_neg h3] at h; exact Bool.noConfusion h

private lemma isUnivSpillT4_eq_true {rem : ℕ} (h : isUnivSpillT4 rem = true) :
    rem = 2 ∨ rem = 6 ∨ rem = 8 ∨ rem = 124 ∨ rem = 126 ∨ rem = 128 := by
  unfold isUnivSpillT4 at h
  by_cases h1 : rem = 2
  · exact Or.inl h1
  · rw [if_neg h1] at h
    by_cases h2 : rem = 6
    · exact Or.inr (Or.inl h2)
    · rw [if_neg h2] at h
      by_cases h3 : rem = 8
      · exact Or.inr (Or.inr (Or.inl h3))
      · rw [if_neg h3] at h
        by_cases h4 : rem = 124
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · rw [if_neg h4] at h
          by_cases h5 : rem = 126
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
          · rw [if_neg h5] at h
            by_cases h6 : rem = 128
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
            · rw [if_neg h6] at h; exact Bool.noConfusion h

private lemma isUnivSpillT4_eq_false {rem : ℕ} (h : isUnivSpillT4 rem = false) :
    rem ≠ 2 ∧ rem ≠ 6 ∧ rem ≠ 8 ∧ rem ≠ 124 ∧ rem ≠ 126 ∧ rem ≠ 128 := by
  refine ⟨fun e => by subst e; simp [isUnivSpillT4] at h,
          fun e => by subst e; simp [isUnivSpillT4] at h,
          fun e => by subst e; simp [isUnivSpillT4] at h,
          fun e => by subst e; simp [isUnivSpillT4] at h,
          fun e => by subst e; simp [isUnivSpillT4] at h,
          fun e => by subst e; simp [isUnivSpillT4] at h⟩

-- Atomare Evaluierungs-Lemmata für specT4 und specC128 (0 syntaktische rw-Fallen!)
private lemma specT4_r : specT4.r = 7 := rfl
private lemma specT4_D : specT4.D = 10 := rfl
private lemma specT4_lenL : specT4.lenL = 124 := rfl
private lemma specT4_midShift : specT4.midShift = 5 := rfl
private lemma specC128_r : specC128.r = 7 := rfl
private lemma specC128_D : specC128.D = 0 := rfl
private lemma specC128_lenL : specC128.lenL = 121 := rfl
private lemma specC128_midShift : specC128.midShift = 8 := rfl

private lemma specT4_evalBlock_fin (vk j : ℕ) (h : vk < 10) :
    specT4.evalBlock vk j = specT4.finLeaf vk j := by
  unfold MidpointSpec.evalBlock; rw [specT4_D, if_pos h]

private lemma specT4_evalBlock_infL (vk j : ℕ) (hvk : 10 ≤ vk) (hj : j < 124) :
    specT4.evalBlock vk j = specT4.infLeft j := by
  unfold MidpointSpec.evalBlock
  rw [specT4_D, specT4_lenL, if_neg (by omega), if_pos hj]

private lemma specT4_evalBlock_infM (vk j : ℕ) (hvk : 10 ≤ vk) (h1 : 124 ≤ j) (h2 : j < 129 + vk) :
    specT4.evalBlock vk j = 128 := by
  unfold MidpointSpec.evalBlock
  rw [specT4_D, specT4_lenL, specT4_midShift, specT4_r,
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  norm_num

private lemma specT4_evalBlock_infR (vk j : ℕ) (hvk : 10 ≤ vk) (h1 : 129 + vk ≤ j) :
    specT4.evalBlock vk j = specT4.infRight (j - (129 + vk)) := by
  unfold MidpointSpec.evalBlock
  rw [specT4_D, specT4_lenL, specT4_midShift,
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 124 + vk + 5 = 129 + vk by omega]

private lemma specC128_evalBlock_L (vk j : ℕ) (hj : j < 121) :
    specC128.evalBlock vk j = specC128.infLeft j := by
  unfold MidpointSpec.evalBlock
  rw [specC128_D, specC128_lenL, if_neg (Nat.not_lt_zero _), if_pos hj]

private lemma specC128_evalBlock_M (vk j : ℕ) (h1 : 121 ≤ j) (h2 : j < 129 + vk) :
    specC128.evalBlock vk j = 128 := by
  unfold MidpointSpec.evalBlock
  rw [specC128_D, specC128_lenL, specC128_midShift, specC128_r,
      if_neg (Nat.not_lt_zero _), if_neg (by omega), if_pos (by omega)]
  norm_num

private lemma specC128_evalBlock_R (vk j : ℕ) (h1 : 129 + vk ≤ j) :
    specC128.evalBlock vk j = specC128.infRight (j - (129 + vk)) := by
  unfold MidpointSpec.evalBlock
  rw [specC128_D, specC128_lenL, specC128_midShift,
      if_neg (Nat.not_lt_zero _), if_neg (by omega), if_neg (by omega),
      show 121 + vk + 8 = 129 + vk by omega]

-- Atomare Analyse-Checker für Basis & Blätter von T_4 (jeweils ≤ 6 Konjunkte!)

def checkT4BaseLoop : Bool :=
  allPow2 9 0 (fun n =>
    if n = 0 then true
    else if 383 < n then true
    else
      let v := initT4 n
      let c := initC n
      let okLeg := if 3 ≤ n then decide (v < n) else true
      let okMiss := if v ≤ 192 then !(isMissInitT4 v) else isRightSpillVal v
      okLeg && decide (1 ≤ v) && decide (c ≤ v + 8) && decide (v ≤ c + 15) && okMiss)

def checkT4BaseHits : Bool :=
  allPow2 8 0 (fun idx =>
    let val := idx + 1
    if 192 < val then true
    else if isMissInitT4 val then true
    else
      let n := hitInitT4 idx
      decide (1 ≤ n) && decide (n ≤ 385) && (initT4 n == val))

def checkT4FinLoop (vk : ℕ) : Bool :=
  let L := 255 + vk
  allPow2 9 0 (fun j =>
    if L < j then true
    else
      let p := specT4.finLeaf vk j
      let c := specC128.evalBlock vk j
      let okVal :=
        if p ≤ 64 then isLeftSpillVal p
        else if p ≤ 192 then !(isMissT4Leaf vk (p - 64))
        else isRightSpillVal p
      decide (60 ≤ p) && decide (p ≤ 200) &&
      decide (c ≤ p + 8) && decide (p ≤ c + 15) && okVal)

def checkT4FinHits (vk : ℕ) : Bool :=
  let L := 255 + vk
  allPow2 7 0 (fun idx =>
    let rem := idx + 1
    if isMissT4Leaf vk rem then !(isUnivSpillT4 rem)
    else if isUnivSpillT4 rem then true
    else
      let j := hitFinT4 vk idx
      decide (j ≤ L) && (specT4.finLeaf vk j == 64 + rem))

def checkT4FinSpill (vk : ℕ) : Bool :=
  let L := 255 + vk
  (specT4.finLeaf vk 1 == 64) && (specT4.finLeaf vk 2 == 62) && (specT4.finLeaf vk 6 == 60) &&
  (specT4.finLeaf vk L == 198) && (specT4.finLeaf vk (L - 1) == 194) && (specT4.finLeaf vk (L - 3) == 200)

def checkT4FinCounts (vk : ℕ) : Bool :=
  let L := 255 + vk
  (sumPow2 7 0 (fun idx => if isMissT4Leaf vk (idx + 1) then 1 else 0) == missCountT4 vk) &&
  (sumPow2 9 0 (fun j =>
    if 1 ≤ j then (if j ≤ L then (if specT4.finLeaf vk j < specT4.finLeaf vk (j - 1) then 1 else 0) else 0) else 0)
    == descCountT4 vk)

def checkT4InfLoopL : Bool :=
  allPow2 7 0 (fun j =>
    if 124 ≤ j then true
    else
      let p := specT4.infLeft j
      let c := if j < 121 then specC128.infLeft j else 128
      let okVal :=
        if p ≤ 64 then isLeftSpillVal p
        else if p ≤ 192 then !(isMissT4Leaf 10 (p - 64))
        else isRightSpillVal p
      decide (60 ≤ p) && decide (p ≤ 200) &&
      decide (c ≤ p + 8) && decide (p ≤ c + 15) && okVal)

def checkT4InfLoopR : Bool :=
  allPow2 7 0 (fun i =>
    if 127 ≤ i then true
    else
      let p := specT4.infRight i
      let c := specC128.infRight i
      let okVal :=
        if p ≤ 64 then isLeftSpillVal p
        else if p ≤ 192 then !(isMissT4Leaf 10 (p - 64))
        else isRightSpillVal p
      decide (60 ≤ p) && decide (p ≤ 200) &&
      decide (c ≤ p + 8) && decide (p ≤ c + 15) && okVal)

def checkT4InfHits : Bool :=
  allPow2 7 0 (fun idx =>
    let rem := idx + 1
    if isMissT4Leaf 10 rem then !(isUnivSpillT4 rem)
    else if isUnivSpillT4 rem then true
    else
      let w := hitInfT4 idx
      if w < 124 then specT4.infLeft w == 64 + rem
      else if w = 124 then 64 + rem == 128
      else decide (128 ≤ w) && decide (w < 255) && (specT4.infRight (w - 128) == 64 + rem))

def checkSeedT3_64 : Bool :=
  allPow2 4 0 (fun back =>
    if back = 0 then true
    else if 11 ≤ back then true
    else initT3 (191 - back) == 64 + (specT3_64.infRight (63 - 1 - back) - 64))

-- Basis-Zertifikate (je 385 Schritte)
private lemma cert_base_C  : checkBaseConolly 9 385 initC = true := by decide
private lemma cert_base_T1 : checkBaseSP 9 385 initC initT1 = true := by decide
private lemma cert_base_T2 : checkBaseSP 9 385 initT1 initT2 = true := by decide
private lemma cert_base_T3 : checkBaseSP 9 385 initT2 initT3 = true := by decide
private lemma cert_base_T4 : checkBaseSP 9 385 initT3 initT4 = true := by decide

-- Conolly-Midpoint-Zertifikate (`C4` & `C128`)
private lemma cert_C4_mid   : checkConollyMid 2 specC4.infLeft specC4.infRight = true := by decide
private lemma cert_C128_mid : checkConollyMid 7 specC128.infLeft specC128.infRight = true := by decide

-- Shared-Boundary-Zertifikate
private lemma cert_sh_C4    : checkSharedBoundaries specC4 1 2 = true := by decide
private lemma cert_sh_T1    : checkSharedBoundaries specT1 2 2 = true := by decide
private lemma cert_sh_T2    : checkSharedBoundaries specT2 2 2 = true := by decide
private lemma cert_sh_T3_64 : checkSharedBoundaries specT3_64 11 5 = true := by decide

-- Lift-Zertifikate `C4 -> T1 -> T2 -> T3_32 -> T3_64 -> T4` (blattweise!)
private lemma cert_lift_T1_infL : checkMidInfLeft  specC4 specT1 1 = true := by decide
private lemma cert_lift_T1_infR : checkMidInfRight specC4 specT1 2 = true := by decide

private lemma cert_lift_T2_infL : checkMidInfLeft  specT1 specT2 2 = true := by decide
private lemma cert_lift_T2_infR : checkMidInfRight specT1 specT2 2 = true := by decide

private lemma cert_lift_T3_fin_0 : checkMidFinLeaf specT2 specT3_32 2 2 0 = true := by decide
private lemma cert_lift_T3_fin_1 : checkMidFinLeaf specT2 specT3_32 2 2 1 = true := by decide
private lemma cert_lift_T3_fin_2 : checkMidFinLeaf specT2 specT3_32 2 2 2 = true := by decide
private lemma cert_lift_T3_infL  : checkMidInfLeft  specT2 specT3_32 2 = true := by decide
private lemma cert_lift_T3_infR  : checkMidInfRight specT2 specT3_32 2 = true := by decide

private lemma cert_db_T3_fin_0 : checkDoubleBaseFinLeaf  specT3_32 specT3_64 0 = true := by decide
private lemma cert_db_T3_fin_1 : checkDoubleBaseFinLeaf  specT3_32 specT3_64 1 = true := by decide
private lemma cert_db_T3_infL  : checkDoubleBaseInfLeft  specT3_32 specT3_64 = true := by decide
private lemma cert_db_T3_infR  : checkDoubleBaseInfRight specT3_32 specT3_64 = true := by decide
private lemma cert_seed_T3_64  : checkSeedT3_64 = true := by decide

private lemma cert_lift_T4_fin_0 : checkMidFinLeaf specT3_64 specT4 11 5 0 = true := by decide
private lemma cert_lift_T4_fin_1 : checkMidFinLeaf specT3_64 specT4 11 5 1 = true := by decide
private lemma cert_lift_T4_fin_2 : checkMidFinLeaf specT3_64 specT4 11 5 2 = true := by decide
private lemma cert_lift_T4_fin_3 : checkMidFinLeaf specT3_64 specT4 11 5 3 = true := by decide
private lemma cert_lift_T4_fin_4 : checkMidFinLeaf specT3_64 specT4 11 5 4 = true := by decide
private lemma cert_lift_T4_fin_5 : checkMidFinLeaf specT3_64 specT4 11 5 5 = true := by decide
private lemma cert_lift_T4_fin_6 : checkMidFinLeaf specT3_64 specT4 11 5 6 = true := by decide
private lemma cert_lift_T4_fin_7 : checkMidFinLeaf specT3_64 specT4 11 5 7 = true := by decide
private lemma cert_lift_T4_fin_8 : checkMidFinLeaf specT3_64 specT4 11 5 8 = true := by decide
private lemma cert_lift_T4_fin_9 : checkMidFinLeaf specT3_64 specT4 11 5 9 = true := by decide
private lemma cert_lift_T4_infL  : checkMidInfLeft  specT3_64 specT4 11 = true := by decide
private lemma cert_lift_T4_infR  : checkMidInfRight specT3_64 specT4 5 = true := by decide

-- Atomare T_4-Analyse-Zertifikate
private lemma cert_T4_base_loop : checkT4BaseLoop = true := by decide
private lemma cert_T4_base_hits : checkT4BaseHits = true := by decide
private lemma cert_T4_base_miss_card :
    sumPow2 8 0 (fun idx => if idx < 192 then (if isMissInitT4 (idx + 1) then 1 else 0) else 0) = 43 := by decide
private lemma cert_T4_base_desc_card :
    sumPow2 9 0 (fun n => if 2 ≤ n then (if n ≤ 383 then (if initT4 n < initT4 (n - 1) then 1 else 0) else 0) else 0) = 132 := by decide

private lemma cert_T4_fin_loop_0 : checkT4FinLoop 0 = true := by decide
private lemma cert_T4_fin_loop_1 : checkT4FinLoop 1 = true := by decide
private lemma cert_T4_fin_loop_2 : checkT4FinLoop 2 = true := by decide
private lemma cert_T4_fin_loop_3 : checkT4FinLoop 3 = true := by decide
private lemma cert_T4_fin_loop_4 : checkT4FinLoop 4 = true := by decide
private lemma cert_T4_fin_loop_5 : checkT4FinLoop 5 = true := by decide
private lemma cert_T4_fin_loop_6 : checkT4FinLoop 6 = true := by decide
private lemma cert_T4_fin_loop_7 : checkT4FinLoop 7 = true := by decide
private lemma cert_T4_fin_loop_8 : checkT4FinLoop 8 = true := by decide
private lemma cert_T4_fin_loop_9 : checkT4FinLoop 9 = true := by decide

private lemma cert_T4_fin_hits_0 : checkT4FinHits 0 = true := by decide
private lemma cert_T4_fin_hits_1 : checkT4FinHits 1 = true := by decide
private lemma cert_T4_fin_hits_2 : checkT4FinHits 2 = true := by decide
private lemma cert_T4_fin_hits_3 : checkT4FinHits 3 = true := by decide
private lemma cert_T4_fin_hits_4 : checkT4FinHits 4 = true := by decide
private lemma cert_T4_fin_hits_5 : checkT4FinHits 5 = true := by decide
private lemma cert_T4_fin_hits_6 : checkT4FinHits 6 = true := by decide
private lemma cert_T4_fin_hits_7 : checkT4FinHits 7 = true := by decide
private lemma cert_T4_fin_hits_8 : checkT4FinHits 8 = true := by decide
private lemma cert_T4_fin_hits_9 : checkT4FinHits 9 = true := by decide

private lemma cert_T4_fin_spill_0 : checkT4FinSpill 0 = true := by decide
private lemma cert_T4_fin_spill_1 : checkT4FinSpill 1 = true := by decide
private lemma cert_T4_fin_spill_2 : checkT4FinSpill 2 = true := by decide
private lemma cert_T4_fin_spill_3 : checkT4FinSpill 3 = true := by decide
private lemma cert_T4_fin_spill_4 : checkT4FinSpill 4 = true := by decide
private lemma cert_T4_fin_spill_5 : checkT4FinSpill 5 = true := by decide
private lemma cert_T4_fin_spill_6 : checkT4FinSpill 6 = true := by decide
private lemma cert_T4_fin_spill_7 : checkT4FinSpill 7 = true := by decide
private lemma cert_T4_fin_spill_8 : checkT4FinSpill 8 = true := by decide
private lemma cert_T4_fin_spill_9 : checkT4FinSpill 9 = true := by decide

private lemma cert_T4_fin_counts_0 : checkT4FinCounts 0 = true := by decide
private lemma cert_T4_fin_counts_1 : checkT4FinCounts 1 = true := by decide
private lemma cert_T4_fin_counts_2 : checkT4FinCounts 2 = true := by decide
private lemma cert_T4_fin_counts_3 : checkT4FinCounts 3 = true := by decide
private lemma cert_T4_fin_counts_4 : checkT4FinCounts 4 = true := by decide
private lemma cert_T4_fin_counts_5 : checkT4FinCounts 5 = true := by decide
private lemma cert_T4_fin_counts_6 : checkT4FinCounts 6 = true := by decide
private lemma cert_T4_fin_counts_7 : checkT4FinCounts 7 = true := by decide
private lemma cert_T4_fin_counts_8 : checkT4FinCounts 8 = true := by decide
private lemma cert_T4_fin_counts_9 : checkT4FinCounts 9 = true := by decide

private lemma cert_T4_inf_loopL : checkT4InfLoopL = true := by decide
private lemma cert_T4_inf_loopR : checkT4InfLoopR = true := by decide
private lemma cert_T4_inf_hits  : checkT4InfHits = true := by decide
private lemma cert_T4_inf_miss_card :
    sumPow2 7 0 (fun idx => if isMissT4Leaf 10 (idx + 1) then 1 else 0) = missCountT4 10 := by decide
private lemma cert_T4_inf_desc_card :
    sumPow2 7 0 (fun j =>
      if 1 ≤ j then (if j < 124 then (if specT4.infLeft j < specT4.infLeft (j - 1) then 1 else 0) else 0) else 0) +
    sumPow2 7 0 (fun i =>
      if 1 ≤ i then (if i < 127 then (if specT4.infRight i < specT4.infRight (i - 1) then 1 else 0) else 0) else 0) =
    descCountT4 10 := by decide

private lemma cert_T4_dyadic_miss : dyadicSum 10 missCountT4 = 31752 := by decide
private lemma cert_T4_dyadic_desc : dyadicSum 10 descCountT4 = 87882 := by decide

-- ============================================================================
-- TEIL 3 (ZIEL 4A-1): VOLLBEWEIS VON T_4 = T^4(C) (11-BLATT-MIDPOINT-AUTOMAT)
-- ============================================================================

private lemma L_C_M_mid_3_2 : L_C (M_mid 3 2) = 23 := by
  rw [show M_mid 3 2 = 12 by decide, L_C_eq_fuel 4 12 (by decide)]; decide

private lemma L_C_M_mid_3_3 : L_C (M_mid 3 3) = 39 := by
  rw [show M_mid 3 3 = 20 by decide, L_C_eq_fuel 5 20 (by decide)]; decide

private lemma L_C_M_mid_4_3 : L_C (M_mid 4 3) = 79 := by
  rw [show M_mid 4 3 = 40 by decide, L_C_eq_fuel 6 40 (by decide)]; decide

private lemma L_C_M_mid_5_3 : L_C (M_mid 5 3) = 159 := by
  rw [show M_mid 5 3 = 80 by decide, L_C_eq_fuel 7 80 (by decide)]; decide

private lemma L_C_M_mid_6_2 : L_C (M_mid 6 2) = 191 := by
  rw [show M_mid 6 2 = 96 by decide, L_C_eq_fuel 7 96 (by decide)]; decide

private lemma L_C_M_mid_7_2 : L_C (M_mid 7 2) = 383 := by
  rw [show M_mid 7 2 = 192 by decide, L_C_eq_fuel 8 192 (by decide)]; decide

/-- Zertifizierte Herleitung der gesamten Midpoint-Clopen-Kette `C4 → T1 → T2 → T3(32) → T3(64) → T4`
    sowie `C(128)` und der Basis `[1..385]`. -/
private lemma t4_midpoint_chain
    (C T1 T2 T3 T4 : ℕ → ℕ)
    (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hT1_1 : T1 1 = 1) (hT1_2 : T1 2 = 1)
    (hT1_rec : ∀ n, 3 ≤ n → T1 n = C (n - T1 (n - 1)) + C (n - T1 (n - 2)))
    (hT2_1 : T2 1 = 1) (hT2_2 : T2 2 = 1)
    (hT2_rec : ∀ n, 3 ≤ n → T2 n = T1 (n - T2 (n - 1)) + T1 (n - T2 (n - 2)))
    (hT3_1 : T3 1 = 1) (hT3_2 : T3 2 = 1)
    (hT3_rec : ∀ n, 3 ≤ n → T3 n = T2 (n - T3 (n - 1)) + T2 (n - T3 (n - 2)))
    (hT4_1 : T4 1 = 1) (hT4_2 : T4 2 = 1)
    (hT4_rec : ∀ n, 3 ≤ n → T4 n = T3 (n - T4 (n - 1)) + T3 (n - T4 (n - 2))) :
    (∀ n, 1 ≤ n → n ≤ 385 → C n = initC n) ∧
    (∀ n, 1 ≤ n → n ≤ 385 → T4 n = initT4 n) ∧
    IsMidpointAutomaton C specC128 1 ∧
    IsMidpointAutomaton T4 specT4 2 := by
  have hC_base  := certified_base_conolly hC1 hC2 hCrec (by decide) cert_base_C
  have hT1_base := certified_base_semipicard hC_base  hT1_1 hT1_2 hT1_rec (by decide) cert_base_T1
  have hT2_base := certified_base_semipicard hT1_base hT2_1 hT2_2 hT2_rec (by decide) cert_base_T2
  have hT3_base := certified_base_semipicard hT2_base hT3_1 hT3_2 hT3_rec (by decide) cert_base_T3
  have hT4_base := certified_base_semipicard hT3_base hT4_1 hT4_2 hT4_rec (by decide) cert_base_T4
  have hC4 : IsMidpointAutomaton C specC4 1 :=
    conolly_isMidpointAutomaton hC1 hC2 hCrec (by decide) rfl (by decide) (by decide) (by decide) cert_C4_mid
  have hC128 : IsMidpointAutomaton C specC128 1 :=
    conolly_isMidpointAutomaton hC1 hC2 hCrec (by decide) rfl (by decide) (by decide) (by decide) cert_C128_mid
  have hT1 : IsMidpointAutomaton T1 specT1 2 := by
    refine thm_4A_midpoint_clopen_lift hC4 hT1_rec (by decide) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) cert_sh_C4 ?_ ?_ ?_ ?_
      cert_lift_T1_infL (by decide) (by decide) cert_lift_T1_infR
    · intro back hb1 hblt; omega
    · change T1 (L_C (M_mid 3 2) - 1) = 12
      rw [L_C_M_mid_3_2, show 23 - 1 = 22 by rfl, hT1_base 22 (by decide) (by decide)]; decide
    · change T1 (L_C (M_mid 3 2)) = 13
      rw [L_C_M_mid_3_2, hT1_base 23 (by decide) (by decide)]; decide
    · intro vk hvk; exact absurd hvk (Nat.not_lt_zero _)
  have hT2 : IsMidpointAutomaton T2 specT2 3 := by
    refine thm_4A_midpoint_clopen_lift hT1 hT2_rec (by decide) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) cert_sh_T1 ?_ ?_ ?_ ?_
      cert_lift_T2_infL (by decide) (by decide) cert_lift_T2_infR
    · intro back hb1 hblt
      have hbeq : back = 1 := by omega
      subst hbeq
      change T1 (L_C (M_mid 3 3) - 1) = 16 + (specT1.infRight (7 - 1 - 1) - 8)
      rw [L_C_M_mid_3_3, show 39 - 1 = 38 by rfl, hT1_base 38 (by decide) (by decide)]; decide
    · change T2 (L_C (M_mid 4 3) - 1) = 40
      rw [L_C_M_mid_4_3, show 79 - 1 = 78 by rfl, hT2_base 78 (by decide) (by decide)]; decide
    · change T2 (L_C (M_mid 4 3)) = 42
      rw [L_C_M_mid_4_3, hT2_base 79 (by decide) (by decide)]; decide
    · intro vk hvk; exact absurd hvk (Nat.not_lt_zero _)
  have hT3_32 : IsMidpointAutomaton T3 specT3_32 3 := by
    refine thm_4A_midpoint_clopen_lift hT2 hT3_rec (by decide) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) cert_sh_T2 ?_ ?_ ?_ ?_
      cert_lift_T3_infL (by decide) (by decide) cert_lift_T3_infR
    · intro back hb1 hblt
      have hbeq : back = 1 := by omega
      subst hbeq
      change T2 (L_C (M_mid 4 3) - 1) = 32 + (specT2.infRight (15 - 1 - 1) - 16)
      rw [L_C_M_mid_4_3, show 79 - 1 = 78 by rfl, hT2_base 78 (by decide) (by decide)]; decide
    · change T3 (L_C (M_mid 5 3) - 1) = 82
      rw [L_C_M_mid_5_3, show 159 - 1 = 158 by rfl, hT3_base 158 (by decide) (by decide)]; decide
    · change T3 (L_C (M_mid 5 3)) = 80
      rw [L_C_M_mid_5_3, hT3_base 159 (by decide) (by decide)]; decide
    · intro vk hvk
      change vk < 3 at hvk
      interval_cases vk
      · exact cert_lift_T3_fin_0
      · exact cert_lift_T3_fin_1
      · exact cert_lift_T3_fin_2
  have hT3_64 : IsMidpointAutomaton T3 specT3_64 2 := by
    refine hT3_32.doubleBase (by decide) (by decide) rfl (by decide) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ cert_db_T3_infL cert_db_T3_infR
    intro vk hvk
    change vk < 2 at hvk
    interval_cases vk
    · exact cert_db_T3_fin_0
    · exact cert_db_T3_fin_1
  have hT4 : IsMidpointAutomaton T4 specT4 2 := by
    refine thm_4A_midpoint_clopen_lift hT3_64 hT4_rec (by decide) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) cert_sh_T3_64 ?_ ?_ ?_ ?_
      cert_lift_T4_infL (by decide) (by decide) cert_lift_T4_infR
    · intro back hb1 hblt
      change T3 (L_C (M_mid 6 2) - back) = 64 + (specT3_64.infRight (63 - 1 - back) - 64)
      rw [L_C_M_mid_6_2, hT3_base (191 - back) (by omega) (by omega)]
      have hcs := cert_seed_T3_64
      unfold checkSeedT3_64 at hcs
      have h := allPow2_spec 4 0 _ hcs back (Nat.zero_le back) (by omega)
      rw [if_neg (by omega), if_neg (by omega), beq_iff_eq] at h
      exact h
    · change T4 (L_C (M_mid 7 2) - 1) = 194
      rw [L_C_M_mid_7_2, show 383 - 1 = 382 by rfl, hT4_base 382 (by decide) (by decide)]; decide
    · change T4 (L_C (M_mid 7 2)) = 198
      rw [L_C_M_mid_7_2, hT4_base 383 (by decide) (by decide)]; decide
    · intro vk hvk
      change vk < 10 at hvk
      interval_cases vk
      · exact cert_lift_T4_fin_0
      · exact cert_lift_T4_fin_1
      · exact cert_lift_T4_fin_2
      · exact cert_lift_T4_fin_3
      · exact cert_lift_T4_fin_4
      · exact cert_lift_T4_fin_5
      · exact cert_lift_T4_fin_6
      · exact cert_lift_T4_fin_7
      · exact cert_lift_T4_fin_8
      · exact cert_lift_T4_fin_9
  exact ⟨hC_base, hT4_base, hC128, hT4⟩

private lemma cert_T4_fin_loop_all (vk : ℕ) (hvk : vk < 10) : checkT4FinLoop vk = true := by
  interval_cases vk
  · exact cert_T4_fin_loop_0
  · exact cert_T4_fin_loop_1
  · exact cert_T4_fin_loop_2
  · exact cert_T4_fin_loop_3
  · exact cert_T4_fin_loop_4
  · exact cert_T4_fin_loop_5
  · exact cert_T4_fin_loop_6
  · exact cert_T4_fin_loop_7
  · exact cert_T4_fin_loop_8
  · exact cert_T4_fin_loop_9

private lemma cert_T4_fin_hits_all (vk : ℕ) (hvk : vk < 10) : checkT4FinHits vk = true := by
  interval_cases vk
  · exact cert_T4_fin_hits_0
  · exact cert_T4_fin_hits_1
  · exact cert_T4_fin_hits_2
  · exact cert_T4_fin_hits_3
  · exact cert_T4_fin_hits_4
  · exact cert_T4_fin_hits_5
  · exact cert_T4_fin_hits_6
  · exact cert_T4_fin_hits_7
  · exact cert_T4_fin_hits_8
  · exact cert_T4_fin_hits_9

private lemma cert_T4_fin_spill_all (vk : ℕ) (hvk : vk < 10) : checkT4FinSpill vk = true := by
  interval_cases vk
  · exact cert_T4_fin_spill_0
  · exact cert_T4_fin_spill_1
  · exact cert_T4_fin_spill_2
  · exact cert_T4_fin_spill_3
  · exact cert_T4_fin_spill_4
  · exact cert_T4_fin_spill_5
  · exact cert_T4_fin_spill_6
  · exact cert_T4_fin_spill_7
  · exact cert_T4_fin_spill_8
  · exact cert_T4_fin_spill_9

private lemma cert_T4_fin_counts_all (vk : ℕ) (hvk : vk < 10) : checkT4FinCounts vk = true := by
  interval_cases vk
  · exact cert_T4_fin_counts_0
  · exact cert_T4_fin_counts_1
  · exact cert_T4_fin_counts_2
  · exact cert_T4_fin_counts_3
  · exact cert_T4_fin_counts_4
  · exact cert_T4_fin_counts_5
  · exact cert_T4_fin_counts_6
  · exact cert_T4_fin_counts_7
  · exact cert_T4_fin_counts_8
  · exact cert_T4_fin_counts_9

private lemma cert_T4_fin_shock (vk : ℕ) (h1 : 1 ≤ vk) (h2 : vk < 10) :
    specT4.finLeaf vk (129 + vk) = 144 := by
  interval_cases vk <;> decide

/-- Jeder Index `n > 383` liegt in einem Block `k ≥ 2` mit `L_C (M_mid 7 k) < n ≤ L_C (M_mid 7 (k + 1))`. -/
private lemma t4_block_cover (n : ℕ) (hn : 383 < n) :
    ∃ k, 2 ≤ k ∧ L_C (M_mid 7 k) < n ∧ n ≤ L_C (M_mid 7 (k + 1)) := by
  have hgt : ∃ m, 2 ≤ m ∧ n ≤ L_C (M_mid 7 m) := by
    refine ⟨max 2 n, le_max_left _ _, ?_⟩
    have h1 := L_C_M_mid_ge 7 (max 2 n) (by decide) (by omega)
    have h2 : n ≤ max 2 n := le_max_right _ _
    have h128 : 2 ^ 7 = 128 := by norm_num
    rw [h128] at h1; omega
  let m := Nat.find hgt
  have hm_spec : 2 ≤ m ∧ n ≤ L_C (M_mid 7 m) := Nat.find_spec hgt
  have hm_min : ∀ j, j < m → ¬ (2 ≤ j ∧ n ≤ L_C (M_mid 7 j)) := fun j hj => Nat.find_min hgt hj
  have hm_gt : 2 < m := by
    by_contra hle
    have hmeq : m = 2 := by omega
    rw [hmeq, L_C_M_mid_7_2] at hm_spec; omega
  have hprev := hm_min (m - 1) (by omega)
  push_neg at hprev
  refine ⟨m - 1, by omega, hprev (by omega), ?_⟩
  rw [show m - 1 + 1 = m by omega]; exact hm_spec.2

open Classical in
/-- **Hauptsatz 4A-1 (`T^(4)(C)` — Vollständiger, unbedingter 11-Blatt-Midpoint-Clopen-Vollbeweis):**
    Für `C` (Conolly) und den 4-fach iterierten Semi-Picard-Turm `T1 = T(C), T2 = T(T1), T3 = T(T2), T4 = T(T3)`
    gelten ohne jede Zusatzannahme:
    1. **11-Blatt-Midpoint-Clopen-Struktur & Basis:** `IsMidpointAutomaton T4 specT4 2` und `T4 = initT4` auf `[1..385]`;
    2. **Globale Legalität:** `∀ n ≥ 1, 1 ≤ T4 n`, `∀ n ≥ 3, T4 n < n`, `IsLegal T4`, `IsSemiPicard T3 T4`;
    3. **Exakte Fehlwert-Charakterisierung & Dichte `3969 / 16384`:**
       - auf `[1..192]` exakt durch `isMissInitT4`,
       - auf jedem Block `[M_mid 7 k + 1, M_mid 7 k + 128]` (`k ≥ 2`) exakt durch `isMissT4Leaf (min (val2 k) 10)`,
       - globale exakte Zählformel `∀ Q, |{v ∈ [1, 192 + 131072 * Q] | v ∉ Im(T4)}| = 43 + 31752 * Q`
         (mit `31752 / 131072 = 3969 / 16384`);
    4. **Exakte Nicht-Monotonie & Abstiegsdichte `43941 / 131072`:**
       - pro Block `k ≥ 2` exakt `descCountT4 (min (val2 k) 10)` strikte Abstiege `T4 n < T4 (n - 1)`,
       - globale exakte Zählformel über `Q` 1024-Block-Superperioden:
         `∀ Q, |{n ∈ (1, L_C (M_mid 7 (2 + 1024 * Q))] | T4 n < T4 (n - 1)}| = 132 + 87882 * Q`
         bei exakter Endpunktlänge `L_C (M_mid 7 (2 + 1024 * Q)) = 383 + 262144 * Q - popcount Q`
         (mit `87882 / 262144 = 43941 / 131072`);
    5. **Scharfe globale Abweichungsschranke `|T_4(n) - C(n)| ≤ 15` (`= 2^4 - 1`):**
       - `∀ n ≥ 1, |(T4 n : ℤ) - (C n : ℤ)| ≤ 15` (scharf `C n - 8 ≤ T4 n ≤ C n + 15`),
       - exakte Erreichung `(T4 96 : ℤ) - (C 96 : ℤ) = 15`,
       - unendlich oft scharfe Erreichung `∀ k ≥ 1, (T4 (L_C (256 * k) + 1) : ℤ) - (C (L_C (256 * k) + 1) : ℤ) = 15`. -/
theorem satz_T4_vollbeweis_existenz_fehlwerte_und_nichtmonotonie
    (C T1 T2 T3 T4 : ℕ → ℕ)
    (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hT1_1 : T1 1 = 1) (hT1_2 : T1 2 = 1)
    (hT1_rec : ∀ n, 3 ≤ n → T1 n = C (n - T1 (n - 1)) + C (n - T1 (n - 2)))
    (hT2_1 : T2 1 = 1) (hT2_2 : T2 2 = 1)
    (hT2_rec : ∀ n, 3 ≤ n → T2 n = T1 (n - T2 (n - 1)) + T1 (n - T2 (n - 2)))
    (hT3_1 : T3 1 = 1) (hT3_2 : T3 2 = 1)
    (hT3_rec : ∀ n, 3 ≤ n → T3 n = T2 (n - T3 (n - 1)) + T2 (n - T3 (n - 2)))
    (hT4_1 : T4 1 = 1) (hT4_2 : T4 2 = 1)
    (hT4_rec : ∀ n, 3 ≤ n → T4 n = T3 (n - T4 (n - 1)) + T3 (n - T4 (n - 2))) :
    IsMidpointAutomaton T4 specT4 2 ∧
    (∀ n, 1 ≤ n → n ≤ 385 → T4 n = initT4 n) ∧
    (∀ n, 1 ≤ n → 1 ≤ T4 n) ∧
    (∀ n, 3 ≤ n → T4 n < n) ∧
    IsLegal T4 ∧
    IsSemiPicard T3 T4 ∧
    (∀ val, 1 ≤ val → val ≤ 192 →
      ((∀ n, 1 ≤ n → T4 n ≠ val) ↔ isMissInitT4 val = true)) ∧
    (∀ k, 2 ≤ k → ∀ rem, 1 ≤ rem → rem ≤ 128 →
      ((∀ n, 1 ≤ n → T4 n ≠ M_mid 7 k + rem) ↔ isMissT4Leaf (Nat.min (val2 k) 10) rem = true)) ∧
    (∀ Q, ((Finset.Icc 1 (192 + 131072 * Q)).filter (fun val => ∀ n, 1 ≤ n → T4 n ≠ val)).card =
      43 + 31752 * Q) ∧
    (∀ k, 2 ≤ k →
      ((Finset.Ioc (L_C (M_mid 7 k)) (L_C (M_mid 7 (k + 1)))).filter
        (fun n => T4 n < T4 (n - 1))).card = descCountT4 (Nat.min (val2 k) 10)) ∧
    (∀ Q, ((Finset.Ioc 1 (L_C (M_mid 7 (2 + 1024 * Q)))).filter
        (fun n => T4 n < T4 (n - 1))).card = 132 + 87882 * Q ∧
      L_C (M_mid 7 (2 + 1024 * Q)) = 383 + 262144 * Q - popcount Q) ∧
    (∀ n, 1 ≤ n → |(T4 n : ℤ) - (C n : ℤ)| ≤ 15) ∧
    ((T4 96 : ℤ) - (C 96 : ℤ) = 15) ∧
    (∀ k, 1 ≤ k → (T4 (L_C (256 * k) + 1) : ℤ) - (C (L_C (256 * k) + 1) : ℤ) = 15) := by
  obtain ⟨hC_base, hT4_base, hC128, hT4⟩ :=
    t4_midpoint_chain C T1 T2 T3 T4 hC1 hC2 hCrec hT1_1 hT1_2 hT1_rec
      hT2_1 hT2_2 hT2_rec hT3_1 hT3_2 hT3_rec hT4_1 hT4_2 hT4_rec
  have hT4_prof : ∀ k, 2 ≤ k → ∀ j, j ≤ 255 + val2 k →
      T4 (L_C (M_mid 7 k) + j) = 128 * (k - 1) + specT4.evalBlock (val2 k) j := by
    intro k hk j hj
    have h := hT4.profile k hk j (by rw [specT4_r]; norm_num; omega)
    rw [specT4_r] at h; norm_num at h; exact h
  have hC128_prof : ∀ k, 1 ≤ k → ∀ j, j ≤ 255 + val2 k →
      C (L_C (M_mid 7 k) + j) = 128 * (k - 1) + specC128.evalBlock (val2 k) j := by
    intro k hk j hj
    have h := hC128.profile k hk j (by rw [specC128_r]; norm_num; omega)
    rw [specC128_r] at h; norm_num at h; exact h
  have hBaseProp : ∀ n, 1 ≤ n → n ≤ 383 →
      (3 ≤ n → initT4 n < n) ∧ 1 ≤ initT4 n ∧
      initC n ≤ initT4 n + 8 ∧ initT4 n ≤ initC n + 15 ∧
      (if initT4 n ≤ 192 then isMissInitT4 (initT4 n) = false
       else initT4 n = 194 ∨ initT4 n = 198 ∨ initT4 n = 200) := by
    intro n hn1 hn383
    have hbl := cert_T4_base_loop
    unfold checkT4BaseLoop at hbl
    have h := allPow2_spec 9 0 _ hbl n (Nat.zero_le n) (by omega)
    rw [if_neg (by omega), if_neg (by omega)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hleg, hv1⟩, hdev1⟩, hdev2⟩, hmiss⟩
    refine ⟨?_, hv1, hdev1, hdev2, ?_⟩
    · intro hn3; rw [if_pos hn3, decide_eq_true_eq] at hleg; exact hleg
    · by_cases hle192 : initT4 n ≤ 192
      · rw [if_pos hle192] at hmiss ⊢; simpa [Bool.not_eq_true'] using hmiss
      · rw [if_neg hle192] at hmiss ⊢; exact isRightSpillVal_eq_true hmiss
  have hBaseHit : ∀ val, 1 ≤ val → val ≤ 192 → isMissInitT4 val = false →
      ∃ n, 1 ≤ n ∧ n ≤ 385 ∧ initT4 n = val := by
    intro val hv1 hv192 hnot
    have hbh := cert_T4_base_hits
    unfold checkT4BaseHits at hbh
    have h := allPow2_spec 8 0 _ hbh (val - 1) (Nat.zero_le _) (by omega)
    rw [show val - 1 + 1 = val by omega, if_neg (by omega), hnot] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨hitInitT4 (val - 1), h.1.1, h.1.2, h.2⟩
  have hLeafValProp : ∀ vk j, j ≤ 255 + vk →
      let p := specT4.evalBlock vk j
      let c := specC128.evalBlock vk j
      60 ≤ p ∧ p ≤ 200 ∧ c ≤ p + 8 ∧ p ≤ c + 15 ∧
      (if p ≤ 64 then p = 60 ∨ p = 62 ∨ p = 64
       else if p ≤ 192 then isMissT4Leaf (Nat.min vk 10) (p - 64) = false
       else p = 194 ∨ p = 198 ∨ p = 200) := by
    intro vk j hj
    by_cases hvk : vk < 10
    · have hmin : Nat.min vk 10 = vk := Nat.min_eq_left (by omega)
      have hfl := cert_T4_fin_loop_all vk hvk
      unfold checkT4FinLoop at hfl
      have h := allPow2_spec 9 0 _ hfl j (Nat.zero_le j) (by omega)
      rw [if_neg (by omega)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨hp60, hp200⟩, hd1⟩, hd2⟩, hok⟩
      dsimp only; rw [specT4_evalBlock_fin vk j hvk, hmin]
      refine ⟨hp60, hp200, hd1, hd2, ?_⟩
      by_cases h64 : specT4.finLeaf vk j ≤ 64
      · rw [if_pos h64] at hok ⊢; exact isLeftSpillVal_eq_true hok
      · rw [if_neg h64] at hok ⊢
        by_cases h192 : specT4.finLeaf vk j ≤ 192
        · rw [if_pos h192] at hok ⊢; simpa [Bool.not_eq_true'] using hok
        · rw [if_neg h192] at hok ⊢; exact isRightSpillVal_eq_true hok
    · have hvk10 : 10 ≤ vk := by omega
      have hmin : Nat.min vk 10 = 10 := Nat.min_eq_right hvk10
      dsimp only; rw [hmin]
      by_cases hjL : j < 124
      · rw [specT4_evalBlock_infL vk j hvk10 hjL]
        have hc_eq : specC128.evalBlock vk j = if j < 121 then specC128.infLeft j else 128 := by
          by_cases h121 : j < 121
          · rw [if_pos h121, specC128_evalBlock_L vk j h121]
          · rw [if_neg h121, specC128_evalBlock_M vk j (by omega) (by omega)]
        rw [hc_eq]
        have hil := cert_T4_inf_loopL
        unfold checkT4InfLoopL at hil
        have h := allPow2_spec 7 0 _ hil j (Nat.zero_le j) (by omega)
        rw [if_neg (by omega)] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨hp60, hp200⟩, hd1⟩, hd2⟩, hok⟩
        refine ⟨hp60, hp200, hd1, hd2, ?_⟩
        by_cases h64 : specT4.infLeft j ≤ 64
        · rw [if_pos h64] at hok ⊢; exact isLeftSpillVal_eq_true hok
        · rw [if_neg h64] at hok ⊢
          by_cases h192 : specT4.infLeft j ≤ 192
          · rw [if_pos h192] at hok ⊢; simpa [Bool.not_eq_true'] using hok
          · rw [if_neg h192] at hok ⊢; exact isRightSpillVal_eq_true hok
      · by_cases hjM : j < 129 + vk
        · rw [specT4_evalBlock_infM vk j hvk10 (by omega) hjM,
              specC128_evalBlock_M vk j (by omega) hjM]
          refine ⟨by omega, by omega, by omega, by omega, ?_⟩
          rw [if_neg (by omega), if_pos (by omega)]; decide
        · set i := j - (129 + vk)
          have hi_lt : i < 127 := by omega
          rw [specT4_evalBlock_infR vk j hvk10 (by omega),
              specC128_evalBlock_R vk j (by omega)]
          have hir := cert_T4_inf_loopR
          unfold checkT4InfLoopR at hir
          have h := allPow2_spec 7 0 _ hir i (Nat.zero_le i) (by omega)
          rw [if_neg (by omega)] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨⟨⟨hp60, hp200⟩, hd1⟩, hd2⟩, hok⟩
          refine ⟨hp60, hp200, hd1, hd2, ?_⟩
          by_cases h64 : specT4.infRight i ≤ 64
          · rw [if_pos h64] at hok ⊢; exact isLeftSpillVal_eq_true hok
          · rw [if_neg h64] at hok ⊢
            by_cases h192 : specT4.infRight i ≤ 192
            · rw [if_pos h192] at hok ⊢; simpa [Bool.not_eq_true'] using hok
            · rw [if_neg h192] at hok ⊢; exact isRightSpillVal_eq_true hok
  have hUnivSpillBlock : ∀ k, 2 ≤ k →
      T4 (L_C (M_mid 7 k) + 1) = 128 * (k - 1) + 64 ∧
      T4 (L_C (M_mid 7 k) + 2) = 128 * (k - 1) + 62 ∧
      T4 (L_C (M_mid 7 k) + 6) = 128 * (k - 1) + 60 ∧
      T4 (L_C (M_mid 7 (k + 1)))     = 128 * (k - 1) + 198 ∧
      T4 (L_C (M_mid 7 (k + 1)) - 1) = 128 * (k - 1) + 194 ∧
      T4 (L_C (M_mid 7 (k + 1)) - 3) = 128 * (k - 1) + 200 := by
    intro k hk
    have hstep := L_C_M_mid_succ 7 k (by decide) (by omega)
    have h128 : 2 ^ 7 = 128 := by norm_num
    rw [h128] at hstep
    by_cases hvk : val2 k < 10
    · have ha := cert_T4_fin_spill_all (val2 k) hvk
      unfold checkT4FinSpill at ha
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      rcases ha with ⟨⟨⟨⟨⟨hj1, hj2⟩, hj6⟩, hL0⟩, hLm1⟩, hLm3⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hT4_prof k hk 1 (by omega), specT4_evalBlock_fin _ _ hvk, hj1]
      · rw [hT4_prof k hk 2 (by omega), specT4_evalBlock_fin _ _ hvk, hj2]
      · rw [hT4_prof k hk 6 (by omega), specT4_evalBlock_fin _ _ hvk, hj6]
      · rw [show L_C (M_mid 7 (k + 1)) = L_C (M_mid 7 k) + (255 + val2 k) by omega,
            hT4_prof k hk (255 + val2 k) le_rfl, specT4_evalBlock_fin _ _ hvk, hL0]
      · rw [show L_C (M_mid 7 (k + 1)) - 1 = L_C (M_mid 7 k) + (255 + val2 k - 1) by omega,
            hT4_prof k hk (255 + val2 k - 1) (by omega), specT4_evalBlock_fin _ _ hvk, hLm1]
      · rw [show L_C (M_mid 7 (k + 1)) - 3 = L_C (M_mid 7 k) + (255 + val2 k - 3) by omega,
            hT4_prof k hk (255 + val2 k - 3) (by omega), specT4_evalBlock_fin _ _ hvk, hLm3]
    · have hvk10 : 10 ≤ val2 k := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hT4_prof k hk 1 (by omega), specT4_evalBlock_infL _ _ hvk10 (by omega),
            show specT4.infLeft 1 = 64 by decide]
      · rw [hT4_prof k hk 2 (by omega), specT4_evalBlock_infL _ _ hvk10 (by omega),
            show specT4.infLeft 2 = 62 by decide]
      · rw [hT4_prof k hk 6 (by omega), specT4_evalBlock_infL _ _ hvk10 (by omega),
            show specT4.infLeft 6 = 60 by decide]
      · rw [show L_C (M_mid 7 (k + 1)) = L_C (M_mid 7 k) + (255 + val2 k) by omega,
            hT4_prof k hk (255 + val2 k) le_rfl,
            specT4_evalBlock_infR _ _ hvk10 (by omega),
            show 255 + val2 k - (129 + val2 k) = 126 by omega,
            show specT4.infRight 126 = 198 by decide]
      · rw [show L_C (M_mid 7 (k + 1)) - 1 = L_C (M_mid 7 k) + (255 + val2 k - 1) by omega,
            hT4_prof k hk (255 + val2 k - 1) (by omega),
            specT4_evalBlock_infR _ _ hvk10 (by omega),
            show 255 + val2 k - 1 - (129 + val2 k) = 125 by omega,
            show specT4.infRight 125 = 194 by decide]
      · rw [show L_C (M_mid 7 (k + 1)) - 3 = L_C (M_mid 7 k) + (255 + val2 k - 3) by omega,
            hT4_prof k hk (255 + val2 k - 3) (by omega),
            specT4_evalBlock_infR _ _ hvk10 (by omega),
            show 255 + val2 k - 3 - (129 + val2 k) = 123 by omega,
            show specT4.infRight 123 = 200 by decide]
  have hT4_pos : ∀ n, 1 ≤ n → 1 ≤ T4 n := by
    intro n hn
    by_cases hle : n ≤ 383
    · rw [hT4_base n hn (by omega)]; exact (hBaseProp n hn hle).2.1
    · obtain ⟨k, hk, hlo, hhi⟩ := t4_block_cover n (by omega)
      have hstep := L_C_M_mid_succ 7 k (by decide) (by omega)
      have h128 : 2 ^ 7 = 128 := by norm_num
      rw [h128] at hstep
      set j := n - L_C (M_mid 7 k)
      rw [show n = L_C (M_mid 7 k) + j by omega, hT4_prof k hk j (by omega)]
      have hp := (hLeafValProp (val2 k) j (by omega)).1; omega
  have hT4_lt : ∀ n, 3 ≤ n → T4 n < n := by
    intro n hn3
    by_cases hle : n ≤ 383
    · rw [hT4_base n (by omega) (by omega)]; exact (hBaseProp n (by omega) hle).1 hn3
    · obtain ⟨k, hk, hlo, hhi⟩ := t4_block_cover n (by omega)
      have hstep := L_C_M_mid_succ 7 k (by decide) (by omega)
      have h128 : 2 ^ 7 = 128 := by norm_num
      rw [h128] at hstep
      set j := n - L_C (M_mid 7 k)
      rw [show n = L_C (M_mid 7 k) + j by omega, hT4_prof k hk j (by omega)]
      have hp := (hLeafValProp (val2 k) j (by omega)).2.1
      have hLC_strict : 128 * (k - 1) + 200 < L_C (M_mid 7 k) + 1 := by
        unfold L_C; rw [popcount_M_mid 7 k (by omega), M_mid_eq_mul_add 7 k (by decide) (by omega)]
        have hpc : popcount (k - 1) ≤ k - 1 := popcount_le (k - 1)
        norm_num; omega
      omega
  have hLegal : IsLegal T4 := by
    refine ⟨hT4_1, hT4_2, fun n hn3 => ?_⟩
    have h1 : 1 ≤ T4 (n - 1) ∧ T4 (n - 1) < n := by
      by_cases h3 : n = 3
      · subst h3; simp [hT4_2]
      · exact ⟨hT4_pos (n - 1) (by omega), by have := hT4_lt (n - 1) (by omega); omega⟩
    have h2 : 1 ≤ T4 (n - 2) ∧ T4 (n - 2) < n := by
      by_cases h3 : n = 3
      · subst h3; simp [hT4_1]
      · by_cases h4 : n = 4
        · subst h4; simp [hT4_2]
        · exact ⟨hT4_pos (n - 2) (by omega), by have := hT4_lt (n - 2) (by omega); omega⟩
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hSP : IsSemiPicard T3 T4 := ⟨hLegal, hT4_rec⟩
  have hDev : ∀ n, 1 ≤ n → |(T4 n : ℤ) - (C n : ℤ)| ≤ 15 := by
    intro n hn1
    have hbounds : C n ≤ T4 n + 8 ∧ T4 n ≤ C n + 15 := by
      by_cases hle : n ≤ 383
      · rw [hT4_base n hn1 (by omega), hC_base n hn1 (by omega)]
        exact ⟨(hBaseProp n hn1 hle).2.2.1, (hBaseProp n hn1 hle).2.2.2.1⟩
      · obtain ⟨k, hk, hlo, hhi⟩ := t4_block_cover n (by omega)
        have hstep := L_C_M_mid_succ 7 k (by decide) (by omega)
        have h128 : 2 ^ 7 = 128 := by norm_num
        rw [h128] at hstep
        set j := n - L_C (M_mid 7 k)
        have hn_eq : n = L_C (M_mid 7 k) + j := by omega
        rw [hn_eq, hT4_prof k hk j (by omega), hC128_prof k (by omega) j (by omega)]
        obtain ⟨_, _, hdev1, hdev2, _⟩ := hLeafValProp (val2 k) j (by omega)
        exact ⟨by omega, by omega⟩
    have h1 : (C n : ℤ) ≤ (T4 n : ℤ) + 8 := by exact_mod_cast hbounds.1
    have h2 : (T4 n : ℤ) ≤ (C n : ℤ) + 15 := by exact_mod_cast hbounds.2
    rw [abs_le]; constructor <;> linarith
  have hAtt96 : (T4 96 : ℤ) - (C 96 : ℤ) = 15 := by
    rw [hT4_base 96 (by decide) (by decide), hC_base 96 (by decide) (by decide),
        show initT4 96 = 64 by decide, show initC 96 = 49 by decide]
    norm_num
  have hAttInf : ∀ k, 1 ≤ k → (T4 (L_C (256 * k) + 1) : ℤ) - (C (L_C (256 * k) + 1) : ℤ) = 15 := by
    intro k hk
    have h2k : 2 ≤ 2 * k := by omega
    have h256 : 256 * k = 2 ^ 7 * (2 * k) := by ring
    have hLC_eq := L_C_mul_eq_M_mid 7 (2 * k) (by decide) (by omega)
    have h128 : 2 ^ 7 = 128 := by norm_num
    rw [h128] at hLC_eq
    have hv_ge1 : 1 ≤ val2 (2 * k) := by rw [val2_two_mul k (by omega)]; omega
    have hpos : L_C (256 * k) + 1 = L_C (M_mid 7 (2 * k)) + (129 + val2 (2 * k)) := by
      rw [h256, h128, hLC_eq]; omega
    have hC_val : C (L_C (256 * k) + 1) = 256 * k + 1 := by
      have hinv := conolly_inversion C hC1 hC2 hCrec
      have hs := L_C_succ (256 * k)
      exact hinv (256 * k + 1) (by omega) (L_C (256 * k) + 1) (by simp) (by omega)
    have hT4_val : T4 (L_C (256 * k) + 1) = 256 * k + 16 := by
      rw [hpos, hT4_prof (2 * k) h2k (129 + val2 (2 * k)) (by omega)]
      have h144 : specT4.evalBlock (val2 (2 * k)) (129 + val2 (2 * k)) = 144 := by
        by_cases hvk : val2 (2 * k) < 10
        · rw [specT4_evalBlock_fin _ _ hvk]; exact cert_T4_fin_shock (val2 (2 * k)) hv_ge1 hvk
        · rw [specT4_evalBlock_infR _ _ (by omega) le_rfl, Nat.sub_self]
          decide
      rw [h144]; omega
    rw [hT4_val, hC_val]; push_cast; ring
  have hMissBase : ∀ val, 1 ≤ val → val ≤ 192 →
      ((∀ n, 1 ≤ n → T4 n ≠ val) ↔ isMissInitT4 val = true) := by
    intro val hv1 hv192
    constructor
    · intro hmiss
      by_contra hne
      have hfalse : isMissInitT4 val = false := Bool.eq_false_iff.mpr hne
      obtain ⟨n, hn1, hn385, hEq⟩ := hBaseHit val hv1 hv192 hfalse
      exact hmiss n hn1 (by rw [hT4_base n hn1 hn385, hEq])
    · intro htrue n hn1
      by_cases hle : n ≤ 383
      · rw [hT4_base n hn1 (by omega)]
        have hbp := (hBaseProp n hn1 hle).2.2.2.2
        intro heq
        rw [heq, if_pos hv192, htrue] at hbp
        exact Bool.noConfusion hbp
      · obtain ⟨k, hk, hlo, hhi⟩ := t4_block_cover n (by omega)
        have hstep := L_C_M_mid_succ 7 k (by decide) (by omega)
        have h128 : 2 ^ 7 = 128 := by norm_num
        rw [h128] at hstep
        set j := n - L_C (M_mid 7 k)
        rw [show n = L_C (M_mid 7 k) + j by omega, hT4_prof k hk j (by omega)]
        obtain ⟨hp60, _, _, _, hsp⟩ := hLeafValProp (val2 k) j (by omega)
        intro heq
        have hk2 : k = 2 := by omega
        subst hk2
        have hp64 : specT4.evalBlock (val2 2) j ≤ 64 := by omega
        rw [if_pos hp64] at hsp
        rcases hsp with h60 | h62 | h64'
        · have : val = 188 := by omega
          rw [this] at htrue; exact Bool.noConfusion (htrue.symm.trans (by decide : isMissInitT4 188 = false))
        · have : val = 190 := by omega
          rw [this] at htrue; exact Bool.noConfusion (htrue.symm.trans (by decide : isMissInitT4 190 = false))
        · have : val = 192 := by omega
          rw [this] at htrue; exact Bool.noConfusion (htrue.symm.trans (by decide : isMissInitT4 192 = false))
  have hMissBlk : ∀ k, 2 ≤ k → ∀ rem, 1 ≤ rem → rem ≤ 128 →
      ((∀ n, 1 ≤ n → T4 n ≠ M_mid 7 k + rem) ↔ isMissT4Leaf (Nat.min (val2 k) 10) rem = true) := by
    intro k hk rem hr1 hr128
    have hMk : M_mid 7 k = 128 * (k - 1) + 64 := by
      rw [M_mid_eq_mul_add 7 k (by decide) (by omega)]; norm_num
    have hstep := L_C_M_mid_succ 7 k (by decide) (by omega)
    have h128 : 2 ^ 7 = 128 := by norm_num
    rw [h128] at hstep
    constructor
    · intro hmiss
      by_contra hne
      have hfalse : isMissT4Leaf (Nat.min (val2 k) 10) rem = false := Bool.eq_false_iff.mpr hne
      by_cases hsp : isUnivSpillT4 rem = true
      · have hnext := hUnivSpillBlock (k + 1) (by omega)
        have hLC_ge : 128 * (k - 1) + 128 ≤ L_C (M_mid 7 k) := by
          have := L_C_M_mid_ge 7 k (by decide) (by omega); norm_num at this; exact this
        rcases isUnivSpillT4_eq_true hsp with rfl | rfl | rfl | rfl | rfl | rfl
        · by_cases hk2 : k = 2
          · subst hk2
            exact hmiss 382 (by decide) (by rw [hT4_base 382 (by decide) (by decide), show initT4 382 = 194 by decide, hMk])
          · have hp := hUnivSpillBlock (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hp
            exact hmiss (L_C (M_mid 7 k) - 1) (by omega) (by rw [hp.2.2.2.2.1, hMk]; omega)
        · by_cases hk2 : k = 2
          · subst hk2
            exact hmiss 383 (by decide) (by rw [hT4_base 383 (by decide) (by decide), show initT4 383 = 198 by decide, hMk])
          · have hp := hUnivSpillBlock (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hp
            exact hmiss (L_C (M_mid 7 k)) (by omega) (by rw [hp.2.2.2.1, hMk]; omega)
        · by_cases hk2 : k = 2
          · subst hk2
            exact hmiss 380 (by decide) (by rw [hT4_base 380 (by decide) (by decide), show initT4 380 = 200 by decide, hMk])
          · have hp := hUnivSpillBlock (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hp
            exact hmiss (L_C (M_mid 7 k) - 3) (by omega) (by rw [hp.2.2.2.2.2, hMk]; omega)
        · exact hmiss (L_C (M_mid 7 (k + 1)) + 6) (by omega) (by rw [hnext.2.2.1, hMk]; omega)
        · exact hmiss (L_C (M_mid 7 (k + 1)) + 2) (by omega) (by rw [hnext.2.1, hMk]; omega)
        · exact hmiss (L_C (M_mid 7 (k + 1)) + 1) (by omega) (by rw [hnext.1, hMk]; omega)
      · have hsp_f : isUnivSpillT4 rem = false := Bool.eq_false_iff.mpr hsp
        have hLC_pos : 1 ≤ L_C (M_mid 7 k) := by
          have := L_C_M_mid_ge 7 k (by decide) (by omega); omega
        by_cases hvk : val2 k < 10
        · have hmin : Nat.min (val2 k) 10 = val2 k := Nat.min_eq_left (by omega)
          rw [hmin] at hfalse
          have hfh := cert_T4_fin_hits_all (val2 k) hvk
          unfold checkT4FinHits at hfh
          have hhit := allPow2_spec 7 0 _ hfh (rem - 1) (Nat.zero_le _) (by omega)
          dsimp only at hhit
          rw [show rem - 1 + 1 = rem by omega, hfalse] at hhit
          simp only [Bool.false_eq_true, ↓reduceIte] at hhit
          rw [hsp_f] at hhit
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhit
          set j := hitFinT4 (val2 k) (rem - 1)
          exact hmiss (L_C (M_mid 7 k) + j) (by omega)
            (by rw [hT4_prof k hk j hhit.1, specT4_evalBlock_fin _ _ hvk, hhit.2, hMk]; omega)
        · have hvk10 : 10 ≤ val2 k := by omega
          have hmin : Nat.min (val2 k) 10 = 10 := Nat.min_eq_right hvk10
          rw [hmin] at hfalse
          have hih := cert_T4_inf_hits
          unfold checkT4InfHits at hih
          have hhit := allPow2_spec 7 0 _ hih (rem - 1) (Nat.zero_le _) (by omega)
          dsimp only at hhit
          rw [show rem - 1 + 1 = rem by omega, hfalse] at hhit
          simp only [Bool.false_eq_true, ↓reduceIte] at hhit
          rw [hsp_f] at hhit
          simp only [Bool.false_eq_true, ↓reduceIte] at hhit
          set w := hitInfT4 (rem - 1)
          by_cases hw1 : w < 124
          · rw [if_pos hw1, beq_iff_eq] at hhit
            exact hmiss (L_C (M_mid 7 k) + w) (by omega)
              (by rw [hT4_prof k hk w (by omega), specT4_evalBlock_infL _ _ hvk10 hw1, hhit, hMk]; omega)
          · rw [if_neg hw1] at hhit
            by_cases hw2 : w = 124
            · rw [if_pos hw2, beq_iff_eq] at hhit
              exact hmiss (L_C (M_mid 7 k) + 124) (by omega)
                (by rw [hT4_prof k hk 124 (by omega),
                        specT4_evalBlock_infM _ _ hvk10 le_rfl (by omega), hMk]; omega)
            · rw [if_neg hw2] at hhit
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhit
              rcases hhit with ⟨⟨hw_lo, hw_hi⟩, hw_eq⟩
              set i := w - 128
              set j := 129 + val2 k + i
              exact hmiss (L_C (M_mid 7 k) + j) (by omega)
                (by rw [hT4_prof k hk j (by omega),
                        specT4_evalBlock_infR _ _ hvk10 (by omega),
                        show j - (129 + val2 k) = i by omega, hw_eq, hMk]; omega)
    · intro htrue
      have hnot_sp : isUnivSpillT4 rem = false := by
        by_cases hvk : val2 k < 10
        · have hmin : Nat.min (val2 k) 10 = val2 k := Nat.min_eq_left (by omega)
          rw [hmin] at htrue
          have hfh := cert_T4_fin_hits_all (val2 k) hvk
          unfold checkT4FinHits at hfh
          have hhit := allPow2_spec 7 0 _ hfh (rem - 1) (Nat.zero_le _) (by omega)
          dsimp only at hhit
          rw [show rem - 1 + 1 = rem by omega, htrue] at hhit
          simp only [↓reduceIte, Bool.not_eq_true'] at hhit; exact hhit
        · have hmin : Nat.min (val2 k) 10 = 10 := Nat.min_eq_right (by omega)
          rw [hmin] at htrue
          have hih := cert_T4_inf_hits
          unfold checkT4InfHits at hih
          have hhit := allPow2_spec 7 0 _ hih (rem - 1) (Nat.zero_le _) (by omega)
          dsimp only at hhit
          rw [show rem - 1 + 1 = rem by omega, htrue] at hhit
          simp only [↓reduceIte, Bool.not_eq_true'] at hhit; exact hhit
      obtain ⟨hrem2, hrem6, hrem8, hrem124, hrem126, hrem128⟩ := isUnivSpillT4_eq_false hnot_sp
      intro n hn1 heq
      by_cases hle : n ≤ 383
      · rw [hT4_base n hn1 (by omega), hMk] at heq
        obtain ⟨_, _, _, _, hsp⟩ := hBaseProp n hn1 hle
        have hgt192 : ¬ (initT4 n ≤ 192) := by omega
        rw [if_neg hgt192] at hsp
        rcases hsp with h194 | h198 | h200 <;> omega
      · obtain ⟨m, hm, hlo, hhi⟩ := t4_block_cover n (by omega)
        have hstep_m := L_C_M_mid_succ 7 m (by decide) (by omega)
        rw [h128] at hstep_m
        set j := n - L_C (M_mid 7 m)
        rw [show n = L_C (M_mid 7 m) + j by omega, hT4_prof m hm j (by omega), hMk] at heq
        obtain ⟨hp60, hp200, _, _, hsp⟩ := hLeafValProp (val2 m) j (by omega)
        have hm_cases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
        rcases hm_cases with rfl | rfl | rfl
        · have hgt192 : ¬ (specT4.evalBlock (val2 (k - 1)) j ≤ 192) := by omega
          rw [if_neg (by omega), if_neg hgt192] at hsp
          rcases hsp with h194 | h198 | h200 <;> omega
        · rw [if_neg (by omega), if_pos (by omega),
              show specT4.evalBlock (val2 m) j - 64 = rem by omega, htrue] at hsp
          exact Bool.noConfusion hsp
        · have hle64 : specT4.evalBlock (val2 (k + 1)) j ≤ 64 := by omega
          rw [if_pos hle64] at hsp
          rcases hsp with h60 | h62 | h64' <;> omega
  have hMissLeafCard : ∀ c,
      (∑ idx ∈ Finset.Ico 0 128, if isMissT4Leaf c (idx + 1) then 1 else 0) = missCountT4 c := by
    intro c
    have hsum7 := sumPow2_eq_finset_sum 7 0 (fun idx => if isMissT4Leaf c (idx + 1) then 1 else 0)
    rw [zero_add, show 2 ^ 7 = 128 by norm_num] at hsum7
    rw [← hsum7]
    by_cases hc : c < 10
    · have ha := cert_T4_fin_counts_all c hc
      unfold checkT4FinCounts at ha
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      exact ha.1
    · have hc_eq : ∀ idx, isMissT4Leaf c (idx + 1) = isMissT4Leaf 10 (idx + 1) := by
        intro idx; unfold isMissT4Leaf
        rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
      have hcongr : sumPow2 7 0 (fun idx => if isMissT4Leaf c (idx + 1) then 1 else 0) =
          sumPow2 7 0 (fun idx => if isMissT4Leaf 10 (idx + 1) then 1 else 0) := by
        rw [sumPow2_eq_finset_sum, sumPow2_eq_finset_sum]
        refine Finset.sum_congr rfl fun idx _ => by rw [hc_eq idx]
      have hmc : missCountT4 c = missCountT4 10 := by
        rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
      rw [hcongr, hmc]; exact cert_T4_inf_miss_card
  have hMissCardK : ∀ K, 2 ≤ K →
      ((Finset.Icc 1 (M_mid 7 K)).filter (fun val => ∀ n, 1 ≤ n → T4 n ≠ val)).card =
        43 + ∑ k ∈ Finset.Ico 2 K, missCountT4 (Nat.min (val2 k) 10) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      have hM2 : M_mid 7 2 = 192 := by decide
      have hzero_sum : (∑ k ∈ Finset.Ico 2 2, missCountT4 (Nat.min (val2 k) 10)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp only [Finset.mem_Ico] at hx; omega
      rw [hM2, hzero_sum, add_zero, Finset.card_filter]
      have h1 : (∑ val ∈ Finset.Icc 1 192, if ∀ n, 1 ≤ n → T4 n ≠ val then 1 else 0) =
          ∑ idx ∈ Finset.Ico 0 256, if idx < 192 then (if isMissInitT4 (idx + 1) then 1 else 0) else 0 := by
        have hsplit : Finset.Ico 0 256 = Finset.Ico 0 192 ∪ Finset.Ico 192 256 := by
          ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico 0 192) (Finset.Ico 192 256) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : (∑ idx ∈ Finset.Ico 192 256,
            if idx < 192 then (if isMissInitT4 (idx + 1) then 1 else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun idx hi => by simp only [Finset.mem_Ico] at hi; rw [if_neg (by omega)]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun val _ => val - 1) ?_ ?_ ?_ ?_
        · intro val hv; simp only [Finset.mem_Icc] at hv; simp only [Finset.mem_Ico]; omega
        · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro idx hi; simp only [Finset.mem_Ico] at hi
          exact ⟨idx + 1, Finset.mem_Icc.mpr (by omega), by dsimp only; omega⟩
        · intro val hv; simp only [Finset.mem_Icc] at hv
          dsimp only
          rw [if_pos (show val - 1 < 192 by omega), show val - 1 + 1 = val by omega, hMissBase val hv.1 hv.2]
          by_cases hm : isMissInitT4 val = true <;> simp [hm]
      rw [h1]
      have hs8 := sumPow2_eq_finset_sum 8 0 (fun idx =>
        if idx < 192 then (if isMissInitT4 (idx + 1) then 1 else 0) else 0)
      rw [zero_add, show 2 ^ 8 = 256 by norm_num] at hs8
      rw [← hs8]; exact cert_T4_base_miss_card
    | succ K hK ih =>
      have hM_step : M_mid 7 (K + 1) = M_mid 7 K + 128 := by
        rw [M_mid_eq_mul_add 7 K (by decide) (by omega),
            M_mid_eq_mul_add 7 (K + 1) (by decide) (by omega)]
        norm_num; omega
      have hM_pos : 1 ≤ M_mid 7 K := by
        rw [M_mid_eq_mul_add 7 K (by decide) (by omega)]; norm_num
      have hsplit : Finset.Icc 1 (M_mid 7 (K + 1)) =
          Finset.Icc 1 (M_mid 7 K) ∪ Finset.Icc (M_mid 7 K + 1) (M_mid 7 (K + 1)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (M_mid 7 K))
          (Finset.Icc (M_mid 7 K + 1) (M_mid 7 (K + 1))) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
      have hblk_card : ((Finset.Icc (M_mid 7 K + 1) (M_mid 7 (K + 1))).filter
          (fun val => ∀ n, 1 ≤ n → T4 n ≠ val)).card = missCountT4 (Nat.min (val2 K) 10) := by
        rw [Finset.card_filter, ← hMissLeafCard (Nat.min (val2 K) 10)]
        refine Finset.sum_bij (fun val _ => val - M_mid 7 K - 1) ?_ ?_ ?_ ?_
        · intro val hv; simp only [Finset.mem_Icc] at hv; simp only [Finset.mem_Ico]; omega
        · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro idx hi; simp only [Finset.mem_Ico] at hi
          exact ⟨M_mid 7 K + (idx + 1), Finset.mem_Icc.mpr (by omega), by dsimp only; omega⟩
        · intro val hv; simp only [Finset.mem_Icc] at hv
          set rem := val - M_mid 7 K
          rw [show val - M_mid 7 K - 1 + 1 = rem by omega,
              show val = M_mid 7 K + rem by omega,
              hMissBlk K hK rem (by omega) (by omega)]
          by_cases hm : isMissT4Leaf (Nat.min (val2 K) 10) rem = true <;> simp [hm]
      have hcon := Finset.sum_Ico_consecutive
        (fun k => missCountT4 (Nat.min (val2 k) 10)) hK (by omega : K ≤ K + 1)
      have hsing : Finset.Ico K (K + 1) = {K} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hsing, Finset.sum_singleton] at hcon
      dsimp only at hcon
      rw [hblk_card, ← hcon]; omega
  have hMissCardQ : ∀ Q,
      ((Finset.Icc 1 (192 + 131072 * Q)).filter (fun val => ∀ n, 1 ≤ n → T4 n ≠ val)).card =
        43 + 31752 * Q := by
    intro Q
    have hMQ : M_mid 7 (2 + 1024 * Q) = 192 + 131072 * Q := by
      unfold M_mid; norm_num; omega
    rw [← hMQ, hMissCardK (2 + 1024 * Q) (by omega)]
    have hsumQ : (∑ k ∈ Finset.Ico 2 (2 + 1024 * Q), missCountT4 (Nat.min (val2 k) 10)) = 31752 * Q := by
      clear hMQ
      induction Q with
      | zero =>
        rw [mul_zero]
        exact Finset.sum_eq_zero fun x hx => by simp only [Finset.mem_Ico] at hx; omega
      | succ Q ihQ =>
        have hcon := Finset.sum_Ico_consecutive
          (fun k => missCountT4 (Nat.min (val2 k) 10))
          (by omega : 2 ≤ 2 + 1024 * Q) (by omega : 2 + 1024 * Q ≤ 2 + 1024 * (Q + 1))
        rw [← hcon, ihQ]
        have hshift : (∑ k ∈ Finset.Ico (2 + 1024 * Q) (2 + 1024 * (Q + 1)),
            missCountT4 (Nat.min (val2 k) 10)) = 31752 := by
          have hbij : (∑ k ∈ Finset.Ico (2 + 1024 * Q) (2 + 1024 * (Q + 1)),
              missCountT4 (Nat.min (val2 k) 10)) =
              ∑ s ∈ Finset.Ico 0 (2 ^ 10), missCountT4 (Nat.min (val2 ((2 + 1024 * Q) + s)) 10) := by
            refine Finset.sum_bij (fun k _ => k - (2 + 1024 * Q)) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; norm_num; omega
            · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Ico] at ha hb; omega
            · intro s hs; simp only [Finset.mem_Ico] at hs
              exact ⟨2 + 1024 * Q + s, Finset.mem_Ico.mpr (by norm_num at hs; omega), by dsimp only; omega⟩
            · intro k hk; simp only [Finset.mem_Ico] at hk
              rw [show 2 + 1024 * Q + (k - (2 + 1024 * Q)) = k by omega]
          rw [hbij, sum_Ico_shift_val2_cap 10 (2 + 1024 * Q) (by omega) missCountT4, cert_T4_dyadic_miss]
        rw [hshift]; ring
    rw [hsumQ]
  have hDescBlk : ∀ k, 2 ≤ k →
      ((Finset.Ioc (L_C (M_mid 7 k)) (L_C (M_mid 7 (k + 1)))).filter
        (fun n => T4 n < T4 (n - 1))).card = descCountT4 (Nat.min (val2 k) 10) := by
    intro k hk
    have hstep := L_C_M_mid_succ 7 k (by decide) (by omega)
    have h128 : 2 ^ 7 = 128 := by norm_num
    rw [h128] at hstep
    rw [Finset.card_filter]
    have hreindex : (∑ n ∈ Finset.Ioc (L_C (M_mid 7 k)) (L_C (M_mid 7 (k + 1))),
        if T4 n < T4 (n - 1) then 1 else 0) =
        ∑ j ∈ Finset.Ico 1 (256 + val2 k),
          if specT4.evalBlock (val2 k) j < specT4.evalBlock (val2 k) (j - 1) then 1 else 0 := by
      refine Finset.sum_bij (fun n _ => n - L_C (M_mid 7 k)) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_Ico]; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Ioc] at ha hb; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact ⟨L_C (M_mid 7 k) + j, Finset.mem_Ioc.mpr (by omega), by dsimp only; omega⟩
      · intro n hn; simp only [Finset.mem_Ioc] at hn
        dsimp only
        set j := n - L_C (M_mid 7 k)
        have h1 := hT4_prof k hk j (by omega)
        have h2 := hT4_prof k hk (j - 1) (by omega)
        conv_lhs => rw [show n = L_C (M_mid 7 k) + j by omega,
            show L_C (M_mid 7 k) + j - 1 = L_C (M_mid 7 k) + (j - 1) by omega, h1, h2]
        by_cases hlt : specT4.evalBlock (val2 k) j < specT4.evalBlock (val2 k) (j - 1)
        · rw [if_pos (by omega), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt]
    rw [hreindex]
    by_cases hvk : val2 k < 10
    · have hmin : Nat.min (val2 k) 10 = val2 k := Nat.min_eq_left (by omega)
      rw [hmin]
      have ha := cert_T4_fin_counts_all (val2 k) hvk
      unfold checkT4FinCounts at ha
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      have hsum9 := sumPow2_eq_finset_sum 9 0 (fun j =>
        if 1 ≤ j then (if j ≤ 255 + val2 k then
          (if specT4.finLeaf (val2 k) j < specT4.finLeaf (val2 k) (j - 1) then 1 else 0) else 0) else 0)
      rw [zero_add, show 2 ^ 9 = 512 by norm_num] at hsum9
      rw [← ha.2, hsum9]
      have hsplit : Finset.Ico 0 512 =
          Finset.Ico 0 1 ∪ (Finset.Ico 1 (256 + val2 k) ∪ Finset.Ico (256 + val2 k) 512) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.Ico 0 1)
          (Finset.Ico 1 (256 + val2 k) ∪ Finset.Ico (256 + val2 k) 512) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
      have hd2 : Disjoint (Finset.Ico 1 (256 + val2 k)) (Finset.Ico (256 + val2 k) 512) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
      have hz1 : (∑ j ∈ Finset.Ico 0 1,
          if 1 ≤ j then (if j ≤ 255 + val2 k then
            (if specT4.finLeaf (val2 k) j < specT4.finLeaf (val2 k) (j - 1) then 1 else 0) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp only [Finset.mem_Ico] at hj; rw [if_neg (by omega)]
      have hz2 : (∑ j ∈ Finset.Ico (256 + val2 k) 512,
          if 1 ≤ j then (if j ≤ 255 + val2 k then
            (if specT4.finLeaf (val2 k) j < specT4.finLeaf (val2 k) (j - 1) then 1 else 0) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          simp only [Finset.mem_Ico] at hj; rw [if_pos (by omega), if_neg (by omega)]
      rw [hz1, hz2, zero_add, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [if_pos hj.1, if_pos (show j ≤ 255 + val2 k by omega),
          specT4_evalBlock_fin _ _ hvk, specT4_evalBlock_fin _ _ hvk]
    · have hvk10 : 10 ≤ val2 k := by omega
      have hmin : Nat.min (val2 k) 10 = 10 := Nat.min_eq_right hvk10
      rw [hmin]
      have hc1 := Finset.sum_Ico_consecutive
        (fun j => if specT4.evalBlock (val2 k) j < specT4.evalBlock (val2 k) (j - 1) then 1 else 0)
        (by omega : 1 ≤ 124) (by omega : 124 ≤ 256 + val2 k)
      have hc2 := Finset.sum_Ico_consecutive
        (fun j => if specT4.evalBlock (val2 k) j < specT4.evalBlock (val2 k) (j - 1) then 1 else 0)
        (by omega : 124 ≤ 130 + val2 k) (by omega : 130 + val2 k ≤ 256 + val2 k)
      rw [← hc1, ← hc2]
      have hmid_zero : (∑ j ∈ Finset.Ico 124 (130 + val2 k),
          if specT4.evalBlock (val2 k) j < specT4.evalBlock (val2 k) (j - 1) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        by_cases hj124 : j = 124
        · subst hj124
          rw [specT4_evalBlock_infM _ _ hvk10 le_rfl (by omega),
              specT4_evalBlock_infL _ _ hvk10 (by omega),
              show specT4.infLeft 123 = 124 by decide]; simp
        · by_cases hjtop : j = 129 + val2 k
          · subst hjtop
            rw [specT4_evalBlock_infR _ _ hvk10 le_rfl, Nat.sub_self,
                show specT4.infRight 0 = 144 by decide,
                specT4_evalBlock_infM _ _ hvk10 (by omega) (by omega)]; simp
          · rw [specT4_evalBlock_infM _ _ hvk10 (by omega) (by omega),
                specT4_evalBlock_infM _ _ hvk10 (by omega) (by omega)]; simp
      rw [hmid_zero, zero_add]
      have hL_eq : (∑ j ∈ Finset.Ico 1 124,
          if specT4.evalBlock (val2 k) j < specT4.evalBlock (val2 k) (j - 1) then 1 else 0) =
          sumPow2 7 0 (fun j =>
            if 1 ≤ j then (if j < 124 then (if specT4.infLeft j < specT4.infLeft (j - 1) then 1 else 0) else 0) else 0) := by
        rw [sumPow2_eq_finset_sum, zero_add, show 2 ^ 7 = 128 by norm_num]
        have hsp : Finset.Ico 0 128 = Finset.Ico 0 1 ∪ (Finset.Ico 1 124 ∪ Finset.Ico 124 128) := by
          ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.Ico 0 1) (Finset.Ico 1 124 ∪ Finset.Ico 124 128) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
        have hd2 : Disjoint (Finset.Ico 1 124) (Finset.Ico 124 128) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hsp, Finset.sum_union hd1, Finset.sum_union hd2]
        have hz1 : (∑ j ∈ Finset.Ico 0 1,
            if 1 ≤ j then (if j < 124 then (if specT4.infLeft j < specT4.infLeft (j - 1) then 1 else 0) else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp only [Finset.mem_Ico] at hj; rw [if_neg (by omega)]
        have hz2 : (∑ j ∈ Finset.Ico 124 128,
            if 1 ≤ j then (if j < 124 then (if specT4.infLeft j < specT4.infLeft (j - 1) then 1 else 0) else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp only [Finset.mem_Ico] at hj; rw [if_pos (by omega), if_neg (by omega)]
        rw [hz1, hz2, zero_add, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        rw [if_pos hj.1, if_pos hj.2,
            specT4_evalBlock_infL _ _ hvk10 hj.2,
            specT4_evalBlock_infL _ _ hvk10 (by omega)]
      have hR_eq : (∑ j ∈ Finset.Ico (130 + val2 k) (256 + val2 k),
          if specT4.evalBlock (val2 k) j < specT4.evalBlock (val2 k) (j - 1) then 1 else 0) =
          sumPow2 7 0 (fun i =>
            if 1 ≤ i then (if i < 127 then (if specT4.infRight i < specT4.infRight (i - 1) then 1 else 0) else 0) else 0) := by
        rw [sumPow2_eq_finset_sum, zero_add, show 2 ^ 7 = 128 by norm_num]
        have hsp : Finset.Ico 0 128 = Finset.Ico 0 1 ∪ (Finset.Ico 1 127 ∪ Finset.Ico 127 128) := by
          ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.Ico 0 1) (Finset.Ico 1 127 ∪ Finset.Ico 127 128) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
        have hd2 : Disjoint (Finset.Ico 1 127) (Finset.Ico 127 128) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hsp, Finset.sum_union hd1, Finset.sum_union hd2]
        have hz1 : (∑ i ∈ Finset.Ico 0 1,
            if 1 ≤ i then (if i < 127 then (if specT4.infRight i < specT4.infRight (i - 1) then 1 else 0) else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp only [Finset.mem_Ico] at hi; rw [if_neg (by omega)]
        have hz2 : (∑ i ∈ Finset.Ico 127 128,
            if 1 ≤ i then (if i < 127 then (if specT4.infRight i < specT4.infRight (i - 1) then 1 else 0) else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp only [Finset.mem_Ico] at hi; rw [if_pos (by omega), if_neg (by omega)]
        rw [hz1, hz2, zero_add, add_zero]
        refine Finset.sum_bij (fun j _ => j - (129 + val2 k)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro i hi; simp only [Finset.mem_Ico] at hi
          exact ⟨129 + val2 k + i, Finset.mem_Ico.mpr (by omega), by dsimp only; omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          dsimp only
          set i := j - (129 + val2 k)
          rw [if_pos (show 1 ≤ i by omega), if_pos (show i < 127 by omega),
              specT4_evalBlock_infR _ _ hvk10 (by omega),
              specT4_evalBlock_infR _ _ hvk10 (by omega),
              show j - 1 - (129 + val2 k) = i - 1 by omega]
      rw [hL_eq, hR_eq]; exact cert_T4_inf_desc_card
  have hDescCardK : ∀ K, 2 ≤ K →
      ((Finset.Ioc 1 (L_C (M_mid 7 K))).filter (fun n => T4 n < T4 (n - 1))).card =
        132 + ∑ k ∈ Finset.Ico 2 K, descCountT4 (Nat.min (val2 k) 10) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      have hzero_sum : (∑ k ∈ Finset.Ico 2 2, descCountT4 (Nat.min (val2 k) 10)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp only [Finset.mem_Ico] at hx; omega
      rw [L_C_M_mid_7_2, hzero_sum, add_zero, Finset.card_filter]
      have hsum9 := sumPow2_eq_finset_sum 9 0 (fun n =>
        if 2 ≤ n then (if n ≤ 383 then (if initT4 n < initT4 (n - 1) then 1 else 0) else 0) else 0)
      rw [zero_add, show 2 ^ 9 = 512 by norm_num] at hsum9
      rw [← cert_T4_base_desc_card, hsum9]
      have hsp : Finset.Ico 0 512 = Finset.Ico 0 2 ∪ (Finset.Ioc 1 383 ∪ Finset.Ico 384 512) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
      have hd1 : Disjoint (Finset.Ico 0 2) (Finset.Ioc 1 383 ∪ Finset.Ico 384 512) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
      have hd2 : Disjoint (Finset.Ioc 1 383) (Finset.Ico 384 512) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Ioc, Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hd1, Finset.sum_union hd2]
      have hz1 : (∑ n ∈ Finset.Ico 0 2,
          if 2 ≤ n then (if n ≤ 383 then (if initT4 n < initT4 (n - 1) then 1 else 0) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by simp only [Finset.mem_Ico] at hn; rw [if_neg (by omega)]
      have hz2 : (∑ n ∈ Finset.Ico 384 512,
          if 2 ≤ n then (if n ≤ 383 then (if initT4 n < initT4 (n - 1) then 1 else 0) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by simp only [Finset.mem_Ico] at hn; rw [if_pos (by omega), if_neg (by omega)]
      rw [hz1, hz2, zero_add, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Ioc] at hn
      rw [if_pos (show 2 ≤ n by omega), if_pos hn.2,
          hT4_base n (by omega) (by omega), hT4_base (n - 1) (by omega) (by omega)]
    | succ K hK ih =>
      have hstep := L_C_M_mid_succ 7 K (by decide) (by omega)
      have hLC_ge := L_C_M_mid_ge 7 K (by decide) (by omega)
      have h128 : 2 ^ 7 = 128 := by norm_num
      rw [h128] at hstep hLC_ge
      have hsplit : Finset.Ioc 1 (L_C (M_mid 7 (K + 1))) =
          Finset.Ioc 1 (L_C (M_mid 7 K)) ∪ Finset.Ioc (L_C (M_mid 7 K)) (L_C (M_mid 7 (K + 1))) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc 1 (L_C (M_mid 7 K)))
          (Finset.Ioc (L_C (M_mid 7 K)) (L_C (M_mid 7 (K + 1)))) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih, hDescBlk K hK]
      have hcon := Finset.sum_Ico_consecutive
        (fun k => descCountT4 (Nat.min (val2 k) 10)) hK (by omega : K ≤ K + 1)
      have hsing : Finset.Ico K (K + 1) = {K} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hsing, Finset.sum_singleton] at hcon
      dsimp only at hcon
      rw [← hcon]; omega
  have hDescCardQ : ∀ Q,
      ((Finset.Ioc 1 (L_C (M_mid 7 (2 + 1024 * Q)))).filter (fun n => T4 n < T4 (n - 1))).card =
        132 + 87882 * Q ∧
      L_C (M_mid 7 (2 + 1024 * Q)) = 383 + 262144 * Q - popcount Q := by
    intro Q
    refine ⟨?_, L_C_M_mid_7_superperiod Q⟩
    rw [hDescCardK (2 + 1024 * Q) (by omega)]
    have hsumQ : (∑ k ∈ Finset.Ico 2 (2 + 1024 * Q), descCountT4 (Nat.min (val2 k) 10)) = 87882 * Q := by
      induction Q with
      | zero =>
        rw [mul_zero]
        exact Finset.sum_eq_zero fun x hx => by simp only [Finset.mem_Ico] at hx; omega
      | succ Q ihQ =>
        have hcon := Finset.sum_Ico_consecutive
          (fun k => descCountT4 (Nat.min (val2 k) 10))
          (by omega : 2 ≤ 2 + 1024 * Q) (by omega : 2 + 1024 * Q ≤ 2 + 1024 * (Q + 1))
        rw [← hcon, ihQ]
        have hshift : (∑ k ∈ Finset.Ico (2 + 1024 * Q) (2 + 1024 * (Q + 1)),
            descCountT4 (Nat.min (val2 k) 10)) = 87882 := by
          have hbij : (∑ k ∈ Finset.Ico (2 + 1024 * Q) (2 + 1024 * (Q + 1)),
              descCountT4 (Nat.min (val2 k) 10)) =
              ∑ s ∈ Finset.Ico 0 (2 ^ 10), descCountT4 (Nat.min (val2 ((2 + 1024 * Q) + s)) 10) := by
            refine Finset.sum_bij (fun k _ => k - (2 + 1024 * Q)) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; norm_num; omega
            · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Ico] at ha hb; omega
            · intro s hs; simp only [Finset.mem_Ico] at hs
              exact ⟨2 + 1024 * Q + s, Finset.mem_Ico.mpr (by norm_num at hs; omega), by dsimp only; omega⟩
            · intro k hk; simp only [Finset.mem_Ico] at hk
              rw [show 2 + 1024 * Q + (k - (2 + 1024 * Q)) = k by omega]
          rw [hbij, sum_Ico_shift_val2_cap 10 (2 + 1024 * Q) (by omega) descCountT4, cert_T4_dyadic_desc]
        rw [hshift]; ring
    rw [hsumQ]
  exact ⟨hT4, hT4_base, hT4_pos, hT4_lt, hLegal, hSP, hMissBase, hMissBlk, hMissCardQ,
         hDescBlk, hDescCardQ, hDev, hAtt96, hAttInf⟩

/-- Exakte gekürzte Bruchidentitäten für Fehlwert- (`3969/16384`) und Abstiegsdichte (`43941/131072`) von `T_4`. -/
theorem satz_T4_dichte_brueche :
    31752 * 16384 = 3969 * 131072 ∧ 87882 * 131072 = 43941 * 262144 := by
  decide


end Erdos422Phase4Rolle2

-- ============================================================================
-- Vektor 4B (Rolle 3 — Dynamik & RG: Conolly-Steigung, Q^(1)-Hexagon-Bulk & V_K-Reset)
-- ============================================================================

namespace Erdos422Phase4Rolle3

-- ============================================================================
-- TEIL 0: GRUNDBEGRIFFE (EIGENSTÄNDIG, OHNE REPO-IMPORTE)
-- ============================================================================

/-- Binäre Quersumme `s_2(n)`. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      (n + 1) % 2 + popcount ((n + 1) / 2)

/-- Exakte Conolly-Letztindex-Koordinate `L_C(M) = 2M - s_2(M) + 1`. -/
def L_C (M : ℕ) : ℕ := 2 * M - popcount M + 1

/-- Gekoppelte Hexagon-Norm auf `ℝ²`. -/
def hexNormR (x v : ℝ) : ℝ := max (|x|) (max (|v|) (|x + v|))

/-- Gekoppelte Hexagon-Norm auf `ℤ²`. -/
def hexNormZ (d v : ℤ) : ℤ := max (|d|) (max (|v|) (|d + v|))

/-- Lineare gekoppelte 1-Parameter-Übergangsabbildung `B(θ)(x, v) = (-θ x - v, θ x)`. -/
def stepB (θ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (-θ * w.1 - w.2, θ * w.1)

/-- Abstrakte Conolly-Hypothese (Basis + Rekursion). -/
def IsConolly (C : ℕ → ℕ) : Prop :=
  C 1 = 1 ∧ C 2 = 1 ∧ ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))

/-- Abstrakte `V_K`-Geodäten-Rekursion auf `Q^(1) = K(C)`. -/
def IsVKGeodesic (C Q1 VK : ℕ → ℕ) : Prop :=
  VK 1 = 1 ∧ VK 2 = 1 ∧
  ∀ n, 3 ≤ n → VK n = max (VK (n - 1)) (VK (n - Q1 (n - 1)) + C (n - Q1 (n - 2)))

-- ============================================================================
-- HILFSLEMMATA: POTENZEN, POPCOUNT-SUBADDITIVITÄT & CONOLLY-BASISALGEBRA
-- ============================================================================

private lemma two_pow_succ_eq (g : ℕ) : 2 ^ (g + 1) = 2 * 2 ^ g := by
  rw [pow_succ]; ring

private lemma two_pow_pred_mul (g : ℕ) (hg : 1 ≤ g) : 2 ^ g = 2 * 2 ^ (g - 1) := by
  have h := two_pow_succ_eq (g - 1)
  rwa [show g - 1 + 1 = g by omega] at h

private lemma popcount_eq (n : ℕ) (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => omega
  | succ k => simp [popcount]

private lemma popcount_two_mul (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => simp [popcount]
  | succ k =>
    rw [popcount_eq (2 * (k + 1)) (by omega)]
    have h1 : (2 * (k + 1)) % 2 = 0 := by omega
    have h2 : (2 * (k + 1)) / 2 = k + 1 := by omega
    rw [h1, h2, zero_add]

private lemma popcount_two_mul_add_one (m : ℕ) : popcount (2 * m + 1) = popcount m + 1 := by
  rw [popcount_eq (2 * m + 1) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]; omega

private lemma popcount_two_pow (k : ℕ) : popcount (2 ^ k) = 1 := by
  induction k with
  | zero => rw [pow_zero, popcount_eq 1 (by omega)]; simp [popcount]
  | succ k ih => rw [two_pow_succ_eq k, popcount_two_mul, ih]

private lemma popcount_two_pow_add (k m : ℕ) (hm_lt : m < 2 ^ k) :
    popcount (2 ^ k + m) = 1 + popcount m := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by simp at hm_lt; omega
    subst hm0; rw [add_zero, pow_zero, popcount_eq 1 (by omega)]
  | succ j ihj =>
    have hpj := two_pow_succ_eq j
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h2q : q + q = 2 * q := by ring
      rw [h2q] at hm_lt ⊢
      rw [show 2 ^ (j + 1) + 2 * q = 2 * (2 ^ j + q) by omega,
          popcount_two_mul, popcount_two_mul]
      exact ihj q (by omega)
    · rw [show 2 ^ (j + 1) + (2 * q + 1) = 2 * (2 ^ j + q) + 1 by omega,
          popcount_two_mul_add_one, popcount_two_mul_add_one]
      have := ihj q (by omega)
      omega

private lemma popcount_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ popcount n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [popcount_eq n (by omega)]
    by_cases hmod : n % 2 = 1
    · omega
    · have hdiv : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      have := ih (n / 2) hlt hdiv
      omega

private lemma popcount_le (n : ℕ) : popcount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [popcount]
    | succ k =>
      rw [popcount_eq (k + 1) (by omega)]
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have := ih ((k + 1) / 2) hlt
      omega

private lemma popcount_le_of_lt_two_pow (k n : ℕ) (h : n < 2 ^ k) : popcount n ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at h; omega
    subst hn0; simp [popcount]
  | succ k ih =>
    have hpk := two_pow_succ_eq k
    cases n with
    | zero => simp [popcount]
    | succ m =>
      rw [popcount_eq (m + 1) (by omega)]
      have hdiv : (m + 1) / 2 < 2 ^ k := by omega
      have := ih ((m + 1) / 2) hdiv
      omega

private lemma popcount_succ_le (n : ℕ) : popcount (n + 1) ≤ popcount n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h2q : q + q = 2 * q := by ring
      rw [h2q, popcount_two_mul_add_one, popcount_two_mul]
    · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, popcount_two_mul, popcount_two_mul_add_one]
      have := ih q (by omega)
      omega

private lemma popcount_add_le (a b : ℕ) : popcount (a + b) ≤ popcount a + popcount b := by
  have hgen : ∀ s a b, a + b = s → popcount (a + b) ≤ popcount a + popcount b := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hs
      by_cases ha0 : a = 0
      · subst ha0; simp [popcount]
      by_cases hb0 : b = 0
      · subst hb0; simp [popcount]
      rcases Nat.even_or_odd a with ⟨qa, rfl⟩ | ⟨qa, rfl⟩
      · have h2a : qa + qa = 2 * qa := by ring
        rw [h2a] at ha0 hs ⊢
        rcases Nat.even_or_odd b with ⟨qb, rfl⟩ | ⟨qb, rfl⟩
        · have h2b : qb + qb = 2 * qb := by ring
          rw [h2b] at hb0 hs ⊢
          rw [show 2 * qa + 2 * qb = 2 * (qa + qb) by omega,
              popcount_two_mul, popcount_two_mul, popcount_two_mul]
          exact ih (qa + qb) (by omega) qa qb rfl
        · rw [show 2 * qa + (2 * qb + 1) = 2 * (qa + qb) + 1 by omega,
              popcount_two_mul_add_one, popcount_two_mul, popcount_two_mul_add_one]
          have := ih (qa + qb) (by omega) qa qb rfl
          omega
      · rcases Nat.even_or_odd b with ⟨qb, rfl⟩ | ⟨qb, rfl⟩
        · have h2b : qb + qb = 2 * qb := by ring
          rw [h2b] at hb0 hs ⊢
          rw [show (2 * qa + 1) + 2 * qb = 2 * (qa + qb) + 1 by omega,
              popcount_two_mul_add_one, popcount_two_mul_add_one, popcount_two_mul]
          have := ih (qa + qb) (by omega) qa qb rfl
          omega
        · rw [show (2 * qa + 1) + (2 * qb + 1) = 2 * (qa + qb + 1) by omega,
              popcount_two_mul, popcount_two_mul_add_one, popcount_two_mul_add_one]
          have h1 := popcount_succ_le (qa + qb)
          have h2 := ih (qa + qb) (by omega) qa qb rfl
          omega
  exact hgen (a + b) a b rfl

/-- Vollständige eigenständige Conolly-Kernalgebra: Potenzen, Block-Shift, Langsamkeit,
    dyadische Abweichung und exakte `L_C`-Inversion `C n ≤ M ↔ n ≤ L_C M`. -/
private lemma conolly_core_algebra (C : ℕ → ℕ) (hC : IsConolly C) :
    (∀ g, 1 ≤ g → C (2 ^ g) = 2 ^ (g - 1)) ∧
    (∀ g r, 1 ≤ g → 1 ≤ r → r < 2 ^ g → C (2 ^ g + r) = 2 ^ (g - 1) + C (r + 1)) ∧
    (∀ n, 2 ≤ n → C (n - 1) ≤ C n ∧ C n ≤ C (n - 1) + 1) ∧
    (∀ g n, 1 ≤ g → 2 ^ g ≤ n → n < 2 ^ (g + 1) → n ≤ 2 * C n ∧ 2 * C n ≤ n + g) ∧
    (∀ M, 1 ≤ M → ∀ n, 1 ≤ n → (C n ≤ M ↔ n ≤ L_C M)) := by
  have hC1 : C 1 = 1 := hC.1
  have hC2 : C 2 = 1 := hC.2.1
  have hC3 : C 3 = 2 := by
    have := hC.2.2 3 (by omega)
    simp [hC1, hC2] at this; exact this
  -- Hauptinduktion über Schalenindex g ≥ 1
  have hshell : ∀ g, 1 ≤ g →
      (∀ j, 1 ≤ j → j ≤ g → C (2 ^ j) = 2 ^ (j - 1)) ∧
      (∀ j r, 1 ≤ j → j ≤ g → 1 ≤ r → r < 2 ^ j → C (2 ^ j + r) = 2 ^ (j - 1) + C (r + 1)) ∧
      (∀ n, 2 ≤ n → n < 2 ^ (g + 1) → C (n - 1) ≤ C n ∧ C n ≤ C (n - 1) + 1) ∧
      (∀ j n, 1 ≤ j → j ≤ g → 2 ^ j ≤ n → n < 2 ^ (j + 1) → n ≤ 2 * C n ∧ 2 * C n ≤ n + j) := by
    intro g hg
    induction g with
    | zero => omega
    | succ g ih =>
      by_cases hg0 : g = 0
      · subst hg0
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j hj1 hj2
          have hj : j = 1 := by omega
          subst hj; simpa using hC2
        · intro j r hj1 hj2 hr1 hr2
          have hj : j = 1 := by omega
          subst hj
          have hr : r = 1 := by omega
          subst hr; norm_num; rw [hC3, hC2]
        · intro n hn1 hn2
          have hcases : n = 2 ∨ n = 3 := by omega
          rcases hcases with rfl | rfl <;> simp [hC1, hC2, hC3]
        · intro j n hj1 hj2 hn1 hn2
          have hj : j = 1 := by omega
          subst hj
          have hcases : n = 2 ∨ n = 3 := by omega
          rcases hcases with rfl | rfl <;> simp [hC2, hC3]
      · obtain ⟨ih_pow, ih_shift, ih_slow, ih_dev⟩ := ih (by omega)
        have hpg := two_pow_succ_eq g
        have hpg1 := two_pow_succ_eq (g + 1)
        have hpg_pred := two_pow_pred_mul g (by omega)
        have h2g_ge2 : 2 ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
        -- Hilfsfakt: C m ≤ m - 1 für 2 ≤ m < 2^(g+1)
        have hC_lt_self : ∀ m, 2 ≤ m → m < 2 ^ (g + 1) → C m ≤ m - 1 := by
          intro m hm1 hm2
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm1
          induction t with
          | zero => simp [hC2]
          | succ t iht =>
            have hs := (ih_slow (2 + t + 1) (by omega) (by omega)).2
            rw [show 2 + t + 1 - 1 = 2 + t by omega] at hs
            have hprev := iht (by omega)
            rw [show 2 + (t + 1) = 2 + t + 1 by omega]; omega
        -- Hilfsfakt: C(2^(g+1) - 1) = 2^g
        have hC_top1 : C (2 ^ (g + 1) - 1) = 2 ^ g := by
          have h1 := ih_shift g (2 ^ g - 1) (by omega) le_rfl (by omega) (by omega)
          rw [show 2 ^ g + (2 ^ g - 1) = 2 ^ (g + 1) - 1 by omega,
              show 2 ^ g - 1 + 1 = 2 ^ g by omega, ih_pow g (by omega) le_rfl] at h1
          omega
        -- Hilfsfakt: C(2^(g+1)) = 2^g
        have hC_next_pow : C (2 ^ (g + 1)) = 2 ^ g := by
          have hrec := hC.2.2 (2 ^ (g + 1)) (by omega)
          by_cases hg1 : g = 1
          · subst hg1; norm_num at hrec ⊢; rw [hC3, hC2] at hrec; norm_num at hrec; rw [hC2] at hrec; omega
          · have h2g_ge4 : 4 ≤ 2 ^ g := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hC_top2 : C (2 ^ (g + 1) - 2) = 2 ^ g := by
              have h1 := ih_shift g (2 ^ g - 2) (by omega) le_rfl (by omega) (by omega)
              rw [show 2 ^ g + (2 ^ g - 2) = 2 ^ (g + 1) - 2 by omega,
                  show 2 ^ g - 2 + 1 = 2 ^ g - 1 by omega] at h1
              have hC_prev_top : C (2 ^ g - 1) = 2 ^ (g - 1) := by
                have h2 := ih_shift (g - 1) (2 ^ (g - 1) - 1) (by omega) (by omega) (by omega) (by omega)
                rw [show 2 ^ (g - 1) + (2 ^ (g - 1) - 1) = 2 ^ g - 1 by omega,
                    show 2 ^ (g - 1) - 1 + 1 = 2 ^ (g - 1) by omega,
                    ih_pow (g - 1) (by omega) (by omega)] at h2
                have hpp := two_pow_pred_mul (g - 1) (by omega)
                omega
              rw [hC_prev_top] at h1; omega
            have hC_prev_top : C (2 ^ g - 1) = 2 ^ (g - 1) := by
              have h2 := ih_shift (g - 1) (2 ^ (g - 1) - 1) (by omega) (by omega) (by omega) (by omega)
              rw [show 2 ^ (g - 1) + (2 ^ (g - 1) - 1) = 2 ^ g - 1 by omega,
                  show 2 ^ (g - 1) - 1 + 1 = 2 ^ (g - 1) by omega,
                  ih_pow (g - 1) (by omega) (by omega)] at h2
              have hpp := two_pow_pred_mul (g - 1) (by omega)
              omega
            rw [hC_top1, show 2 ^ (g + 1) - 2 = 2 ^ (g + 1) - 2 from rfl] at hrec
            have hsub2 : 2 ^ (g + 1) - 2 = 2 ^ (g + 1) - 2 := rfl
            rw [hC_top2] at hrec
            rw [show 2 ^ (g + 1) - 2 ^ g = 2 ^ g by omega,
                show 2 ^ (g + 1) - 1 - 2 ^ g = 2 ^ g - 1 by omega,
                ih_pow g (by omega) le_rfl, hC_prev_top] at hrec
            omega
        -- Hilfsfakt: Block-Shift für j = g + 1
        have hshift_next : ∀ r, 1 ≤ r → r < 2 ^ (g + 1) → C (2 ^ (g + 1) + r) = 2 ^ g + C (r + 1) := by
          intro r
          induction r using Nat.strong_induction_on with
          | h r ihr =>
            intro hr1 hr2
            by_cases hr_eq1 : r = 1
            · subst hr_eq1
              have hrec := hC.2.2 (2 ^ (g + 1) + 1) (by omega)
              rw [show 2 ^ (g + 1) + 1 - 1 = 2 ^ (g + 1) by omega,
                  show 2 ^ (g + 1) + 1 - 2 = 2 ^ (g + 1) - 1 by omega,
                  hC_next_pow, hC_top1,
                  show 2 ^ (g + 1) + 1 - 2 ^ g = 2 ^ g + 1 by omega,
                  show 2 ^ (g + 1) - 2 ^ g = 2 ^ g by omega,
                  ih_shift g 1 (by omega) le_rfl le_rfl (by omega),
                  ih_pow g (by omega) le_rfl] at hrec
              rw [show 1 + 1 = 2 by omega] at hrec ⊢; omega
            by_cases hr_eq2 : r = 2
            · subst hr_eq2
              have hrec := hC.2.2 (2 ^ (g + 1) + 2) (by omega)
              have h1 := ihr 1 (by omega) le_rfl (by omega)
              rw [show 2 ^ (g + 1) + 2 - 1 = 2 ^ (g + 1) + 1 by omega,
                  show 2 ^ (g + 1) + 2 - 2 = 2 ^ (g + 1) by omega,
                  h1, hC_next_pow, show 1 + 1 = 2 by omega, hC2,
                  show 2 ^ (g + 1) + 2 - (2 ^ g + 1) = 2 ^ g + 1 by omega,
                  show 2 ^ (g + 1) + 1 - 2 ^ g = 2 ^ g + 1 by omega,
                  ih_shift g 1 (by omega) le_rfl le_rfl (by omega)] at hrec
              rw [show 1 + 1 = 2 by omega, hC2] at hrec
              rw [show 2 + 1 = 3 by omega, hC3]; omega
            · -- Kernfall 3 ≤ r < 2^(g+1)
              have hr3 : 3 ≤ r := by omega
              have hrec := hC.2.2 (2 ^ (g + 1) + r) (by omega)
              have h1 := ihr (r - 1) (by omega) (by omega) (by omega)
              have h2 := ihr (r - 2) (by omega) (by omega) (by omega)
              rw [show 2 ^ (g + 1) + r - 1 = 2 ^ (g + 1) + (r - 1) by omega,
                  show 2 ^ (g + 1) + r - 2 = 2 ^ (g + 1) + (r - 2) by omega,
                  h1, h2, show r - 1 + 1 = r by omega, show r - 2 + 1 = r - 1 by omega] at hrec
              -- Schranken für r - C r und r - 1 - C (r - 1) in [1, 2^g - 1]
              have hCr_lt : C r ≤ r - 1 := hC_lt_self r (by omega) hr2
              have hCr1_lt : C (r - 1) ≤ r - 2 := hC_lt_self (r - 1) (by omega) (by omega)
              have hsub_a_lt : r - C r < 2 ^ g := by
                by_cases hlt : r < 2 ^ g
                · omega
                · have := (ih_dev g r (by omega) le_rfl (by omega) hr2).1; omega
              have hsub_b_lt : r - 1 - C (r - 1) < 2 ^ g := by
                by_cases hlt : r - 1 < 2 ^ g
                · omega
                · have := (ih_dev g (r - 1) (by omega) le_rfl (by omega) (by omega)).1; omega
              have ha_eq : 2 ^ (g + 1) + r - (2 ^ g + C r) = 2 ^ g + (r - C r) := by omega
              have hb_eq : 2 ^ (g + 1) + (r - 1) - (2 ^ g + C (r - 1)) = 2 ^ g + (r - 1 - C (r - 1)) := by omega
              rw [ha_eq, hb_eq,
                  ih_shift g (r - C r) (by omega) le_rfl (by omega) hsub_a_lt,
                  ih_shift g (r - 1 - C (r - 1)) (by omega) le_rfl (by omega) hsub_b_lt] at hrec
              have hC_rp1 := hC.2.2 (r + 1) (by omega)
              rw [show r + 1 - 1 = r by omega, show r + 1 - 2 = r - 1 by omega] at hC_rp1
              rw [show r - C r + 1 = r + 1 - C r by omega,
                  show r - 1 - C (r - 1) + 1 = r - C (r - 1) by omega] at hrec
              omega
        -- Nun die vier neuen Induktionsbehauptungen für g + 1 zusammensetzen
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j hj1 hj2
          by_cases hjeq : j = g + 1
          · subst hjeq; simpa using hC_next_pow
          · exact ih_pow j hj1 (by omega)
        · intro j r hj1 hj2 hr1 hr2
          by_cases hjeq : j = g + 1
          · subst hjeq; simpa using hshift_next r hr1 hr2
          · exact ih_shift j r hj1 (by omega) hr1 hr2
        · intro n hn1 hn2
          by_cases hlt : n < 2 ^ (g + 1)
          · exact ih_slow n hn1 hlt
          · by_cases heq0 : n = 2 ^ (g + 1)
            · subst heq0; rw [hC_next_pow, hC_top1]; omega
            · by_cases heq1 : n = 2 ^ (g + 1) + 1
              · subst heq1
                rw [show 2 ^ (g + 1) + 1 - 1 = 2 ^ (g + 1) by omega,
                    hshift_next 1 le_rfl (by omega), hC_next_pow,
                    show 1 + 1 = 2 by omega, hC2]; omega
              · set r := n - 2 ^ (g + 1)
                have hr2 : 2 ≤ r := by omega
                have hr_lt : r < 2 ^ (g + 1) := by omega
                have hn_eq : n = 2 ^ (g + 1) + r := by omega
                have hn1_eq : n - 1 = 2 ^ (g + 1) + (r - 1) := by omega
                rw [hn1_eq, hn_eq, hshift_next r (by omega) hr_lt,
                    hshift_next (r - 1) (by omega) (by omega), show r - 1 + 1 = r by omega]
                by_cases hr_top : r + 1 = 2 ^ (g + 1)
                · rw [hr_top, hC_next_pow, show r = 2 ^ (g + 1) - 1 by omega, hC_top1]; omega
                · have hs := ih_slow (r + 1) (by omega) (by omega)
                  rw [show r + 1 - 1 = r by omega] at hs; omega
        · intro j n hj1 hj2 hn1 hn2
          by_cases hjeq : j = g + 1
          · subst hjeq
            by_cases hn0 : n = 2 ^ (g + 1)
            · subst hn0; rw [hC_next_pow]; omega
            · set r := n - 2 ^ (g + 1)
              have hr1 : 1 ≤ r := by omega
              have hr_lt : r < 2 ^ (g + 1) := by omega
              have hn_eq : n = 2 ^ (g + 1) + r := by omega
              rw [hn_eq, hshift_next r hr1 hr_lt]
              have hm_bound : r ≤ 2 * C (r + 1) ∧ 2 * C (r + 1) ≤ r + g + 1 := by
                by_cases htop : r + 1 = 2 ^ (g + 1)
                · rw [htop, hC_next_pow]; omega
                · set k := Nat.log 2 (r + 1)
                  have hk1 : 1 ≤ k := by
                    have : Nat.log 2 2 ≤ Nat.log 2 (r + 1) := Nat.log_mono_right (by omega)
                    have hlog2 : Nat.log 2 2 = 1 := by norm_num
                    omega
                  have hkle : k ≤ g := by
                    have : Nat.log 2 (r + 1) < g + 1 := Nat.log_lt_of_lt_pow (by omega) (by omega)
                    omega
                  have hk_lo : 2 ^ k ≤ r + 1 := Nat.pow_log_le_self 2 (by omega)
                  have hk_hi : r + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (r + 1)
                  have hd := ih_dev k (r + 1) hk1 hkle hk_lo hk_hi
                  omega
              omega
          · exact ih_dev j n hj1 (by omega) hn1 hn2
  -- Die ersten vier Eigenschaften direkt aus hshell auslesen
  have hpow : ∀ g, 1 ≤ g → C (2 ^ g) = 2 ^ (g - 1) := fun g hg =>
    (hshell g hg).1 g hg le_rfl
  have hshift : ∀ g r, 1 ≤ g → 1 ≤ r → r < 2 ^ g → C (2 ^ g + r) = 2 ^ (g - 1) + C (r + 1) :=
    fun g r hg hr1 hr2 => (hshell g hg).2.1 g r hg le_rfl hr1 hr2
  have hslow : ∀ n, 2 ≤ n → C (n - 1) ≤ C n ∧ C n ≤ C (n - 1) + 1 := by
    intro n hn
    set g := Nat.log 2 n
    have hg1 : 1 ≤ g := by
      have : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right hn
      have hlog2 : Nat.log 2 2 = 1 := by norm_num
      omega
    have hlt : n < 2 ^ (g + 1) := Nat.lt_pow_succ_log_self (by decide) n
    exact (hshell g hg1).2.2.1 n hn hlt
  have hdev : ∀ g n, 1 ≤ g → 2 ^ g ≤ n → n < 2 ^ (g + 1) → n ≤ 2 * C n ∧ 2 * C n ≤ n + g :=
    fun g n hg h1 h2 => (hshell g hg).2.2.2 g n hg le_rfl h1 h2
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → C a ≤ C b := by
    intro a b ha hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => simp
    | succ t iht =>
      have hs := (hslow (a + t + 1) (by omega)).1
      rw [show a + t + 1 - 1 = a + t by omega] at hs
      rw [show a + (t + 1) = a + t + 1 by omega]; exact le_trans (iht (by omega)) hs
  -- Exakte L_C-Identität: C (L_C M) = M ∧ C (L_C M + 1) = M + 1
  have hLC_exact : ∀ M, 1 ≤ M → C (L_C M) = M ∧ C (L_C M + 1) = M + 1 := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hM
      by_cases hM1 : M = 1
      · subst hM1
        have hpop1 : popcount 1 = 1 := by simp [popcount]
        have hLC1 : L_C 1 = 2 := by unfold L_C; rw [hpop1]
        rw [hLC1, hC2, hC3]; exact ⟨rfl, rfl⟩
      · set k := Nat.log 2 M
        have hk1 : 1 ≤ k := by
          have : Nat.log 2 2 ≤ Nat.log 2 M := Nat.log_mono_right (by omega)
          have hlog2 : Nat.log 2 2 = 1 := by norm_num
          omega
        have hk_lo : 2 ^ k ≤ M := Nat.pow_log_le_self 2 (by omega)
        have hk_hi : M < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) M
        have hp := two_pow_succ_eq k
        by_cases hMeq : M = 2 ^ k
        · have hLC_pow : L_C M = 2 ^ (k + 1) := by
            unfold L_C; rw [hMeq, popcount_two_pow, hp]; omega
          rw [hLC_pow, hMeq, hpow (k + 1) (by omega), show k + 1 - 1 = k by omega]
          constructor
          · rfl
          · have h2kp : 1 < 2 ^ (k + 1) := by
              have := Nat.one_le_pow k 2 (by decide); omega
            rw [hshift (k + 1) 1 (by omega) le_rfl h2kp, show k + 1 - 1 = k by omega,
                show 1 + 1 = 2 by omega, hC2]
        · set m := M - 2 ^ k
          have hm1 : 1 ≤ m := by omega
          have hm_lt : m < 2 ^ k := by omega
          have hM_eq : M = 2 ^ k + m := by omega
          have hpop_M : popcount M = 1 + popcount m := by
            rw [hM_eq]; exact popcount_two_pow_add k m hm_lt
          have hpop_m_le : popcount m ≤ m := popcount_le m
          have hpop_m_pos : 1 ≤ popcount m := popcount_pos m hm1
          have hLC_M : L_C M = 2 ^ (k + 1) + (L_C m - 1) := by
            unfold L_C; rw [hpop_M, hp]; omega
          have hLCm_ge2 : 2 ≤ L_C m := by unfold L_C; omega
          have hLCm_lt : L_C m < 2 ^ (k + 1) := by unfold L_C; omega
          have hih := ih m (by omega) hm1
          constructor
          · rw [hLC_M, hshift (k + 1) (L_C m - 1) (by omega) (by omega) (by omega),
                show L_C m - 1 + 1 = L_C m by omega, hih.1, show k + 1 - 1 = k by omega]; omega
          · rw [hLC_M, show 2 ^ (k + 1) + (L_C m - 1) + 1 = 2 ^ (k + 1) + L_C m by omega,
                hshift (k + 1) (L_C m) (by omega) (by omega) hLCm_lt,
                hih.2, show k + 1 - 1 = k by omega]; omega
  have hinv : ∀ M, 1 ≤ M → ∀ n, 1 ≤ n → (C n ≤ M ↔ n ≤ L_C M) := by
    intro M hM n hn
    obtain ⟨hEq, hNext⟩ := hLC_exact M hM
    constructor
    · intro hle
      by_contra hgt
      push_neg at hgt
      have := hmono (L_C M + 1) n (by omega) (by omega)
      omega
    · intro hle
      have := hmono n (L_C M) hn hle
      omega
  exact ⟨hpow, hshift, hslow, hdev, hinv⟩

-- ============================================================================
-- HAUPTSATZ 1 (ZIEL 4B-1): CONOLLY-INTERVALLSTEIGUNG, SUBADDITIVITÄT & FLACHDICHTE
-- ============================================================================

/-- **Hauptsatz 1 (Ziel 4B-1 — Globales Conolly-Intervallsteigungs-, Subadditivitäts- und
    Flachstellen-Dichtegesetz):**
Für jede Conolly-Folge `C` gelten unbedingt (ohne Annahmen):
1. **Exakte universelle Subadditivität:** `∀ a ≥ 1, L ≥ 1, C (a + L) ≤ C a + C (L + 1)`
   (und exakt scharf bei `a = 2^g` für `L < 2^g`).
2. **Scharfe dyadische Flachstellen-Dichte (`k ≥ 1, a ≥ 1`):**
   `C (a + 2^k) ≤ C a + 2^(k - 1) + 1` (also mindestens `2^(k - 1) - 1` flache Schritte
   auf jedem Intervall der Länge `2^k`), sowie allgemeine `(2^m - 1)`-Steigungsfamilie
   `C (a + (2^m - 1)) ≤ C a + 2^(m - 1)` und schalenunabhängige `4/7`-Schranke
   `7 * (C (a + d) - C a) ≤ 4 * d + 8`.
3. **Exaktes zweiseitiges Intervall-Defizit-Gesetz:**
   - Obere Schranke (unabhängig von `a` und `g`):
     `2 * (C (a + L) - C a) ≤ L + Nat.log 2 (L + 1) + 1` (und `≤ L + g` für `L < 2^g`);
   - Untere Schranke (exakt scharf für `g ≥ 2`, `a ≥ 1`, `L ≥ 1`, `a + L ≤ 2^g`):
     `L ≤ 2 * (C (a + L) - C a) + (g - 1)`. -/
theorem satz1_conolly_intervallsteigung_subadditivitaet_und_flachdichte
    (C : ℕ → ℕ) (hC : IsConolly C) :
    -- (1) Exakte universelle Subadditivität + Schärfe
    ((∀ a L, 1 ≤ a → 1 ≤ L → C (a + L) ≤ C a + C (L + 1)) ∧
     (∀ g L, 1 ≤ g → 1 ≤ L → L < 2 ^ g → C (2 ^ g + L) = C (2 ^ g) + C (L + 1))) ∧
    -- (2) Scharfe dyadische Flachstellen-Dichte, (2^m - 1)-Familie & 4/7-Schranke
    ((∀ a k, 1 ≤ a → 1 ≤ k → C (a + 2 ^ k) ≤ C a + 2 ^ (k - 1) + 1) ∧
     (∀ a m, 1 ≤ a → 1 ≤ m → C (a + (2 ^ m - 1)) ≤ C a + 2 ^ (m - 1)) ∧
     (∀ a d, 1 ≤ a → 7 * (C (a + d) - C a) ≤ 4 * d + 8)) ∧
    -- (3) Exaktes zweiseitiges Intervall-Defizit-Gesetz
    ((∀ a L, 1 ≤ a → 1 ≤ L → 2 * (C (a + L) - C a) ≤ L + Nat.log 2 (L + 1) + 1) ∧
     (∀ g a L, 1 ≤ g → 1 ≤ a → 1 ≤ L → L < 2 ^ g → 2 * (C (a + L) - C a) ≤ L + g) ∧
     (∀ g a L, 2 ≤ g → 1 ≤ a → 1 ≤ L → a + L ≤ 2 ^ g → L ≤ 2 * (C (a + L) - C a) + (g - 1))) := by
  obtain ⟨hpow, hshift, hslow, hdev, hinv⟩ := conolly_core_algebra C hC
  have hC1 : C 1 = 1 := hC.1
  have hC2 : C 2 = 1 := hC.2.1
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → C a ≤ C b := by
    intro a b ha hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => simp
    | succ t iht =>
      have hs := (hslow (a + t + 1) (by omega)).1
      rw [show a + t + 1 - 1 = a + t by omega] at hs
      rw [show a + (t + 1) = a + t + 1 by omega]; exact le_trans (iht (by omega)) hs
  have hC_pos : ∀ n, 1 ≤ n → 1 ≤ C n := fun n hn => by
    have := hmono 1 n le_rfl hn; rw [hC1] at this; exact this
  -- Beweis (1a): Exakte Subadditivität C(a + L) ≤ C a + C (L + 1)
  have hsubadd : ∀ a L, 1 ≤ a → 1 ≤ L → C (a + L) ≤ C a + C (L + 1) := by
    intro a L ha hL
    set m := C a
    have hm1 : 1 ≤ m := hC_pos a ha
    have hCa_le : C a ≤ C (a + L) := hmono a (a + L) ha (by omega)
    set d := C (a + L) - m
    have hCL_eq : C (a + L) = m + d := by omega
    by_cases hd0 : d = 0
    · omega
    by_cases hd1 : d = 1
    · have := hC_pos (L + 1) (by omega); omega
    have ha_le : a ≤ L_C m := (hinv m hm1 a ha).mp le_rfl
    have haL_gt : L_C (m + d - 1) < a + L := by
      by_contra hle
      push_neg at hle
      have := (hinv (m + d - 1) (by omega) (a + L) (by omega)).mpr hle
      omega
    have hpop_sub : popcount (m + (d - 1)) ≤ popcount m + popcount (d - 1) :=
      popcount_add_le m (d - 1)
    have hpop_m_le : popcount m ≤ m := popcount_le m
    have hpop_d_le : popcount (d - 1) ≤ d - 1 := popcount_le (d - 1)
    have hpop_md_le : popcount (m + d - 1) ≤ m + d - 1 := popcount_le (m + d - 1)
    have hmd_eq : m + d - 1 = m + (d - 1) := by omega
    rw [hmd_eq] at haL_gt hpop_md_le
    have hL_ge : L_C (d - 1) ≤ L := by
      unfold L_C at ha_le haL_gt ⊢
      omega
    have hC_ge : d ≤ C (L + 1) := by
      by_contra hlt
      push_neg at hlt
      have := (hinv (d - 1) (by omega) (L + 1) (by omega)).mp (by omega)
      omega
    omega
  -- Beweis (1b): Exakte Schärfe bei a = 2^g
  have hsharp : ∀ g L, 1 ≤ g → 1 ≤ L → L < 2 ^ g → C (2 ^ g + L) = C (2 ^ g) + C (L + 1) := by
    intro g L hg hL hlt
    rw [hpow g hg, hshift g L hg hL hlt]
  -- Beweis (2a): Dyadisches Flachstellen-Gesetz C(a + 2^k) ≤ C a + 2^(k-1) + 1
  have hdyad : ∀ a k, 1 ≤ a → 1 ≤ k → C (a + 2 ^ k) ≤ C a + 2 ^ (k - 1) + 1 := by
    intro a k ha hk
    have h1 := hsubadd a (2 ^ k) ha (Nat.one_le_pow k 2 (by decide))
    have hC_2kp1 : C (2 ^ k + 1) = 2 ^ (k - 1) + 1 := by
      have h2k : 1 < 2 ^ k := by
        calc 1 < 2 := by norm_num
          _ = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [hshift k 1 hk le_rfl h2k, show 1 + 1 = 2 by omega, hC2]
    omega
  -- Beweis (2b): (2^m - 1)-Familie C(a + (2^m - 1)) ≤ C a + 2^(m-1)
  have hmersenne : ∀ a m, 1 ≤ a → 1 ≤ m → C (a + (2 ^ m - 1)) ≤ C a + 2 ^ (m - 1) := by
    intro a m ha hm
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have h1 := hsubadd a (2 ^ m - 1) ha (by omega)
    rw [show 2 ^ m - 1 + 1 = 2 ^ m by omega, hpow m hm] at h1
    exact h1
  -- Konkrete Anfangswerte C 3..C 7 für die 4/7-Schranke
  have hC3 : C 3 = 2 := by have := hC.2.2 3 (by omega); simp [hC1, hC2] at this; exact this
  have hC4 : C 4 = 2 := by simpa using hpow 2 (by omega)
  have hC5 : C 5 = 3 := by
    have := hshift 2 1 (by omega) le_rfl (by norm_num); simp [hC2] at this; exact this
  have hC6 : C 6 = 4 := by
    have := hshift 2 2 (by omega) (by omega) (by norm_num); simp [hC3] at this; exact this
  have hC7 : C 7 = 4 := by
    have := hshift 2 3 (by omega) (by omega) (by norm_num); simp [hC4] at this; exact this
  -- Beweis (2c): Schalenunabhängige 4/7-Schranke 7 * (C(a+d) - C a) ≤ 4 * d + 8
  have h47 : ∀ a d, 1 ≤ a → 7 * (C (a + d) - C a) ≤ 4 * d + 8 := by
    intro a d ha
    have hstep7 : ∀ x, 1 ≤ x → C (x + 7) ≤ C x + 4 := fun x hx => by
      simpa using hmersenne x 3 hx (by omega)
    have hq_bound : ∀ q x, 1 ≤ x → C (x + 7 * q) ≤ C x + 4 * q := by
      intro q
      induction q with
      | zero => intro x _; simp
      | succ q ih =>
        intro x hx
        have h1 := hstep7 (x + 7 * q) (by omega)
        have h2 := ih x hx
        rw [show x + 7 * (q + 1) = x + 7 * q + 7 by ring]; omega
    set q := d / 7
    set r := d % 7
    have hd_eq : d = 7 * q + r := by omega
    have h1 := hq_bound q a ha
    have hrem : 7 * (C (a + 7 * q + r) - C (a + 7 * q)) ≤ 4 * r + 8 := by
      by_cases hr0 : r = 0
      · rw [hr0]; simp
      · have hs := hsubadd (a + 7 * q) r (by omega) (by omega)
        have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
        rcases hcases with hr | hr | hr | hr | hr | hr <;>
          rw [hr] at hs ⊢ <;>
          simp only [hC2, hC3, hC4, hC5, hC6, hC7] at hs <;> omega
    have hmono1 : C a ≤ C (a + 7 * q) := hmono a (a + 7 * q) ha (by omega)
    have hmono2 : C (a + 7 * q) ≤ C (a + 7 * q + r) := hmono _ _ (by omega) (by omega)
    rw [show a + d = a + 7 * q + r by omega]; omega
  -- Beweis (3a): Obere Intervall-Defizit-Schranke 2*(C(a+L) - C a) ≤ L + Nat.log 2 (L + 1) + 1
  have hub_log : ∀ a L, 1 ≤ a → 1 ≤ L → 2 * (C (a + L) - C a) ≤ L + Nat.log 2 (L + 1) + 1 := by
    intro a L ha hL
    have hs := hsubadd a L ha hL
    set k := Nat.log 2 (L + 1)
    have hk1 : 1 ≤ k := by
      have : Nat.log 2 2 ≤ Nat.log 2 (L + 1) := Nat.log_mono_right (by omega)
      have hlog2 : Nat.log 2 2 = 1 := by norm_num
      omega
    have hk_lo : 2 ^ k ≤ L + 1 := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : L + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (L + 1)
    have hd := (hdev k (L + 1) hk1 hk_lo hk_hi).2
    omega
  -- Beweis (3b): Schalen-Halbsteigungs-Schranke 2*(C(a+L) - C a) ≤ L + g für L < 2^g
  have hub_g : ∀ g a L, 1 ≤ g → 1 ≤ a → 1 ≤ L → L < 2 ^ g → 2 * (C (a + L) - C a) ≤ L + g := by
    intro g a L hg ha hL hLlt
    by_cases htop : L + 1 = 2 ^ g
    · have hs := hsubadd a L ha hL
      rw [htop, hpow g hg] at hs
      have hp := two_pow_pred_mul g hg; omega
    · have hlog_lt : Nat.log 2 (L + 1) < g :=
        Nat.log_lt_of_lt_pow (by omega) (by omega)
      have := hub_log a L ha hL
      omega
  -- Beweis (3c): Exakte untere Intervall-Defizit-Schranke L ≤ 2*(C(a+L) - C a) + (g - 1)
  have hlb_g : ∀ g a L, 2 ≤ g → 1 ≤ a → 1 ≤ L → a + L ≤ 2 ^ g →
      L ≤ 2 * (C (a + L) - C a) + (g - 1) := by
    intro g a L hg ha hL hle2g
    set m := C a
    have hm1 : 1 ≤ m := hC_pos a ha
    have hCa_le : C a ≤ C (a + L) := hmono a (a + L) ha (by omega)
    set d := C (a + L) - m
    have hCL_eq : C (a + L) = m + d := by omega
    have hmd_pos : 1 ≤ m + d := by omega
    have haL_le : a + L ≤ L_C (m + d) := (hinv (m + d) hmd_pos (a + L) (by omega)).mp (by omega)
    have hpop_md_pos : 1 ≤ popcount (m + d) := popcount_pos (m + d) hmd_pos
    have hpop_md_le : popcount (m + d) ≤ m + d := popcount_le (m + d)
    by_cases hm_eq1 : m = 1
    · unfold L_C at haL_le; omega
    · have hm_ge2 : 2 ≤ m := by omega
      have ha_gt : L_C (m - 1) < a := by
        by_contra hle
        push_neg at hle
        have := (hinv (m - 1) (by omega) a ha).mpr hle
        omega
      have hm_le_pow : m ≤ 2 ^ (g - 1) := by
        have := hmono a (2 ^ g) ha (by omega)
        rw [hpow g (by omega)] at this; exact this
      have hpop_mm1 : popcount (m - 1) ≤ g - 1 :=
        popcount_le_of_lt_two_pow (g - 1) (m - 1) (by omega)
      have hpop_mm1_le : popcount (m - 1) ≤ m - 1 := popcount_le (m - 1)
      unfold L_C at haL_le ha_gt
      omega
  exact ⟨⟨hsubadd, hsharp⟩, ⟨hdyad, hmersenne, h47⟩, ⟨hub_log, hub_g, hlb_g⟩⟩

-- ============================================================================
-- HAUPTSATZ 2 (ZIEL 4B-2): MULTI-SCHRITT-HEXAGON-KONTRAKTION & BULK-REDUKTION
-- ============================================================================

private lemma between_zero_and_d (d v w : ℤ)
    (hbet : (0 ≤ d ∧ 0 ≤ v ∧ v ≤ d) ∨ (d ≤ 0 ∧ d ≤ v ∧ v ≤ 0)) :
    |v| ≤ |d| ∧ |v + w| ≤ max (|w|) (|d + w|) := by
  rcases hbet with ⟨hd, hv0, hvd⟩ | ⟨hd, hdv, hv0⟩
  · constructor
    · rw [abs_of_nonneg hv0, abs_of_nonneg hd]; exact hvd
    · rw [le_max_iff]
      by_cases hsign : 0 ≤ v + w
      · right; rw [abs_of_nonneg hsign, abs_of_nonneg (by omega)]; omega
      · left; rw [abs_of_neg (by omega)]
        cases le_or_gt 0 w with
        | inl hw => omega
        | inr hw => rw [abs_of_neg hw]; omega
  · constructor
    · rw [abs_of_nonpos hv0, abs_of_nonpos hd]; omega
    · rw [le_max_iff]
      by_cases hsign : 0 ≤ v + w
      · left; rw [abs_of_nonneg hsign, abs_of_nonneg (by omega)]; omega
      · right; rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega

private lemma hex_one_step_Z (d0 v0 d1 v1 r1 : ℤ)
    (hbet : (0 ≤ d0 ∧ 0 ≤ v1 ∧ v1 ≤ d0) ∨ (d0 ≤ 0 ∧ d0 ≤ v1 ∧ v1 ≤ 0))
    (hd1 : d1 = r1 - v1 - v0) :
    hexNormZ d1 v1 ≤ hexNormZ d0 v0 + |r1| := by
  obtain ⟨hv1_le, hsum_le⟩ := between_zero_and_d d0 v1 v0 hbet
  simp only [hexNormZ]
  have hd0_H : |d0| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) := le_max_left _ _
  have hv0_H : |v0| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hmx_H : max (|v0|) (|d0 + v0|) ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) := le_max_right _ _
  have h_d1 : |d1| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) + |r1| := by
    have hrew : d1 = r1 - (v1 + v0) := by omega
    rw [hrew]; have := abs_sub r1 (v1 + v0); linarith
  have h_v1 : |v1| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) + |r1| := by
    have := abs_nonneg r1; linarith
  have h_d1v1 : |d1 + v1| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) + |r1| := by
    have hrew : d1 + v1 = r1 - v0 := by omega
    rw [hrew]; have := abs_sub r1 v0; linarith
  exact max_le h_d1 (max_le h_v1 h_d1v1)

private lemma hex_one_step_R (θ x v : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    hexNormR (-θ * x - v) (θ * x) ≤ hexNormR x v := by
  have hx' : |-θ * x - v| ≤ max (|v|) (|x + v|) := by
    have hrew : -θ * x - v = -((1 - θ) * v + θ * (x + v)) := by ring
    rw [hrew, abs_neg]
    calc |(1 - θ) * v + θ * (x + v)|
        ≤ |(1 - θ) * v| + |θ * (x + v)| := abs_add_le _ _
      _ = (1 - θ) * |v| + θ * |x + v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h0]
      _ ≤ (1 - θ) * max (|v|) (|x + v|) + θ * max (|v|) (|x + v|) := by
          have ha := mul_le_mul_of_nonneg_left (le_max_left (|v|) (|x + v|)) (by linarith : 0 ≤ 1 - θ)
          have hb := mul_le_mul_of_nonneg_left (le_max_right (|v|) (|x + v|)) h0
          linarith
      _ = max (|v|) (|x + v|) := by ring
  have hv' : |θ * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg x]
  have hxv' : |(-θ * x - v) + θ * x| = |v| := by ring_nf; exact abs_neg v
  simp only [hexNormR]
  exact max_le (le_trans hx' (le_max_right _ _))
    (max_le (le_trans hv' (le_max_left _ _))
      (by rw [hxv']; exact le_trans (le_max_left _ _) (le_max_right _ _)))

/-- **Hauptsatz 2 (Ziel 4B-2 — Exakte Multi-Schritt-Hexagon-Dissipation ohne `M_{n+1} M_n = 0`,
    nicht-benachbarte Nilpotenz, allgemeine `(p, q, c)`-`3K`-Block-Kontraktion & Bulk-Reduktion):**
1. **Exakte 2-Schritt-Dissipation (`ℝ`) & isolierte Flachstelle (`ℤ`):**
   - Für alle `θ₁, θ₂ ∈ [0, 1]` gilt `‖B(θ₂) B(θ₁) w‖_H ≤ (1 - (1 - θ₁)(1 - θ₂)) ‖w‖_H`
     (kontinuierliche Verallgemeinerung des Nilpotenz-Resets `θ₁ = θ₂ = 0 → 0`!);
   - Nichtlinear in `ℤ`: Bei **nur einer isolierten flachen Stelle** `v₁ = 0` und
     `q * |v₂| ≤ p * |d₁| + c` gilt bereits nach **2 Schritten**:
     `q * H₂ ≤ p * H₀ + p * |r₁| + q * |r₂| + c`.
2. **Nicht-benachbarte Nilpotenz:** `B(1)^3 = id`, also `B(0) ∘ B(1)^(3k) ∘ B(0) = 0` für alle `k : ℕ`
   (zwei flache Stellen im Abstand `3k + 1` tilgen den Propagator vollständig ohne `M_{n+1} M_n = 0`).
3. **Allgemeine nichtlineare `(p, q, c)`-3-Schritt- & geometrische `3K`-Schritt-Block-Kontraktion:**
   Für `0 ≤ p < q`, `c ≥ 0` und jede Folge `d_k = r_k - v_k - v_{k-1}` mit `v_k ∈ conv{0, d_{k-1}}`,
   `q * |v_k| ≤ p * |d_{k-1}| + c` und `|r_k| ≤ M` gilt für alle `K : ℕ`:
     `(q - p) * q^K * H_{3K} ≤ (q - p) * p^K * H_0 + (q^K - p^K) * ((p + 2*q) * M + c)`.
4. **Explizite Bulk-Reduktion von `(C-Right)` & `(C-Left)` auf `H_n`:**
   Aus `|Q1 n - C(n+1)| ≤ H_n` und Conollys `n + 1 ≤ 2 C(n+1) ≤ n + 1 + g` folgen
   `(C-Right)` aus `2 * H_n ≤ 2^(g+1) - n - 3` und `(C-Left)` aus `2 * H_n ≤ n - 3*2^(g-1) + g - 3`. -/
theorem satz2_q1_multischritt_hexagon_kontraktion_und_bulk_reduktion :
    -- (1a) Exakte 2-Schritt-Hexagon-Dissipation in ℝ
    (∀ (θ1 θ2 x v : ℝ), 0 ≤ θ1 → θ1 ≤ 1 → 0 ≤ θ2 → θ2 ≤ 1 →
      let w2 := stepB θ2 (stepB θ1 (x, v))
      hexNormR w2.1 w2.2 ≤ (1 - (1 - θ1) * (1 - θ2)) * hexNormR x v) ∧
    -- (1b) Exakte nichtlineare 2-Schritt-Kontraktion bei isolierter flacher Stelle v1 = 0
    (∀ (p q c d0 v0 d1 d2 v2 r1 r2 : ℤ),
      0 ≤ p → p ≤ q → 0 < q →
      ((0 ≤ d1 ∧ 0 ≤ v2 ∧ v2 ≤ d1) ∨ (d1 ≤ 0 ∧ d1 ≤ v2 ∧ v2 ≤ 0)) →
      q * |v2| ≤ p * |d1| + c →
      d1 = r1 - 0 - v0 →
      d2 = r2 - v2 - 0 →
      q * hexNormZ d2 v2 ≤ p * hexNormZ d0 v0 + p * |r1| + q * |r2| + c) ∧
    -- (2) Exakte nicht-benachbarte Nilpotenz B(0) ∘ B(1)^(3k) ∘ B(0) = 0
    (∀ (k : ℕ) (w : ℝ × ℝ),
      stepB 0 (((stepB 1)^[3 * k]) (stepB 0 w)) = (0, 0)) ∧
    -- (3) Allgemeine (p, q, c)-3-Schritt- & geometrische 3K-Schritt-Block-Kontraktion
    (∀ (p q c M : ℤ) (d v r : ℕ → ℤ),
      0 ≤ p → p < q → 0 ≤ c → 0 ≤ M →
      (∀ k, ((0 ≤ d k ∧ 0 ≤ v (k + 1) ∧ v (k + 1) ≤ d k) ∨
             (d k ≤ 0 ∧ d k ≤ v (k + 1) ∧ v (k + 1) ≤ 0))) →
      (∀ k, q * |v (k + 1)| ≤ p * |d k| + c) →
      (∀ k, d (k + 1) = r (k + 1) - v (k + 1) - v k) →
      (∀ k, |r (k + 1)| ≤ M) →
      ∀ K : ℕ,
        (q - p) * q ^ K * hexNormZ (d (3 * K)) (v (3 * K)) ≤
          (q - p) * p ^ K * hexNormZ (d 0) (v 0) +
          (q ^ K - p ^ K) * ((p + 2 * q) * M + c)) ∧
    -- (4) Explizite Bulk-Reduktion von (C-Right) & (C-Left) auf H_n
    (∀ (C Q1 : ℕ → ℕ) (g n : ℕ) (H : ℤ),
      2 ≤ g →
      (n + 1 : ℤ) ≤ 2 * (C (n + 1) : ℤ) →
      2 * (C (n + 1) : ℤ) ≤ (n + 1 : ℤ) + (g : ℤ) →
      |(Q1 n : ℤ) - (C (n + 1) : ℤ)| ≤ H →
      (2 * H ≤ (2 ^ (g + 1) : ℤ) - (n : ℤ) - 3 →
        (n : ℤ) + 2 - (2 ^ g : ℤ) ≤ (Q1 n : ℤ)) ∧
      (2 * H ≤ (n : ℤ) - 3 * (2 ^ (g - 1) : ℤ) + (g : ℤ) - 3 →
        (Q1 n : ℤ) ≤ (n : ℤ) - 3 * (2 ^ (g - 2) : ℤ) + ((g : ℤ) - 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Teil (1a): Exakte 2-Schritt-Hexagon-Dissipation in ℝ
    intro θ1 θ2 x v h10 h11 h20 h21
    dsimp only [stepB]
    set ρ : ℝ := 1 - (1 - θ1) * (1 - θ2)
    set H := hexNormR x v
    have hH0 : 0 ≤ H := le_trans (abs_nonneg x) (le_max_left _ _)
    have hxH : |x| ≤ H := le_max_left _ _
    have hvH : |v| ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
    have hρ_eq : ρ = θ1 * (1 - θ2) + θ2 := by dsimp only [ρ]; ring
    have h1_le_ρ : θ1 ≤ ρ := by rw [hρ_eq]; nlinarith
    have h2_le_ρ : θ2 ≤ ρ := by rw [hρ_eq]; nlinarith
    have hx1H : |-θ1 * x - v| ≤ H :=
      le_trans (le_max_left _ _) (hex_one_step_R θ1 x v h10 h11)
    have hx2 : |-θ2 * (-θ1 * x - v) - θ1 * x| ≤ ρ * H := by
      have hrew : -θ2 * (-θ1 * x - v) - θ1 * x = θ1 * (1 - θ2) * (-x) + θ2 * v := by ring
      rw [hrew]
      calc |θ1 * (1 - θ2) * (-x) + θ2 * v|
          ≤ |θ1 * (1 - θ2) * (-x)| + |θ2 * v| := abs_add_le _ _
        _ = θ1 * (1 - θ2) * |x| + θ2 * |v| := by
            rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg h10,
                abs_of_nonneg (by linarith : 0 ≤ 1 - θ2), abs_of_nonneg h20]
        _ ≤ θ1 * (1 - θ2) * H + θ2 * H := by
            have ha := mul_le_mul_of_nonneg_left hxH (mul_nonneg h10 (by linarith : 0 ≤ 1 - θ2))
            have hb := mul_le_mul_of_nonneg_left hvH h20
            linarith
        _ = ρ * H := by rw [hρ_eq]; ring
    have hv2 : |θ2 * (-θ1 * x - v)| ≤ ρ * H := by
      rw [abs_mul, abs_of_nonneg h20]
      calc θ2 * |-θ1 * x - v| ≤ θ2 * H := mul_le_mul_of_nonneg_left hx1H h20
        _ ≤ ρ * H := mul_le_mul_of_nonneg_right h2_le_ρ hH0
    have hxv2 : |(-θ2 * (-θ1 * x - v) - θ1 * x) + θ2 * (-θ1 * x - v)| ≤ ρ * H := by
      have hrew : (-θ2 * (-θ1 * x - v) - θ1 * x) + θ2 * (-θ1 * x - v) = -(θ1 * x) := by ring
      rw [hrew, abs_neg, abs_mul, abs_of_nonneg h10]
      calc θ1 * |x| ≤ θ1 * H := mul_le_mul_of_nonneg_left hxH h10
        _ ≤ ρ * H := mul_le_mul_of_nonneg_right h1_le_ρ hH0
    exact max_le hx2 (max_le hv2 hxv2)
  · -- Teil (1b): Exakte nichtlineare 2-Schritt-Kontraktion bei isolierter flacher Stelle v1 = 0
    intro p q c d0 v0 d1 d2 v2 r1 r2 hp0 _ hq0 _ hqv2 hd1 hd2
    set H0 := hexNormZ d0 v0
    have hv0H : |v0| ≤ H0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd1_le : |d1| ≤ H0 + |r1| := by
      have hrew : d1 = r1 - v0 := by omega
      rw [hrew]; have := abs_sub r1 v0; linarith
    have hqv2' : q * |v2| ≤ p * H0 + p * |r1| + c := by nlinarith
    have hr2_nn : 0 ≤ |r2| := abs_nonneg r2
    have hd2_le : q * |d2| ≤ p * H0 + p * |r1| + q * |r2| + c := by
      have hrew : d2 = r2 - v2 := by omega
      rw [hrew]; have := abs_sub r2 v2; nlinarith
    have hd2v2_le : q * |d2 + v2| ≤ p * H0 + p * |r1| + q * |r2| + c := by
      have hrew : d2 + v2 = r2 := by omega
      rw [hrew]
      have hqv2_nn : 0 ≤ q * |v2| := mul_nonneg (le_of_lt hq0) (abs_nonneg v2)
      linarith
    simp only [hexNormZ]
    rw [mul_max_of_nonneg _ _ (le_of_lt hq0), mul_max_of_nonneg _ _ (le_of_lt hq0)]
    exact max_le hd2_le (max_le (by nlinarith) hd2v2_le)
  · -- Teil (2): Nicht-benachbarte Nilpotenz B(0) ∘ B(1)^(3k) ∘ B(0) = 0
    intro k w
    have hB1_3 : ∀ u : ℝ × ℝ, stepB 1 (stepB 1 (stepB 1 u)) = u := fun u => by
      ext <;> dsimp [stepB] <;> ring
    have hB1_3k : ∀ m : ℕ, ∀ u : ℝ × ℝ, ((stepB 1)^[3 * m]) u = u := by
      intro m
      induction m with
      | zero => intro u; simp
      | succ m ih =>
        intro u
        rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply,
            Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
            hB1_3, ih]
    rw [hB1_3k k (stepB 0 w)]
    ext <;> dsimp [stepB] <;> ring
  · -- Teil (3): Allgemeine (p, q, c)-3-Schritt- & geometrische 3K-Schritt-Block-Kontraktion
    intro p q c M d v r hp0 hpq hc0 hM0 hbet hlip hrec hrM
    have hq_nn : 0 ≤ q := by omega
    have h3step : ∀ n : ℕ,
        q * hexNormZ (d (n + 3)) (v (n + 3)) ≤
          p * hexNormZ (d n) (v n) + (p + 2 * q) * M + c := by
      intro n
      set H0 := hexNormZ (d n) (v n)
      have hd0_H0 : |d n| ≤ H0 := le_max_left _ _
      have hr1 := hrM n
      have hr2 : |r (n + 2)| ≤ M := by simpa [show n + 1 + 1 = n + 2 by omega] using hrM (n + 1)
      have hr3 : |r (n + 3)| ≤ M := by simpa [show n + 2 + 1 = n + 3 by omega] using hrM (n + 2)
      have hrec1 : d (n + 2) = r (n + 2) - v (n + 2) - v (n + 1) := by
        simpa [show n + 1 + 1 = n + 2 by omega] using hrec (n + 1)
      have hrec2 : d (n + 3) = r (n + 3) - v (n + 3) - v (n + 2) := by
        simpa [show n + 2 + 1 = n + 3 by omega] using hrec (n + 2)
      have hbet1 : (0 ≤ d (n + 1) ∧ 0 ≤ v (n + 2) ∧ v (n + 2) ≤ d (n + 1)) ∨
                   (d (n + 1) ≤ 0 ∧ d (n + 1) ≤ v (n + 2) ∧ v (n + 2) ≤ 0) := by
        simpa [show n + 1 + 1 = n + 2 by omega] using hbet (n + 1)
      have hbet2 : (0 ≤ d (n + 2) ∧ 0 ≤ v (n + 3) ∧ v (n + 3) ≤ d (n + 2)) ∨
                   (d (n + 2) ≤ 0 ∧ d (n + 2) ≤ v (n + 3) ∧ v (n + 3) ≤ 0) := by
        simpa [show n + 2 + 1 = n + 3 by omega] using hbet (n + 2)
      have hlip1 : q * |v (n + 2)| ≤ p * |d (n + 1)| + c := by
        simpa [show n + 1 + 1 = n + 2 by omega] using hlip (n + 1)
      have hlip2 : q * |v (n + 3)| ≤ p * |d (n + 2)| + c := by
        simpa [show n + 2 + 1 = n + 3 by omega] using hlip (n + 2)
      have hH1 : hexNormZ (d (n + 1)) (v (n + 1)) ≤ H0 + |r (n + 1)| :=
        hex_one_step_Z (d n) (v n) (d (n + 1)) (v (n + 1)) (r (n + 1)) (hbet n) (hrec n)
      have hd1_le : |d (n + 1)| ≤ H0 + M := by
        have h1 : |d (n + 1)| ≤ hexNormZ (d (n + 1)) (v (n + 1)) := le_max_left _ _
        linarith
      have hH2 : hexNormZ (d (n + 2)) (v (n + 2)) ≤ H0 + |r (n + 1)| + |r (n + 2)| := by
        have := hex_one_step_Z (d (n + 1)) (v (n + 1)) (d (n + 2)) (v (n + 2)) (r (n + 2))
          hbet1 hrec1
        linarith
      have hd2_le : |d (n + 2)| ≤ H0 + 2 * M := by
        have h2 : |d (n + 2)| ≤ hexNormZ (d (n + 2)) (v (n + 2)) := le_max_left _ _
        linarith
      have hqv1 : q * |v (n + 1)| ≤ p * H0 + c := by
        have := hlip n; nlinarith
      have hqv2 : q * |v (n + 2)| ≤ p * H0 + p * M + c := by nlinarith
      have hqd2v2 : q * |d (n + 2) + v (n + 2)| ≤ p * H0 + q * M + c := by
        have hrew : d (n + 2) + v (n + 2) = r (n + 2) - v (n + 1) := by omega
        rw [hrew]; have := abs_sub (r (n + 2)) (v (n + 1)); nlinarith
      have hqv3 : q * |v (n + 3)| ≤ p * H0 + (p + 2 * q) * M + c := by nlinarith
      have hqd3v3 : q * |d (n + 3) + v (n + 3)| ≤ p * H0 + (p + 2 * q) * M + c := by
        have hrew : d (n + 3) + v (n + 3) = r (n + 3) - v (n + 2) := by omega
        rw [hrew]; have := abs_sub (r (n + 3)) (v (n + 2)); nlinarith
      have hqd3 : q * |d (n + 3)| ≤ p * H0 + (p + 2 * q) * M + c := by
        obtain ⟨_, hsum3⟩ := between_zero_and_d (d (n + 2)) (v (n + 3)) (v (n + 2)) hbet2
        have hrew : d (n + 3) = r (n + 3) - (v (n + 3) + v (n + 2)) := by omega
        rw [hrew]
        have htr := abs_sub (r (n + 3)) (v (n + 3) + v (n + 2))
        have hmx : q * max (|v (n + 2)|) (|d (n + 2) + v (n + 2)|) ≤ p * H0 + q * M + c := by
          rw [mul_max_of_nonneg _ _ hq_nn]
          exact max_le (by nlinarith) hqd2v2
        nlinarith
      simp only [hexNormZ]
      rw [mul_max_of_nonneg _ _ hq_nn, mul_max_of_nonneg _ _ hq_nn]
      exact max_le hqd3 (max_le hqv3 hqd3v3)
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hqK_nn : 0 ≤ q ^ K := pow_nonneg hq_nn K
      have hstep := h3step (3 * K)
      rw [show 3 * (K + 1) = 3 * K + 3 by ring]
      have hmul : (q - p) * q ^ K * (q * hexNormZ (d (3 * K + 3)) (v (3 * K + 3))) ≤
          (q - p) * q ^ K * (p * hexNormZ (d (3 * K)) (v (3 * K)) + (p + 2 * q) * M + c) :=
        mul_le_mul_of_nonneg_left hstep (mul_nonneg (by omega) hqK_nn)
      have hmul_ih : p * ((q - p) * q ^ K * hexNormZ (d (3 * K)) (v (3 * K))) ≤
          p * ((q - p) * p ^ K * hexNormZ (d 0) (v 0) +
               (q ^ K - p ^ K) * ((p + 2 * q) * M + c)) :=
        mul_le_mul_of_nonneg_left ih hp0
      have hpow_q : q ^ (K + 1) = q ^ K * q := pow_succ q K
      have hpow_p : p ^ (K + 1) = p ^ K * p := pow_succ p K
      rw [hpow_q, hpow_p]
      linarith
  · -- Teil (4): Explizite Bulk-Reduktion von (C-Right) und (C-Left) auf H_n
    intro C Q1 g n H hg hClo hChi hH
    have habs := abs_le.mp hH
    have hpow_g1 : (2 ^ (g + 1) : ℤ) = 2 * (2 ^ g : ℤ) := by
      exact_mod_cast two_pow_succ_eq g
    constructor
    · intro hCR
      linarith
    · intro hCL
      have hpow_g : (2 ^ (g - 1) : ℤ) = 2 * (2 ^ (g - 2) : ℤ) := by
        exact_mod_cast (by
          simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_pred_mul (g - 1) (by omega) :
            2 ^ (g - 1) = 2 * 2 ^ (g - 2))
      linarith

/-- **Korollar (Direkte Kopplung 4B-1 → 4B-2 auf realem `Q^(1) = K(C)`):**
Verbindet `satz1` unmittelbar mit `satz2` für jede Folge `Q1` mit der realen `Q^(1)`-Rekursion
`Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))` auf einem Fenster `[n0, n0 + 3 * K]`:
Mit `Δ n := (Q1 n : ℤ) - (C (n + 1) : ℤ)` und `v n := (C (n + 1 - C n) : ℤ) - (C (n + 1 - Q1 (n - 1)) : ℤ)`
folgen ohne jede abstrakte Lipschitz-Annahme direkt aus `IsConolly C`:
1. **Schalenunabhängige `(4/7)`-`3K`-Block-Kontraktion:**
   `3 * 7^K * H(n0 + 3K) ≤ 3 * 4^K * H(n0) + (7^K - 4^K) * (18 * M + 8)` (Radius `6 M + 8/3`);
2. **Schalen-`(1/2)`-`3K`-Block-Kontraktion** (falls `|Δ(n0 + k)| < 2^g` entlang des Fensters):
   `2^K * H(n0 + 3K) ≤ H(n0) + (2^K - 1) * (5 * M + g)` (Radius `5 M + g`, Faktor `(1/2)^K`). -/
theorem korollar_q1_conolly_block_kontraktion
    (C Q1 : ℕ → ℕ) (hC : IsConolly C) (n0 K : ℕ) (M : ℤ)
    (hn0 : 2 ≤ n0) (hM0 : 0 ≤ M)
    (hQrec : ∀ k, k < 3 * K →
      Q1 (n0 + k + 1) = Q1 (n0 + k + 1 - Q1 (n0 + k)) + C (n0 + k + 1 - Q1 (n0 + k - 1)))
    (hpos_Q : ∀ k, k ≤ 3 * K → 1 ≤ n0 + k + 1 - Q1 (n0 + k - 1))
    (hpos_C : ∀ k, k ≤ 3 * K → 1 ≤ n0 + k + 1 - C (n0 + k))
    (hQ_le : ∀ k, k ≤ 3 * K → Q1 (n0 + k - 1) ≤ n0 + k)
    (hC_le : ∀ k, k ≤ 3 * K → C (n0 + k) ≤ n0 + k)
    (hrM : ∀ k, k < 3 * K →
      |(Q1 (n0 + k + 1 - Q1 (n0 + k)) : ℤ) - (C (n0 + k + 1 - Q1 (n0 + k) + 1) : ℤ)| ≤ M) :
    let Δ : ℕ → ℤ := fun m => (Q1 m : ℤ) - (C (m + 1) : ℤ)
    let v : ℕ → ℤ := fun m => (C (m + 1 - C m) : ℤ) - (C (m + 1 - Q1 (m - 1)) : ℤ)
    (3 * 7 ^ K * hexNormZ (Δ (n0 + 3 * K)) (v (n0 + 3 * K)) ≤
      3 * 4 ^ K * hexNormZ (Δ n0) (v n0) + (7 ^ K - 4 ^ K) * (18 * M + 8)) ∧
    (∀ g : ℕ, 1 ≤ g →
      (∀ k, k < 3 * K → |Δ (n0 + k)| < (2 ^ g : ℤ)) →
      2 ^ K * hexNormZ (Δ (n0 + 3 * K)) (v (n0 + 3 * K)) ≤
        hexNormZ (Δ n0) (v n0) + (2 ^ K - 1) * (5 * M + (g : ℤ))) := by
  intro Δ v
  obtain ⟨_, ⟨_, _, h47⟩, ⟨_, hub_g, _⟩⟩ :=
    satz1_conolly_intervallsteigung_subadditivitaet_und_flachdichte C hC
  obtain ⟨_, _, hCslow, _, _⟩ := conolly_core_algebra C hC
  have hC_step_lip : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      let d : ℤ := (b : ℤ) - (a : ℤ)
      let dv : ℤ := (C b : ℤ) - (C a : ℤ)
      ((0 ≤ d ∧ 0 ≤ dv ∧ dv ≤ d) ∨ (d ≤ 0 ∧ d ≤ dv ∧ dv ≤ 0)) ∧
      7 * |dv| ≤ 4 * |d| + 8 ∧
      (∀ g : ℕ, 1 ≤ g → |d| < (2 ^ g : ℤ) → 2 * |dv| ≤ |d| + (g : ℤ)) := by
    intro a b ha hb
    have hmono_slow : ∀ x y : ℕ, 1 ≤ x → x ≤ y → C x ≤ C y ∧ C y - C x ≤ y - x := by
      intro x y hx hxy
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy
      induction t with
      | zero => simp
      | succ t iht =>
        have ⟨h1, h2⟩ := iht (by omega)
        have hs := hCslow (x + t + 1) (by omega)
        rw [show x + t + 1 - 1 = x + t by omega] at hs
        rw [show x + (t + 1) = x + t + 1 by omega]; omega
    by_cases hab : a ≤ b
    · obtain ⟨hm, hs⟩ := hmono_slow a b ha hab
      have h7 := h47 a (b - a) ha
      rw [show a + (b - a) = b by omega] at h7
      refine ⟨Or.inl ⟨by omega, by omega, by omega⟩, ?_, ?_⟩
      · rw [abs_of_nonneg (by omega : 0 ≤ (C b : ℤ) - (C a : ℤ)),
            abs_of_nonneg (by omega : 0 ≤ (b : ℤ) - (a : ℤ))]
        omega
      · intro g hg hlt
        rw [abs_of_nonneg (by omega : 0 ≤ (b : ℤ) - (a : ℤ))] at hlt ⊢
        rw [abs_of_nonneg (by omega : 0 ≤ (C b : ℤ) - (C a : ℤ))]
        by_cases heq : a = b
        · subst heq; simp
        · have hba_lt : b - a < 2 ^ g := by
            have h1 : ((b - a : ℕ) : ℤ) < ((2 ^ g : ℕ) : ℤ) := by
              push_cast [Nat.cast_sub hab]; exact hlt
            exact_mod_cast h1
          have hg_b := hub_g g a (b - a) hg ha (by omega) hba_lt
          rw [show a + (b - a) = b by omega] at hg_b
          omega
    · have hba : b ≤ a := by omega
      obtain ⟨hm, hs⟩ := hmono_slow b a hb hba
      have h7 := h47 b (a - b) hb
      rw [show b + (a - b) = a by omega] at h7
      refine ⟨Or.inr ⟨by omega, by omega, by omega⟩, ?_, ?_⟩
      · rw [abs_of_nonpos (by omega : (C b : ℤ) - (C a : ℤ) ≤ 0),
            abs_of_nonpos (by omega : (b : ℤ) - (a : ℤ) ≤ 0)]
        omega
      · intro g hg hlt
        rw [abs_of_nonpos (by omega : (b : ℤ) - (a : ℤ) ≤ 0)] at hlt ⊢
        rw [abs_of_nonpos (by omega : (C b : ℤ) - (C a : ℤ) ≤ 0)]
        have hab_lt : a - b < 2 ^ g := by
          have h1 : ((a - b : ℕ) : ℤ) < ((2 ^ g : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hba]; linarith
          exact_mod_cast h1
        have hg_b := hub_g g b (a - b) hg hb (by omega) hab_lt
        rw [show b + (a - b) = a by omega] at hg_b
        omega
  have harg_eq : ∀ k, k < 3 * K →
      ((n0 + (k + 1) + 1 - C (n0 + (k + 1)) : ℕ) : ℤ) -
      ((n0 + (k + 1) + 1 - Q1 (n0 + (k + 1) - 1) : ℕ) : ℤ) = Δ (n0 + k) := by
    intro k hk
    have hk1 : k + 1 ≤ 3 * K := by omega
    have hC_l := hC_le (k + 1) hk1
    have hQ_l := hQ_le (k + 1) hk1
    have hadd : n0 + (k + 1) = n0 + k + 1 := by omega
    have hsub : n0 + k + 1 - 1 = n0 + k := by omega
    rw [hadd] at hC_l hQ_l ⊢
    rw [hsub] at hQ_l ⊢
    simp only [Δ]; omega
  let dExt : ℕ → ℤ := fun k =>
    if k ≤ 3 * K then Δ (n0 + k)
    else if k = 3 * K + 1 then -v (n0 + 3 * K)
    else 0
  let vExt : ℕ → ℤ := fun k => if k ≤ 3 * K then v (n0 + k) else 0
  let rExt : ℕ → ℤ := fun k =>
    if k = 0 then 0
    else if k ≤ 3 * K then
      (Q1 (n0 + k - Q1 (n0 + k - 1)) : ℤ) - (C (n0 + k - Q1 (n0 + k - 1) + 1) : ℤ)
    else 0
  have hbetExt : ∀ k, (0 ≤ dExt k ∧ 0 ≤ vExt (k + 1) ∧ vExt (k + 1) ≤ dExt k) ∨
      (dExt k ≤ 0 ∧ dExt k ≤ vExt (k + 1) ∧ vExt (k + 1) ≤ 0) := by
    intro k
    by_cases hk : k < 3 * K
    · have hk0 : k ≤ 3 * K := by omega
      have hk1 : k + 1 ≤ 3 * K := by omega
      simp only [dExt, vExt, hk0, hk1, ite_true]
      have hlip := (hC_step_lip (n0 + (k + 1) + 1 - Q1 (n0 + (k + 1) - 1))
        (n0 + (k + 1) + 1 - C (n0 + (k + 1))) (hpos_Q (k + 1) hk1) (hpos_C (k + 1) hk1)).1
      dsimp only [v]
      rw [harg_eq k hk] at hlip
      exact hlip
    · have hk1 : ¬ k + 1 ≤ 3 * K := by omega
      simp only [vExt, hk1, ite_false]
      cases le_or_gt 0 (dExt k) with
      | inl h => exact Or.inl ⟨h, le_rfl, h⟩
      | inr h => exact Or.inr ⟨le_of_lt h, le_of_lt h, le_rfl⟩
  have hrecExt : ∀ k, dExt (k + 1) = rExt (k + 1) - vExt (k + 1) - vExt k := by
    intro k
    by_cases hk : k < 3 * K
    · have hk0 : k ≤ 3 * K := by omega
      have hk1 : k + 1 ≤ 3 * K := by omega
      simp only [dExt, vExt, rExt, hk0, hk1, Nat.succ_ne_zero, ite_true, ite_false]
      have hQ := hQrec k hk
      have hCeq := hC.2.2 (n0 + k + 2) (by omega)
      have hsub1 : n0 + k + 2 - 1 = n0 + k + 1 := by omega
      have hsub2 : n0 + k + 2 - 2 = n0 + k := by omega
      rw [hsub1, hsub2] at hCeq
      have hadd : n0 + (k + 1) = n0 + k + 1 := by omega
      have hsub : n0 + k + 1 - 1 = n0 + k := by omega
      have hQ_l := hQ_le (k + 1) hk1
      rw [hadd, hsub] at hQ_l
      simp only [Δ, v]
      rw [hadd, hsub, hQ, show n0 + k + 1 + 1 = n0 + k + 2 by omega, hCeq]
      have h4 : n0 + k + 1 - Q1 (n0 + k) + 1 = n0 + k + 2 - Q1 (n0 + k) := by omega
      rw [h4]; push_cast; ring
    · by_cases hkeq : k = 3 * K
      · subst hkeq
        simp [dExt, vExt, rExt]
      · have h1 : ¬ k ≤ 3 * K := by omega
        have h2 : ¬ k + 1 ≤ 3 * K := by omega
        simp [dExt, vExt, rExt, h1, h2, hkeq]
  have hrMExt : ∀ k, |rExt (k + 1)| ≤ M := by
    intro k
    by_cases hk : k < 3 * K
    · have hk1 : k + 1 ≤ 3 * K := by omega
      simp only [rExt, Nat.succ_ne_zero, hk1, ite_true, ite_false]
      have hadd : n0 + (k + 1) = n0 + k + 1 := by omega
      have hsub : n0 + k + 1 - 1 = n0 + k := by omega
      rw [hadd, hsub]; exact hrM k hk
    · have hk1 : ¬ k + 1 ≤ 3 * K := by omega
      simp [rExt, hk1, hM0]
  have hmain := (satz2_q1_multischritt_hexagon_kontraktion_und_bulk_reduktion).2.2.2.1
  have hEqK : dExt (3 * K) = Δ (n0 + 3 * K) ∧ vExt (3 * K) = v (n0 + 3 * K) := by
    simp [dExt, vExt]
  have hEq0 : dExt 0 = Δ n0 ∧ vExt 0 = v n0 := by
    simp [dExt, vExt]
  constructor
  · have hlip47 : ∀ k, 7 * |vExt (k + 1)| ≤ 4 * |dExt k| + 8 := by
      intro k
      by_cases hk : k < 3 * K
      · have hk0 : k ≤ 3 * K := by omega
        have hk1 : k + 1 ≤ 3 * K := by omega
        simp only [dExt, vExt, hk0, hk1, ite_true]
        have hlip := (hC_step_lip (n0 + (k + 1) + 1 - Q1 (n0 + (k + 1) - 1))
          (n0 + (k + 1) + 1 - C (n0 + (k + 1))) (hpos_Q (k + 1) hk1) (hpos_C (k + 1) hk1)).2.1
        dsimp only [v]
        rw [harg_eq k hk] at hlip
        exact hlip
      · have hk1 : ¬ k + 1 ≤ 3 * K := by omega
        simp only [vExt, hk1, ite_false, abs_zero, mul_zero]
        have := abs_nonneg (dExt k); linarith
    have hres := hmain 4 7 8 M dExt vExt rExt (by omega) (by omega) (by omega) hM0
      hbetExt hlip47 hrecExt hrMExt K
    rw [hEqK.1, hEqK.2, hEq0.1, hEq0.2] at hres
    linarith
  · intro g hg hsmall
    have hlip12 : ∀ k, 2 * |vExt (k + 1)| ≤ 1 * |dExt k| + (g : ℤ) := by
      intro k
      by_cases hk : k < 3 * K
      · have hk0 : k ≤ 3 * K := by omega
        have hk1 : k + 1 ≤ 3 * K := by omega
        simp only [dExt, vExt, hk0, hk1, ite_true]
        have hlip := (hC_step_lip (n0 + (k + 1) + 1 - Q1 (n0 + (k + 1) - 1))
          (n0 + (k + 1) + 1 - C (n0 + (k + 1))) (hpos_Q (k + 1) hk1) (hpos_C (k + 1) hk1)).2.2
          g hg (by rw [harg_eq k hk]; exact hsmall k hk)
        dsimp only [v]
        rw [harg_eq k hk] at hlip
        linarith
      · have hk1 : ¬ k + 1 ≤ 3 * K := by omega
        simp only [vExt, hk1, ite_false, abs_zero, mul_zero]
        have := abs_nonneg (dExt k); linarith
    have hres := hmain 1 2 (g : ℤ) M dExt vExt rExt (by omega) (by omega) (by omega) hM0
      hbetExt hlip12 hrecExt hrMExt K
    rw [hEqK.1, hEqK.2, hEq0.1, hEq0.2] at hres
    have h1p : (1 : ℤ) ^ K = 1 := one_pow K
    rw [h1p] at hres
    linarith

-- ============================================================================
-- HAUPTSATZ 3 (ZIEL 4B-3): EXAKTER SCHALENEND-RESET V_K(2^(g+1)-1) = 2^g
--                          & ERSTE-HÄLFTE-LOCK-IN OHNE SCHALENDRIFT
-- ============================================================================

/-- **Hauptsatz 3 (Ziel 4B-3 — Exaktes Schalenend-Reset-Theorem `V_K(2^(g+1)-1) = 2^g`,
    exakter Erste-Hälfte-Lock-in `V_K = Q^(1)` und globale Driftfreiheit `V_K(n) < n`):**
Für jede Conolly-Folge `C`, `Q1` und obere 1D-Geodäte `VK` (`IsVKGeodesic C Q1 VK`) gelten:
1. **Teil A (Monotonie & obere Hülle):** `VK` ist schwach monoton (`1 ≤ a ≤ b → VK a ≤ VK b`)
   und dominiert `Q1` punktweise (`Q1 n ≤ VK n`).
2. **Teil B (Exakter Erste-Hälfte-Lock-in auf `I_g^L = [2^g, 3·2^(g-1) - 1]`):**
   Gilt in Schale `g - 1` (`g ≥ 3`) der Schalenend-Reset `VK (2^g - 1) = 2^(g - 1)` samt
   Erste-Hälfte-Lock-in `∀ s ≤ 2^(g - 2) - 1, VK (2^(g - 1) + s) = Q1 (2^(g - 1) + s)`,
   und erfüllt `Q1` auf `I_g^L` die bereits in Phase 2 bewiesene Lock-in-Darstellung
   `Q1 (2^g + r) = 2^(g - 1) + C (r + 2)` (`0 ≤ r ≤ 2^(g - 1) - 2`),
   `Q1 (3·2^(g - 1) - 1) = 3·2^(g - 2)` samt Endankern `Q1 (2^g - 2) = Q1 (2^g - 1) = 2^(g - 1)`,
   so gilt **unbedingt ohne Ausnahme**:
     `∀ r ≤ 2^(g - 1) - 1, VK (2^g + r) = Q1 (2^g + r)` (Null Geodäten-Exzess auf `I_g^L`!).
3. **Teil C (Exakter Schalenend-Reset `V_K(2^(g+1) - 2) = V_K(2^(g+1) - 1) = 2^g` &
   strikte globale Schranke `V_K(n) + (2^(g - 1) - 1) ≤ n`):**
   Aus den symmetrischen Schalenankern `VK (2^g - 2) = VK (2^g - 1) = 2^(g - 1)`,
   `VK (3·2^(g - 1) - 1) ≤ 3·2^(g - 2)` (sofort aus Teil B!), den Endankern aus `g - 1`,
   dem Mittelpunkts-Plateau und `(C-Right)` auf `R_g` folgt unbedingt:
   - `∀ n ∈ [3·2^(g - 1), 2^(g + 1) - 1], VK n ≤ 2^g`;
   - `VK (2^(g + 1) - 2) = 2^g ∧ VK (2^(g + 1) - 1) = 2^g` (Null akkumulierte Schalendrift!);
   - zusammen mit Teil B: `∀ n ∈ [2^g, 2^(g + 1) - 1], VK n + (2^(g - 1) - 1) ≤ n` (`V_K(n) < n`!).
4. **Teil D (Unbedingter Induktionsanker `g = 3`):** Aus den Anfangswerten `1..7` folgen
   `VK 4 = Q1 4`, `VK 5 = Q1 5`, `VK 6 = 4`, `VK 7 = 4`. -/
theorem satz3_vk_schalenend_reset_erste_haelfte_lockin_und_driftfreiheit
    (C Q1 VK : ℕ → ℕ) (hC : IsConolly C) (hVK : IsVKGeodesic C Q1 VK) :
    -- Teil A: Monotonie & punktweise Dominanz Q1 ≤ VK
    ((∀ a b, 1 ≤ a → a ≤ b → VK a ≤ VK b) ∧
     (Q1 1 = 1 → Q1 2 = 1 →
      (∀ n, 3 ≤ n → Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) ∧
        1 ≤ n - Q1 (n - 1) ∧ n - Q1 (n - 1) < n) →
      ∀ n, 1 ≤ n → Q1 n ≤ VK n)) ∧
    -- Teil B: Exakter Erste-Hälfte-Lock-in VK(2^g + r) = Q1(2^g + r) für 0 ≤ r ≤ 2^(g-1) - 1
    (∀ g, 3 ≤ g →
      (∀ n, 2 ^ g ≤ n → n < 3 * 2 ^ (g - 1) →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      Q1 (2 ^ g - 2) = 2 ^ (g - 1) →
      Q1 (2 ^ g - 1) = 2 ^ (g - 1) →
      (∀ r, r ≤ 2 ^ (g - 1) - 2 → Q1 (2 ^ g + r) = 2 ^ (g - 1) + C (r + 2)) →
      Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) →
      VK (2 ^ g - 1) = 2 ^ (g - 1) →
      (∀ s, s ≤ 2 ^ (g - 2) - 1 → VK (2 ^ (g - 1) + s) = Q1 (2 ^ (g - 1) + s)) →
      ∀ r, r ≤ 2 ^ (g - 1) - 1 → VK (2 ^ g + r) = Q1 (2 ^ g + r)) ∧
    -- Teil C: Exakter Schalenend-Reset VK(2^(g+1)-2) = VK(2^(g+1)-1) = 2^g & globale Schranke < n
    (∀ g, 3 ≤ g →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      Q1 (2 ^ g - 2) = 2 ^ (g - 1) →
      Q1 (2 ^ g - 1) = 2 ^ (g - 1) →
      Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) →
      Q1 (3 * 2 ^ (g - 1) - 2) = 3 * 2 ^ (g - 2) →
      (∀ m, m < 2 ^ g → Q1 m ≤ 2 ^ (g - 1)) →
      (∀ k, 3 * 2 ^ (g - 1) ≤ k → k ≤ 2 ^ (g + 1) - 2 → k + 2 - 2 ^ g ≤ Q1 k) →
      VK (2 ^ g - 2) = 2 ^ (g - 1) →
      VK (2 ^ g - 1) = 2 ^ (g - 1) →
      VK (3 * 2 ^ (g - 1) - 1) ≤ 3 * 2 ^ (g - 2) →
      (∀ r, r ≤ 2 ^ (g - 1) - 2 → VK (2 ^ g + r) = 2 ^ (g - 1) + C (r + 2)) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → VK n ≤ 2 ^ g) ∧
      VK (2 ^ (g + 1) - 2) = 2 ^ g ∧
      VK (2 ^ (g + 1) - 1) = 2 ^ g ∧
      (∀ n, 2 ^ g ≤ n → n < 2 ^ (g + 1) → VK n + (2 ^ (g - 1) - 1) ≤ n)) ∧
    -- Teil D: Unbedingter Induktionsanker g = 3 (Basiswerte 1..7)
    (Q1 1 = 1 → Q1 2 = 1 →
      (∀ n, 3 ≤ n → n ≤ 7 → Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      VK 4 = Q1 4 ∧ VK 5 = Q1 5 ∧ VK 6 = 4 ∧ VK 7 = 4) := by
  obtain ⟨hCpow, _, hCslow, _, _⟩ := conolly_core_algebra C hC
  rcases hVK with ⟨hVK1, hVK2, hVKrec⟩
  have hC1 : C 1 = 1 := hC.1
  have hC2 : C 2 = 1 := hC.2.1
  have hCmono : ∀ a b, 1 ≤ a → a ≤ b → C a ≤ C b := by
    intro a b ha hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => simp
    | succ t iht =>
      have hs := (hCslow (a + t + 1) (by omega)).1
      rw [show a + t + 1 - 1 = a + t by omega] at hs
      rw [show a + (t + 1) = a + t + 1 by omega]; exact le_trans (iht (by omega)) hs
  -- Teil A1: Monotonie von VK
  have hVKmono : ∀ a b, 1 ≤ a → a ≤ b → VK a ≤ VK b := by
    intro a b ha hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => simp
    | succ t iht =>
      have hstep : VK (a + t) ≤ VK (a + t + 1) := by
        by_cases h1 : a + t = 1
        · rw [h1, show 1 + 1 = 2 by omega, hVK1, hVK2]
        · have hr := hVKrec (a + t + 1) (by omega)
          rw [show a + t + 1 - 1 = a + t by omega] at hr
          rw [hr]; exact le_max_left _ _
      rw [show a + (t + 1) = a + t + 1 by omega]
      exact le_trans (iht (by omega)) hstep
  -- Teil A2: Punktweise Dominanz Q1 n ≤ VK n
  have hQ1_le_VK : Q1 1 = 1 → Q1 2 = 1 →
      (∀ n, 3 ≤ n → Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) ∧
        1 ≤ n - Q1 (n - 1) ∧ n - Q1 (n - 1) < n) →
      ∀ n, 1 ≤ n → Q1 n ≤ VK n := by
    intro hQ1 hQ2 hQrec n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1; rw [hQ1, hVK1]
      by_cases hn2 : n = 2
      · subst hn2; rw [hQ2, hVK2]
      obtain ⟨hrec_n, ha1, halt⟩ := hQrec n (by omega)
      have hih := ih (n - Q1 (n - 1)) halt ha1
      rw [hrec_n, hVKrec n (by omega)]
      exact le_trans (Nat.add_le_add_right hih _) (le_max_right _ _)
  refine ⟨⟨hVKmono, hQ1_le_VK⟩, ?_, ?_, ?_⟩
  · -- Teil B: Exakter Erste-Hälfte-Lock-in VK (2^g + r) = Q1 (2^g + r) für 0 ≤ r ≤ 2^(g-1) - 1
    intro g hg hQrec _ hQend1 hQlock hQmid hVK_end hVK_prev r hr
    have hp_g := two_pow_pred_mul g (by omega)
    have hp_gm1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
      simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_pred_mul (g - 1) (by omega)
    have h4gm2 : 2 ≤ 2 ^ (g - 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (g - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsub_mono : ∀ x y, 1 ≤ x → x ≤ y → x - C (x + 1) ≤ y - C (y + 1) := by
      intro x y hx hxy
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy
      induction t with
      | zero => simp
      | succ t iht =>
        have h1 := iht (by omega)
        have hs := (hCslow (x + t + 2) (by omega)).2
        rw [show x + t + 2 - 1 = x + t + 1 by omega] at hs
        have hle_c : C (x + t + 1) ≤ x + t + 1 := by
          have : C (x + t + 1) ≤ C 1 + (x + t) := by
            clear h1 hs iht hxy hx
            induction (x + t) with
            | zero => simp
            | succ k ihk =>
              have hsk := (hCslow (k + 2) (by omega)).2
              rw [show k + 2 - 1 = k + 1 by omega] at hsk
              rw [show k + 1 + 1 = k + 2 by omega]; omega
          rw [hC1] at this; omega
        rw [show x + (t + 1) = x + t + 1 by omega, show x + t + 1 + 1 = x + t + 2 by omega]; omega
    induction r with
    | zero =>
      have hn := hVKrec (2 ^ g) (by omega)
      have hqn := hQrec (2 ^ g) le_rfl (by omega)
      have ha : 2 ^ g - Q1 (2 ^ g - 1) = 2 ^ (g - 1) + 0 := by rw [hQend1]; omega
      rw [show 2 ^ g + 0 = 2 ^ g by omega, hn, ha, hVK_prev 0 (by omega), ← ha, ← hqn]
      have hq0 : Q1 (2 ^ g) = 2 ^ (g - 1) + 1 := by
        have := hQlock 0 (by omega); simpa [hC2] using this
      rw [hVK_end, hq0]; exact max_eq_right (by omega)
    | succ r ihr =>
      have hprev_eq : VK (2 ^ g + r) = Q1 (2 ^ g + r) := ihr (by omega)
      have hn := hVKrec (2 ^ g + (r + 1)) (by omega)
      have hqn := hQrec (2 ^ g + (r + 1)) (by omega) (by omega)
      rw [show 2 ^ g + (r + 1) - 1 = 2 ^ g + r by omega, hprev_eq] at hn
      rw [show 2 ^ g + (r + 1) - 1 = 2 ^ g + r by omega] at hqn
      by_cases hlast : r + 1 = 2 ^ (g - 1) - 1
      · have hq_prev : Q1 (2 ^ g + r) = 3 * 2 ^ (g - 2) := by
          rw [hQlock r (by omega), show r + 2 = 2 ^ (g - 1) by omega,
              hCpow (g - 1) (by omega), show g - 1 - 1 = g - 2 by omega]; omega
        have hq_cur : Q1 (2 ^ g + (r + 1)) = 3 * 2 ^ (g - 2) := by
          rw [show 2 ^ g + (r + 1) = 3 * 2 ^ (g - 1) - 1 by omega]; exact hQmid
        have ha : 2 ^ g + (r + 1) - Q1 (2 ^ g + r) = 2 ^ (g - 1) + (2 ^ (g - 2) - 1) := by
          rw [hq_prev]; omega
        rw [ha, hVK_prev (2 ^ (g - 2) - 1) le_rfl, ← ha, ← hqn, hq_prev, hq_cur] at hn
        rw [hn, hq_cur]; exact max_eq_right le_rfl
      · have hq_prev : Q1 (2 ^ g + r) = 2 ^ (g - 1) + C (r + 2) := hQlock r (by omega)
        have hq_cur : Q1 (2 ^ g + (r + 1)) = 2 ^ (g - 1) + C (r + 3) := hQlock (r + 1) (by omega)
        have hC_ge1 : 1 ≤ C (r + 2) := by
          have := hCmono 1 (r + 2) le_rfl (by omega); rw [hC1] at this; exact this
        have hC_le_r1 : C (r + 2) ≤ r + 1 := by
          have hstep1 : ∀ t, C (t + 2) ≤ t + 1 := by
            intro t; induction t with
            | zero => simp [hC2]
            | succ t iht =>
              have hs := (hCslow (t + 3) (by omega)).2
              rw [show t + 3 - 1 = t + 2 by omega] at hs
              rw [show t + 1 + 2 = t + 3 by omega]; omega
          exact hstep1 r
        set s := (r + 1) - C (r + 2)
        have hs_le : s ≤ 2 ^ (g - 2) - 1 := by
          have h1 := hsub_mono (r + 1) (2 ^ (g - 1) - 2) (by omega) (by omega)
          have hC_top : C (2 ^ (g - 1) - 1) ≤ 2 ^ (g - 2) := by
            have := hCmono (2 ^ (g - 1) - 1) (2 ^ (g - 1)) (by omega) (by omega)
            rw [hCpow (g - 1) (by omega), show g - 1 - 1 = g - 2 by omega] at this; exact this
          have hC_top_ge : 2 ^ (g - 2) ≤ C (2 ^ (g - 1) - 1) := by
            have hdev_prev := (conolly_core_algebra C hC).2.2.2.1 (g - 2) (2 ^ (g - 1) - 1)
              (by omega) (by omega) (by rw [show g - 2 + 1 = g - 1 by omega]; omega)
            omega
          have hsub_eq : 2 ^ (g - 1) - 2 + 1 = 2 ^ (g - 1) - 1 := by omega
          have hr_eq : r + 1 + 1 = r + 2 := by omega
          rw [hsub_eq, hr_eq] at h1; omega
        have ha : 2 ^ g + (r + 1) - Q1 (2 ^ g + r) = 2 ^ (g - 1) + s := by
          rw [hq_prev]; dsimp only [s]; omega
        rw [ha, hVK_prev s hs_le, ← ha, ← hqn] at hn
        have hq_mono : Q1 (2 ^ g + r) ≤ Q1 (2 ^ g + (r + 1)) := by
          rw [hq_prev, hq_cur]
          have := hCmono (r + 2) (r + 3) (by omega) (by omega); omega
        rw [hn]; exact max_eq_right hq_mono
  · -- Teil C: Exakter Schalenend-Reset VK(2^(g+1)-2) = VK(2^(g+1)-1) = 2^g & globale Schranke < n
    intro g hg hQrec _ _ hQmid1 hQmid2 hQprev_ub hCR hVK_end2 hVK_end hVK_mid hVK_left
    have hp_g1 := two_pow_succ_eq g
    have hp_g := two_pow_pred_mul g (by omega)
    have hp_gm1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
      simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_pred_mul (g - 1) (by omega)
    have h8g : 8 ≤ 2 ^ g := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    have hC_ub : ∀ m, 1 ≤ m → m ≤ 2 ^ g → C m ≤ 2 ^ (g - 1) := fun m hm1 hm2 =>
      le_trans (hCmono m (2 ^ g) hm1 hm2) (le_of_eq (hCpow g (by omega)))
    have hCR_ext : ∀ k, 3 * 2 ^ (g - 1) - 2 ≤ k → k ≤ 2 ^ (g + 1) - 2 → k + 2 - 2 ^ g ≤ Q1 k := by
      intro k hk1 hk2
      by_cases hk : 3 * 2 ^ (g - 1) ≤ k
      · exact hCR k hk hk2
      · have : k = 3 * 2 ^ (g - 1) - 1 ∨ k = 3 * 2 ^ (g - 1) - 2 := by omega
        rcases this with rfl | rfl <;> [rw [hQmid1]; rw [hQmid2]] <;> omega
    have hQ_ub : ∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → Q1 n ≤ 2 ^ g := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn1 hn2
        rw [hQrec n hn1 hn2]
        have hq1_ub : Q1 (n - 1) ≤ 2 ^ g := by
          by_cases h1 : 3 * 2 ^ (g - 1) ≤ n - 1
          · exact ih (n - 1) (by omega) h1 (by omega)
          · rw [show n - 1 = 3 * 2 ^ (g - 1) - 1 by omega, hQmid1]; omega
        have hq2_ub : Q1 (n - 2) ≤ 2 ^ g := by
          by_cases h2 : 3 * 2 ^ (g - 1) ≤ n - 2
          · exact ih (n - 2) (by omega) h2 (by omega)
          · have : n - 2 = 3 * 2 ^ (g - 1) - 1 ∨ n - 2 = 3 * 2 ^ (g - 1) - 2 := by omega
            rcases this with h | h <;> [rw [h, hQmid1]; rw [h, hQmid2]] <;> omega
        have h1 := hCR_ext (n - 1) (by omega) (by omega)
        have h2 := hCR_ext (n - 2) (by omega) (by omega)
        have hQa := hQprev_ub (n - Q1 (n - 1)) (by omega)
        have hCb := hC_ub (n - Q1 (n - 2)) (by omega) (by omega)
        omega
    have hVK_ub_R : ∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → VK n ≤ 2 ^ g := by
      intro n hn1 hn2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
      clear hn1
      induction k with
      | zero =>
        rw [add_zero, hVKrec (3 * 2 ^ (g - 1)) (by omega)]
        apply max_le (by omega : VK (3 * 2 ^ (g - 1) - 1) ≤ 2 ^ g)
        have h1 := hCR_ext (3 * 2 ^ (g - 1) - 1) (by omega) (by omega)
        have h2 := hCR_ext (3 * 2 ^ (g - 1) - 2) (by omega) (by omega)
        have ha_le : 3 * 2 ^ (g - 1) - Q1 (3 * 2 ^ (g - 1) - 1) ≤ 2 ^ g - 1 := by omega
        have ha_ge : 1 ≤ 3 * 2 ^ (g - 1) - Q1 (3 * 2 ^ (g - 1) - 1) := by rw [hQmid1]; omega
        have hb_le : 3 * 2 ^ (g - 1) - Q1 (3 * 2 ^ (g - 1) - 2) ≤ 2 ^ g := by omega
        have hb_ge : 1 ≤ 3 * 2 ^ (g - 1) - Q1 (3 * 2 ^ (g - 1) - 2) := by rw [hQmid2]; omega
        have hVa := le_trans (hVKmono _ (2 ^ g - 1) ha_ge ha_le) (le_of_eq hVK_end)
        have hCb := hC_ub _ hb_ge hb_le
        omega
      | succ k ihk =>
        set m := 3 * 2 ^ (g - 1) + (k + 1)
        have hm_prev : VK (m - 1) ≤ 2 ^ g := by
          rw [show m - 1 = 3 * 2 ^ (g - 1) + k by omega]; exact ihk (by omega)
        rw [hVKrec m (by omega)]
        apply max_le hm_prev
        have hq1_ub : Q1 (m - 1) ≤ 2 ^ g := hQ_ub (m - 1) (by omega) (by omega)
        have hq2_ub : Q1 (m - 2) ≤ 2 ^ g := by
          by_cases h2 : 3 * 2 ^ (g - 1) ≤ m - 2
          · exact hQ_ub (m - 2) h2 (by omega)
          · rw [show m - 2 = 3 * 2 ^ (g - 1) - 1 by omega, hQmid1]; omega
        have h1 := hCR_ext (m - 1) (by omega) (by omega)
        have h2 := hCR_ext (m - 2) (by omega) (by omega)
        have hVa := le_trans (hVKmono (m - Q1 (m - 1)) (2 ^ g - 1) (by omega) (by omega)) (le_of_eq hVK_end)
        have hCb := hC_ub (m - Q1 (m - 2)) (by omega) (by omega)
        omega
    have hC_end1 : C (2 ^ g - 1) = 2 ^ (g - 1) := by
      have hle := hC_ub (2 ^ g - 1) (by omega) (by omega)
      have hdev_g := (conolly_core_algebra C hC).2.2.2.1 (g - 1) (2 ^ g - 1)
        (by omega) (by omega) (by rw [show g - 1 + 1 = g by omega]; omega)
      omega
    have hC_end2 : C (2 ^ g - 2) = 2 ^ (g - 1) := by
      have hle := hC_ub (2 ^ g - 2) (by omega) (by omega)
      have hinv_C := (conolly_core_algebra C hC).2.2.2.2
      have hpop_sub1 : popcount (2 ^ (g - 1) - 1) = g - 1 := by
        have hgen : ∀ k, popcount (2 ^ k - 1) = k := by
          intro k; induction k with
          | zero => simp [popcount]
          | succ k ihk =>
            have hpk := two_pow_succ_eq k
            have h1k := Nat.one_le_pow k 2 (by decide)
            rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by omega, popcount_two_mul_add_one, ihk]
        exact hgen (g - 1)
      have hlt_LC : L_C (2 ^ (g - 1) - 1) < 2 ^ g - 2 := by
        unfold L_C; rw [hpop_sub1]; omega
      have hgt : ¬ C (2 ^ g - 2) ≤ 2 ^ (g - 1) - 1 := by
        rw [hinv_C (2 ^ (g - 1) - 1) (by omega) (2 ^ g - 2) (by omega)]; omega
      omega
    have hVK_end2_ge : 2 ^ g ≤ VK (2 ^ (g + 1) - 2) := by
      have hn := hVKrec (2 ^ (g + 1) - 2) (by omega)
      have hq3_ub := hQ_ub (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hq3_lb := hCR (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hq4_ub : Q1 (2 ^ (g + 1) - 4) ≤ 2 ^ g := by
        by_cases h4 : 3 * 2 ^ (g - 1) ≤ 2 ^ (g + 1) - 4
        · exact hQ_ub (2 ^ (g + 1) - 4) h4 (by omega)
        · have : 2 ^ (g + 1) - 4 = 3 * 2 ^ (g - 1) - 1 ∨ 2 ^ (g + 1) - 4 = 3 * 2 ^ (g - 1) - 2 := by omega
          rcases this with h | h <;> [rw [h, hQmid1]; rw [h, hQmid2]] <;> omega
      have hq4_lb := hCR_ext (2 ^ (g + 1) - 4) (by omega) (by omega)
      have ha_cases : 2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 1) = 2 ^ g - 2 ∨
                      2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 1) = 2 ^ g - 1 := by
        rw [show 2 ^ (g + 1) - 2 - 1 = 2 ^ (g + 1) - 3 by omega]; omega
      have hb_cases : 2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2) = 2 ^ g - 2 ∨
                      2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2) = 2 ^ g - 1 ∨
                      2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2) = 2 ^ g := by
        rw [show 2 ^ (g + 1) - 2 - 2 = 2 ^ (g + 1) - 4 by omega]; omega
      have hVa : VK (2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 1)) = 2 ^ (g - 1) := by
        rcases ha_cases with ha | ha <;> rw [ha] <;> [exact hVK_end2; exact hVK_end]
      have hCb : C (2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2)) = 2 ^ (g - 1) := by
        rcases hb_cases with hb | hb | hb <;> rw [hb]
        · exact hC_end2
        · exact hC_end1
        · exact hCpow g (by omega)
      rw [hn, hVa, hCb]
      exact le_trans (by omega) (le_max_right _ _)
    have hVK_end2_eq : VK (2 ^ (g + 1) - 2) = 2 ^ g :=
      le_antisymm (hVK_ub_R (2 ^ (g + 1) - 2) (by omega) (by omega)) hVK_end2_ge
    have hVK_end1_eq : VK (2 ^ (g + 1) - 1) = 2 ^ g := by
      have hle := hVK_ub_R (2 ^ (g + 1) - 1) (by omega) (by omega)
      have hge := hVKmono (2 ^ (g + 1) - 2) (2 ^ (g + 1) - 1) (by omega) (by omega)
      omega
    have hVK_margin : ∀ n, 2 ^ g ≤ n → n < 2 ^ (g + 1) → VK n + (2 ^ (g - 1) - 1) ≤ n := by
      intro n hn1 hn2
      by_cases hR : 3 * 2 ^ (g - 1) ≤ n
      · have hle := hVK_ub_R n hR hn2; omega
      · by_cases hmid : n = 3 * 2 ^ (g - 1) - 1
        · rw [hmid]; omega
        · set r := n - 2 ^ g
          have hr_le : r ≤ 2 ^ (g - 1) - 2 := by omega
          have hn_eq : n = 2 ^ g + r := by omega
          have hVeq := hVK_left r hr_le
          have hC_le_r1 : C (r + 2) ≤ r + 1 := by
            have hstep1 : ∀ t, C (t + 2) ≤ t + 1 := by
              intro t; induction t with
              | zero => simp [hC2]
              | succ t iht =>
                have hs := (hCslow (t + 3) (by omega)).2
                rw [show t + 3 - 1 = t + 2 by omega] at hs
                rw [show t + 1 + 2 = t + 3 by omega]; omega
            exact hstep1 r
          rw [hn_eq, hVeq]; omega
    exact ⟨hVK_ub_R, hVK_end2_eq, hVK_end1_eq, hVK_margin⟩
  · -- Teil D: Unbedingter Induktionsanker g = 3 (Basiswerte 1..7)
    intro hQ1 hQ2 hQrec7
    have hC3 : C 3 = 2 := by have := hC.2.2 3 (by omega); simp [hC1, hC2] at this; exact this
    have hC4 : C 4 = 2 := by simpa using hCpow 2 (by omega)
    have hQ3 : Q1 3 = 2 := by have := hQrec7 3 (by omega) (by omega); simp [hQ1, hQ2, hC2] at this; exact this
    have hQ4 : Q1 4 = 3 := by have := hQrec7 4 (by omega) (by omega); simp [hQ2, hQ3, hC3] at this; exact this
    have hQ5 : Q1 5 = 3 := by have := hQrec7 5 (by omega) (by omega); simp [hQ2, hQ3, hQ4, hC3] at this; exact this
    have hV3 : VK 3 = 2 := by have := hVKrec 3 (by omega); simp [hVK2, hQ1, hQ2, hC2] at this; exact this
    have hV4 : VK 4 = 3 := by have := hVKrec 4 (by omega); simp [hVK2, hV3, hQ2, hQ3, hC3] at this; exact this
    have hV5 : VK 5 = 3 := by have := hVKrec 5 (by omega); simp [hVK2, hV4, hQ3, hQ4, hC3] at this; exact this
    have hV6 : VK 6 = 4 := by have := hVKrec 6 (by omega); simp [hV3, hV5, hQ4, hQ5, hC3] at this; exact this
    have hV7 : VK 7 = 4 := by
      have hQ6 : Q1 6 = 4 := by have := hQrec7 6 (by omega) (by omega); simp [hQ3, hQ4, hQ5, hC3] at this; exact this
      have := hVKrec 7 (by omega); simp [hV3, hV6, hQ5, hQ6, hC4] at this; exact this
    exact ⟨by omega, by omega, hV6, hV7⟩

end Erdos422Phase4Rolle3

-- ============================================================================
-- Vektor 4C-1 (Rolle 1 — Kombinatorik: Gekoppelte Perioden P = 8, 10 & Bandbreite W <= 7)
-- ============================================================================

namespace Erdos422Phase4Rolle1

private lemma periodic_mod (f : ℤ → ℤ) (p : ℤ)
    (hper : ∀ n : ℤ, f (n + p) = f n) : ∀ n : ℤ, f n = f (n % p) := by
  have hmul : ∀ k : ℤ, ∀ r : ℤ, f (r + k * p) = f r := by
    intro k
    refine Int.induction_on k ?zero ?succ ?pred
    · intro r; simp
    · intro k ih r
      have h1 : r + ((k : ℤ) + 1) * p = (r + (k : ℤ) * p) + p := by ring
      rw [h1, hper, ih]
    · intro k ih r
      have h1 : r + (-(k : ℤ) - 1) * p + p = r + (-(k : ℤ)) * p := by ring
      rw [← hper (r + (-(k : ℤ) - 1) * p), h1, ih]
  intro n
  have hdiv : n % p + (n / p) * p = n := by
    have := Int.mul_ediv_add_emod n p
    linarith
  calc
    f n = f (n % p + (n / p) * p) := by rw [hdiv]
    _ = f (n % p) := hmul (n / p) (n % p)

/-! ## Teil 1: Ziel 4C-1A — Gekoppelte Nichtlineare `P = 8`-Unmoeglichkeit -/

section PeriodEight

private def a4Nat (n rPrev : Nat) : Nat := ((n + 9 - rPrev) / 2) % 4

private def b4Nat (n rPrev2 : Nat) : Nat := ((n + 10 - rPrev2) / 2) % 4

private def idx4 (f0 f1 f2 f3 : Nat) : Nat → Nat
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | _ => f3

private def coeffP8 (n k a_n b_n a_n4 b_n4 : Nat) : Int :=
  2 * (if n == k then (1 : Int) else 0) +
  (if (n + 3) % 4 == k then 1 else 0) +
  (if (n + 2) % 4 == k then 1 else 0) -
  (if a_n == k then 1 else 0) -
  (if b_n == k then 1 else 0) -
  (if a_n4 == k then 1 else 0) -
  (if b_n4 == k then 1 else 0)

private def det3Int (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private def cofactorSumP8 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Int :=
  let c01 := coeffP8 0 1 a0 b0 a4 b4
  let c02 := coeffP8 0 2 a0 b0 a4 b4
  let c03 := coeffP8 0 3 a0 b0 a4 b4
  let c11 := coeffP8 1 1 a1 b1 a5 b5
  let c12 := coeffP8 1 2 a1 b1 a5 b5
  let c13 := coeffP8 1 3 a1 b1 a5 b5
  let c21 := coeffP8 2 1 a2 b2 a6 b6
  let c22 := coeffP8 2 2 a2 b2 a6 b6
  let c23 := coeffP8 2 3 a2 b2 a6 b6
  let c31 := coeffP8 3 1 a3 b3 a7 b7
  let c32 := coeffP8 3 2 a3 b3 a7 b7
  let c33 := coeffP8 3 3 a3 b3 a7 b7
  let w0 :=  det3Int c11 c12 c13 c21 c22 c23 c31 c32 c33
  let w1 := -det3Int c01 c02 c03 c21 c22 c23 c31 c32 c33
  let w2 :=  det3Int c01 c02 c03 c11 c12 c13 c31 c32 c33
  let w3 := -det3Int c01 c02 c03 c11 c12 c13 c21 c22 c23
  w0 + w1 + w2 + w3

private lemma cofactor_linear_vanish
    (c01 c02 c03 c11 c12 c13 c21 c22 c23 c31 c32 c33 u1 u2 u3 : Int)
    (h0 : c01 * u1 + c02 * u2 + c03 * u3 = 6)
    (h1 : c11 * u1 + c12 * u2 + c13 * u3 = 6)
    (h2 : c21 * u1 + c22 * u2 + c23 * u3 = 6)
    (h3 : c31 * u1 + c32 * u2 + c33 * u3 = 6) :
    det3Int c11 c12 c13 c21 c22 c23 c31 c32 c33 +
    (-det3Int c01 c02 c03 c21 c22 c23 c31 c32 c33) +
    det3Int c01 c02 c03 c11 c12 c13 c31 c32 c33 +
    (-det3Int c01 c02 c03 c11 c12 c13 c21 c22 c23) = 0 := by
  have hid :
      det3Int c11 c12 c13 c21 c22 c23 c31 c32 c33 * (c01 * u1 + c02 * u2 + c03 * u3) +
      (-det3Int c01 c02 c03 c21 c22 c23 c31 c32 c33) * (c11 * u1 + c12 * u2 + c13 * u3) +
      det3Int c01 c02 c03 c11 c12 c13 c31 c32 c33 * (c21 * u1 + c22 * u2 + c23 * u3) +
      (-det3Int c01 c02 c03 c11 c12 c13 c21 c22 c23) * (c31 * u1 + c32 * u2 + c33 * u3) = 0 := by
    unfold det3Int
    ring
  rw [h0, h1, h2, h3] at hid
  omega

/-- Prueft ein einzelnes Paritaetstupel `(q0..q7) ∈ {0,1,2,3}^8`:
entweder verletzt es eine der 8 unbekanntenfreien `mod 8`-Kongruenzen
oder die exakte `4 × 4`-Kofaktorsumme verschwindet nicht. -/
private def refuteTupleP8 (q0 q1 q2 q3 q4 q5 q6 q7 : Nat) : Bool :=
  let r0 := 2 * q0
  let r1 := 2 * q1 + 1
  let r2 := 2 * q2
  let r3 := 2 * q3 + 1
  let r4 := 2 * q4
  let r5 := 2 * q5 + 1
  let r6 := 2 * q6
  let r7 := 2 * q7 + 1
  let f0 := (r0 + r4) % 8
  let f1 := (r1 + r5) % 8
  let f2 := (r2 + r6) % 8
  let f3 := (r3 + r7) % 8
  let a0 := a4Nat 0 r7; let b0 := b4Nat 0 r6
  if (2 * r0 + r7 + r6 + 5) % 8 != (idx4 f0 f1 f2 f3 a0 + idx4 f0 f1 f2 f3 b0) % 8 then true
  else
  let a1 := a4Nat 1 r0; let b1 := b4Nat 1 r7
  if (2 * r1 + r0 + r7 + 5) % 8 != (idx4 f0 f1 f2 f3 a1 + idx4 f0 f1 f2 f3 b1) % 8 then true
  else
  let a2 := a4Nat 2 r1; let b2 := b4Nat 2 r0
  if (2 * r2 + r1 + r0 + 5) % 8 != (idx4 f0 f1 f2 f3 a2 + idx4 f0 f1 f2 f3 b2) % 8 then true
  else
  let a3 := a4Nat 3 r2; let b3 := b4Nat 3 r1
  if (2 * r3 + r2 + r1 + 5) % 8 != (idx4 f0 f1 f2 f3 a3 + idx4 f0 f1 f2 f3 b3) % 8 then true
  else
  let a4 := a4Nat 4 r3; let b4 := b4Nat 4 r2
  if (2 * r4 + r3 + r2 + 5) % 8 != (idx4 f0 f1 f2 f3 a4 + idx4 f0 f1 f2 f3 b4) % 8 then true
  else
  let a5 := a4Nat 5 r4; let b5 := b4Nat 5 r3
  if (2 * r5 + r4 + r3 + 5) % 8 != (idx4 f0 f1 f2 f3 a5 + idx4 f0 f1 f2 f3 b5) % 8 then true
  else
  let a6 := a4Nat 6 r5; let b6 := b4Nat 6 r4
  if (2 * r6 + r5 + r4 + 5) % 8 != (idx4 f0 f1 f2 f3 a6 + idx4 f0 f1 f2 f3 b6) % 8 then true
  else
  let a7 := a4Nat 7 r6; let b7 := b4Nat 7 r5
  if (2 * r7 + r6 + r5 + 5) % 8 != (idx4 f0 f1 f2 f3 a7 + idx4 f0 f1 f2 f3 b7) % 8 then true
  else
  cofactorSumP8 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 != 0

private def all4 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3

private lemma all4_true (p : Nat → Bool) (h : all4 p = true) :
    ∀ x : Nat, x < 4 → p x = true := by
  intro x hx
  unfold all4 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> assumption

private def checkSliceP8 (q0 q1 : Nat) : Bool :=
  all4 fun q2 => all4 fun q3 => all4 fun q4 =>
    all4 fun q5 => all4 fun q6 => all4 fun q7 =>
      refuteTupleP8 q0 q1 q2 q3 q4 q5 q6 q7

private lemma checkSliceP8_00 : checkSliceP8 0 0 = true := by decide
private lemma checkSliceP8_01 : checkSliceP8 0 1 = true := by decide
private lemma checkSliceP8_02 : checkSliceP8 0 2 = true := by decide
private lemma checkSliceP8_03 : checkSliceP8 0 3 = true := by decide
private lemma checkSliceP8_10 : checkSliceP8 1 0 = true := by decide
private lemma checkSliceP8_11 : checkSliceP8 1 1 = true := by decide
private lemma checkSliceP8_12 : checkSliceP8 1 2 = true := by decide
private lemma checkSliceP8_13 : checkSliceP8 1 3 = true := by decide
private lemma checkSliceP8_20 : checkSliceP8 2 0 = true := by decide
private lemma checkSliceP8_21 : checkSliceP8 2 1 = true := by decide
private lemma checkSliceP8_22 : checkSliceP8 2 2 = true := by decide
private lemma checkSliceP8_23 : checkSliceP8 2 3 = true := by decide
private lemma checkSliceP8_30 : checkSliceP8 3 0 = true := by decide
private lemma checkSliceP8_31 : checkSliceP8 3 1 = true := by decide
private lemma checkSliceP8_32 : checkSliceP8 3 2 = true := by decide
private lemma checkSliceP8_33 : checkSliceP8 3 3 = true := by decide

private lemma refuteTupleP8_all (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (h0 : q0 < 4) (h1 : q1 < 4) (h2 : q2 < 4) (h3 : q3 < 4)
    (h4 : q4 < 4) (h5 : q5 < 4) (h6 : q6 < 4) (h7 : q7 < 4) :
    refuteTupleP8 q0 q1 q2 q3 q4 q5 q6 q7 = true := by
  have hs : checkSliceP8 q0 q1 = true := by
    have c0 : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 := by omega
    have c1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 ∨ q1 = 3 := by omega
    rcases c0 with rfl | rfl | rfl | rfl <;>
    rcases c1 with rfl | rfl | rfl | rfl
    · exact checkSliceP8_00
    · exact checkSliceP8_01
    · exact checkSliceP8_02
    · exact checkSliceP8_03
    · exact checkSliceP8_10
    · exact checkSliceP8_11
    · exact checkSliceP8_12
    · exact checkSliceP8_13
    · exact checkSliceP8_20
    · exact checkSliceP8_21
    · exact checkSliceP8_22
    · exact checkSliceP8_23
    · exact checkSliceP8_30
    · exact checkSliceP8_31
    · exact checkSliceP8_32
    · exact checkSliceP8_33
  unfold checkSliceP8 at hs
  exact all4_true _ (all4_true _ (all4_true _ (all4_true _ (all4_true _ (all4_true _ hs q2 h2) q3 h3) q4 h4) q5 h5) q6 h6) q7 h7

private lemma f_eq_coeff_row (F : ℤ → ℤ) (a_n b_n a_n4 b_n4 n : Nat)
    (hn : n < 4) (ha1 : a_n < 4) (hb1 : b_n < 4) (ha2 : a_n4 < 4) (hb2 : b_n4 < 4)
    (heq : 2 * F (n : ℤ) + F (((n + 3) % 4 : Nat) : ℤ) + F (((n + 2) % 4 : Nat) : ℤ) -
           F (a_n : ℤ) - F (b_n : ℤ) - F (a_n4 : ℤ) - F (b_n4 : ℤ) = 6) :
    coeffP8 n 1 a_n b_n a_n4 b_n4 * (F 1 - F 0) +
    coeffP8 n 2 a_n b_n a_n4 b_n4 * (F 2 - F 0) +
    coeffP8 n 3 a_n b_n a_n4 b_n4 * (F 3 - F 0) = 6 := by
  have hval : ∀ x : Nat, x < 4 →
      F (x : ℤ) - F 0 =
        (if x == 1 then (1 : Int) else 0) * (F 1 - F 0) +
        (if x == 2 then (1 : Int) else 0) * (F 2 - F 0) +
        (if x == 3 then (1 : Int) else 0) * (F 3 - F 0) := by
    intro x hx
    have cx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases cx with rfl | rfl | rfl | rfl <;> norm_num
  have h1 := hval n hn
  have h2 := hval ((n + 3) % 4) (Nat.mod_lt _ (by omega))
  have h3 := hval ((n + 2) % 4) (Nat.mod_lt _ (by omega))
  have h4 := hval a_n ha1
  have h5 := hval b_n hb1
  have h6 := hval a_n4 ha2
  have h7 := hval b_n4 hb2
  unfold coeffP8
  have hcomb :
      2 * (F (n : ℤ) - F 0) + (F (((n + 3) % 4 : Nat) : ℤ) - F 0) +
      (F (((n + 2) % 4 : Nat) : ℤ) - F 0) -
      (F (a_n : ℤ) - F 0) - (F (b_n : ℤ) - F 0) -
      (F (a_n4 : ℤ) - F 0) - (F (b_n4 : ℤ) - F 0) = 6 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7] at hcomb
  rw [← hcomb]
  ring

/-- **Hauptsatz 4C-1A (`half_slope_period_8_impossible`)**:
Es existiert KEINE globale ganzzahlige Loesung `Q : ℤ → ℤ` der Hofstadter-Rekursion
mit `8`-periodischem Halbsteigungs-Residuum `E(n) = 2 Q(n) - n` — vollstaendig
amplitudenfrei und ohne Linearisierungs-Entkopplung. -/
theorem half_slope_period_8_impossible (Q : ℤ → ℤ)
    (hQ : ∀ n : ℤ, Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hper : ∀ n : ℤ, 2 * Q (n + 8) - (n + 8) = 2 * Q n - n) : False := by
  let E : ℤ → ℤ := fun n => 2 * Q n - n
  let a : ℤ → ℤ := fun n => n - Q (n - 1)
  let b : ℤ → ℤ := fun n => n - Q (n - 2)
  let F : ℤ → ℤ := fun k => E k + E (k + 4)
  have hEper : ∀ n : ℤ, E (n + 8) = E n := hper
  have hEmod : ∀ n : ℤ, E n = E (n % 8) := periodic_mod E 8 hEper
  have hFper : ∀ k : ℤ, F (k + 4) = F k := by
    intro k
    dsimp only [F]
    have h8 : E (k + 4 + 4) = E k := by
      have : k + 4 + 4 = k + 8 := by ring
      rw [this, hEper]
    linarith
  have hFmod : ∀ k : ℤ, F k = F (k % 4) := periodic_mod F 4 hFper
  have ha2 : ∀ n : ℤ, 2 * a n = n + 1 - E (n - 1) := by
    intro n; dsimp only [a, E]; ring
  have hb2 : ∀ n : ℤ, 2 * b n = n + 2 - E (n - 2) := by
    intro n; dsimp only [b, E]; ring
  have ha8 : ∀ n : ℤ, a (n + 8) = a n + 4 := by
    intro n
    have h1 := ha2 (n + 8)
    have h2 := ha2 n
    have h3 : E (n + 8 - 1) = E (n - 1) := by
      have : n + 8 - 1 = (n - 1) + 8 := by ring
      rw [this, hEper]
    omega
  have hb8 : ∀ n : ℤ, b (n + 8) = b n + 4 := by
    intro n
    have h1 := hb2 (n + 8)
    have h2 := hb2 n
    have h3 : E (n + 8 - 2) = E (n - 2) := by
      have : n + 8 - 2 = (n - 2) + 8 := by ring
      rw [this, hEper]
    omega
  have hEeq : ∀ n : ℤ, 2 * E n + E (n - 1) + E (n - 2) - 3 = 2 * E (a n) + 2 * E (b n) := by
    intro n
    have hqn := hQ n
    have h1 := ha2 n
    have h2 := hb2 n
    dsimp only [E, a, b] at h1 h2 ⊢
    omega
  have hFeq : ∀ n : ℤ, 2 * E n + E (n - 1) + E (n - 2) - 3 = F (a n) + F (b n) := by
    intro n
    have h1 := hEeq n
    have h2 := hEeq (n + 8)
    have he0 : E (n + 8) = E n := hEper n
    have he1 : E (n + 8 - 1) = E (n - 1) := by
      have : n + 8 - 1 = (n - 1) + 8 := by ring
      rw [this, hEper]
    have he2 : E (n + 8 - 2) = E (n - 2) := by
      have : n + 8 - 2 = (n - 2) + 8 := by ring
      rw [this, hEper]
    rw [he0, he1, he2, ha8 n, hb8 n] at h2
    dsimp only [F]
    omega
  let rNat : Nat → Nat := fun k => (E (k : ℤ) % 8).toNat
  have hr_eq : ∀ k : Nat, (rNat k : ℤ) = E (k : ℤ) % 8 := by
    intro k; dsimp only [rNat]; omega
  have hr_lt : ∀ k : Nat, rNat k < 8 := by
    intro k; dsimp only [rNat]; omega
  have hr_par : ∀ k : Nat, rNat k % 2 = k % 2 := by
    intro k
    have h1 := hr_eq k
    have h2 : E (k : ℤ) = 2 * Q (k : ℤ) - (k : ℤ) := rfl
    omega
  let q0 := rNat 0 / 2; let q1 := rNat 1 / 2; let q2 := rNat 2 / 2; let q3 := rNat 3 / 2
  let q4 := rNat 4 / 2; let q5 := rNat 5 / 2; let q6 := rNat 6 / 2; let q7 := rNat 7 / 2
  have hq0 : q0 < 4 := by have := hr_lt 0; omega
  have hq1 : q1 < 4 := by have := hr_lt 1; omega
  have hq2 : q2 < 4 := by have := hr_lt 2; omega
  have hq3 : q3 < 4 := by have := hr_lt 3; omega
  have hq4 : q4 < 4 := by have := hr_lt 4; omega
  have hq5 : q5 < 4 := by have := hr_lt 5; omega
  have hq6 : q6 < 4 := by have := hr_lt 6; omega
  have hq7 : q7 < 4 := by have := hr_lt 7; omega
  have hr0 : rNat 0 = 2 * q0 := by have := hr_par 0; omega
  have hr1 : rNat 1 = 2 * q1 + 1 := by have := hr_par 1; omega
  have hr2 : rNat 2 = 2 * q2 := by have := hr_par 2; omega
  have hr3 : rNat 3 = 2 * q3 + 1 := by have := hr_par 3; omega
  have hr4 : rNat 4 = 2 * q4 := by have := hr_par 4; omega
  have hr5 : rNat 5 = 2 * q5 + 1 := by have := hr_par 5; omega
  have hr6 : rNat 6 = 2 * q6 := by have := hr_par 6; omega
  have hr7 : rNat 7 = 2 * q7 + 1 := by have := hr_par 7; omega
  have ha4_eq : ∀ n : Nat, a (n : ℤ) % 4 = (a4Nat n (rNat ((n + 7) % 8)) : ℤ) := by
    intro n
    have h2a := ha2 (n : ℤ)
    have hmod : E ((n : ℤ) - 1) = E (((n + 7) % 8 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 1), hEmod (((n + 7) % 8 : Nat) : ℤ)]
      congr 1; omega
    have hrp := hr_eq ((n + 7) % 8)
    have hrl := hr_lt ((n + 7) % 8)
    have hrpar := hr_par ((n + 7) % 8)
    dsimp only [a4Nat]
    omega
  have hb4_eq : ∀ n : Nat, b (n : ℤ) % 4 = (b4Nat n (rNat ((n + 6) % 8)) : ℤ) := by
    intro n
    have h2b := hb2 (n : ℤ)
    have hmod : E ((n : ℤ) - 2) = E (((n + 6) % 8 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 2), hEmod (((n + 6) % 8 : Nat) : ℤ)]
      congr 1; omega
    have hrp := hr_eq ((n + 6) % 8)
    have hrl := hr_lt ((n + 6) % 8)
    have hrpar := hr_par ((n + 6) % 8)
    dsimp only [b4Nat]
    omega
  have hF8_eq : ∀ k : Nat, k < 4 →
      F (k : ℤ) % 8 =
        (idx4 ((rNat 0 + rNat 4) % 8) ((rNat 1 + rNat 5) % 8)
              ((rNat 2 + rNat 6) % 8) ((rNat 3 + rNat 7) % 8) k : ℤ) := by
    intro k hk
    have ck : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases ck with rfl | rfl | rfl | rfl
    · dsimp only [F, idx4]
      have h0 := hr_eq 0; have h4 := hr_eq 4
      norm_num at h0 h4 ⊢; omega
    · dsimp only [F, idx4]
      have h1 := hr_eq 1; have h5 := hr_eq 5
      norm_num at h1 h5 ⊢; omega
    · dsimp only [F, idx4]
      have h2 := hr_eq 2; have h6 := hr_eq 6
      norm_num at h2 h6 ⊢; omega
    · dsimp only [F, idx4]
      have h3 := hr_eq 3; have h7 := hr_eq 7
      norm_num at h3 h7 ⊢; omega
  have hmod8 : ∀ n : Nat, n < 8 →
      (2 * rNat n + rNat ((n + 7) % 8) + rNat ((n + 6) % 8) + 5) % 8 =
      (idx4 ((rNat 0 + rNat 4) % 8) ((rNat 1 + rNat 5) % 8)
            ((rNat 2 + rNat 6) % 8) ((rNat 3 + rNat 7) % 8) (a4Nat n (rNat ((n + 7) % 8))) +
       idx4 ((rNat 0 + rNat 4) % 8) ((rNat 1 + rNat 5) % 8)
            ((rNat 2 + rNat 6) % 8) ((rNat 3 + rNat 7) % 8) (b4Nat n (rNat ((n + 6) % 8)))) % 8 := by
    intro n _
    have hfe := hFeq (n : ℤ)
    have he1 : E ((n : ℤ) - 1) = E (((n + 7) % 8 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 1), hEmod (((n + 7) % 8 : Nat) : ℤ)]; congr 1; omega
    have he2 : E ((n : ℤ) - 2) = E (((n + 6) % 8 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 2), hEmod (((n + 6) % 8 : Nat) : ℤ)]; congr 1; omega
    have hfa : F (a (n : ℤ)) = F (a4Nat n (rNat ((n + 7) % 8)) : ℤ) := by
      rw [hFmod (a (n : ℤ)), ha4_eq n]
    have hfb : F (b (n : ℤ)) = F (b4Nat n (rNat ((n + 6) % 8)) : ℤ) := by
      rw [hFmod (b (n : ℤ)), hb4_eq n]
    rw [he1, he2, hfa, hfb] at hfe
    have hFa8 := hF8_eq (a4Nat n (rNat ((n + 7) % 8))) (Nat.mod_lt _ (by omega))
    have hFb8 := hF8_eq (b4Nat n (rNat ((n + 6) % 8))) (Nat.mod_lt _ (by omega))
    have hre0 := hr_eq n
    have hre1 := hr_eq ((n + 7) % 8)
    have hre2 := hr_eq ((n + 6) % 8)
    omega
  have hrow : ∀ n : Nat, n < 4 →
      coeffP8 n 1 (a4Nat n (rNat ((n + 7) % 8))) (b4Nat n (rNat ((n + 6) % 8)))
                  (a4Nat (n + 4) (rNat ((n + 4 + 7) % 8))) (b4Nat (n + 4) (rNat ((n + 4 + 6) % 8))) *
        (F 1 - F 0) +
      coeffP8 n 2 (a4Nat n (rNat ((n + 7) % 8))) (b4Nat n (rNat ((n + 6) % 8)))
                  (a4Nat (n + 4) (rNat ((n + 4 + 7) % 8))) (b4Nat (n + 4) (rNat ((n + 4 + 6) % 8))) *
        (F 2 - F 0) +
      coeffP8 n 3 (a4Nat n (rNat ((n + 7) % 8))) (b4Nat n (rNat ((n + 6) % 8)))
                  (a4Nat (n + 4) (rNat ((n + 4 + 7) % 8))) (b4Nat (n + 4) (rNat ((n + 4 + 6) % 8))) *
        (F 3 - F 0) = 6 := by
    intro n hn
    apply f_eq_coeff_row F _ _ _ _ n hn
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have h1 := hFeq (n : ℤ)
    have h2 := hFeq ((n + 4 : Nat) : ℤ)
    have hfa1 : F (a (n : ℤ)) = F (a4Nat n (rNat ((n + 7) % 8)) : ℤ) := by
      rw [hFmod (a (n : ℤ)), ha4_eq n]
    have hfb1 : F (b (n : ℤ)) = F (b4Nat n (rNat ((n + 6) % 8)) : ℤ) := by
      rw [hFmod (b (n : ℤ)), hb4_eq n]
    have hfa2 : F (a ((n + 4 : Nat) : ℤ)) = F (a4Nat (n + 4) (rNat ((n + 4 + 7) % 8)) : ℤ) := by
      rw [hFmod (a ((n + 4 : Nat) : ℤ)), ha4_eq (n + 4)]
    have hfb2 : F (b ((n + 4 : Nat) : ℤ)) = F (b4Nat (n + 4) (rNat ((n + 4 + 6) % 8)) : ℤ) := by
      rw [hFmod (b ((n + 4 : Nat) : ℤ)), hb4_eq (n + 4)]
    have hfn1 : F ((n : ℤ) - 1) = F (((n + 3) % 4 : Nat) : ℤ) := by
      rw [hFmod ((n : ℤ) - 1), hFmod (((n + 3) % 4 : Nat) : ℤ)]; congr 1; omega
    have hfn2 : F ((n : ℤ) - 2) = F (((n + 2) % 4 : Nat) : ℤ) := by
      rw [hFmod ((n : ℤ) - 2), hFmod (((n + 2) % 4 : Nat) : ℤ)]; congr 1; omega
    have hsum : 2 * F (n : ℤ) + F ((n : ℤ) - 1) + F ((n : ℤ) - 2) - 6 =
                F (a (n : ℤ)) + F (b (n : ℤ)) +
                F (a ((n + 4 : Nat) : ℤ)) + F (b ((n + 4 : Nat) : ℤ)) := by
      have hc0 : E ((n + 4 : Nat) : ℤ) = E ((n : ℤ) + 4) := by push_cast; rfl
      have hc1 : E (((n + 4 : Nat) : ℤ) - 1) = E (((n : ℤ) - 1) + 4) := by congr 1; omega
      have hc2 : E (((n + 4 : Nat) : ℤ) - 2) = E (((n : ℤ) - 2) + 4) := by congr 1; omega
      rw [hc0, hc1, hc2] at h2
      have hFdef0 : F (n : ℤ) = E (n : ℤ) + E ((n : ℤ) + 4) := rfl
      have hFdef1 : F ((n : ℤ) - 1) = E ((n : ℤ) - 1) + E (((n : ℤ) - 1) + 4) := rfl
      have hFdef2 : F ((n : ℤ) - 2) = E ((n : ℤ) - 2) + E (((n : ℤ) - 2) + 4) := rfl
      linarith
    rw [hfn1, hfn2, hfa1, hfb1, hfa2, hfb2] at hsum
    dsimp only [a4Nat, b4Nat] at hsum
    linarith
  have hcof0 : cofactorSumP8
      (a4Nat 0 (rNat 7)) (a4Nat 1 (rNat 0)) (a4Nat 2 (rNat 1)) (a4Nat 3 (rNat 2))
      (a4Nat 4 (rNat 3)) (a4Nat 5 (rNat 4)) (a4Nat 6 (rNat 5)) (a4Nat 7 (rNat 6))
      (b4Nat 0 (rNat 6)) (b4Nat 1 (rNat 7)) (b4Nat 2 (rNat 0)) (b4Nat 3 (rNat 1))
      (b4Nat 4 (rNat 2)) (b4Nat 5 (rNat 3)) (b4Nat 6 (rNat 4)) (b4Nat 7 (rNat 5)) = 0 := by
    unfold cofactorSumP8
    exact cofactor_linear_vanish _ _ _ _ _ _ _ _ _ _ _ _ (F 1 - F 0) (F 2 - F 0) (F 3 - F 0)
      (hrow 0 (by omega)) (hrow 1 (by omega)) (hrow 2 (by omega)) (hrow 3 (by omega))
  have hcert := refuteTupleP8_all q0 q1 q2 q3 q4 q5 q6 q7 hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7
  unfold refuteTupleP8 at hcert
  rw [← hr0, ← hr1, ← hr2, ← hr3, ← hr4, ← hr5, ← hr6, ← hr7] at hcert
  have hm0 := hmod8 0 (by omega)
  have hm1 := hmod8 1 (by omega)
  have hm2 := hmod8 2 (by omega)
  have hm3 := hmod8 3 (by omega)
  have hm4 := hmod8 4 (by omega)
  have hm5 := hmod8 5 (by omega)
  have hm6 := hmod8 6 (by omega)
  have hm7 := hmod8 7 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMod] at hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7
  simp only [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hcof0, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte] at hcert

end PeriodEight

/-! ## Teil 2: Bonus 4C-1A+ — Gekoppelte Nichtlineare `P = 10`-Unmoeglichkeit (`5^7`-Inversion) -/

section PeriodTen

private def a5Nat (n rPrev : Nat) : Nat := ((n + 11 - rPrev) / 2) % 5

private def b5Nat (n rPrev2 : Nat) : Nat := ((n + 12 - rPrev2) / 2) % 5

private def idx5 (f0 f1 f2 f3 f4 : Nat) : Nat → Nat
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | 3 => f3
  | _ => f4

private def colCoeff5 (k : Nat) (w0 w1 w2 w3 w4 : Int)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) : Int :=
  let r (n : Nat) (wn : Int) (an bn an5 bn5 : Nat) : Int :=
    wn * (2 * (if n == k then (1 : Int) else 0) +
          (if (n + 4) % 5 == k then 1 else 0) +
          (if (n + 3) % 5 == k then 1 else 0) -
          (if an == k then 1 else 0) -
          (if bn == k then 1 else 0) -
          (if an5 == k then 1 else 0) -
          (if bn5 == k then 1 else 0))
  r 0 w0 a0 b0 a5 b5 + r 1 w1 a1 b1 a6 b6 + r 2 w2 a2 b2 a7 b7 +
  r 3 w3 a3 b3 a8 b8 + r 4 w4 a4 b4 a9 b9

private def isFarkas5 (w0 w1 w2 w3 w4 : Int)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) : Bool :=
  (colCoeff5 0 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 == 0) &&
  (colCoeff5 1 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 == 0) &&
  (colCoeff5 2 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 == 0) &&
  (colCoeff5 3 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 == 0) &&
  (colCoeff5 4 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 == 0)

private def anyFarkasP10
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) : Bool :=
  isFarkas5 1 1 1 1 1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ||
  isFarkas5 2 1 1 0 1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ||
  isFarkas5 1 2 1 1 0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ||
  isFarkas5 0 1 2 1 1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ||
  isFarkas5 1 0 1 2 1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ||
  isFarkas5 1 1 0 1 2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

private lemma farkas5_row_expand (F : ℤ → ℤ) (n an bn an5 bn5 : Nat)
    (hn : n < 5) (ha1 : an < 5) (hb1 : bn < 5) (ha2 : an5 < 5) (hb2 : bn5 < 5) :
    2 * F (n : ℤ) + F (((n + 4) % 5 : Nat) : ℤ) + F (((n + 3) % 5 : Nat) : ℤ) -
      F (an : ℤ) - F (bn : ℤ) - F (an5 : ℤ) - F (bn5 : ℤ) =
    (2 * (if n == 0 then (1 : Int) else 0) + (if (n + 4) % 5 == 0 then 1 else 0) + (if (n + 3) % 5 == 0 then 1 else 0) -
     (if an == 0 then 1 else 0) - (if bn == 0 then 1 else 0) - (if an5 == 0 then 1 else 0) - (if bn5 == 0 then 1 else 0)) * F 0 +
    (2 * (if n == 1 then (1 : Int) else 0) + (if (n + 4) % 5 == 1 then 1 else 0) + (if (n + 3) % 5 == 1 then 1 else 0) -
     (if an == 1 then 1 else 0) - (if bn == 1 then 1 else 0) - (if an5 == 1 then 1 else 0) - (if bn5 == 1 then 1 else 0)) * F 1 +
    (2 * (if n == 2 then (1 : Int) else 0) + (if (n + 4) % 5 == 2 then 1 else 0) + (if (n + 3) % 5 == 2 then 1 else 0) -
     (if an == 2 then 1 else 0) - (if bn == 2 then 1 else 0) - (if an5 == 2 then 1 else 0) - (if bn5 == 2 then 1 else 0)) * F 2 +
    (2 * (if n == 3 then (1 : Int) else 0) + (if (n + 4) % 5 == 3 then 1 else 0) + (if (n + 3) % 5 == 3 then 1 else 0) -
     (if an == 3 then 1 else 0) - (if bn == 3 then 1 else 0) - (if an5 == 3 then 1 else 0) - (if bn5 == 3 then 1 else 0)) * F 3 +
    (2 * (if n == 4 then (1 : Int) else 0) + (if (n + 4) % 5 == 4 then 1 else 0) + (if (n + 3) % 5 == 4 then 1 else 0) -
     (if an == 4 then 1 else 0) - (if bn == 4 then 1 else 0) - (if an5 == 4 then 1 else 0) - (if bn5 == 4 then 1 else 0)) * F 4 := by
  have hval : ∀ x : Nat, x < 5 →
      F (x : ℤ) =
        (if x == 0 then (1 : Int) else 0) * F 0 +
        (if x == 1 then (1 : Int) else 0) * F 1 +
        (if x == 2 then (1 : Int) else 0) * F 2 +
        (if x == 3 then (1 : Int) else 0) * F 3 +
        (if x == 4 then (1 : Int) else 0) * F 4 := by
    intro x hx
    have cx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases cx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h1 := hval n hn
  have h2 := hval ((n + 4) % 5) (Nat.mod_lt _ (by omega))
  have h3 := hval ((n + 3) % 5) (Nat.mod_lt _ (by omega))
  have h4 := hval an ha1
  have h5 := hval bn hb1
  have h6 := hval an5 ha2
  have h7 := hval bn5 hb2
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

private lemma farkas5_contradiction (F : ℤ → ℤ) (w0 w1 w2 w3 w4 : Int)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
    (ha0 : a0 < 5) (ha1 : a1 < 5) (ha2 : a2 < 5) (ha3 : a3 < 5) (ha4 : a4 < 5)
    (ha5 : a5 < 5) (ha6 : a6 < 5) (ha7 : a7 < 5) (ha8 : a8 < 5) (ha9 : a9 < 5)
    (hb0 : b0 < 5) (hb1 : b1 < 5) (hb2 : b2 < 5) (hb3 : b3 < 5) (hb4 : b4 < 5)
    (hb5 : b5 < 5) (hb6 : b6 < 5) (hb7 : b7 < 5) (hb8 : b8 < 5) (hb9 : b9 < 5)
    (hr0 : 2 * F 0 + F 4 + F 3 - F (a0 : ℤ) - F (b0 : ℤ) - F (a5 : ℤ) - F (b5 : ℤ) = 6)
    (hr1 : 2 * F 1 + F 0 + F 4 - F (a1 : ℤ) - F (b1 : ℤ) - F (a6 : ℤ) - F (b6 : ℤ) = 6)
    (hr2 : 2 * F 2 + F 1 + F 0 - F (a2 : ℤ) - F (b2 : ℤ) - F (a7 : ℤ) - F (b7 : ℤ) = 6)
    (hr3 : 2 * F 3 + F 2 + F 1 - F (a3 : ℤ) - F (b3 : ℤ) - F (a8 : ℤ) - F (b8 : ℤ) = 6)
    (hr4 : 2 * F 4 + F 3 + F 2 - F (a4 : ℤ) - F (b4 : ℤ) - F (a9 : ℤ) - F (b9 : ℤ) = 6)
    (hsumw : w0 + w1 + w2 + w3 + w4 = 5)
    (hfark : isFarkas5 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = true) :
    False := by
  unfold isFarkas5 at hfark
  simp only [Bool.and_eq_true, beq_iff_eq] at hfark
  rcases hfark with ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩
  have e0 := farkas5_row_expand F 0 a0 b0 a5 b5 (by omega) ha0 hb0 ha5 hb5
  have e1 := farkas5_row_expand F 1 a1 b1 a6 b6 (by omega) ha1 hb1 ha6 hb6
  have e2 := farkas5_row_expand F 2 a2 b2 a7 b7 (by omega) ha2 hb2 ha7 hb7
  have e3 := farkas5_row_expand F 3 a3 b3 a8 b8 (by omega) ha3 hb3 ha8 hb8
  have e4 := farkas5_row_expand F 4 a4 b4 a9 b9 (by omega) ha4 hb4 ha9 hb9
  norm_num at e0 e1 e2 e3 e4
  have hcomb :
      w0 * (2 * F 0 + F 4 + F 3 - F (a0 : ℤ) - F (b0 : ℤ) - F (a5 : ℤ) - F (b5 : ℤ)) +
      w1 * (2 * F 1 + F 0 + F 4 - F (a1 : ℤ) - F (b1 : ℤ) - F (a6 : ℤ) - F (b6 : ℤ)) +
      w2 * (2 * F 2 + F 1 + F 0 - F (a2 : ℤ) - F (b2 : ℤ) - F (a7 : ℤ) - F (b7 : ℤ)) +
      w3 * (2 * F 3 + F 2 + F 1 - F (a3 : ℤ) - F (b3 : ℤ) - F (a8 : ℤ) - F (b8 : ℤ)) +
      w4 * (2 * F 4 + F 3 + F 2 - F (a4 : ℤ) - F (b4 : ℤ) - F (a9 : ℤ) - F (b9 : ℤ)) =
      colCoeff5 0 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 * F 0 +
      colCoeff5 1 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 * F 1 +
      colCoeff5 2 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 * F 2 +
      colCoeff5 3 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 * F 3 +
      colCoeff5 4 w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 * F 4 := by
    rw [e0, e1, e2, e3, e4]
    unfold colCoeff5
    norm_num
    ring
  rw [hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4] at hcomb
  linarith

/-- Prueft ein `5^7`-Inversionstupel `(f0..f4, q0, q1) ∈ {0..4}^7`:
rekonstruiert `q2, q3, q4, q5..q9` deterministisch aus den `mod 5`-Gleichungen
fuer `n = 2, 3, 4` sowie `f_k = (q_k + q_{k+5}) % 5` und widerlegt das Tupel
entweder an einer der 7 uebrigen `mod 10`-Kongruenzen oder via `anyFarkasP10`. -/
private def refuteTupleP10 (f0 f1 f2 f3 f4 q0 q1 : Nat) : Bool :=
  let r0 := 2 * q0
  let r1 := 2 * q1 + 1
  let a2 := a5Nat 2 r1; let b2 := b5Nat 2 r0
  let q2 := (3 * (idx5 f0 f1 f2 f3 f4 a2 + idx5 f0 f1 f2 f3 f4 b2 + 12 - q1 - q0)) % 5
  let r2 := 2 * q2
  let a3 := a5Nat 3 r2; let b3 := b5Nat 3 r1
  let q3 := (3 * (idx5 f0 f1 f2 f3 f4 a3 + idx5 f0 f1 f2 f3 f4 b3 + 11 - q2 - q1)) % 5
  let r3 := 2 * q3 + 1
  let a4 := a5Nat 4 r3; let b4 := b5Nat 4 r2
  let q4 := (3 * (idx5 f0 f1 f2 f3 f4 a4 + idx5 f0 f1 f2 f3 f4 b4 + 12 - q3 - q2)) % 5
  let r4 := 2 * q4
  let q5 := (f0 + 5 - q0) % 5; let r5 := 2 * q5 + 1
  let q6 := (f1 + 5 - q1) % 5; let r6 := 2 * q6
  let q7 := (f2 + 5 - q2) % 5; let r7 := 2 * q7 + 1
  let q8 := (f3 + 5 - q3) % 5; let r8 := 2 * q8
  let q9 := (f4 + 5 - q4) % 5; let r9 := 2 * q9 + 1
  let a5 := a5Nat 5 r4; let b5 := b5Nat 5 r3
  if (2 * q5 + q4 + q3) % 5 != (idx5 f0 f1 f2 f3 f4 a5 + idx5 f0 f1 f2 f3 f4 b5 + 1) % 5 then true
  else
  let a6 := a5Nat 6 r5; let b6 := b5Nat 6 r4
  if (2 * q6 + q5 + q4) % 5 != (idx5 f0 f1 f2 f3 f4 a6 + idx5 f0 f1 f2 f3 f4 b6 + 2) % 5 then true
  else
  let a7 := a5Nat 7 r6; let b7 := b5Nat 7 r5
  if (2 * q7 + q6 + q5) % 5 != (idx5 f0 f1 f2 f3 f4 a7 + idx5 f0 f1 f2 f3 f4 b7 + 1) % 5 then true
  else
  let a8 := a5Nat 8 r7; let b8 := b5Nat 8 r6
  if (2 * q8 + q7 + q6) % 5 != (idx5 f0 f1 f2 f3 f4 a8 + idx5 f0 f1 f2 f3 f4 b8 + 2) % 5 then true
  else
  let a9 := a5Nat 9 r8; let b9 := b5Nat 9 r7
  if (2 * q9 + q8 + q7) % 5 != (idx5 f0 f1 f2 f3 f4 a9 + idx5 f0 f1 f2 f3 f4 b9 + 1) % 5 then true
  else
  let a0 := a5Nat 0 r9; let b0 := b5Nat 0 r8
  if (2 * q0 + q9 + q8) % 5 != (idx5 f0 f1 f2 f3 f4 a0 + idx5 f0 f1 f2 f3 f4 b0 + 2) % 5 then true
  else
  let a1 := a5Nat 1 r0; let b1 := b5Nat 1 r9
  if (2 * q1 + q0 + q9) % 5 != (idx5 f0 f1 f2 f3 f4 a1 + idx5 f0 f1 f2 f3 f4 b1 + 1) % 5 then true
  else
  anyFarkasP10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

private def all5 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4

private lemma all5_true (p : Nat → Bool) (h : all5 p = true) :
    ∀ x : Nat, x < 5 → p x = true := by
  intro x hx
  unfold all5 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> assumption

private def checkSliceP10 (f0 f1 : Nat) : Bool :=
  all5 fun f2 => all5 fun f3 => all5 fun f4 =>
    all5 fun q0 => all5 fun q1 =>
      refuteTupleP10 f0 f1 f2 f3 f4 q0 q1

private lemma checkSliceP10_00 : checkSliceP10 0 0 = true := by decide
private lemma checkSliceP10_01 : checkSliceP10 0 1 = true := by decide
private lemma checkSliceP10_02 : checkSliceP10 0 2 = true := by decide
private lemma checkSliceP10_03 : checkSliceP10 0 3 = true := by decide
private lemma checkSliceP10_04 : checkSliceP10 0 4 = true := by decide
private lemma checkSliceP10_10 : checkSliceP10 1 0 = true := by decide
private lemma checkSliceP10_11 : checkSliceP10 1 1 = true := by decide
private lemma checkSliceP10_12 : checkSliceP10 1 2 = true := by decide
private lemma checkSliceP10_13 : checkSliceP10 1 3 = true := by decide
private lemma checkSliceP10_14 : checkSliceP10 1 4 = true := by decide
private lemma checkSliceP10_20 : checkSliceP10 2 0 = true := by decide
private lemma checkSliceP10_21 : checkSliceP10 2 1 = true := by decide
private lemma checkSliceP10_22 : checkSliceP10 2 2 = true := by decide
private lemma checkSliceP10_23 : checkSliceP10 2 3 = true := by decide
private lemma checkSliceP10_24 : checkSliceP10 2 4 = true := by decide
private lemma checkSliceP10_30 : checkSliceP10 3 0 = true := by decide
private lemma checkSliceP10_31 : checkSliceP10 3 1 = true := by decide
private lemma checkSliceP10_32 : checkSliceP10 3 2 = true := by decide
private lemma checkSliceP10_33 : checkSliceP10 3 3 = true := by decide
private lemma checkSliceP10_34 : checkSliceP10 3 4 = true := by decide
private lemma checkSliceP10_40 : checkSliceP10 4 0 = true := by decide
private lemma checkSliceP10_41 : checkSliceP10 4 1 = true := by decide
private lemma checkSliceP10_42 : checkSliceP10 4 2 = true := by decide
private lemma checkSliceP10_43 : checkSliceP10 4 3 = true := by decide
private lemma checkSliceP10_44 : checkSliceP10 4 4 = true := by decide

private lemma refuteTupleP10_all (f0 f1 f2 f3 f4 q0 q1 : Nat)
    (hf0 : f0 < 5) (hf1 : f1 < 5) (hf2 : f2 < 5) (hf3 : f3 < 5) (hf4 : f4 < 5)
    (hq0 : q0 < 5) (hq1 : q1 < 5) :
    refuteTupleP10 f0 f1 f2 f3 f4 q0 q1 = true := by
  have hs : checkSliceP10 f0 f1 = true := by
    have c0 : f0 = 0 ∨ f0 = 1 ∨ f0 = 2 ∨ f0 = 3 ∨ f0 = 4 := by omega
    have c1 : f1 = 0 ∨ f1 = 1 ∨ f1 = 2 ∨ f1 = 3 ∨ f1 = 4 := by omega
    rcases c0 with rfl | rfl | rfl | rfl | rfl <;>
    rcases c1 with rfl | rfl | rfl | rfl | rfl
    · exact checkSliceP10_00
    · exact checkSliceP10_01
    · exact checkSliceP10_02
    · exact checkSliceP10_03
    · exact checkSliceP10_04
    · exact checkSliceP10_10
    · exact checkSliceP10_11
    · exact checkSliceP10_12
    · exact checkSliceP10_13
    · exact checkSliceP10_14
    · exact checkSliceP10_20
    · exact checkSliceP10_21
    · exact checkSliceP10_22
    · exact checkSliceP10_23
    · exact checkSliceP10_24
    · exact checkSliceP10_30
    · exact checkSliceP10_31
    · exact checkSliceP10_32
    · exact checkSliceP10_33
    · exact checkSliceP10_34
    · exact checkSliceP10_40
    · exact checkSliceP10_41
    · exact checkSliceP10_42
    · exact checkSliceP10_43
    · exact checkSliceP10_44
  unfold checkSliceP10 at hs
  exact all5_true _ (all5_true _ (all5_true _ (all5_true _ (all5_true _ hs f2 hf2) f3 hf3) f4 hf4) q0 hq0) q1 hq1

private lemma sub_mod5 (a b : Nat) (ha : a < 5) (hb : b < 5) :
    b = ((a + b) % 5 + 5 - a) % 5 := by omega

private lemma inv2_mod5 (q q1 q2 rhs : Nat) (hq : q < 5) (hq1 : q1 < 5) (hq2 : q2 < 5)
    (h : (2 * q + q1 + q2) % 5 = rhs % 5) :
    q = (3 * (rhs + 10 - q1 - q2)) % 5 := by omega

private lemma refuteTupleP10_farkas
    (f0 f1 f2 f3 f4 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : Nat)
    (hf0 : f0 < 5) (hf1 : f1 < 5) (hf2 : f2 < 5) (hf3 : f3 < 5) (hf4 : f4 < 5)
    (hq0 : q0 < 5) (hq1 : q1 < 5)
    (hr0 : r0 = 2 * q0) (hr1 : r1 = 2 * q1 + 1) (hr2 : r2 = 2 * q2) (hr3 : r3 = 2 * q3 + 1)
    (hr4 : r4 = 2 * q4) (hr5 : r5 = 2 * q5 + 1) (hr6 : r6 = 2 * q6) (hr7 : r7 = 2 * q7 + 1)
    (hr8 : r8 = 2 * q8) (hr9 : r9 = 2 * q9 + 1)
    (hq2 : q2 = (3 * (idx5 f0 f1 f2 f3 f4 (a5Nat 2 r1) + idx5 f0 f1 f2 f3 f4 (b5Nat 2 r0) + 12 - q1 - q0)) % 5)
    (hq3 : q3 = (3 * (idx5 f0 f1 f2 f3 f4 (a5Nat 3 r2) + idx5 f0 f1 f2 f3 f4 (b5Nat 3 r1) + 11 - q2 - q1)) % 5)
    (hq4 : q4 = (3 * (idx5 f0 f1 f2 f3 f4 (a5Nat 4 r3) + idx5 f0 f1 f2 f3 f4 (b5Nat 4 r2) + 12 - q3 - q2)) % 5)
    (hq5 : q5 = (f0 + 5 - q0) % 5) (hq6 : q6 = (f1 + 5 - q1) % 5)
    (hq7 : q7 = (f2 + 5 - q2) % 5) (hq8 : q8 = (f3 + 5 - q3) % 5)
    (hq9 : q9 = (f4 + 5 - q4) % 5)
    (hm5 : (2 * q5 + q4 + q3) % 5 = (idx5 f0 f1 f2 f3 f4 (a5Nat 5 r4) + idx5 f0 f1 f2 f3 f4 (b5Nat 5 r3) + 1) % 5)
    (hm6 : (2 * q6 + q5 + q4) % 5 = (idx5 f0 f1 f2 f3 f4 (a5Nat 6 r5) + idx5 f0 f1 f2 f3 f4 (b5Nat 6 r4) + 2) % 5)
    (hm7 : (2 * q7 + q6 + q5) % 5 = (idx5 f0 f1 f2 f3 f4 (a5Nat 7 r6) + idx5 f0 f1 f2 f3 f4 (b5Nat 7 r5) + 1) % 5)
    (hm8 : (2 * q8 + q7 + q6) % 5 = (idx5 f0 f1 f2 f3 f4 (a5Nat 8 r7) + idx5 f0 f1 f2 f3 f4 (b5Nat 8 r6) + 2) % 5)
    (hm9 : (2 * q9 + q8 + q7) % 5 = (idx5 f0 f1 f2 f3 f4 (a5Nat 9 r8) + idx5 f0 f1 f2 f3 f4 (b5Nat 9 r7) + 1) % 5)
    (hm0 : (2 * q0 + q9 + q8) % 5 = (idx5 f0 f1 f2 f3 f4 (a5Nat 0 r9) + idx5 f0 f1 f2 f3 f4 (b5Nat 0 r8) + 2) % 5)
    (hm1 : (2 * q1 + q0 + q9) % 5 = (idx5 f0 f1 f2 f3 f4 (a5Nat 1 r0) + idx5 f0 f1 f2 f3 f4 (b5Nat 1 r9) + 1) % 5) :
    anyFarkasP10
      (a5Nat 0 r9) (a5Nat 1 r0) (a5Nat 2 r1) (a5Nat 3 r2) (a5Nat 4 r3)
      (a5Nat 5 r4) (a5Nat 6 r5) (a5Nat 7 r6) (a5Nat 8 r7) (a5Nat 9 r8)
      (b5Nat 0 r8) (b5Nat 1 r9) (b5Nat 2 r0) (b5Nat 3 r1) (b5Nat 4 r2)
      (b5Nat 5 r3) (b5Nat 6 r4) (b5Nat 7 r5) (b5Nat 8 r6) (b5Nat 9 r7) = true := by
  have hcert := refuteTupleP10_all f0 f1 f2 f3 f4 q0 q1 hf0 hf1 hf2 hf3 hf4 hq0 hq1
  unfold refuteTupleP10 at hcert
  dsimp only at hcert
  rw [← hr0, ← hr1, ← hq2, ← hr2, ← hq3, ← hr3, ← hq4, ← hr4,
      ← hq5, ← hr5, ← hq6, ← hr6, ← hq7, ← hr7, ← hq8, ← hr8, ← hq9, ← hr9] at hcert
  rw [← hr6] at hm6
  rw [← hr8] at hm8
  rw [← hr0] at hm0
  simp only [hm5, hm6, hm7, hm8, hm9, hm0, hm1, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte] at hcert
  exact hcert

/-- **Bonus-Hauptsatz 4C-1A+ (`half_slope_period_10_impossible`)**:
Es existiert KEINE globale ganzzahlige Loesung `Q : ℤ → ℤ` der Hofstadter-Rekursion
mit `10`-periodischem Halbsteigungs-Residuum `E(n) = 2 Q(n) - n` — vollstaendig
amplitudenfrei durch `5^7`-Inversion und `6` 5D-Farkas-Vektoren. -/
theorem half_slope_period_10_impossible (Q : ℤ → ℤ)
    (hQ : ∀ n : ℤ, Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hper : ∀ n : ℤ, 2 * Q (n + 10) - (n + 10) = 2 * Q n - n) : False := by
  let E : ℤ → ℤ := fun n => 2 * Q n - n
  let a : ℤ → ℤ := fun n => n - Q (n - 1)
  let b : ℤ → ℤ := fun n => n - Q (n - 2)
  let F : ℤ → ℤ := fun k => E k + E (k + 5)
  have hEper : ∀ n : ℤ, E (n + 10) = E n := hper
  have hEmod : ∀ n : ℤ, E n = E (n % 10) := periodic_mod E 10 hEper
  have hFper : ∀ k : ℤ, F (k + 5) = F k := by
    intro k
    dsimp only [F]
    have h10 : E (k + 5 + 5) = E k := by
      have : k + 5 + 5 = k + 10 := by ring
      rw [this, hEper]
    linarith
  have hFmod : ∀ k : ℤ, F k = F (k % 5) := periodic_mod F 5 hFper
  have ha2 : ∀ n : ℤ, 2 * a n = n + 1 - E (n - 1) := by
    intro n; dsimp only [a, E]; ring
  have hb2 : ∀ n : ℤ, 2 * b n = n + 2 - E (n - 2) := by
    intro n; dsimp only [b, E]; ring
  have ha10 : ∀ n : ℤ, a (n + 10) = a n + 5 := by
    intro n
    have h1 := ha2 (n + 10)
    have h2 := ha2 n
    have h3 : E (n + 10 - 1) = E (n - 1) := by
      have : n + 10 - 1 = (n - 1) + 10 := by ring
      rw [this, hEper]
    omega
  have hb10 : ∀ n : ℤ, b (n + 10) = b n + 5 := by
    intro n
    have h1 := hb2 (n + 10)
    have h2 := hb2 n
    have h3 : E (n + 10 - 2) = E (n - 2) := by
      have : n + 10 - 2 = (n - 2) + 10 := by ring
      rw [this, hEper]
    omega
  have hEeq : ∀ n : ℤ, 2 * E n + E (n - 1) + E (n - 2) - 3 = 2 * E (a n) + 2 * E (b n) := by
    intro n
    have hqn := hQ n
    have h1 := ha2 n
    have h2 := hb2 n
    dsimp only [E, a, b] at h1 h2 ⊢
    omega
  have hFeq : ∀ n : ℤ, 2 * E n + E (n - 1) + E (n - 2) - 3 = F (a n) + F (b n) := by
    intro n
    have h1 := hEeq n
    have h2 := hEeq (n + 10)
    have he0 : E (n + 10) = E n := hEper n
    have he1 : E (n + 10 - 1) = E (n - 1) := by
      have : n + 10 - 1 = (n - 1) + 10 := by ring
      rw [this, hEper]
    have he2 : E (n + 10 - 2) = E (n - 2) := by
      have : n + 10 - 2 = (n - 2) + 10 := by ring
      rw [this, hEper]
    rw [he0, he1, he2, ha10 n, hb10 n] at h2
    dsimp only [F]
    omega
  let rNat : Nat → Nat := fun k => (E (k : ℤ) % 10).toNat
  have hr_eq : ∀ k : Nat, (rNat k : ℤ) = E (k : ℤ) % 10 := by
    intro k; dsimp only [rNat]; omega
  have hr_lt : ∀ k : Nat, rNat k < 10 := by
    intro k; dsimp only [rNat]; omega
  have hr_par : ∀ k : Nat, rNat k % 2 = k % 2 := by
    intro k
    have h1 := hr_eq k
    have h2 : E (k : ℤ) = 2 * Q (k : ℤ) - (k : ℤ) := rfl
    omega
  let qNat : Nat → Nat := fun k => rNat k / 2
  have hq_lt : ∀ k : Nat, qNat k < 5 := by
    intro k; dsimp only [qNat]; have := hr_lt k; omega
  have hr_decomp : ∀ k : Nat, rNat k = 2 * qNat k + k % 2 := by
    intro k; dsimp only [qNat]; have := hr_par k; omega
  let f0 := (qNat 0 + qNat 5) % 5
  let f1 := (qNat 1 + qNat 6) % 5
  let f2 := (qNat 2 + qNat 7) % 5
  let f3 := (qNat 3 + qNat 8) % 5
  let f4 := (qNat 4 + qNat 9) % 5
  have hf0 : f0 < 5 := Nat.mod_lt _ (by omega)
  have hf1 : f1 < 5 := Nat.mod_lt _ (by omega)
  have hf2 : f2 < 5 := Nat.mod_lt _ (by omega)
  have hf3 : f3 < 5 := Nat.mod_lt _ (by omega)
  have hf4 : f4 < 5 := Nat.mod_lt _ (by omega)
  have ha5_eq : ∀ n : Nat, a (n : ℤ) % 5 = (a5Nat n (rNat ((n + 9) % 10)) : ℤ) := by
    intro n
    have h2a := ha2 (n : ℤ)
    have hmod : E ((n : ℤ) - 1) = E (((n + 9) % 10 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 1), hEmod (((n + 9) % 10 : Nat) : ℤ)]
      congr 1; omega
    have hrp := hr_eq ((n + 9) % 10)
    have hrl := hr_lt ((n + 9) % 10)
    have hrpar := hr_par ((n + 9) % 10)
    dsimp only [a5Nat]
    omega
  have hb5_eq : ∀ n : Nat, b (n : ℤ) % 5 = (b5Nat n (rNat ((n + 8) % 10)) : ℤ) := by
    intro n
    have h2b := hb2 (n : ℤ)
    have hmod : E ((n : ℤ) - 2) = E (((n + 8) % 10 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 2), hEmod (((n + 8) % 10 : Nat) : ℤ)]
      congr 1; omega
    have hrp := hr_eq ((n + 8) % 10)
    have hrl := hr_lt ((n + 8) % 10)
    have hrpar := hr_par ((n + 8) % 10)
    dsimp only [b5Nat]
    omega
  have hF10_eq : ∀ k : Nat, k < 5 →
      F (k : ℤ) % 10 = (2 * idx5 f0 f1 f2 f3 f4 k + 1 : ℤ) := by
    intro k hk
    have ck : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases ck with rfl | rfl | rfl | rfl | rfl
    · dsimp only [F, idx5, f0]
      have h0 := hr_eq 0; have h5 := hr_eq 5
      have hd0 := hr_decomp 0; have hd5 := hr_decomp 5
      norm_num at h0 h5 hd0 hd5 ⊢; omega
    · dsimp only [F, idx5, f1]
      have h1 := hr_eq 1; have h6 := hr_eq 6
      have hd1 := hr_decomp 1; have hd6 := hr_decomp 6
      norm_num at h1 h6 hd1 hd6 ⊢; omega
    · dsimp only [F, idx5, f2]
      have h2 := hr_eq 2; have h7 := hr_eq 7
      have hd2 := hr_decomp 2; have hd7 := hr_decomp 7
      norm_num at h2 h7 hd2 hd7 ⊢; omega
    · dsimp only [F, idx5, f3]
      have h3 := hr_eq 3; have h8 := hr_eq 8
      have hd3 := hr_decomp 3; have hd8 := hr_decomp 8
      norm_num at h3 h8 hd3 hd8 ⊢; omega
    · dsimp only [F, idx5, f4]
      have h4 := hr_eq 4; have h9 := hr_eq 9
      have hd4 := hr_decomp 4; have hd9 := hr_decomp 9
      norm_num at h4 h9 hd4 hd9 ⊢; omega
  have hmod5 : ∀ n : Nat, n < 10 →
      (2 * qNat n + qNat ((n + 9) % 10) + qNat ((n + 8) % 10)) % 5 =
      (idx5 f0 f1 f2 f3 f4 (a5Nat n (rNat ((n + 9) % 10))) +
       idx5 f0 f1 f2 f3 f4 (b5Nat n (rNat ((n + 8) % 10))) +
       (if n % 2 == 0 then 2 else 1)) % 5 := by
    intro n _
    have hfe := hFeq (n : ℤ)
    have he1 : E ((n : ℤ) - 1) = E (((n + 9) % 10 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 1), hEmod (((n + 9) % 10 : Nat) : ℤ)]; congr 1; omega
    have he2 : E ((n : ℤ) - 2) = E (((n + 8) % 10 : Nat) : ℤ) := by
      rw [hEmod ((n : ℤ) - 2), hEmod (((n + 8) % 10 : Nat) : ℤ)]; congr 1; omega
    have hfa : F (a (n : ℤ)) = F (a5Nat n (rNat ((n + 9) % 10)) : ℤ) := by
      rw [hFmod (a (n : ℤ)), ha5_eq n]
    have hfb : F (b (n : ℤ)) = F (b5Nat n (rNat ((n + 8) % 10)) : ℤ) := by
      rw [hFmod (b (n : ℤ)), hb5_eq n]
    rw [he1, he2, hfa, hfb] at hfe
    have hFa := hF10_eq (a5Nat n (rNat ((n + 9) % 10))) (Nat.mod_lt _ (by omega))
    have hFb := hF10_eq (b5Nat n (rNat ((n + 8) % 10))) (Nat.mod_lt _ (by omega))
    have hre0 := hr_eq n
    have hre1 := hr_eq ((n + 9) % 10)
    have hre2 := hr_eq ((n + 8) % 10)
    have hd0 := hr_decomp n
    have hd1 := hr_decomp ((n + 9) % 10)
    have hd2 := hr_decomp ((n + 8) % 10)
    generalize hfa_v : idx5 f0 f1 f2 f3 f4 (a5Nat n (rNat ((n + 9) % 10))) = fa at hFa ⊢
    generalize hfb_v : idx5 f0 f1 f2 f3 f4 (b5Nat n (rNat ((n + 8) % 10))) = fb at hFb ⊢
    generalize hq0_v : qNat n = qn at hd0 ⊢
    generalize hq1_v : qNat ((n + 9) % 10) = qm1 at hd1 ⊢
    generalize hq2_v : qNat ((n + 8) % 10) = qm2 at hd2 ⊢
    generalize hr0_v : rNat n = rn at hre0 hd0
    generalize hr1_v : rNat ((n + 9) % 10) = rm1 at hre1 hd1
    generalize hr2_v : rNat ((n + 8) % 10) = rm2 at hre2 hd2
    clear hfa_v hfb_v hq0_v hq1_v hq2_v hr0_v hr1_v hr2_v
    by_cases hev : n % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte]
      have h1 : (n + 9) % 10 % 2 = 1 := by omega
      have h2 : (n + 8) % 10 % 2 = 0 := by omega
      rw [hev] at hd0; rw [h1] at hd1; rw [h2] at hd2
      omega
    · have hne : (n % 2 == 0) = false := by simp [hev]
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : n % 2 = 1 := by omega
      have h1 : (n + 9) % 10 % 2 = 0 := by omega
      have h2 : (n + 8) % 10 % 2 = 1 := by omega
      rw [h0] at hd0; rw [h1] at hd1; rw [h2] at hd2
      omega
  -- Exakte Rekonstruktion von q2, q3, q4 und q5..q9 aus (f0..f4, q0, q1)
  have hm0 := hmod5 0 (by omega)
  have hm1 := hmod5 1 (by omega)
  have hm2 := hmod5 2 (by omega)
  have hm3 := hmod5 3 (by omega)
  have hm4 := hmod5 4 (by omega)
  have hm5 := hmod5 5 (by omega)
  have hm6 := hmod5 6 (by omega)
  have hm7 := hmod5 7 (by omega)
  have hm8 := hmod5 8 (by omega)
  have hm9 := hmod5 9 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMod, beq_self_eq_true, ↓reduceIte,
             Nat.one_ne_zero, beq_iff_eq] at hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
  have hq0_lt := hq_lt 0; have hq1_lt := hq_lt 1; have hq2_lt := hq_lt 2
  have hq3_lt := hq_lt 3; have hq4_lt := hq_lt 4; have hq5_lt := hq_lt 5
  have hq6_lt := hq_lt 6; have hq7_lt := hq_lt 7; have hq8_lt := hq_lt 8
  have hq9_lt := hq_lt 9
  have hr0 := hr_decomp 0; have hr1 := hr_decomp 1; have hr2 := hr_decomp 2
  have hr3 := hr_decomp 3; have hr4 := hr_decomp 4; have hr5 := hr_decomp 5
  have hr6 := hr_decomp 6; have hr7 := hr_decomp 7; have hr8 := hr_decomp 8
  have hr9 := hr_decomp 9
  norm_num at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  have hq2_eq : qNat 2 =
      (3 * (idx5 f0 f1 f2 f3 f4 (a5Nat 2 (rNat 1)) +
            idx5 f0 f1 f2 f3 f4 (b5Nat 2 (rNat 0)) + 12 - qNat 1 - qNat 0)) % 5 := by
    have h := inv2_mod5 (qNat 2) (qNat 1) (qNat 0)
      (idx5 f0 f1 f2 f3 f4 (a5Nat 2 (rNat 1)) + idx5 f0 f1 f2 f3 f4 (b5Nat 2 (rNat 0)) + 2)
      hq2_lt hq1_lt hq0_lt hm2
    simpa [Nat.add_assoc] using h
  have hq3_eq : qNat 3 =
      (3 * (idx5 f0 f1 f2 f3 f4 (a5Nat 3 (rNat 2)) +
            idx5 f0 f1 f2 f3 f4 (b5Nat 3 (rNat 1)) + 11 - qNat 2 - qNat 1)) % 5 := by
    have h := inv2_mod5 (qNat 3) (qNat 2) (qNat 1)
      (idx5 f0 f1 f2 f3 f4 (a5Nat 3 (rNat 2)) + idx5 f0 f1 f2 f3 f4 (b5Nat 3 (rNat 1)) + 1)
      hq3_lt hq2_lt hq1_lt hm3
    simpa [Nat.add_assoc] using h
  have hq4_eq : qNat 4 =
      (3 * (idx5 f0 f1 f2 f3 f4 (a5Nat 4 (rNat 3)) +
            idx5 f0 f1 f2 f3 f4 (b5Nat 4 (rNat 2)) + 12 - qNat 3 - qNat 2)) % 5 := by
    have h := inv2_mod5 (qNat 4) (qNat 3) (qNat 2)
      (idx5 f0 f1 f2 f3 f4 (a5Nat 4 (rNat 3)) + idx5 f0 f1 f2 f3 f4 (b5Nat 4 (rNat 2)) + 2)
      hq4_lt hq3_lt hq2_lt hm4
    simpa [Nat.add_assoc] using h
  have hq5_eq : qNat 5 = (f0 + 5 - qNat 0) % 5 := sub_mod5 (qNat 0) (qNat 5) hq0_lt hq5_lt
  have hq6_eq : qNat 6 = (f1 + 5 - qNat 1) % 5 := sub_mod5 (qNat 1) (qNat 6) hq1_lt hq6_lt
  have hq7_eq : qNat 7 = (f2 + 5 - qNat 2) % 5 := sub_mod5 (qNat 2) (qNat 7) hq2_lt hq7_lt
  have hq8_eq : qNat 8 = (f3 + 5 - qNat 3) % 5 := sub_mod5 (qNat 3) (qNat 8) hq3_lt hq8_lt
  have hq9_eq : qNat 9 = (f4 + 5 - qNat 4) % 5 := sub_mod5 (qNat 4) (qNat 9) hq4_lt hq9_lt
  -- Alle 5 Zeilen des exakten 5×5-Systems fuer F(0..4) gelten!
  have hFrow : ∀ n : Nat, n < 5 →
      2 * F (n : ℤ) + F (((n + 4) % 5 : Nat) : ℤ) + F (((n + 3) % 5 : Nat) : ℤ) -
      F (a5Nat n (rNat ((n + 9) % 10)) : ℤ) - F (b5Nat n (rNat ((n + 8) % 10)) : ℤ) -
      F (a5Nat (n + 5) (rNat ((n + 5 + 9) % 10)) : ℤ) - F (b5Nat (n + 5) (rNat ((n + 5 + 8) % 10)) : ℤ) = 6 := by
    intro n _
    have h1 := hFeq (n : ℤ)
    have h2 := hFeq ((n + 5 : Nat) : ℤ)
    have hfa1 : F (a (n : ℤ)) = F (a5Nat n (rNat ((n + 9) % 10)) : ℤ) := by
      rw [hFmod (a (n : ℤ)), ha5_eq n]
    have hfb1 : F (b (n : ℤ)) = F (b5Nat n (rNat ((n + 8) % 10)) : ℤ) := by
      rw [hFmod (b (n : ℤ)), hb5_eq n]
    have hfa2 : F (a ((n + 5 : Nat) : ℤ)) = F (a5Nat (n + 5) (rNat ((n + 5 + 9) % 10)) : ℤ) := by
      rw [hFmod (a ((n + 5 : Nat) : ℤ)), ha5_eq (n + 5)]
    have hfb2 : F (b ((n + 5 : Nat) : ℤ)) = F (b5Nat (n + 5) (rNat ((n + 5 + 8) % 10)) : ℤ) := by
      rw [hFmod (b ((n + 5 : Nat) : ℤ)), hb5_eq (n + 5)]
    have hfn1 : F ((n : ℤ) - 1) = F (((n + 4) % 5 : Nat) : ℤ) := by
      rw [hFmod ((n : ℤ) - 1), hFmod (((n + 4) % 5 : Nat) : ℤ)]
      congr 1; clear * -; omega
    have hfn2 : F ((n : ℤ) - 2) = F (((n + 3) % 5 : Nat) : ℤ) := by
      rw [hFmod ((n : ℤ) - 2), hFmod (((n + 3) % 5 : Nat) : ℤ)]
      congr 1; clear * -; omega
    have hc0 : E ((n + 5 : Nat) : ℤ) = E ((n : ℤ) + 5) := by push_cast; rfl
    have hc1 : E (((n + 5 : Nat) : ℤ) - 1) = E (((n : ℤ) - 1) + 5) := by congr 1; clear * -; omega
    have hc2 : E (((n + 5 : Nat) : ℤ) - 2) = E (((n : ℤ) - 2) + 5) := by congr 1; clear * -; omega
    rw [hc0, hc1, hc2] at h2
    have hFdef0 : F (n : ℤ) = E (n : ℤ) + E ((n : ℤ) + 5) := rfl
    have hFdef1 : F ((n : ℤ) - 1) = E ((n : ℤ) - 1) + E (((n : ℤ) - 1) + 5) := rfl
    have hFdef2 : F ((n : ℤ) - 2) = E ((n : ℤ) - 2) + E (((n : ℤ) - 2) + 5) := rfl
    have hsum : 2 * F (n : ℤ) + F ((n : ℤ) - 1) + F ((n : ℤ) - 2) - 6 =
                F (a (n : ℤ)) + F (b (n : ℤ)) +
                F (a ((n + 5 : Nat) : ℤ)) + F (b ((n + 5 : Nat) : ℤ)) := by
      linarith only [h1, h2, hFdef0, hFdef1, hFdef2]
    rw [hfn1, hfn2, hfa1, hfb1, hfa2, hfb2] at hsum
    linarith only [hsum]
  have hrow0 := hFrow 0 (by decide)
  have hrow1 := hFrow 1 (by decide)
  have hrow2 := hFrow 2 (by decide)
  have hrow3 := hFrow 3 (by decide)
  have hrow4 := hFrow 4 (by decide)
  norm_num at hrow0 hrow1 hrow2 hrow3 hrow4
  -- Anwendung des 5^7-Kernel-Zertifikats `refuteTupleP10_farkas`!
  have hcert := refuteTupleP10_farkas f0 f1 f2 f3 f4
    (qNat 0) (qNat 1) (qNat 2) (qNat 3) (qNat 4) (qNat 5) (qNat 6) (qNat 7) (qNat 8) (qNat 9)
    (rNat 0) (rNat 1) (rNat 2) (rNat 3) (rNat 4) (rNat 5) (rNat 6) (rNat 7) (rNat 8) (rNat 9)
    hf0 hf1 hf2 hf3 hf4 hq0_lt hq1_lt
    hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
    hq2_eq hq3_eq hq4_eq hq5_eq hq6_eq hq7_eq hq8_eq hq9_eq
    hm5 hm6 hm7 hm8 hm9 hm0 hm1
  unfold anyFarkasP10 at hcert
  simp only [Bool.or_eq_true] at hcert
  have hlt : ∀ n r : Nat, a5Nat n r < 5 := fun n r => Nat.mod_lt _ (by omega)
  have hltb : ∀ n r : Nat, b5Nat n r < 5 := fun n r => Nat.mod_lt _ (by omega)
  rcases hcert with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact farkas5_contradiction F 1 1 1 1 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
      (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _)
      hrow0 hrow1 hrow2 hrow3 hrow4 (by norm_num) h1
  · exact farkas5_contradiction F 2 1 1 0 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
      (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _)
      hrow0 hrow1 hrow2 hrow3 hrow4 (by norm_num) h2
  · exact farkas5_contradiction F 1 2 1 1 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
      (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _)
      hrow0 hrow1 hrow2 hrow3 hrow4 (by norm_num) h3
  · exact farkas5_contradiction F 0 1 2 1 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
      (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _)
      hrow0 hrow1 hrow2 hrow3 hrow4 (by norm_num) h4
  · exact farkas5_contradiction F 1 0 1 2 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
      (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _)
      hrow0 hrow1 hrow2 hrow3 hrow4 (by norm_num) h5
  · exact farkas5_contradiction F 1 1 0 1 2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
      (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _) (hltb _ _)
      hrow0 hrow1 hrow2 hrow3 hrow4 (by norm_num) h6

end PeriodTen

/-! ## Teil 3: Ziel 4C-1B — Aperiodische Bandbreitenverbote `W = 6` und `W = 7` -/

section AperiodicBandwidth

/-- Exakte zentrierte Residuengleichung fuer `Δ(k) = C - (2 Q(k) - k)`. -/
private lemma delta_eq (Q : ℤ → ℤ) (C k : ℤ)
    (hQk : Q k = Q (k - Q (k - 1)) + Q (k - Q (k - 2))) :
    let Δ : ℤ → ℤ := fun n => C - (2 * Q n - n)
    2 * Δ (k - Q (k - 1)) + 2 * Δ (k - Q (k - 2)) =
    2 * Δ k + Δ (k - 1) + Δ (k - 2) + 3 := by
  intro Δ
  dsimp only [Δ]
  omega

/-- Zentrierte Kind-Gleichung `X → Y` um ein `m` mit `Δ(m) = 0`. -/
private lemma centered_xy_eq (Q : ℤ → ℤ) (C m t : ℤ)
    (hm0 : C - (2 * Q m - m) = 0)
    (hQk : Q (2 * m + C + t) =
           Q ((2 * m + C + t) - Q (2 * m + C + t - 1)) +
           Q ((2 * m + C + t) - Q (2 * m + C + t - 2))) :
    let Δ : ℤ → ℤ := fun n => C - (2 * Q n - n)
    let X : ℤ → ℤ := fun s => Δ (2 * m + C + s)
    let Y : ℤ → ℤ := fun j => Δ (m + j)
    2 * Y ((t + 1 + X (t - 1)) / 2) + 2 * Y ((t + 2 + X (t - 2)) / 2) =
    2 * X t + X (t - 1) + X (t - 2) + 3 := by
  intro Δ X Y
  have hde := delta_eq Q C (2 * m + C + t) hQk
  have hk1 : 2 * m + C + t - 1 = 2 * m + C + (t - 1) := by ring
  have hk2 : 2 * m + C + t - 2 = 2 * m + C + (t - 2) := by ring
  have hu1 : (2 * m + C + t) - Q (2 * m + C + t - 1) = m + (t + 1 + X (t - 1)) / 2 := by
    rw [hk1]; dsimp only [X, Δ]; omega
  have hu2 : (2 * m + C + t) - Q (2 * m + C + t - 2) = m + (t + 2 + X (t - 2)) / 2 := by
    rw [hk2]; dsimp only [X, Δ]; omega
  dsimp only [X, Y] at hu1 hu2 ⊢
  rw [hu1, hu2, hk1, hk2] at hde
  exact hde

/-- Zentrierte Grosseltern-Gleichung `Y → Z` um `c = (m - C) / 2` bei `Δ(m) = 0`. -/
private lemma centered_yz_eq (Q : ℤ → ℤ) (C m j : ℤ)
    (hm0 : C - (2 * Q m - m) = 0)
    (hQk : Q (m + j) = Q ((m + j) - Q (m + j - 1)) + Q ((m + j) - Q (m + j - 2))) :
    let Δ : ℤ → ℤ := fun n => C - (2 * Q n - n)
    let Y : ℤ → ℤ := fun s => Δ (m + s)
    let Z : ℤ → ℤ := fun u => Δ ((m - C) / 2 + u)
    2 * Z ((j + 1 + Y (j - 1)) / 2) + 2 * Z ((j + 2 + Y (j - 2)) / 2) =
    2 * Y j + Y (j - 1) + Y (j - 2) + 3 := by
  intro Δ Y Z
  have hde := delta_eq Q C (m + j) hQk
  have hk1 : m + j - 1 = m + (j - 1) := by ring
  have hk2 : m + j - 2 = m + (j - 2) := by ring
  have hu1 : (m + j) - Q (m + j - 1) = (m - C) / 2 + (j + 1 + Y (j - 1)) / 2 := by
    rw [hk1]; dsimp only [Y, Δ]; omega
  have hu2 : (m + j) - Q (m + j - 2) = (m - C) / 2 + (j + 2 + Y (j - 2)) / 2 := by
    rw [hk2]; dsimp only [Y, Δ]; omega
  dsimp only [Y, Z] at hu1 hu2 ⊢
  rw [hu1, hu2, hk1, hk2] at hde
  exact hde

/-- Selbstreferenz-Regel fuer Nachbarn von Nullstellen `Δ(k) = 0` im Abstand `d ∈ {-2, -1, +1, +2}`. -/
private structure Rule where
  lm2 : Nat
  lm1 : Nat
  hm1 : Nat
  lp1 : Nat
  lp2 : Nat

private def RuleHolds (Δ : ℤ → ℤ) (K : ℤ) (r : Rule) : Prop :=
  ∀ k : ℤ, k ≥ K → Δ k = 0 →
    (r.lm2 : ℤ) ≤ Δ (k - 2) ∧
    (r.lm1 : ℤ) ≤ Δ (k - 1) ∧ Δ (k - 1) ≤ (r.hm1 : ℤ) ∧
    (r.lp1 : ℤ) ≤ Δ (k + 1) ∧
    (r.lp2 : ℤ) ≤ Δ (k + 2)

private def okTriple (r : Rule) (xm2 xm1 x : Nat) : Bool :=
  (if x == 0 then r.lm2 <= xm2 && r.lm1 <= xm1 && xm1 <= r.hm1 else true) &&
  (if xm1 == 0 then r.lp1 <= x else true) &&
  (if xm2 == 0 then r.lp2 <= x else true)

private def okPair (r : Rule) (xm2 xm1 : Nat) : Bool :=
  (if xm2 == 0 then r.lp1 <= xm1 else true) &&
  (if xm1 == 0 then r.lm1 <= xm2 && xm2 <= r.hm1 else true)

private lemma okPair_of_holds (Δ : ℤ → ℤ) (K base : ℤ) (r : Rule)
    (hr : RuleHolds Δ K r) (hK : base ≥ K)
    (xm2 xm1 : Nat) (h1 : Δ base = xm2) (h2 : Δ (base + 1) = xm1) :
    okPair r xm2 xm1 = true := by
  unfold okPair
  simp only [Bool.and_eq_true]
  constructor
  · by_cases hx : xm2 == 0
    · simp only [hx, ↓reduceIte, decide_eq_true_eq]
      have h0 : Δ base = 0 := by
        have : xm2 = 0 := by simpa using hx
        omega
      have := (hr base hK h0).2.2.2.1
      omega
    · simp [hx]
  · by_cases hx : xm1 == 0
    · simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have h0 : Δ (base + 1) = 0 := by
        have : xm1 = 0 := by simpa using hx
        omega
      have hsub := hr (base + 1) (by omega) h0
      have hb : base + 1 - 1 = base := by ring
      rw [hb] at hsub
      omega
    · simp [hx]

private lemma okTriple_of_holds (Δ : ℤ → ℤ) (K base : ℤ) (r : Rule)
    (hr : RuleHolds Δ K r) (hK : base ≥ K)
    (xm2 xm1 x : Nat) (h1 : Δ base = xm2) (h2 : Δ (base + 1) = xm1) (h3 : Δ (base + 2) = x) :
    okTriple r xm2 xm1 x = true := by
  unfold okTriple
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases hx : x == 0
    · simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have h0 : Δ (base + 2) = 0 := by
        have : x = 0 := by simpa using hx
        omega
      have hsub := hr (base + 2) (by omega) h0
      have hb1 : base + 2 - 2 = base := by ring
      have hb2 : base + 2 - 1 = base + 1 := by ring
      rw [hb1, hb2] at hsub
      omega
    · simp [hx]
  · by_cases hx : xm1 == 0
    · simp only [hx, ↓reduceIte, decide_eq_true_eq]
      have h0 : Δ (base + 1) = 0 := by
        have : xm1 = 0 := by simpa using hx
        omega
      have hsub := hr (base + 1) (by omega) h0
      have hb : base + 1 + 1 = base + 2 := by ring
      rw [hb] at hsub
      omega
    · simp [hx]
  · by_cases hx : xm2 == 0
    · simp only [hx, ↓reduceIte, decide_eq_true_eq]
      have h0 : Δ base = 0 := by
        have : xm2 = 0 := by simpa using hx
        omega
      have hsub := hr base hK h0
      omega
    · simp [hx]

/-- Partielle Belegung von `Y(j)` fuer `j ∈ [-5 .. 4]` (`Y(0) = 0` fest verdrahtet). -/
private structure YPart where
  ym5 : Option Nat
  ym4 : Option Nat
  ym3 : Option Nat
  ym2 : Option Nat
  ym1 : Option Nat
  y1  : Option Nat
  y2  : Option Nat
  y3  : Option Nat
  y4  : Option Nat

private def YPart.empty : YPart := ⟨none, none, none, none, none, none, none, none, none⟩

private def YPart.get (y : YPart) : Int → Option Nat
  | -5 => y.ym5
  | -4 => y.ym4
  | -3 => y.ym3
  | -2 => y.ym2
  | -1 => y.ym1
  |  0 => some 0
  |  1 => y.y1
  |  2 => y.y2
  |  3 => y.y3
  |  4 => y.y4
  |  _ => none

private def YPart.set (y : YPart) (j : Int) (v : Nat) : YPart :=
  match j with
  | -5 => { y with ym5 := some v }
  | -4 => { y with ym4 := some v }
  | -3 => { y with ym3 := some v }
  | -2 => { y with ym2 := some v }
  | -1 => { y with ym1 := some v }
  |  1 => { y with y1  := some v }
  |  2 => { y with y2  := some v }
  |  3 => { y with y3  := some v }
  |  4 => { y with y4  := some v }
  |  _ => y

private def YMatches (Y : ℤ → ℤ) (y : YPart) : Prop :=
  ∀ j : Int, ∀ v : Nat, y.get j = some v → Y j = (v : ℤ)

private lemma YMatches_empty (Y : ℤ → ℤ) (h0 : Y 0 = 0) : YMatches Y YPart.empty := by
  intro j v hj
  unfold YPart.get YPart.empty at hj
  split at hj
  · simp at hj
  · simp at hj
  · simp at hj
  · simp at hj
  · simp at hj
  · simp only [Option.some.injEq] at hj; subst hj; exact h0
  · simp at hj
  · simp at hj
  · simp at hj
  · simp at hj
  · simp at hj

private lemma YMatches_set (Y : ℤ → ℤ) (y : YPart) (j : Int) (v : Nat)
    (hm : YMatches Y y) (hv : Y j = (v : ℤ)) : YMatches Y (y.set j v) := by
  intro j' v' hj'
  unfold YPart.set at hj'
  split at hj'
  all_goals
    unfold YPart.get at hj'
    split at hj'
    any_goals (simp_all; done)
    any_goals (exact hm _ _ hj')

/-- Partielle Belegung von `Z(u)` fuer `u ∈ [-1 .. 6]`. -/
private structure ZPart where
  zm1 : Option Nat
  z0  : Option Nat
  z1  : Option Nat
  z2  : Option Nat
  z3  : Option Nat
  z4  : Option Nat
  z5  : Option Nat
  z6  : Option Nat

private def ZPart.empty : ZPart := ⟨none, none, none, none, none, none, none, none⟩

private def ZPart.get (z : ZPart) : Int → Option Nat
  | -1 => z.zm1
  |  0 => z.z0
  |  1 => z.z1
  |  2 => z.z2
  |  3 => z.z3
  |  4 => z.z4
  |  5 => z.z5
  |  6 => z.z6
  |  _ => none

private def ZPart.set (z : ZPart) (u : Int) (v : Nat) : ZPart :=
  match u with
  | -1 => { z with zm1 := some v }
  |  0 => { z with z0  := some v }
  |  1 => { z with z1  := some v }
  |  2 => { z with z2  := some v }
  |  3 => { z with z3  := some v }
  |  4 => { z with z4  := some v }
  |  5 => { z with z5  := some v }
  |  6 => { z with z6  := some v }
  |  _ => z

private def ZMatches (Z : ℤ → ℤ) (z : ZPart) : Prop :=
  ∀ u : Int, ∀ v : Nat, z.get u = some v → Z u = (v : ℤ)

private lemma ZMatches_empty (Z : ℤ → ℤ) : ZMatches Z ZPart.empty := by
  intro u v hu
  unfold ZPart.get ZPart.empty at hu
  split at hu <;> simp at hu

private lemma ZMatches_set (Z : ℤ → ℤ) (z : ZPart) (u : Int) (v : Nat)
    (hm : ZMatches Z z) (hv : Z u = (v : ℤ)) : ZMatches Z (z.set u v) := by
  intro u' v' hu'
  unfold ZPart.set at hu'
  split at hu'
  all_goals
    unfold ZPart.get at hu'
    split at hu'
    any_goals (simp_all; done)
    any_goals (exact hm _ _ hu')

private def allNatLe (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1) && allNatLe k f

private lemma allNatLe_true (n : Nat) (f : Nat → Bool) (h : allNatLe n f = true) :
    ∀ x : Nat, x ≤ n → f x = true := by
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this; exact h
  | succ k ih =>
    intro x hx
    unfold allNatLe at h
    simp only [Bool.and_eq_true] at h
    by_cases hxk : x = k + 1
    · subst hxk; exact h.1
    · exact ih h.2 x (by omega)

private def anyNatLe (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1) || anyNatLe k f

private lemma anyNatLe_false (n : Nat) (f : Nat → Bool) (h : anyNatLe n f = false) :
    ∀ x : Nat, x ≤ n → f x = false := by
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this; exact h
  | succ k ih =>
    intro x hx
    unfold anyNatLe at h
    simp only [Bool.or_eq_false_iff] at h
    by_cases hxk : x = k + 1
    · subst hxk; exact h.1
    · exact ih h.2 x (by omega)

private def parOk (v : Nat) (idx : Int) (p : Nat) : Bool :=
  ((v : Int) - idx - (p : Int)) % 2 == 0

/-- Nicht-rekursiver Einzelschritt fuer eine `Z`-Gleichung `Z(u1) + Z(u2) = s`. -/
private def stepZ (W p : Nat) (u1 u2 : Int) (s : Nat) (z : ZPart) (k : ZPart → Bool) : Bool :=
  match z.get u1, z.get u2 with
  | some v1, some v2 =>
    if v1 + v2 == s then k z else false
  | some v1, none =>
    if decide (v1 ≤ s) then
      let v2 := s - v1
      if decide (v2 ≤ W) && parOk v2 u2 p then k (z.set u2 v2) else false
    else false
  | none, some v2 =>
    if decide (v2 ≤ s) then
      let v1 := s - v2
      if decide (v1 ≤ W) && parOk v1 u1 p then k (z.set u1 v1) else false
    else false
  | none, none =>
    if u1 == u2 then
      if s % 2 == 0 then
        let v := s / 2
        if decide (v ≤ W) && parOk v u1 p then k (z.set u1 v) else false
      else false
    else
      anyNatLe W fun v1 =>
        if parOk v1 u1 p && decide (v1 ≤ s) then
          let v2 := s - v1
          if decide (v2 ≤ W) && parOk v2 u2 p then
            k ((z.set u1 v1).set u2 v2)
          else false
        else false

private lemma stepZ_sound (W p : Nat) (Z : ℤ → ℤ) (u1 u2 : Int) (s : Nat)
    (z : ZPart) (k : ZPart → Bool)
    (hZm : ZMatches Z z)
    (hZ1 : 0 ≤ Z u1 ∧ Z u1 ≤ (W : ℤ) ∧ (Z u1 - u1 - (p : ℤ)) % 2 = 0)
    (hZ2 : 0 ≤ Z u2 ∧ Z u2 ≤ (W : ℤ) ∧ (Z u2 - u2 - (p : ℤ)) % 2 = 0)
    (hsum : Z u1 + Z u2 = (s : ℤ))
    (hfalse : stepZ W p u1 u2 s z k = false) :
    ∃ z' : ZPart, ZMatches Z z' ∧ k z' = false := by
  unfold stepZ at hfalse
  cases hz1 : z.get u1 with
  | some v1 =>
    cases hz2 : z.get u2 with
    | some v2 =>
      rw [hz1, hz2] at hfalse; dsimp only at hfalse
      have hv1 : Z u1 = (v1 : ℤ) := hZm u1 v1 hz1
      have hv2 : Z u2 = (v2 : ℤ) := hZm u2 v2 hz2
      have hvv : (v1 + v2 == s) = true := by rw [beq_iff_eq]; omega
      rw [hvv] at hfalse; simp only [↓reduceIte] at hfalse
      exact ⟨z, hZm, hfalse⟩
    | none =>
      rw [hz1, hz2] at hfalse; dsimp only at hfalse
      have hv1 : Z u1 = (v1 : ℤ) := hZm u1 v1 hz1
      have hle : decide (v1 ≤ s) = true := by rw [decide_eq_true_eq]; omega
      rw [hle] at hfalse; simp only [↓reduceIte] at hfalse
      have hZ2eq : Z u2 = ((s - v1 : Nat) : ℤ) := by omega
      have hok : (decide (s - v1 ≤ W) && parOk (s - v1) u2 p) = true := by
        unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
      rw [hok] at hfalse; simp only [↓reduceIte] at hfalse
      exact ⟨z.set u2 (s - v1), ZMatches_set Z z u2 (s - v1) hZm hZ2eq, hfalse⟩
  | none =>
    cases hz2 : z.get u2 with
    | some v2 =>
      rw [hz1, hz2] at hfalse; dsimp only at hfalse
      have hv2 : Z u2 = (v2 : ℤ) := hZm u2 v2 hz2
      have hle : decide (v2 ≤ s) = true := by rw [decide_eq_true_eq]; omega
      rw [hle] at hfalse; simp only [↓reduceIte] at hfalse
      have hZ1eq : Z u1 = ((s - v2 : Nat) : ℤ) := by omega
      have hok : (decide (s - v2 ≤ W) && parOk (s - v2) u1 p) = true := by
        unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
      rw [hok] at hfalse; simp only [↓reduceIte] at hfalse
      exact ⟨z.set u1 (s - v2), ZMatches_set Z z u1 (s - v2) hZm hZ1eq, hfalse⟩
    | none =>
      rw [hz1, hz2] at hfalse; dsimp only at hfalse
      by_cases hu : u1 == u2
      · rw [hu] at hfalse; simp only [↓reduceIte] at hfalse
        have hueq : u1 = u2 := by simpa [beq_iff_eq] using hu
        rw [← hueq] at hsum
        have hsev : (s % 2 == 0) = true := by rw [beq_iff_eq]; omega
        rw [hsev] at hfalse; simp only [↓reduceIte] at hfalse
        have hZeqv : Z u1 = ((s / 2 : Nat) : ℤ) := by omega
        have hok : (decide (s / 2 ≤ W) && parOk (s / 2) u1 p) = true := by
          unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hok] at hfalse; simp only [↓reduceIte] at hfalse
        exact ⟨z.set u1 (s / 2), ZMatches_set Z z u1 (s / 2) hZm hZeqv, hfalse⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hfalse
        have hv1_nat : (Z u1).toNat ≤ W := by omega
        have hspec := anyNatLe_false W _ hfalse (Z u1).toNat hv1_nat
        have hZ1eq : Z u1 = ((Z u1).toNat : ℤ) := by omega
        have hcond1 : (parOk (Z u1).toNat u1 p && decide ((Z u1).toNat ≤ s)) = true := by
          unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hcond1] at hspec; simp only [↓reduceIte] at hspec
        have hZ2eq : Z u2 = ((s - (Z u1).toNat : Nat) : ℤ) := by omega
        have hcond2 : (decide (s - (Z u1).toNat ≤ W) && parOk (s - (Z u1).toNat) u2 p) = true := by
          unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hcond2] at hspec; simp only [↓reduceIte] at hspec
        exact ⟨(z.set u1 (Z u1).toNat).set u2 (s - (Z u1).toNat),
               ZMatches_set Z (z.set u1 (Z u1).toNat) u2 (s - (Z u1).toNat)
                 (ZMatches_set Z z u1 (Z u1).toNat hZm hZ1eq) hZ2eq,
               hspec⟩

/-- Prueft die Grosseltern-Realisierbarkeit von `y` auf `j ∈ [-2, -1, 0, 1, 2, 3]`
im Paritaetssektor `p ∈ {0, 1}`. Rueckgabe `false` beweist UNMOEGLICHKEIT! -/
private def checkZList (W p : Nat) (y : YPart) : List Int → ZPart → Bool
  | [], _ => true
  | j :: js, z =>
    match y.get j, y.get (j - 1), y.get (j - 2) with
    | some yj, some ym1, some ym2 =>
      let rhs := 2 * yj + ym1 + ym2 + 3
      if rhs % 2 != 0 then false
      else
        stepZ W p ((j + 1 + (ym1 : Int)) / 2) ((j + 2 + (ym2 : Int)) / 2) (rhs / 2) z
          (fun z' => checkZList W p y js z')
    | _, _, _ => checkZList W p y js z

private lemma checkZList_sound (W p : Nat) (Y Z : ℤ → ℤ) (y : YPart)
    (hYm : YMatches Y y)
    (hZbnd : ∀ u : Int, -1 ≤ u → u ≤ 6 → 0 ≤ Z u ∧ Z u ≤ (W : ℤ) ∧ (Z u - u - (p : ℤ)) % 2 = 0)
    (hZeq : ∀ j : Int, -2 ≤ j → j ≤ 3 →
      2 * Z ((j + 1 + Y (j - 1)) / 2) + 2 * Z ((j + 2 + Y (j - 2)) / 2) =
      2 * Y j + Y (j - 1) + Y (j - 2) + 3)
    (hYrng : ∀ j : Int, -4 ≤ j → j ≤ 3 → 0 ≤ Y j ∧ Y j ≤ (W : ℤ))
    (hW : W ≤ 7)
    (js : List Int) (hjs : ∀ j ∈ js, -2 ≤ j ∧ j ≤ 3) :
    ∀ z : ZPart, ZMatches Z z → checkZList W p y js z = false → False := by
  induction js with
  | nil =>
    intro z _ hfalse; simp [checkZList] at hfalse
  | cons j js ih =>
    intro z hZm hfalse
    have hj_rng := hjs j (by simp)
    have hjs' : ∀ j' ∈ js, -2 ≤ j' ∧ j' ≤ 3 := fun j' hj' => hjs j' (by simp [hj'])
    unfold checkZList at hfalse
    cases hgj : y.get j with
    | none => rw [hgj] at hfalse; exact ih hjs' z hZm hfalse
    | some yj =>
      cases hgm1 : y.get (j - 1) with
      | none => rw [hgj, hgm1] at hfalse; exact ih hjs' z hZm hfalse
      | some ym1 =>
        cases hgm2 : y.get (j - 2) with
        | none => rw [hgj, hgm1, hgm2] at hfalse; exact ih hjs' z hZm hfalse
        | some ym2 =>
          rw [hgj, hgm1, hgm2] at hfalse
          dsimp only at hfalse
          have hYj : Y j = (yj : ℤ) := hYm j yj hgj
          have hYm1 : Y (j - 1) = (ym1 : ℤ) := hYm (j - 1) ym1 hgm1
          have hYm2 : Y (j - 2) = (ym2 : ℤ) := hYm (j - 2) ym2 hgm2
          have heq := hZeq j hj_rng.1 hj_rng.2
          rw [hYj, hYm1, hYm2] at heq
          have hY1b := hYrng (j - 1) (by omega) (by omega)
          have hY2b := hYrng (j - 2) (by omega) (by omega)
          have hrhs_even : (2 * yj + ym1 + ym2 + 3) % 2 = 0 := by omega
          have hne_false : ((2 * yj + ym1 + ym2 + 3) % 2 != 0) = false := by simp [hrhs_even]
          rw [hne_false] at hfalse
          simp only [Bool.false_eq_true, ↓reduceIte] at hfalse
          set u1 : Int := (j + 1 + (ym1 : Int)) / 2
          set u2 : Int := (j + 2 + (ym2 : Int)) / 2
          have hZu1 := hZbnd u1 (by omega) (by omega)
          have hZu2 := hZbnd u2 (by omega) (by omega)
          have hsum : Z u1 + Z u2 = (((2 * yj + ym1 + ym2 + 3) / 2 : Nat) : ℤ) := by omega
          rcases stepZ_sound W p Z u1 u2 ((2 * yj + ym1 + ym2 + 3) / 2) z _ hZm hZu1 hZu2 hsum hfalse
            with ⟨z', hZm', hfalse'⟩
          exact ih hjs' z' hZm' hfalse'

private def checkZReal (W : Nat) (y : YPart) : Bool :=
  checkZList W 0 y [-2, -1, 0, 1, 2, 3] ZPart.empty ||
  checkZList W 1 y [-2, -1, 0, 1, 2, 3] ZPart.empty

/-- Nicht-rekursiver Einzelschritt fuer eine `Y`-Gleichung `Y(i1) + Y(i2) = s`. -/
private def stepY (W : Nat) (i1 i2 : Int) (s : Nat) (y : YPart) (k : YPart → Bool) : Bool :=
  match y.get i1, y.get i2 with
  | some v1, some v2 =>
    if v1 + v2 == s then k y else true
  | some v1, none =>
    if decide (v1 ≤ s) then
      let v2 := s - v1
      if decide (v2 ≤ W) && parOk v2 i2 0 then k (y.set i2 v2) else true
    else true
  | none, some v2 =>
    if decide (v2 ≤ s) then
      let v1 := s - v2
      if decide (v1 ≤ W) && parOk v1 i1 0 then k (y.set i1 v1) else true
    else true
  | none, none =>
    if i1 == i2 then
      if s % 2 == 0 then
        let v := s / 2
        if decide (v ≤ W) && parOk v i1 0 then k (y.set i1 v) else true
      else true
    else
      allNatLe W fun v1 =>
        if parOk v1 i1 0 && decide (v1 ≤ s) then
          let v2 := s - v1
          if decide (v2 ≤ W) && parOk v2 i2 0 then
            k ((y.set i1 v1).set i2 v2)
          else true
        else true

private lemma stepY_sound (W : Nat) (Y : ℤ → ℤ) (i1 i2 : Int) (s : Nat)
    (y : YPart) (k : YPart → Bool)
    (hYm : YMatches Y y)
    (hY1 : 0 ≤ Y i1 ∧ Y i1 ≤ (W : ℤ) ∧ (Y i1 - i1) % 2 = 0)
    (hY2 : 0 ≤ Y i2 ∧ Y i2 ≤ (W : ℤ) ∧ (Y i2 - i2) % 2 = 0)
    (hsum : Y i1 + Y i2 = (s : ℤ))
    (htrue : stepY W i1 i2 s y k = true) :
    ∃ y' : YPart, YMatches Y y' ∧ k y' = true := by
  unfold stepY at htrue
  cases hy1 : y.get i1 with
  | some v1 =>
    cases hy2 : y.get i2 with
    | some v2 =>
      rw [hy1, hy2] at htrue; dsimp only at htrue
      have hv1 : Y i1 = (v1 : ℤ) := hYm i1 v1 hy1
      have hv2 : Y i2 = (v2 : ℤ) := hYm i2 v2 hy2
      have hvv : (v1 + v2 == s) = true := by rw [beq_iff_eq]; omega
      rw [hvv] at htrue; simp only [↓reduceIte] at htrue
      exact ⟨y, hYm, htrue⟩
    | none =>
      rw [hy1, hy2] at htrue; dsimp only at htrue
      have hv1 : Y i1 = (v1 : ℤ) := hYm i1 v1 hy1
      have hle : decide (v1 ≤ s) = true := by rw [decide_eq_true_eq]; omega
      rw [hle] at htrue; simp only [↓reduceIte] at htrue
      have hY2eq : Y i2 = ((s - v1 : Nat) : ℤ) := by omega
      have hok : (decide (s - v1 ≤ W) && parOk (s - v1) i2 0) = true := by
        unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
      rw [hok] at htrue; simp only [↓reduceIte] at htrue
      exact ⟨y.set i2 (s - v1), YMatches_set Y y i2 (s - v1) hYm hY2eq, htrue⟩
  | none =>
    cases hy2 : y.get i2 with
    | some v2 =>
      rw [hy1, hy2] at htrue; dsimp only at htrue
      have hv2 : Y i2 = (v2 : ℤ) := hYm i2 v2 hy2
      have hle : decide (v2 ≤ s) = true := by rw [decide_eq_true_eq]; omega
      rw [hle] at htrue; simp only [↓reduceIte] at htrue
      have hY1eq : Y i1 = ((s - v2 : Nat) : ℤ) := by omega
      have hok : (decide (s - v2 ≤ W) && parOk (s - v2) i1 0) = true := by
        unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
      rw [hok] at htrue; simp only [↓reduceIte] at htrue
      exact ⟨y.set i1 (s - v2), YMatches_set Y y i1 (s - v2) hYm hY1eq, htrue⟩
    | none =>
      rw [hy1, hy2] at htrue; dsimp only at htrue
      by_cases hi : i1 == i2
      · rw [hi] at htrue; simp only [↓reduceIte] at htrue
        have hieq : i1 = i2 := by simpa [beq_iff_eq] using hi
        rw [← hieq] at hsum
        have hsev : (s % 2 == 0) = true := by rw [beq_iff_eq]; omega
        rw [hsev] at htrue; simp only [↓reduceIte] at htrue
        have hYeqv : Y i1 = ((s / 2 : Nat) : ℤ) := by omega
        have hok : (decide (s / 2 ≤ W) && parOk (s / 2) i1 0) = true := by
          unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hok] at htrue; simp only [↓reduceIte] at htrue
        exact ⟨y.set i1 (s / 2), YMatches_set Y y i1 (s / 2) hYm hYeqv, htrue⟩
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at htrue
        have hv1_nat : (Y i1).toNat ≤ W := by omega
        have hspec := allNatLe_true W _ htrue (Y i1).toNat hv1_nat
        have hY1eq : Y i1 = ((Y i1).toNat : ℤ) := by omega
        have hc1 : (parOk (Y i1).toNat i1 0 && decide ((Y i1).toNat ≤ s)) = true := by
          unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hc1] at hspec; simp only [↓reduceIte] at hspec
        have hY2eq : Y i2 = ((s - (Y i1).toNat : Nat) : ℤ) := by omega
        have hc2 : (decide (s - (Y i1).toNat ≤ W) && parOk (s - (Y i1).toNat) i2 0) = true := by
          unfold parOk; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hc2] at hspec; simp only [↓reduceIte] at hspec
        exact ⟨(y.set i1 (Y i1).toNat).set i2 (s - (Y i1).toNat),
               YMatches_set Y (y.set i1 (Y i1).toNat) i2 (s - (Y i1).toNat)
                 (YMatches_set Y y i1 (Y i1).toNat hYm hY1eq) hY2eq,
               hspec⟩

/-- Backtracking-Refutierer fuer zentrierte Fenster `t ∈ [t0 .. t0 + rem - 1]`.
Rueckgabe `true` beweist: jede zentrierte Loesung mit `Z`-Realisierbarkeit
erfuellt `goal y = true`! -/
private def refuteCentered (W : Nat) (r : Rule) (goal : YPart → Bool) :
    Nat → Int → Nat → Nat → YPart → Bool
  | 0, _, _, _, y =>
    goal y || !(checkZReal W y)
  | rem + 1, t, xm2, xm1, y =>
    allNatLe W fun x =>
      if parOk x t 0 && okTriple r xm2 xm1 x then
        let rhs := 2 * x + xm1 + xm2 + 3
        if rhs % 2 != 0 then true
        else
          stepY W ((t + 1 + (xm1 : Int)) / 2) ((t + 2 + (xm2 : Int)) / 2) (rhs / 2) y
            (fun y' => refuteCentered W r goal rem (t + 1) xm1 x y')
      else true

private def refuteWindow (W : Nat) (r : Rule) (goal : YPart → Bool)
    (tmin : Int) (len : Nat) : Bool :=
  allNatLe W fun xm2 =>
    if parOk xm2 (tmin - 2) 0 then
      allNatLe W fun xm1 =>
        if parOk xm1 (tmin - 1) 0 && okPair r xm2 xm1 then
          refuteCentered W r goal len tmin xm2 xm1 YPart.empty
        else true
    else true

private lemma refuteCentered_sound (W : Nat) (r : Rule) (goal : YPart → Bool)
    (X Y Z : ℤ → ℤ) (p : Nat) (hp : p = 0 ∨ p = 1) (hW : W ≤ 7)
    (hXpar : ∀ t : Int, -12 ≤ t → t ≤ -1 → 0 ≤ X t ∧ X t ≤ (W : ℤ) ∧ (X t - t) % 2 = 0)
    (hYpar : ∀ j : Int, -5 ≤ j → j ≤ 4 → 0 ≤ Y j ∧ Y j ≤ (W : ℤ) ∧ (Y j - j) % 2 = 0)
    (hZpar : ∀ u : Int, -1 ≤ u → u ≤ 6 → 0 ≤ Z u ∧ Z u ≤ (W : ℤ) ∧ (Z u - u - (p : ℤ)) % 2 = 0)
    (hXY : ∀ t : Int, -10 ≤ t → t ≤ -1 →
      2 * Y ((t + 1 + X (t - 1)) / 2) + 2 * Y ((t + 2 + X (t - 2)) / 2) =
      2 * X t + X (t - 1) + X (t - 2) + 3)
    (hYZ : ∀ j : Int, -2 ≤ j → j ≤ 3 →
      2 * Z ((j + 1 + Y (j - 1)) / 2) + 2 * Z ((j + 2 + Y (j - 2)) / 2) =
      2 * Y j + Y (j - 1) + Y (j - 2) + 3)
    (hXtrip : ∀ t : Int, -10 ≤ t → t ≤ -1 →
      okTriple r (X (t - 2)).toNat (X (t - 1)).toNat (X t).toNat = true) :
    ∀ (rem : Nat) (t : Int) (y : YPart),
      -10 ≤ t → t + (rem : Int) ≤ 0 → YMatches Y y →
      refuteCentered W r goal rem t (X (t - 2)).toNat (X (t - 1)).toNat y = true →
      ∃ y' : YPart, YMatches Y y' ∧ goal y' = true := by
  intro rem
  induction rem with
  | zero =>
    intro t y _ _ hYm hcert
    unfold refuteCentered at hcert
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcert
    rcases hcert with hgoal | hzfalse
    · exact ⟨y, hYm, hgoal⟩
    · unfold checkZReal at hzfalse
      simp only [Bool.or_eq_false_iff] at hzfalse
      have hYrng : ∀ j : Int, -4 ≤ j → j ≤ 3 → 0 ≤ Y j ∧ Y j ≤ (W : ℤ) :=
        fun j h1 h2 => ⟨(hYpar j (by omega) (by omega)).1, (hYpar j (by omega) (by omega)).2.1⟩
      have hjs : ∀ j ∈ ([-2, -1, 0, 1, 2, 3] : List Int), -2 ≤ j ∧ j ≤ 3 := by decide
      rcases hp with rfl | rfl
      · exact False.elim (checkZList_sound W 0 Y Z y hYm hZpar hYZ hYrng hW _ hjs ZPart.empty (ZMatches_empty Z) hzfalse.1)
      · exact False.elim (checkZList_sound W 1 Y Z y hYm hZpar hYZ hYrng hW _ hjs ZPart.empty (ZMatches_empty Z) hzfalse.2)
  | succ rem ih =>
    intro t y ht1 ht2 hYm hcert
    unfold refuteCentered at hcert
    have hXt := hXpar t (by omega) (by omega)
    have hX1 := hXpar (t - 1) (by omega) (by omega)
    have hX2 := hXpar (t - 2) (by omega) (by omega)
    have hspec := allNatLe_true W _ hcert (X t).toNat (by omega)
    have hcond : (parOk (X t).toNat t 0 &&
                  okTriple r (X (t - 2)).toNat (X (t - 1)).toNat (X t).toNat) = true := by
      simp only [Bool.and_eq_true]
      refine ⟨?_, hXtrip t (by omega) (by omega)⟩
      unfold parOk; simp only [beq_iff_eq]; omega
    rw [hcond] at hspec; simp only [↓reduceIte] at hspec
    have hEq := hXY t (by omega) (by omega)
    set xm2 : Nat := (X (t - 2)).toNat
    set xm1 : Nat := (X (t - 1)).toNat
    set xv : Nat := (X t).toNat
    have hXeq0 : X t = (xv : ℤ) := by omega
    have hXeq1 : X (t - 1) = (xm1 : ℤ) := by omega
    have hXeq2 : X (t - 2) = (xm2 : ℤ) := by omega
    rw [hXeq0, hXeq1, hXeq2] at hEq
    have hrhs_ev : (2 * xv + xm1 + xm2 + 3) % 2 = 0 := by omega
    have hne : ((2 * xv + xm1 + xm2 + 3) % 2 != 0) = false := by simp [hrhs_ev]
    rw [hne] at hspec; simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    set i1 : Int := (t + 1 + (xm1 : Int)) / 2
    set i2 : Int := (t + 2 + (xm2 : Int)) / 2
    have hYi1 := hYpar i1 (by omega) (by omega)
    have hYi2 := hYpar i2 (by omega) (by omega)
    have hsum : Y i1 + Y i2 = (((2 * xv + xm1 + xm2 + 3) / 2 : Nat) : ℤ) := by omega
    rcases stepY_sound W Y i1 i2 ((2 * xv + xm1 + xm2 + 3) / 2) y _ hYm hYi1 hYi2 hsum hspec
      with ⟨y', hYm', hnext⟩
    have hcast1 : t + 1 - 2 = t - 1 := by ring
    have hcast2 : t + 1 - 1 = t := by ring
    have hnext' : refuteCentered W r goal rem (t + 1) (X (t + 1 - 2)).toNat (X (t + 1 - 1)).toNat y' = true := by
      rw [hcast1, hcast2]; exact hnext
    exact ih (t + 1) y' (by omega) (by omega) hYm' hnext'

/-- Brueckenlemma: Ein Kernel-Zertifikat `refuteWindow W r goal tmin len = true`
impliziert fuer jedes hinreichend grosse `m` mit `Δ(m) = 0`, dass es eine
mit `Y(j) = Δ(m + j)` konsistente partielle Belegung `y'` mit `goal y' = true` gibt. -/
private lemma window_step (Q : ℤ → ℤ) (L K0 K : ℤ) (W : Nat) (r : Rule) (goal : YPart → Bool)
    (tmin : Int) (len : Nat)
    (hW : W ≤ 7) (hKK0 : K ≥ K0) (ht1 : -10 ≤ tmin) (ht2 : tmin + (len : Int) ≤ 0)
    (hQ : ∀ n : ℤ, n ≥ K0 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + (W : ℤ))
    (hr : RuleHolds (fun n => (L + (W : ℤ)) - (2 * Q n - n)) K r)
    (hcert : refuteWindow W r goal tmin len = true) :
    let Δ : ℤ → ℤ := fun n => (L + (W : ℤ)) - (2 * Q n - n)
    let Knext : ℤ := max 0 (max (K0 + 10) (max (2 * K0 + (L + (W : ℤ)) + 10) (K - (L + (W : ℤ)) + 20)))
    ∀ m : ℤ, m ≥ Knext → Δ m = 0 →
      ∃ y' : YPart, YMatches (fun j => Δ (m + j)) y' ∧ goal y' = true := by
  intro Δ Knext m hm hm0
  let C : ℤ := L + (W : ℤ)
  let X : ℤ → ℤ := fun s => Δ (2 * m + C + s)
  let Y : ℤ → ℤ := fun j => Δ (m + j)
  let c : ℤ := (m - C) / 2
  let Z : ℤ → ℤ := fun u => Δ (c + u)
  let p : Nat := ((C + c) % 2).toNat
  have hp : p = 0 ∨ p = 1 := by dsimp only [p]; omega
  have hm_nonneg : 0 ≤ m := le_trans (le_max_left _ _) hm
  have hm_k0 : K0 + 10 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_2k0 : 2 * K0 + C + 10 ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hm_k : K - C + 20 ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hXpar : ∀ t : Int, -12 ≤ t → t ≤ -1 → 0 ≤ X t ∧ X t ≤ (W : ℤ) ∧ (X t - t) % 2 = 0 := by
    intro t ht_lo ht_hi
    have hk : 2 * m + C + t ≥ K0 := by omega
    have hb := hband (2 * m + C + t) hk
    dsimp only [X, Δ, C] at hm0 hb ⊢
    omega
  have hYpar : ∀ j : Int, -5 ≤ j → j ≤ 4 → 0 ≤ Y j ∧ Y j ≤ (W : ℤ) ∧ (Y j - j) % 2 = 0 := by
    intro j hj_lo hj_hi
    have hk : m + j ≥ K0 := by omega
    have hb := hband (m + j) hk
    dsimp only [Y, Δ, C] at hm0 ⊢
    omega
  have hZpar : ∀ u : Int, -1 ≤ u → u ≤ 6 → 0 ≤ Z u ∧ Z u ≤ (W : ℤ) ∧ (Z u - u - (p : ℤ)) % 2 = 0 := by
    intro u hu_lo hu_hi
    have hk : c + u ≥ K0 := by dsimp only [c]; omega
    have hb := hband (c + u) hk
    dsimp only [Z, Δ, C, p] at hm0 ⊢
    omega
  have hXY : ∀ t : Int, -10 ≤ t → t ≤ -1 →
      2 * Y ((t + 1 + X (t - 1)) / 2) + 2 * Y ((t + 2 + X (t - 2)) / 2) =
      2 * X t + X (t - 1) + X (t - 2) + 3 := by
    intro t ht_lo ht_hi
    have hk : 2 * m + C + t ≥ K0 := by omega
    exact centered_xy_eq Q C m t hm0 (hQ (2 * m + C + t) hk)
  have hYZ : ∀ j : Int, -2 ≤ j → j ≤ 3 →
      2 * Z ((j + 1 + Y (j - 1)) / 2) + 2 * Z ((j + 2 + Y (j - 2)) / 2) =
      2 * Y j + Y (j - 1) + Y (j - 2) + 3 := by
    intro j hj_lo hj_hi
    have hk : m + j ≥ K0 := by omega
    exact centered_yz_eq Q C m j hm0 (hQ (m + j) hk)
  have hXtrip : ∀ t : Int, -10 ≤ t → t ≤ -1 →
      okTriple r (X (t - 2)).toNat (X (t - 1)).toNat (X t).toNat = true := by
    intro t ht_lo ht_hi
    have hbase : 2 * m + C + (t - 2) ≥ K := by omega
    have h1 : Δ (2 * m + C + (t - 2)) = ((X (t - 2)).toNat : ℤ) := by
      have hxp := hXpar (t - 2) (by omega) (by omega)
      change X (t - 2) = ((X (t - 2)).toNat : ℤ); omega
    have h2 : Δ (2 * m + C + (t - 2) + 1) = ((X (t - 1)).toNat : ℤ) := by
      have hxp := hXpar (t - 1) (by omega) (by omega)
      have hc : 2 * m + C + (t - 2) + 1 = 2 * m + C + (t - 1) := by ring
      rw [hc]; change X (t - 1) = ((X (t - 1)).toNat : ℤ); omega
    have h3 : Δ (2 * m + C + (t - 2) + 2) = ((X t).toNat : ℤ) := by
      have hxp := hXpar t (by omega) (by omega)
      have hc : 2 * m + C + (t - 2) + 2 = 2 * m + C + t := by ring
      rw [hc]; change X t = ((X t).toNat : ℤ); omega
    exact okTriple_of_holds Δ K (2 * m + C + (t - 2)) r hr hbase _ _ _ h1 h2 h3
  have hXpair : okPair r (X (tmin - 2)).toNat (X (tmin - 1)).toNat = true := by
    have hbase : 2 * m + C + (tmin - 2) ≥ K := by omega
    have h1 : Δ (2 * m + C + (tmin - 2)) = ((X (tmin - 2)).toNat : ℤ) := by
      have hxp := hXpar (tmin - 2) (by omega) (by omega)
      change X (tmin - 2) = ((X (tmin - 2)).toNat : ℤ); omega
    have h2 : Δ (2 * m + C + (tmin - 2) + 1) = ((X (tmin - 1)).toNat : ℤ) := by
      have hxp := hXpar (tmin - 1) (by omega) (by omega)
      have hc : 2 * m + C + (tmin - 2) + 1 = 2 * m + C + (tmin - 1) := by ring
      rw [hc]; change X (tmin - 1) = ((X (tmin - 1)).toNat : ℤ); omega
    exact okPair_of_holds Δ K (2 * m + C + (tmin - 2)) r hr hbase _ _ h1 h2
  unfold refuteWindow at hcert
  have hx2b := hXpar (tmin - 2) (by omega) (by omega)
  have hx1b := hXpar (tmin - 1) (by omega) (by omega)
  have hs1 := allNatLe_true W _ hcert (X (tmin - 2)).toNat (by omega)
  have hp2 : parOk (X (tmin - 2)).toNat (tmin - 2) 0 = true := by
    unfold parOk; simp only [beq_iff_eq]; omega
  rw [hp2] at hs1; simp only [↓reduceIte] at hs1
  have hs2 := allNatLe_true W _ hs1 (X (tmin - 1)).toNat (by omega)
  have hp1 : (parOk (X (tmin - 1)).toNat (tmin - 1) 0 &&
              okPair r (X (tmin - 2)).toNat (X (tmin - 1)).toNat) = true := by
    simp only [Bool.and_eq_true]
    refine ⟨?_, hXpair⟩
    unfold parOk; simp only [beq_iff_eq]; omega
  rw [hp1] at hs2; simp only [↓reduceIte] at hs2
  have hY0 : Y 0 = 0 := by dsimp only [Y]; simpa using hm0
  exact refuteCentered_sound W r goal X Y Z p hp hW hXpar hYpar hZpar hXY hYZ hXtrip
    len tmin YPart.empty ht1 ht2 (YMatches_empty Y hY0) hs2

private def trivialRule : Rule := ⟨0, 0, 7, 0, 0⟩

private lemma trivialRule_holds (Q : ℤ → ℤ) (L K0 : ℤ) (W : Nat) (hW : W ≤ 7)
    (hband : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + (W : ℤ)) :
    RuleHolds (fun n => (L + (W : ℤ)) - (2 * Q n - n)) (K0 + 2) trivialRule := by
  intro k hk _
  dsimp only [trivialRule]
  have h1 := hband (k - 2) (by omega)
  have h2 := hband (k - 1) (by omega)
  have h3 := hband (k + 1) (by omega)
  have h4 := hband (k + 2) (by omega)
  omega

-- Kernel-Zertifikate fuer W = 1..5 (One-Shot mit Grosseltern-Z-Realisierbarkeit!)
private def goalFalse : YPart → Bool := fun _ => false

private lemma cert_w1 : refuteWindow 1 trivialRule goalFalse (-8) 8 = true := by decide
private lemma cert_w2 : refuteWindow 2 trivialRule goalFalse (-8) 8 = true := by decide
private lemma cert_w3 : refuteWindow 3 trivialRule goalFalse (-8) 8 = true := by decide
private lemma cert_w4 : refuteWindow 4 trivialRule goalFalse (-8) 8 = true := by decide
private lemma cert_w5 : refuteWindow 5 trivialRule goalFalse (-8) 8 = true := by decide

-- Kernel-Zertifikate fuer W = 6 (2 Schritte auf [-8 .. -2], insgesamt nur 749 Knoten!)
private def goalW6_1 (y : YPart) : Bool :=
  match y.ym1 with | some v => decide (3 ≤ v) | none => false

private def ruleW6_1 : Rule := ⟨0, 3, 7, 0, 0⟩

private lemma cert_w6_step1 : refuteWindow 6 trivialRule goalW6_1 (-8) 7 = true := by decide
private lemma cert_w6_step2 : refuteWindow 6 ruleW6_1 goalFalse (-8) 7 = true := by decide

-- Kernel-Zertifikate fuer W = 7 (5 Schritte auf [-10 .. -1], reine Einzel-Offset-Selbstreferenz!)
private def goalW7_0 (y : YPart) : Bool :=
  match y.y2 with | some v => decide (2 ≤ v) | none => false

private def ruleW7_1 : Rule := ⟨0, 0, 7, 0, 2⟩

private def goalW7_1 (y : YPart) : Bool :=
  match y.y2 with | some v => decide (4 ≤ v) | none => false

private def ruleW7_2 : Rule := ⟨0, 0, 7, 0, 4⟩

private def goalW7_2 (y : YPart) : Bool :=
  match y.ym1, y.y1 with | some v1, some v2 => decide (3 ≤ v1) && decide (3 ≤ v2) | _, _ => false

private def ruleW7_3 : Rule := ⟨0, 3, 7, 3, 4⟩

private def goalW7_3 (y : YPart) : Bool :=
  match y.ym2, y.ym1 with | some v2, some v1 => decide (4 ≤ v2) && (v1 == 5) | _, _ => false

private def ruleW7_4 : Rule := ⟨4, 5, 5, 3, 4⟩

private lemma cert_w7_step0 : refuteWindow 7 trivialRule goalW7_0 (-10) 10 = true := by decide
private lemma cert_w7_step1 : refuteWindow 7 ruleW7_1 goalW7_1 (-10) 10 = true := by decide
private lemma cert_w7_step2 : refuteWindow 7 ruleW7_2 goalW7_2 (-10) 10 = true := by decide
private lemma cert_w7_step3 : refuteWindow 7 ruleW7_3 goalW7_3 (-10) 10 = true := by decide
private lemma cert_w7_step4 : refuteWindow 7 ruleW7_4 goalFalse (-10) 10 = true := by decide

/-- Eliminationslemma fuer `W ∈ {1, 2, 3, 4, 5}`: schliesslich keine Nullstelle von `Δ`. -/
private lemma bandbreite_elim_le5 (Q : ℤ → ℤ) (L K0 : ℤ) (W : Nat)
    (hW1 : 1 ≤ W) (hW5 : W ≤ 5)
    (hQ : ∀ n : ℤ, n ≥ K0 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + (W : ℤ)) :
    ∃ K1 : ℤ, K1 ≥ K0 ∧ ∀ k : ℤ, k ≥ K1 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + ((W - 1 : Nat) : ℤ) := by
  have hcert : refuteWindow W trivialRule goalFalse (-8) 8 = true := by
    have hcases : W = 1 ∨ W = 2 ∨ W = 3 ∨ W = 4 ∨ W = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact cert_w1
    · exact cert_w2
    · exact cert_w3
    · exact cert_w4
    · exact cert_w5
  have htriv := trivialRule_holds Q L K0 W (by omega) hband
  have hstep := window_step Q L K0 (K0 + 2) W trivialRule goalFalse (-8) 8
    (by omega) (by omega) (by omega) (by omega) hQ hband htriv hcert
  refine ⟨max 0 (max (K0 + 10) (max (2 * K0 + (L + (W : ℤ)) + 10) ((K0 + 2) - (L + (W : ℤ)) + 20))),
          ?_, ?_⟩
  · have : K0 + 10 ≤ max 0 (max (K0 + 10) (max (2 * K0 + (L + (W : ℤ)) + 10) ((K0 + 2) - (L + (W : ℤ)) + 20))) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  · intro k hk
    have hk0 : k ≥ K0 := by
      have : K0 + 10 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      omega
    have hb := hband k hk0
    have hne : (L + (W : ℤ)) - (2 * Q k - k) ≠ 0 := by
      intro h0
      rcases hstep k hk h0 with ⟨_, _, hg⟩
      simp [goalFalse] at hg
    omega

/-- **Reduktionssatz 4C-1B (`bandbreite_w6_elim_zero`)**:
In jedem Band der Breite `W = 6` (`L ≤ 2 Q(k) - k ≤ L + 6`) verschwindet die obere
Randklasse `2 Q(k) - k = L + 6` schliesslich vollstaendig (`W = 6 → W = 5`). -/
theorem bandbreite_w6_elim_zero (Q : ℤ → ℤ) (L K0 : ℤ)
    (hQ : ∀ n : ℤ, n ≥ K0 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + 6) :
    ∃ K1 : ℤ, K1 ≥ K0 ∧ ∀ k : ℤ, k ≥ K1 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + 5 := by
  have hband6 : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + (6 : Nat) := hband
  have htriv := trivialRule_holds Q L K0 6 (by omega) hband6
  have hs1 := window_step Q L K0 (K0 + 2) 6 trivialRule goalW6_1 (-8) 7
    (by omega) (by omega) (by omega) (by omega) hQ hband6 htriv cert_w6_step1
  set K1 : ℤ := max 0 (max (K0 + 10) (max (2 * K0 + (L + (6 : Nat)) + 10) ((K0 + 2) - (L + (6 : Nat)) + 20)))
  have hK1_ge : K1 ≥ K0 + 2 := by
    have : K0 + 10 ≤ K1 := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hr1 : RuleHolds (fun n => (L + (6 : Nat)) - (2 * Q n - n)) K1 ruleW6_1 := by
    intro m hm hm0
    rcases hs1 m hm hm0 with ⟨y', hYm, hg⟩
    unfold goalW6_1 at hg
    cases hgm : y'.ym1 with
    | none => rw [hgm] at hg; simp at hg
    | some v =>
      rw [hgm] at hg; simp only [decide_eq_true_eq] at hg
      have hv : (L + (6 : Nat)) - (2 * Q (m + -1) - (m + -1)) = (v : ℤ) := hYm (-1) v hgm
      have h1 := hband6 (m - 2) (by omega)
      have h2 := hband6 (m - 1) (by omega)
      have h3 := hband6 (m + 1) (by omega)
      have h4 := hband6 (m + 2) (by omega)
      have hcast : m + -1 = m - 1 := by ring
      rw [hcast] at hv
      dsimp only [ruleW6_1]
      omega
  have hs2 := window_step Q L K0 K1 6 ruleW6_1 goalFalse (-8) 7
    (by omega) (by omega) (by omega) (by omega) hQ hband6 hr1 cert_w6_step2
  set K2 : ℤ := max 0 (max (K0 + 10) (max (2 * K0 + (L + (6 : Nat)) + 10) (K1 - (L + (6 : Nat)) + 20)))
  refine ⟨K2, ?_, ?_⟩
  · have : K0 + 10 ≤ K2 := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  · intro k hk
    have hk0 : k ≥ K0 := by
      have : K0 + 10 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      omega
    have hb := hband6 k hk0
    have hne : (L + (6 : Nat)) - (2 * Q k - k) ≠ 0 := by
      intro h0
      rcases hs2 k hk h0 with ⟨_, _, hg⟩
      simp [goalFalse] at hg
    omega

/-- **Reduktionssatz 4C-1B (`bandbreite_w7_elim_zero`)**:
In jedem Band der Breite `W = 7` (`L ≤ 2 Q(k) - k ≤ L + 7`) verschwindet die obere
Randklasse `2 Q(k) - k = L + 7` schliesslich vollstaendig (`W = 7 → W = 6`). -/
theorem bandbreite_w7_elim_zero (Q : ℤ → ℤ) (L K0 : ℤ)
    (hQ : ∀ n : ℤ, n ≥ K0 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + 7) :
    ∃ K1 : ℤ, K1 ≥ K0 ∧ ∀ k : ℤ, k ≥ K1 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + 6 := by
  have hband7 : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + (7 : Nat) := hband
  have htriv := trivialRule_holds Q L K0 7 (by omega) hband7
  -- Schritt 0: Δ(m) = 0 ⇒ Δ(m + 2) ≥ 2
  have hs0 := window_step Q L K0 (K0 + 2) 7 trivialRule goalW7_0 (-10) 10
    (by omega) (by omega) (by omega) (by omega) hQ hband7 htriv cert_w7_step0
  set K1 : ℤ := max 0 (max (K0 + 10) (max (2 * K0 + (L + (7 : Nat)) + 10) ((K0 + 2) - (L + (7 : Nat)) + 20)))
  have hK1_ge : K1 ≥ K0 := by
    have : K0 + 10 ≤ K1 := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hr1 : RuleHolds (fun n => (L + (7 : Nat)) - (2 * Q n - n)) K1 ruleW7_1 := by
    intro m hm hm0
    have hm_k0 : K0 + 10 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    rcases hs0 m hm hm0 with ⟨y', hYm, hg⟩
    unfold goalW7_0 at hg
    cases hgp : y'.y2 with
    | none => rw [hgp] at hg; simp at hg
    | some v =>
      rw [hgp] at hg; simp only [decide_eq_true_eq] at hg
      have hv : (L + (7 : Nat)) - (2 * Q (m + 2) - (m + 2)) = (v : ℤ) := hYm 2 v hgp
      have h1 := hband7 (m - 2) (by omega); have h2 := hband7 (m - 1) (by omega)
      have h3 := hband7 (m + 1) (by omega); have h4 := hband7 (m + 2) (by omega)
      dsimp only [ruleW7_1]; omega
  -- Schritt 1: Δ(m) = 0 ⇒ Δ(m + 2) ≥ 4
  have hs1 := window_step Q L K0 K1 7 ruleW7_1 goalW7_1 (-10) 10
    (by omega) hK1_ge (by omega) (by omega) hQ hband7 hr1 cert_w7_step1
  set K2 : ℤ := max 0 (max (K0 + 10) (max (2 * K0 + (L + (7 : Nat)) + 10) (K1 - (L + (7 : Nat)) + 20)))
  have hK2_ge : K2 ≥ K0 := by
    have : K0 + 10 ≤ K2 := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hr2 : RuleHolds (fun n => (L + (7 : Nat)) - (2 * Q n - n)) K2 ruleW7_2 := by
    intro m hm hm0
    have hm_k0 : K0 + 10 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    rcases hs1 m hm hm0 with ⟨y', hYm, hg⟩
    unfold goalW7_1 at hg
    cases hgp : y'.y2 with
    | none => rw [hgp] at hg; simp at hg
    | some v =>
      rw [hgp] at hg; simp only [decide_eq_true_eq] at hg
      have hv : (L + (7 : Nat)) - (2 * Q (m + 2) - (m + 2)) = (v : ℤ) := hYm 2 v hgp
      have h1 := hband7 (m - 2) (by omega); have h2 := hband7 (m - 1) (by omega)
      have h3 := hband7 (m + 1) (by omega); have h4 := hband7 (m + 2) (by omega)
      dsimp only [ruleW7_2]; omega
  -- Schritt 2: Δ(m) = 0 ⇒ Δ(m - 1) ≥ 3 ∧ Δ(m + 1) ≥ 3 (und Δ(m + 2) ≥ 4)
  have hs2 := window_step Q L K0 K2 7 ruleW7_2 goalW7_2 (-10) 10
    (by omega) hK2_ge (by omega) (by omega) hQ hband7 hr2 cert_w7_step2
  set K3 : ℤ := max K2 (max 0 (max (K0 + 10) (max (2 * K0 + (L + (7 : Nat)) + 10) (K2 - (L + (7 : Nat)) + 20))))
  have hK3_ge : K3 ≥ K0 := le_trans hK2_ge (le_max_left _ _)
  have hr3 : RuleHolds (fun n => (L + (7 : Nat)) - (2 * Q n - n)) K3 ruleW7_3 := by
    intro m hm hm0
    have hm2 : m ≥ K2 := le_trans (le_max_left _ _) hm
    have hms : m ≥ max 0 (max (K0 + 10) (max (2 * K0 + (L + (7 : Nat)) + 10) (K2 - (L + (7 : Nat)) + 20))) :=
      le_trans (le_max_right _ _) hm
    have hm_k0 : K0 + 10 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hms
    have hprev := hr2 m hm2 hm0
    rcases hs2 m hms hm0 with ⟨y', hYm, hg⟩
    unfold goalW7_2 at hg
    cases hgm : y'.ym1 with
    | none => rw [hgm] at hg; simp at hg
    | some v1 =>
      cases hgp : y'.y1 with
      | none => rw [hgm, hgp] at hg; simp at hg
      | some v2 =>
        rw [hgm, hgp] at hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        have hv1 : (L + (7 : Nat)) - (2 * Q (m + -1) - (m + -1)) = (v1 : ℤ) := hYm (-1) v1 hgm
        have hv2 : (L + (7 : Nat)) - (2 * Q (m + 1) - (m + 1)) = (v2 : ℤ) := hYm 1 v2 hgp
        have hcast : m + -1 = m - 1 := by ring
        rw [hcast] at hv1
        have h1 := hband7 (m - 2) (by omega); have h2 := hband7 (m - 1) (by omega)
        dsimp only [ruleW7_2, ruleW7_3] at hprev ⊢; omega
  -- Schritt 3: Δ(m) = 0 ⇒ Δ(m - 2) ≥ 4 ∧ Δ(m - 1) = 5 (sowie Δ(m + 1) ≥ 3, Δ(m + 2) ≥ 4)
  have hs3 := window_step Q L K0 K3 7 ruleW7_3 goalW7_3 (-10) 10
    (by omega) hK3_ge (by omega) (by omega) hQ hband7 hr3 cert_w7_step3
  set K4 : ℤ := max K3 (max 0 (max (K0 + 10) (max (2 * K0 + (L + (7 : Nat)) + 10) (K3 - (L + (7 : Nat)) + 20))))
  have hK4_ge : K4 ≥ K0 := le_trans hK3_ge (le_max_left _ _)
  have hr4 : RuleHolds (fun n => (L + (7 : Nat)) - (2 * Q n - n)) K4 ruleW7_4 := by
    intro m hm hm0
    have hm3 : m ≥ K3 := le_trans (le_max_left _ _) hm
    have hms : m ≥ max 0 (max (K0 + 10) (max (2 * K0 + (L + (7 : Nat)) + 10) (K3 - (L + (7 : Nat)) + 20))) :=
      le_trans (le_max_right _ _) hm
    have hprev := hr3 m hm3 hm0
    rcases hs3 m hms hm0 with ⟨y', hYm, hg⟩
    unfold goalW7_3 at hg
    cases hgm2 : y'.ym2 with
    | none => rw [hgm2] at hg; simp at hg
    | some v2 =>
      cases hgm1 : y'.ym1 with
      | none => rw [hgm2, hgm1] at hg; simp at hg
      | some v1 =>
        rw [hgm2, hgm1] at hg
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
        have hv2 : (L + (7 : Nat)) - (2 * Q (m + -2) - (m + -2)) = (v2 : ℤ) := hYm (-2) v2 hgm2
        have hv1 : (L + (7 : Nat)) - (2 * Q (m + -1) - (m + -1)) = (v1 : ℤ) := hYm (-1) v1 hgm1
        have hc1 : m + -1 = m - 1 := by ring
        have hc2 : m + -2 = m - 2 := by ring
        rw [hc1] at hv1; rw [hc2] at hv2
        dsimp only [ruleW7_3, ruleW7_4] at hprev ⊢; omega
  -- Schritt 4: Δ(m) = 0 ⇒ False!
  have hs4 := window_step Q L K0 K4 7 ruleW7_4 goalFalse (-10) 10
    (by omega) hK4_ge (by omega) (by omega) hQ hband7 hr4 cert_w7_step4
  set K5 : ℤ := max 0 (max (K0 + 10) (max (2 * K0 + (L + (7 : Nat)) + 10) (K4 - (L + (7 : Nat)) + 20)))
  refine ⟨K5, ?_, ?_⟩
  · have : K0 + 10 ≤ K5 := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  · intro k hk
    have hk0 : k ≥ K0 := by
      have : K0 + 10 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      omega
    have hb := hband7 k hk0
    have hne : (L + (7 : Nat)) - (2 * Q k - k) ≠ 0 := by
      intro h0
      rcases hs4 k hk h0 with ⟨_, _, hg⟩
      simp [goalFalse] at hg
    omega

/-- **Hauptsatz 4C-1B (Breite `W = 6`)**:
Keine schliessliche Hofstadter-Loesung liegt schliesslich in einem Band der Breite `6`. -/
theorem bandbreite_w6_unmoeglich (Q : ℤ → ℤ) (L K0 : ℤ)
    (hQ : ∀ n : ℤ, n ≥ K0 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + 6) : False := by
  rcases bandbreite_w6_elim_zero Q L K0 hQ hband with ⟨K5, hK5, hb5⟩
  rcases bandbreite_elim_le5 Q L K5 5 (by omega) (by omega) (fun n hn => hQ n (by omega)) hb5 with ⟨K4, hK4, hb4⟩
  rcases bandbreite_elim_le5 Q L K4 4 (by omega) (by omega) (fun n hn => hQ n (by omega)) hb4 with ⟨K3, hK3, hb3⟩
  rcases bandbreite_elim_le5 Q L K3 3 (by omega) (by omega) (fun n hn => hQ n (by omega)) hb3 with ⟨K2, hK2, hb2⟩
  rcases bandbreite_elim_le5 Q L K2 2 (by omega) (by omega) (fun n hn => hQ n (by omega)) hb2 with ⟨K1, hK1, hb1⟩
  rcases bandbreite_elim_le5 Q L K1 1 (by omega) (by omega) (fun n hn => hQ n (by omega)) hb1 with ⟨K0', _, hb0⟩
  have ha := hb0 K0' (le_refl K0')
  have hb := hb0 (K0' + 1) (by omega)
  omega

/-- **Hauptsatz 4C-1B (Breite `W = 7`)**:
Keine schliessliche Hofstadter-Loesung liegt schliesslich in einem Band der Breite `7`.
Insbesondere gilt fuer jede globale Loesung `limsup (2 Q(k) - k) - liminf (2 Q(k) - k) ≥ 8`. -/
theorem bandbreite_w7_unmoeglich (Q : ℤ → ℤ) (L K0 : ℤ)
    (hQ : ∀ n : ℤ, n ≥ K0 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k : ℤ, k ≥ K0 → L ≤ 2 * Q k - k ∧ 2 * Q k - k ≤ L + 7) : False := by
  rcases bandbreite_w7_elim_zero Q L K0 hQ hband with ⟨K6, hK6, hb6⟩
  exact bandbreite_w6_unmoeglich Q L K6 (fun n hn => hQ n (by omega)) hb6

/-- **Korollar fuer klassische Folgen `Q : ℕ → ℕ` (beliebige Anfangswerte)**:
Keine globale legale Hofstadter-Folge `Q : ℕ → ℕ` liegt schliesslich in einem Band
`L ≤ 2 Q(k) - k ≤ L + 7`. -/
theorem bandbreite_w7_nat_unmoeglich (Q : ℕ → ℕ) (L : ℤ) (N0 : ℕ)
    (hleg : ∀ n : ℕ, n ≥ N0 → Q (n - 1) ≤ n ∧ Q (n - 2) ≤ n)
    (hQ : ∀ n : ℕ, n ≥ N0 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k : ℕ, k ≥ N0 → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 7) :
    False := by
  let Qz : ℤ → ℤ := fun z => (Q z.toNat : ℤ)
  let K0 : ℤ := (N0 : ℤ) + 2
  refine bandbreite_w7_unmoeglich Qz L K0 ?_ ?_
  · intro n hn
    have hn_nat : n.toNat ≥ N0 := by omega
    have hq := hQ n.toNat hn_nat
    have hl := hleg n.toNat hn_nat
    have h1 : (n - 1).toNat = n.toNat - 1 := by omega
    have h2 : (n - 2).toNat = n.toNat - 2 := by omega
    have h3 : (n - Qz (n - 1)).toNat = n.toNat - Q (n.toNat - 1) := by
      dsimp only [Qz]; rw [h1]; omega
    have h4 : (n - Qz (n - 2)).toNat = n.toNat - Q (n.toNat - 2) := by
      dsimp only [Qz]; rw [h2]; omega
    dsimp only [Qz]
    rw [h3, h4]
    exact_mod_cast hq
  · intro k hk
    have hk_nat : k.toNat ≥ N0 := by omega
    have hb := hband k.toNat hk_nat
    dsimp only [Qz]
    omega

end AperiodicBandwidth

end Erdos422Phase4Rolle1

-- ============================================================================
-- Vektor 4C-2 (Rolle 4 — Kausalitaet & L^2-Analyse: L^2-Heisenberg, 256/625-Kollision & Todeshals)
-- ============================================================================

namespace Erdos422Phase4Rolle4

open Finset BigOperators

-- ============================================================================
-- GEMEINSAME GRUNDDEFINITIONEN & ELEMENTARE HILFSLEMMATA
-- ============================================================================

/-- Zentrierte Abweichung `Z(k) := 2 Q(k) - k`. -/
def Zval (Q : ℕ → ℕ) (k : ℕ) : ℤ := 2 * (Q k : ℤ) - (k : ℤ)

/-- Präfixsumme `Zsum Q N := ∑_{k=1}^N Z(k)`. -/
def Zsum (Q : ℕ → ℕ) (N : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 N, Zval Q k

/-- `L²`-Fluktuations-Energie `E_2^2(N) := ∑_{k=1}^N Z(k)^2`. -/
def E2sq (Q : ℕ → ℕ) (N : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 N, (Zval Q k) ^ 2

/-- Verschobene Dual-Abbildung `R'(k) := k + 1 - Q(k)`. -/
def Rshift (Q : ℕ → ℕ) (k : ℕ) : ℕ := k + 1 - Q k

/-- Faser-Multiplizität von `R'` auf `[1..N]`. -/
def multR (Q : ℕ → ℕ) (N j : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun k => Rshift Q k = j)).card

/-- Kausale Links-Multiplizität `c_a(j) := #{n ∈ [3..N] : n - Q(n-1) = j}`. -/
def multA (Q : ℕ → ℕ) (N j : ℕ) : ℕ :=
  ((Finset.Icc 3 N).filter (fun n => n - Q (n - 1) = j)).card

/-- Kausale Rechts-Multiplizität `c_b(j) := #{n ∈ [3..N] : n - Q(n-2) = j}`. -/
def multB (Q : ℕ → ℕ) (N j : ℕ) : ℕ :=
  ((Finset.Icc 3 N).filter (fun n => n - Q (n - 2) = j)).card

/-- Kausaler In-Grad `c_ab(j) := c_a(j) + c_b(j)` im Hofstadter-DAG auf `[3..N]`. -/
def multIn (Q : ℕ → ℕ) (N j : ℕ) : ℕ := multA Q N j + multB Q N j

/-- Kausale In-Grad-Varianz `V_in(2M) := ∑_{j=1}^{2M} (c_ab(j) - 4·1_{j ≤ M})^2`. -/
def causalInVar (Q : ℕ → ℕ) (M : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (2 * M),
    ((multIn Q (2 * M) j : ℤ) - if j ≤ M then 4 else 0) ^ 2

/-- Dual-Multiplizitäts-Varianz `V_R(2M) := ∑_{j=1}^{2M} (c_R(j) - 2·1_{j ≤ M})^2`. -/
def dualVarR (Q : ℕ → ℕ) (M : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (2 * M),
    ((multR Q (2 * M) j : ℤ) - if j ≤ M then 2 else 0) ^ 2

/-- Linearer Dual-Exzess `Exc_2(N) := ∑_{j=1}^N max(c_R(j) - 2, 0)`. -/
def dualExcessR (Q : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 N, (multR Q N j - 2)

/-- Quadratischer Dual-Exzess `Exc_2^(2)(N) := ∑_{j=1}^N max(c_R(j) - 2, 0)^2`. -/
def quadDualExcessR (Q : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 N, (multR Q N j - 2) ^ 2

/-- `L²`-Kollisionsfunktional `S_2(f, A) := ∑_{v ∈ f(A)} (#{k ∈ A : f k = v})^2`. -/
def collS2 (A : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ v ∈ A.image f, (A.filter (fun k => f k = v)).card ^ 2

/-- Endliche Cauchy-Schwarz-Ungleichung auf `Finset` über quadratische Diskriminante. -/
private lemma cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  set A : ℝ := ∑ i ∈ s, u i ^ 2
  set B : ℝ := ∑ i ∈ s, u i * v i
  set C : ℝ := ∑ i ∈ s, v i ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∑ i ∈ s, (t * u i - v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (t * u i - v i) ^ 2 = t ^ 2 * A - 2 * t * B + C := by
      have hpt : ∀ i ∈ s, (t * u i - v i) ^ 2 =
          t ^ 2 * u i ^ 2 - 2 * t * (u i * v i) + v i ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hnn, hexp]
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hAnn with hA0 | hApos
  · have hB0 : B = 0 := by
      have hu0 : ∀ i ∈ s, u i = 0 := by
        intro i hi
        have hle : u i ^ 2 ≤ A := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) hi
        have hsq0 : u i ^ 2 = 0 := le_antisymm (by linarith only [hle, hA0]) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      dsimp only [B]
      exact Finset.sum_eq_zero fun i hi => by rw [hu0 i hi, zero_mul]
    rw [hB0, ← hA0]; norm_num
  · have hq := hquad (B / A)
    have hmul := mul_nonneg (le_of_lt hApos) hq
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [ne_of_gt hApos]; ring
    linarith only [hmul, hsimp]

private lemma sum_Icc_split_int (f : ℕ → ℤ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ k ∈ Finset.Icc a c, f k =
      (∑ k ∈ Finset.Icc a b, f k) + (∑ k ∈ Finset.Icc (b + 1) c, f k) := by
  have hu : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hu, Finset.sum_union hd]

private lemma sum_Icc_shift_int (f : ℕ → ℤ) (a b d : ℕ) (hda : d ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, f (n - d) = ∑ k ∈ Finset.Icc (a - d) (b - d), f k := by
  refine Finset.sum_nbij (fun n => n - d) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro x hx y hy hxy; dsimp only at hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
  · intro _ _; rfl

private lemma sum_Icc_split_nat (f : ℕ → ℕ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ k ∈ Finset.Icc a c, f k =
      (∑ k ∈ Finset.Icc a b, f k) + (∑ k ∈ Finset.Icc (b + 1) c, f k) := by
  have hu : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hu, Finset.sum_union hd]

private lemma sum_Icc_shift_nat (f : ℕ → ℕ) (a b d : ℕ) (hda : d ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, f (n - d) = ∑ k ∈ Finset.Icc (a - d) (b - d), f k := by
  refine Finset.sum_nbij (fun n => n - d) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro x hx y hy hxy; dsimp only at hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
  · intro _ _; rfl

private lemma two_mul_sum_Icc_nat (N : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 N, k = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hni : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hni, mul_add, ih]; ring

private lemma E2sq_nonneg (Q : ℕ → ℕ) (N : ℕ) : 0 ≤ E2sq Q N :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma quadDualExcessR_mono (Q : ℕ → ℕ) {M N : ℕ} (hMN : M ≤ N) :
    quadDualExcessR Q M ≤ quadDualExcessR Q N := by
  dsimp only [quadDualExcessR]
  calc ∑ j ∈ Finset.Icc 1 M, (multR Q M j - 2) ^ 2
      ≤ ∑ j ∈ Finset.Icc 1 M, (multR Q N j - 2) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (Nat.sub_le_sub_right ?_ 2) 2
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨hk.1.1, le_trans hk.1.2 hMN⟩, hk.2⟩
    _ ≤ ∑ j ∈ Finset.Icc 1 N, (multR Q N j - 2) ^ 2 :=
        Finset.sum_le_sum_of_subset fun x hx => by simp only [Finset.mem_Icc] at hx ⊢; omega

private lemma dualExcessR_le_quadDualExcessR (Q : ℕ → ℕ) (N : ℕ) :
    dualExcessR Q N ≤ quadDualExcessR Q N := by
  dsimp only [dualExcessR, quadDualExcessR]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := Nat.le_mul_self (multR Q N j - 2)
  simpa [sq] using h

private lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = Real.sqrt 2 ^ j := by
  induction j with
  | zero => simp
  | succ t iht => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), iht]

private lemma fourth_root_two_pow (j : ℕ) :
    Real.sqrt (Real.sqrt ((2 : ℝ) ^ j)) = Real.sqrt (Real.sqrt 2) ^ j := by
  rw [sqrt_two_pow]
  induction j with
  | zero => simp
  | succ t iht => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), iht]

-- ============================================================================
-- TEIL 1 (ZIEL 4C-2A): UNBEDINGTE L²-HEISENBERG- & N^(1/4)-DUAL-EXZESS-DICHOTOMIE
-- ============================================================================

/-- **Satz 4C-2A.1a (Exakte kausale In-Grad-Master-Identität, 0 Fehlerterm, nur 2 Randterme):**
Für jede legale Hofstadter-Lösung `Q` und jedes `M ≥ 2` gilt exakt:
`4 Zsum(2M) - 8 Zsum(M) = 6M - 3 + 2 Z(2M) + Z(2M - 1) + 2 ∑_{j=1}^{2M} (c_ab(j) - 4·1_{j ≤ M}) Z(j)`. -/
theorem thm_4C2A_exact_causal_indegree_identity
    (Q : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    4 * Zsum Q (2 * M) - 8 * Zsum Q M =
      6 * (M : ℤ) - 3 + 2 * Zval Q (2 * M) + Zval Q (2 * M - 1) +
        2 * ∑ j ∈ Finset.Icc 1 (2 * M),
          ((multIn Q (2 * M) j : ℤ) - if j ≤ M then 4 else 0) * Zval Q j := by
  have hQle : ∀ k, 1 ≤ k → Q k ≤ k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    have := (hQleg k (by omega)).2.1; omega
  have hQpos : ∀ k, 1 ≤ k → 1 ≤ Q k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    exact (hQleg k (by omega)).1
  have hpt : ∀ n ∈ Finset.Icc 3 (2 * M),
      2 * Zval Q n + Zval Q (n - 1) + Zval Q (n - 2) =
        2 * Zval Q (n - Q (n - 1)) + 2 * Zval Q (n - Q (n - 2)) + 3 := by
    intro n hn
    have hn3 := (Finset.mem_Icc.mp hn).1
    have hr := (hQleg n hn3).2.2
    have hq1 := hQle (n - 1) (by omega)
    have hq2 := hQle (n - 2) (by omega)
    dsimp only [Zval]
    have hs1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hs2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have hsa : ((n - Q (n - 1) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 1) : ℤ) := by omega
    have hsb : ((n - Q (n - 2) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 2) : ℤ) := by omega
    rw [hr, hs1, hs2, hsa, hsb]; push_cast; ring
  have hteles := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul] at hteles
  have hcnt : ((2 * M + 1 - 3 : ℕ) : ℤ) = 2 * (M : ℤ) - 2 := by omega
  rw [hcnt] at hteles
  have hZ1 : Zval Q 1 = 1 := by dsimp only [Zval]; rw [hQ1]; norm_num
  have hZ2 : Zval Q 2 = 0 := by dsimp only [Zval]; rw [hQ2]; norm_num
  have hsum_3_2M : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q n = Zsum Q (2 * M) - 1 := by
    have hs := sum_Icc_split_int (Zval Q) 1 2 (2 * M) (by omega) (by omega)
    have h12 : ∑ k ∈ Finset.Icc 1 2, Zval Q k = 1 := by
      have : Finset.Icc 1 2 = {1, 2} := by decide
      rw [this, Finset.sum_pair (by decide), hZ1, hZ2]; norm_num
    dsimp only [Zsum]; linarith only [hs, h12]
  have hsum_n1 : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - 1) = Zsum Q (2 * M) - Zval Q (2 * M) - 1 := by
    rw [sum_Icc_shift_int (Zval Q) 3 (2 * M) 1 (by omega) (by omega)]
    have h1 := sum_Icc_split_int (Zval Q) 1 (2 * M - 1) (2 * M) (by omega) (by omega)
    have h2 := sum_Icc_split_int (Zval Q) 1 1 (2 * M - 1) (by omega) (by omega)
    rw [show 2 * M - 1 + 1 = 2 * M by omega] at h1
    simp only [Finset.Icc_self, Finset.sum_singleton, hZ1] at h1 h2
    dsimp only [Zsum]; linarith only [h1, h2]
  have hsum_n2 : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - 2) =
      Zsum Q (2 * M) - Zval Q (2 * M) - Zval Q (2 * M - 1) := by
    rw [sum_Icc_shift_int (Zval Q) 3 (2 * M) 2 (by omega) (by omega)]
    have h1 := sum_Icc_split_int (Zval Q) 1 (2 * M - 1) (2 * M) (by omega) (by omega)
    have h2 := sum_Icc_split_int (Zval Q) 1 (2 * M - 2) (2 * M - 1) (by omega) (by omega)
    rw [show 2 * M - 1 + 1 = 2 * M by omega] at h1
    rw [show 2 * M - 2 + 1 = 2 * M - 1 by omega] at h2
    simp only [Finset.Icc_self, Finset.sum_singleton] at h1 h2
    dsimp only [Zsum]; linarith only [h1, h2]
  have hfa : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 1)) =
      ∑ j ∈ Finset.Icc 1 (2 * M), (multA Q (2 * M) j : ℤ) * Zval Q j := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 3 (2 * M)) (t := Finset.Icc 1 (2 * M))
      (g := fun n => n - Q (n - 1)) (f := fun n => Zval Q (n - Q (n - 1)))
      (fun n hn => by
        simp only [Finset.mem_Icc] at hn ⊢
        have h1 := hQle (n - 1) (by omega); have h2 := hQpos (n - 1) (by omega); omega)
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ∑ x ∈ (Finset.Icc 3 (2 * M)).filter (fun n => n - Q (n - 1) = j),
        Zval Q (x - Q (x - 1)) =
        ∑ _x ∈ (Finset.Icc 3 (2 * M)).filter (fun n => n - Q (n - 1) = j), Zval Q j :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]; rfl
  have hfb : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 2)) =
      ∑ j ∈ Finset.Icc 1 (2 * M), (multB Q (2 * M) j : ℤ) * Zval Q j := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 3 (2 * M)) (t := Finset.Icc 1 (2 * M))
      (g := fun n => n - Q (n - 2)) (f := fun n => Zval Q (n - Q (n - 2)))
      (fun n hn => by
        simp only [Finset.mem_Icc] at hn ⊢
        have h1 := hQle (n - 2) (by omega); have h2 := hQpos (n - 2) (by omega); omega)
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ∑ x ∈ (Finset.Icc 3 (2 * M)).filter (fun n => n - Q (n - 2) = j),
        Zval Q (x - Q (x - 2)) =
        ∑ _x ∈ (Finset.Icc 3 (2 * M)).filter (fun n => n - Q (n - 2) = j), Zval Q j :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]; rfl
  have h4ZM : ∑ j ∈ Finset.Icc 1 (2 * M), (if j ≤ M then (4 : ℤ) else 0) * Zval Q j =
      4 * Zsum Q M := by
    have hs := sum_Icc_split_int (fun j => (if j ≤ M then (4 : ℤ) else 0) * Zval Q j)
      1 M (2 * M) (by omega) (by omega)
    rw [hs]
    have hlo : ∑ j ∈ Finset.Icc 1 M, (if j ≤ M then (4 : ℤ) else 0) * Zval Q j = 4 * Zsum Q M := by
      dsimp only [Zsum]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Icc.mp hj).2]
    have hhi : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (if j ≤ M then (4 : ℤ) else 0) * Zval Q j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hgt : ¬ j ≤ M := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [hgt]
    rw [hlo, hhi, add_zero]
  have hcomb : ∑ j ∈ Finset.Icc 1 (2 * M),
        ((multIn Q (2 * M) j : ℤ) - if j ≤ M then 4 else 0) * Zval Q j =
      (∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 1))) +
      (∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 2))) - 4 * Zsum Q M := by
    rw [hfa, hfb, ← h4ZM, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [multIn]; push_cast; ring
  linarith only [hteles, hsum_3_2M, hsum_n1, hsum_n2, hcomb]

private lemma sum_causalIn_centered_eq_neg4
    (Q : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hQpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (hQle : ∀ k, 1 ≤ k → Q k ≤ k) :
    ∑ j ∈ Finset.Icc 1 (2 * M), ((multIn Q (2 * M) j : ℤ) - if j ≤ M then 4 else 0) = -4 := by
  have hA : ∑ j ∈ Finset.Icc 1 (2 * M), multA Q (2 * M) j = 2 * M - 2 := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 3 (2 * M)) (t := Finset.Icc 1 (2 * M))
      (g := fun n => n - Q (n - 1)) (f := fun _ => (1 : ℕ))
      (fun n hn => by
        simp only [Finset.mem_Icc] at hn ⊢
        have := hQle (n - 1) (by omega); have := hQpos (n - 1) (by omega); omega)
    simpa [multA, Nat.card_Icc] using h1
  have hB : ∑ j ∈ Finset.Icc 1 (2 * M), multB Q (2 * M) j = 2 * M - 2 := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 3 (2 * M)) (t := Finset.Icc 1 (2 * M))
      (g := fun n => n - Q (n - 2)) (f := fun _ => (1 : ℕ))
      (fun n hn => by
        simp only [Finset.mem_Icc] at hn ⊢
        have := hQle (n - 2) (by omega); have := hQpos (n - 2) (by omega); omega)
    simpa [multB, Nat.card_Icc] using h1
  have h4 : ∑ j ∈ Finset.Icc 1 (2 * M), (if j ≤ M then (4 : ℤ) else 0) = 4 * (M : ℤ) := by
    rw [sum_Icc_split_int (fun j => if j ≤ M then (4 : ℤ) else 0) 1 M (2 * M) (by omega) (by omega)]
    have hlo : ∑ j ∈ Finset.Icc 1 M, (if j ≤ M then (4 : ℤ) else 0) = 4 * (M : ℤ) := by
      have : ∑ j ∈ Finset.Icc 1 M, (if j ≤ M then (4 : ℤ) else 0) = ∑ _j ∈ Finset.Icc 1 M, (4 : ℤ) :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Icc.mp hj).2]
      rw [this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; omega
    have hhi : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (if j ≤ M then (4 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by have := (Finset.mem_Icc.mp hj).1; simp [show ¬ j ≤ M by omega]
    rw [hlo, hhi, add_zero]
  rw [Finset.sum_sub_distrib, h4]
  have hIn : ∑ j ∈ Finset.Icc 1 (2 * M), (multIn Q (2 * M) j : ℤ) = 4 * (M : ℤ) - 4 := by
    have hnat : ∑ j ∈ Finset.Icc 1 (2 * M), multIn Q (2 * M) j = 4 * M - 4 := by
      dsimp only [multIn]; rw [Finset.sum_add_distrib, hA, hB]; omega
    have hZ : (∑ j ∈ Finset.Icc 1 (2 * M), (multIn Q (2 * M) j : ℤ)) =
        ((∑ j ∈ Finset.Icc 1 (2 * M), multIn Q (2 * M) j : ℕ) : ℤ) := by push_cast; rfl
    rw [hZ, hnat]; omega
  linarith only [hIn]

private lemma cast_sub_ite4 (a : ℕ) (p : Prop) [Decidable p] :
    ((((a : ℤ) - if p then (4 : ℤ) else 0) : ℤ) : ℝ) = (a : ℝ) - if p then (4 : ℝ) else 0 := by
  split_ifs <;> push_cast <;> ring

/-- **Satz 4C-2A.1b (Exakte zentrierte Cauchy-Schwarz-Dyaden-Ungleichung & `V_R`-Fehlwerte-Zerlegung).** -/
theorem thm_4C2A_centered_cs_step_and_VR_decomp
    (Q : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    (∀ μ : ℝ,
      let N : ℕ := 2 * M
      let sigIn : ℝ := Real.sqrt ((causalInVar Q M : ℝ) / (N : ℝ))
      let stdMu : ℝ := Real.sqrt ((∑ j ∈ Finset.Icc 1 N, ((Zval Q j : ℝ) - μ) ^ 2) / (N : ℝ))
      let rmsZ : ℝ := Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ))
      (Zsum Q N : ℝ) / (N : ℝ) - (Zsum Q M : ℝ) / (M : ℝ) ≥
        3 / 4 - (1 / 2) * sigIn * stdMu -
          (Real.sqrt 10 / 8) * (rmsZ / Real.sqrt (M : ℝ)) - |μ| / (M : ℝ) - 3 / (8 * (M : ℝ))) ∧
    (let f0 := ((Finset.Icc 1 M).filter (fun j => multR Q (2 * M) j = 0)).card
     let f1 := ((Finset.Icc 1 M).filter (fun j => multR Q (2 * M) j = 1)).card
     dualVarR Q M =
       4 * (f0 : ℤ) + (f1 : ℤ) +
       ∑ j ∈ (Finset.Icc 1 M).filter (fun j => 3 ≤ multR Q (2 * M) j), ((multR Q (2 * M) j : ℤ) - 2) ^ 2 +
       ∑ j ∈ Finset.Icc (M + 1) (2 * M), (multR Q (2 * M) j : ℤ) ^ 2 ∧
     2 * f0 + f1 =
       (∑ j ∈ Finset.Icc 1 M, (multR Q (2 * M) j - 2)) +
       (∑ j ∈ Finset.Icc (M + 1) (2 * M), multR Q (2 * M) j)) := by
  have hQle : ∀ k, 1 ≤ k → Q k ≤ k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    have := (hQleg k (by omega)).2.1; omega
  have hQpos : ∀ k, 1 ≤ k → 1 ≤ Q k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    exact (hQleg k (by omega)).1
  constructor
  · intro μ
    dsimp only
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hNpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    have hNcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    have hidZ := thm_4C2A_exact_causal_indegree_identity Q M hM hQ1 hQ2 hQleg
    have hidR : 4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ) =
        6 * (M : ℝ) - 3 + 2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ) +
        2 * ∑ j ∈ Finset.Icc 1 (2 * M),
          (((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * (Zval Q j : ℝ)) := by
      have hite : ∀ j : ℕ, ((if j ≤ M then (4 : ℤ) else 0 : ℤ) : ℝ) = if j ≤ M then 4 else 0 :=
        fun j => by split_ifs <;> norm_num
      have hcast := congrArg (Int.cast (R := ℝ)) hidZ
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_sum, hite] at hcast
      exact hcast
    have hsum_dZ := sum_causalIn_centered_eq_neg4 Q M hM hQpos hQle
    have hsum_dR : ∑ j ∈ Finset.Icc 1 (2 * M),
        ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) = -4 := by
      have hcast := congrArg (Int.cast (R := ℝ)) hsum_dZ
      simp only [Int.cast_sum, Int.cast_neg, Int.cast_ofNat, cast_sub_ite4] at hcast
      exact hcast
    have hcenter : ∑ j ∈ Finset.Icc 1 (2 * M),
        ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * (Zval Q j : ℝ) =
        (∑ j ∈ Finset.Icc 1 (2 * M),
          ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * ((Zval Q j : ℝ) - μ)) - 4 * μ := by
      have hpt : ∀ j ∈ Finset.Icc 1 (2 * M),
          ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * (Zval Q j : ℝ) =
          ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * ((Zval Q j : ℝ) - μ) +
          ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * μ := fun j _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_dR]; ring
    set I_c : ℝ := ∑ j ∈ Finset.Icc 1 (2 * M),
      ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * ((Zval Q j : ℝ) - μ)
    set S_mu : ℝ := ∑ j ∈ Finset.Icc 1 (2 * M), ((Zval Q j : ℝ) - μ) ^ 2
    have hVin_eq : (causalInVar Q M : ℝ) =
        ∑ j ∈ Finset.Icc 1 (2 * M), ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) ^ 2 := by
      dsimp only [causalInVar]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hVin_nn : 0 ≤ (causalInVar Q M : ℝ) := by
      rw [hVin_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSmu_nn : 0 ≤ S_mu := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCS_sq : I_c ^ 2 ≤ (causalInVar Q M : ℝ) * S_mu := by
      rw [hVin_eq]; exact cauchy_schwarz_finset _ _ _
    have hCS_abs : |I_c| ≤ Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu := by
      have hrnn : 0 ≤ Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu := by positivity
      have hsq : I_c ^ 2 ≤ (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hVin_nn, Real.sq_sqrt hSmu_nn]; exact hCS_sq
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg hrnn] at habs
    have hIc_ge : -(Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) ≤ I_c := (abs_le.mp hCS_abs).1
    have hE2_nn : 0 ≤ (E2sq Q (2 * M) : ℝ) := by exact_mod_cast E2sq_nonneg Q (2 * M)
    have hbdry_sq : (2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ)) ^ 2 ≤
        5 * (E2sq Q (2 * M) : ℝ) := by
      have hpair : (2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ)) ^ 2 ≤
          5 * ((Zval Q (2 * M) : ℝ) ^ 2 + (Zval Q (2 * M - 1) : ℝ) ^ 2) := by
        nlinarith [sq_nonneg ((Zval Q (2 * M) : ℝ) - 2 * (Zval Q (2 * M - 1) : ℝ))]
      have hsub : {2 * M, 2 * M - 1} ⊆ Finset.Icc 1 (2 * M) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢; omega
      have hne : 2 * M ≠ 2 * M - 1 := by omega
      have h2sum : (Zval Q (2 * M) : ℝ) ^ 2 + (Zval Q (2 * M - 1) : ℝ) ^ 2 ≤ (E2sq Q (2 * M) : ℝ) := by
        have hE : (E2sq Q (2 * M) : ℝ) = ∑ k ∈ Finset.Icc 1 (2 * M), (Zval Q k : ℝ) ^ 2 := by
          dsimp only [E2sq]; push_cast; rfl
        rw [hE]
        calc (Zval Q (2 * M) : ℝ) ^ 2 + (Zval Q (2 * M - 1) : ℝ) ^ 2
            = ∑ k ∈ ({2 * M, 2 * M - 1} : Finset ℕ), (Zval Q k : ℝ) ^ 2 := by
              rw [Finset.sum_pair hne]
          _ ≤ ∑ k ∈ Finset.Icc 1 (2 * M), (Zval Q k : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      linarith only [hpair, h2sum]
    have hbdry_ge : -(Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ)) ≤
        2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ) := by
      have hrnn : 0 ≤ Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) := by positivity
      have hsq : (2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ)) ^ 2 ≤
          (Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE2_nn]; exact hbdry_sq
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg hrnn] at habs
      exact (abs_le.mp habs).1
    have hmu_ge : -|μ| ≤ -μ := by linarith only [le_abs_self μ]
    have hcomb_8M : 4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ) ≥
        6 * (M : ℝ) - 3 - Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) -
          2 * (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) - 8 * |μ| := by
      rw [hidR, hcenter]
      linarith only [hIc_ge, hbdry_ge, hmu_ge]
    have hterm1 : 2 * (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) / (8 * (M : ℝ)) =
        (1 / 2) * Real.sqrt ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) *
          Real.sqrt (S_mu / ((2 * M : ℕ) : ℝ)) := by
      rw [Real.sqrt_div hVin_nn, Real.sqrt_div hSmu_nn]
      have hsN : Real.sqrt ((2 * M : ℕ) : ℝ) ^ 2 = ((2 * M : ℕ) : ℝ) := Real.sq_sqrt hNpos.le
      have hsN_ne : Real.sqrt ((2 * M : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
      calc 2 * (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) / (8 * (M : ℝ))
          = (1 / 2) * (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) / ((2 * M : ℕ) : ℝ) := by
            rw [hNcast]; field_simp [hMpos.ne']; ring
        _ = (1 / 2) * (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) /
              (Real.sqrt ((2 * M : ℕ) : ℝ) ^ 2) := by rw [hsN]
        _ = (1 / 2) * (Real.sqrt (causalInVar Q M : ℝ) / Real.sqrt ((2 * M : ℕ) : ℝ)) *
              (Real.sqrt S_mu / Real.sqrt ((2 * M : ℕ) : ℝ)) := by field_simp [hsN_ne]
    have hterm2 : Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) / (8 * (M : ℝ)) =
        (Real.sqrt 10 / 8) *
          (Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / Real.sqrt (M : ℝ)) := by
      rw [Real.sqrt_div hE2_nn, hNcast, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
      have hsM_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hs10 : Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 := by
        rw [show (10 : ℝ) = 5 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
      rw [hs10]
      calc Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) / (8 * (M : ℝ))
          = Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) / (8 * Real.sqrt (M : ℝ) ^ 2) := by rw [hsM]
        _ = Real.sqrt 5 * Real.sqrt 2 / 8 *
              (Real.sqrt (E2sq Q (2 * M) : ℝ) / (Real.sqrt 2 * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ)) := by
            field_simp [hsM_ne, hs2_ne]
    have hlhs : (4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ)) / (8 * (M : ℝ)) =
        (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ) - (Zsum Q M : ℝ) / (M : ℝ) := by
      rw [hNcast]; field_simp [hMpos.ne']; ring
    have hdiv := div_le_div_of_nonneg_right hcomb_8M (by positivity : (0 : ℝ) ≤ 8 * (M : ℝ))
    rw [hlhs] at hdiv
    have hrhs_rew : (6 * (M : ℝ) - 3 - Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) -
        2 * (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) - 8 * |μ|) / (8 * (M : ℝ)) =
        3 / 4 - 2 * (Real.sqrt (causalInVar Q M : ℝ) * Real.sqrt S_mu) / (8 * (M : ℝ)) -
        Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) / (8 * (M : ℝ)) -
        |μ| / (M : ℝ) - 3 / (8 * (M : ℝ)) := by
      field_simp [hMpos.ne']; ring
    rw [hrhs_rew, hterm1, hterm2] at hdiv
    exact hdiv
  · dsimp only
    let c := multR Q (2 * M)
    have hsplit : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hVR_split : dualVarR Q M =
        (∑ j ∈ Finset.Icc 1 M, ((c j : ℤ) - 2) ^ 2) +
        (∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) ^ 2) := by
      dsimp only [dualVarR]; rw [hsplit, Finset.sum_union hdisj]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Icc.mp hj).2, c]
      · exact Finset.sum_congr rfl fun j hj => by
          have := (Finset.mem_Icc.mp hj).1; simp [show ¬ j ≤ M by omega, c]
    have hpart_lo : ∑ j ∈ Finset.Icc 1 M, ((c j : ℤ) - 2) ^ 2 =
        4 * (((Finset.Icc 1 M).filter (fun j => c j = 0)).card : ℤ) +
        (((Finset.Icc 1 M).filter (fun j => c j = 1)).card : ℤ) +
        ∑ j ∈ (Finset.Icc 1 M).filter (fun j => 3 ≤ c j), ((c j : ℤ) - 2) ^ 2 := by
      have hpt : ∀ j ∈ Finset.Icc 1 M, ((c j : ℤ) - 2) ^ 2 =
          (if c j = 0 then 4 else 0) + (if c j = 1 then 1 else 0) +
          (if 3 ≤ c j then ((c j : ℤ) - 2) ^ 2 else 0) := by
        intro j _
        rcases lt_or_ge (c j) 3 with hlt | hge
        · interval_cases (c j) <;> norm_num
        · have h0 : c j ≠ 0 := by omega
          have h1 : c j ≠ 1 := by omega
          simp [h0, h1, hge]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have s0 : ∑ j ∈ Finset.Icc 1 M, (if c j = 0 then (4 : ℤ) else 0) =
          4 * (((Finset.Icc 1 M).filter (fun j => c j = 0)).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      have s1 : ∑ j ∈ Finset.Icc 1 M, (if c j = 1 then (1 : ℤ) else 0) =
          (((Finset.Icc 1 M).filter (fun j => c j = 1)).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      have s3 : ∑ j ∈ Finset.Icc 1 M, (if 3 ≤ c j then ((c j : ℤ) - 2) ^ 2 else 0) =
          ∑ j ∈ (Finset.Icc 1 M).filter (fun j => 3 ≤ c j), ((c j : ℤ) - 2) ^ 2 := by
        rw [← Finset.sum_filter]
      rw [s0, s1, s3]
    have htot_c : ∑ j ∈ Finset.Icc 1 (2 * M), c j = 2 * M := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 (2 * M)) (t := Finset.Icc 1 (2 * M))
        (g := Rshift Q) (f := fun _ => (1 : ℕ))
        (fun k hk => by
          simp only [Finset.mem_Icc] at hk ⊢
          have := hQle k hk.1; have := hQpos k hk.1; dsimp only [Rshift]; omega)
      simpa [c, multR, Nat.card_Icc] using h1
    have hmass : 2 * ((Finset.Icc 1 M).filter (fun j => c j = 0)).card +
        ((Finset.Icc 1 M).filter (fun j => c j = 1)).card =
        (∑ j ∈ Finset.Icc 1 M, (c j - 2)) + ∑ j ∈ Finset.Icc (M + 1) (2 * M), c j := by
      have hsum_split : (∑ j ∈ Finset.Icc 1 M, c j) + (∑ j ∈ Finset.Icc (M + 1) (2 * M), c j) = 2 * M := by
        rw [← Finset.sum_union hdisj, ← hsplit]; exact htot_c
      have hpt : ∀ j ∈ Finset.Icc 1 M,
          (if c j = 0 then (2 : ℤ) else 0) + (if c j = 1 then 1 else 0) - ((c j - 2 : ℕ) : ℤ) =
          2 - (c j : ℤ) := by
        intro j _
        rcases lt_or_ge (c j) 3 with hlt | hge
        · interval_cases (c j) <;> norm_num
        · have h0 : c j ≠ 0 := by omega
          have h1 : c j ≠ 1 := by omega
          simp only [h0, h1, ↓reduceIte]
          omega
      have hsumZ := Finset.sum_congr rfl hpt
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsumZ
      have s0 : ∑ j ∈ Finset.Icc 1 M, (if c j = 0 then (2 : ℤ) else 0) =
          2 * (((Finset.Icc 1 M).filter (fun j => c j = 0)).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      have s1 : ∑ j ∈ Finset.Icc 1 M, (if c j = 1 then (1 : ℤ) else 0) =
          (((Finset.Icc 1 M).filter (fun j => c j = 1)).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      have s2 : ∑ _j ∈ Finset.Icc 1 M, (2 : ℤ) = 2 * (M : ℤ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; omega
      rw [s0, s1, s2] at hsumZ
      have hcast_split : (∑ j ∈ Finset.Icc 1 M, (c j : ℤ)) +
          (∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ)) = 2 * (M : ℤ) := by
        exact_mod_cast hsum_split
      have hcast_hi : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) =
          ((∑ j ∈ Finset.Icc (M + 1) (2 * M), c j : ℕ) : ℤ) := by push_cast; rfl
      have hcast_sub : ∑ j ∈ Finset.Icc 1 M, ((c j - 2 : ℕ) : ℤ) =
          ((∑ j ∈ Finset.Icc 1 M, (c j - 2) : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast_hi] at hcast_split
      rw [hcast_sub] at hsumZ
      omega
    exact ⟨by rw [hVR_split, hpart_lo], hmass⟩

private lemma log_le_four_fourth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hpos : 0 < x := by linarith
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hpow : Real.sqrt (Real.sqrt x) ^ 4 = x := by
    calc Real.sqrt (Real.sqrt x) ^ 4
        = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hs1.le]
      _ = x := Real.sq_sqrt hpos.le
  have hlog : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]; norm_num
  have hle := Real.log_le_sub_one_of_pos hs2
  linarith only [hlog, hle]

private lemma abs_Zbar_le_RMS (Q : ℕ → ℕ) (N : ℕ) (hN : 1 ≤ N) :
    |(Zsum Q N : ℝ) / (N : ℝ)| ≤ Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hE2nn : 0 ≤ (E2sq Q N : ℝ) := by exact_mod_cast E2sq_nonneg Q N
  have hCS : (Zsum Q N : ℝ) ^ 2 ≤ (N : ℝ) * (E2sq Q N : ℝ) := by
    have h1 := cauchy_schwarz_finset (Finset.Icc 1 N) (fun _ => (1 : ℝ)) (fun k => (Zval Q k : ℝ))
    have hcard : ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) ^ 2 = (N : ℝ) := by
      simp only [one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast (show N + 1 - 1 = N by omega)
    have hZ : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) * (Zval Q k : ℝ) = (Zsum Q N : ℝ) := by
      dsimp only [Zsum]; push_cast; simp
    have hE : ∑ k ∈ Finset.Icc 1 N, (Zval Q k : ℝ) ^ 2 = (E2sq Q N : ℝ) := by
      dsimp only [E2sq]; push_cast; rfl
    rw [hcard, hZ, hE] at h1; exact h1
  have hdiv_sq : ((Zsum Q N : ℝ) / (N : ℝ)) ^ 2 ≤ (E2sq Q N : ℝ) / (N : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
    have : (Zsum Q N : ℝ) ^ 2 * (N : ℝ) ≤ (N : ℝ) * (E2sq Q N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hCS hNpos.le
    linarith only [this]
  have hrnn : 0 ≤ Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ)) := Real.sqrt_nonneg _
  have hsq : ((Zsum Q N : ℝ) / (N : ℝ)) ^ 2 ≤ (Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ))) ^ 2 := by
    rwa [Real.sq_sqrt (div_nonneg hE2nn hNpos.le)]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hrnn] at habs

/-- **Satz 4C-2A.1c (100 % Unbedingte reine 2-Wege-`L²`-Heisenberg-Dichotomie — OHNE `L^∞`, OHNE `N_R ≤ 2`!).** -/
theorem thm_4C2A_unconditional_L2_heisenberg_dichotomy
    (Q : ℕ → ℕ) (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (α ε : ℝ) (hα0 : 0 ≤ α) (hα : α < 3 / 4) (hε : 0 < ε) :
    (∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
      α * (Real.log (N : ℝ) / Real.log 2) < Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ))) ∨
    (∀ M0 : ℕ, ∃ M : ℕ, M0 ≤ M ∧
      3 / 4 - α - ε <
        (1 / 2) * Real.sqrt ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) *
          Real.sqrt ((∑ j ∈ Finset.Icc 1 (2 * M),
            ((Zval Q j : ℝ) - (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) ^ 2) / ((2 * M : ℕ) : ℝ))) := by
  by_contra hboth
  let _ := hα
  push_neg at hboth
  obtain ⟨⟨K0, hK0⟩, ⟨K1, hK1⟩⟩ := hboth
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cbd : ℝ := (Real.sqrt 10 / 8 + 1) * (α * 4 / Real.log 2) + 1
  have hCbd_pos : 0 < Cbd := by dsimp only [Cbd]; positivity
  obtain ⟨Mraw, hMraw⟩ := exists_nat_gt ((4 * Cbd / ε) ^ 4)
  set M0 : ℕ := max 2 (max K0 (max K1 Mraw))
  have hM0_ge2 : 2 ≤ M0 := le_max_left _ _
  have hstep : ∀ M : ℕ, M0 ≤ M →
      (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ) - (Zsum Q M : ℝ) / (M : ℝ) ≥ α + ε / 2 := by
    intro M hM
    have hM2 : 2 ≤ M := le_trans hM0_ge2 hM
    have hMK0 : K0 ≤ 2 * M := by
      have : K0 ≤ M0 := le_trans (le_max_left _ _) (le_max_right _ _); omega
    have hMK1 : K1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM
    have hMMraw : Mraw ≤ M := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hcs := (thm_4C2A_centered_cs_step_and_VR_decomp Q M hM2 hQ1 hQ2 hQleg).1
      ((Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ))
    have hprod := hK1 M hMK1
    have hrms := hK0 (2 * M) hMK0
    have hzbar := abs_Zbar_le_RMS Q (2 * M) (by omega)
    have hlog2M : Real.log ((2 * M : ℕ) : ℝ) ≤ 4 * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) :=
      log_le_four_fourth_root (by exact_mod_cast (show 1 ≤ 2 * M by omega))
    have hsqrt2M_4 : Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) ≤ 2 * Real.sqrt (Real.sqrt (M : ℝ)) := by
      have h1 : Real.sqrt ((2 * M : ℕ) : ℝ) ≤ 4 * Real.sqrt (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
        have hs2 : Real.sqrt 2 ≤ 4 := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith [Real.sqrt_nonneg 2]
        nlinarith [Real.sqrt_nonneg (M : ℝ)]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hM4_pos : 0 < Real.sqrt (Real.sqrt (M : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hMpos)
    have hM4_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (M : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have h2 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
    have hM4_gt : 4 * Cbd / ε < Real.sqrt (Real.sqrt (M : ℝ)) := by
      have h1 : (4 * Cbd / ε) ^ 4 < (M : ℝ) := by
        have : (Mraw : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMMraw
        linarith only [hMraw, this]
      have hpow : Real.sqrt (Real.sqrt (M : ℝ)) ^ 4 = (M : ℝ) := by
        calc Real.sqrt (Real.sqrt (M : ℝ)) ^ 4
            = (Real.sqrt (Real.sqrt (M : ℝ)) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (M : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = (M : ℝ) := Real.sq_sqrt hMpos.le
      by_contra hle; push_neg at hle
      have h2 : Real.sqrt (Real.sqrt (M : ℝ)) ^ 4 ≤ (4 * Cbd / ε) ^ 4 :=
        pow_le_pow_left₀ hM4_pos.le hle 4
      linarith only [h1, h2, hpow]
    have hrms_div : Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / Real.sqrt (M : ℝ) ≤
        (α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ)) := by
      have hnum : Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) ≤
          (α * 8 / Real.log 2) * Real.sqrt (Real.sqrt (M : ℝ)) := by
        have h1 : α * (Real.log ((2 * M : ℕ) : ℝ) / Real.log 2) ≤
            α * (8 * Real.sqrt (Real.sqrt (M : ℝ)) / Real.log 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hα0
          exact div_le_div_of_nonneg_right (by linarith only [hlog2M, hsqrt2M_4]) hlog2_pos.le
        have h2 : α * (8 * Real.sqrt (Real.sqrt (M : ℝ)) / Real.log 2) =
            (α * 8 / Real.log 2) * Real.sqrt (Real.sqrt (M : ℝ)) := by ring
        linarith only [hrms, h1, h2]
      have hdiv := div_le_div_of_nonneg_right hnum (Real.sqrt_pos.mpr hMpos).le
      have hsq : Real.sqrt (Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) =
          1 / Real.sqrt (Real.sqrt (M : ℝ)) := by
        have hs := Real.sq_sqrt (Real.sqrt_nonneg (M : ℝ))
        field_simp [hM4_pos.ne', (Real.sqrt_pos.mpr hMpos).ne']; linarith only [hs]
      calc Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / Real.sqrt (M : ℝ)
          ≤ (α * 8 / Real.log 2) * Real.sqrt (Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) := hdiv
        _ = (α * 8 / Real.log 2) * (Real.sqrt (Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ)) := by ring
        _ = (α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ)) := by rw [hsq]; ring
    have hzbar_div : |(Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)| / (M : ℝ) ≤
        (α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ)) := by
      have hsM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ M by omega))
      have hM_ge_sM : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
        have hsq := Real.sq_sqrt hMpos.le; nlinarith only [hsq, hsM_ge1]
      have h1 : |(Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)| / (M : ℝ) ≤
          Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / Real.sqrt (M : ℝ) := by
        calc |(Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)| / (M : ℝ)
            ≤ Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / (M : ℝ) :=
              div_le_div_of_nonneg_right hzbar hMpos.le
          _ ≤ Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / Real.sqrt (M : ℝ) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hMpos) hM_ge_sM
      exact le_trans h1 hrms_div
    have h3_div : 3 / (8 * (M : ℝ)) ≤ 1 / Real.sqrt (Real.sqrt (M : ℝ)) := by
      have hM_ge_M4 : Real.sqrt (Real.sqrt (M : ℝ)) ≤ (M : ℝ) := by
        have h1 := Real.sq_sqrt hMpos.le
        have h2 := Real.sq_sqrt (Real.sqrt_nonneg (M : ℝ))
        have hle1 : Real.sqrt (Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) := by
          nlinarith only [h2, hM4_ge1]
        have hle2 : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
          nlinarith only [h1, hM4_ge1, hle1]
        linarith only [hle1, hle2]
      calc 3 / (8 * (M : ℝ)) ≤ 1 / (M : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hMpos]; linarith only [hMpos]
        _ ≤ 1 / Real.sqrt (Real.sqrt (M : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) hM4_pos hM_ge_M4
    have hbd_tot : (Real.sqrt 10 / 8) *
          (Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / Real.sqrt (M : ℝ)) +
        |(Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)| / (M : ℝ) +
        3 / (8 * (M : ℝ)) ≤ ε / 2 := by
      have h1 : (Real.sqrt 10 / 8) *
            (Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) / Real.sqrt (M : ℝ)) ≤
          (Real.sqrt 10 / 8) * ((α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hrms_div (by positivity)
      have hsum_bd : (Real.sqrt 10 / 8) * ((α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ))) +
          (α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ)) +
          1 / Real.sqrt (Real.sqrt (M : ℝ)) ≤ 2 * Cbd / Real.sqrt (Real.sqrt (M : ℝ)) := by
        have heq : (Real.sqrt 10 / 8) * ((α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ))) +
            (α * 8 / Real.log 2) / Real.sqrt (Real.sqrt (M : ℝ)) +
            1 / Real.sqrt (Real.sqrt (M : ℝ)) =
            (2 * Cbd - 1) / Real.sqrt (Real.sqrt (M : ℝ)) := by
          dsimp only [Cbd]; ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hM4_pos.le
      have hle_eps : 2 * Cbd / Real.sqrt (Real.sqrt (M : ℝ)) ≤ ε / 2 := by
        rw [div_le_iff₀ hM4_pos]
        have hm := (div_lt_iff₀ hε).mp hM4_gt
        linarith only [hm]
      linarith only [h1, hzbar_div, h3_div, hsum_bd, hle_eps]
    linarith only [hcs, hprod, hbd_tot]
  have htele : ∀ r : ℕ,
      (Zsum Q (2 ^ r * M0) : ℝ) / ((2 ^ r * M0 : ℕ) : ℝ) ≥
        (Zsum Q M0 : ℝ) / (M0 : ℝ) + (r : ℝ) * (α + ε / 2) := by
    intro r
    induction r with
    | zero => simp
    | succ k ih =>
      have hge : M0 ≤ 2 ^ k * M0 := Nat.le_mul_of_pos_left M0 (Nat.one_le_pow k 2 (by decide))
      have hs := hstep (2 ^ k * M0) hge
      have hrew : 2 ^ (k + 1) * M0 = 2 * (2 ^ k * M0) := by rw [pow_succ]; ring
      rw [hrew, Nat.cast_succ]
      linarith only [ih, hs]
  obtain ⟨r, hr⟩ := exists_nat_gt ((α * (Real.log (M0 : ℝ) / Real.log 2) -
      (Zsum Q M0 : ℝ) / (M0 : ℝ)) / (ε / 2) + 1)
  have htr := htele r
  have hK0r := hK0 (2 ^ r * M0) (by
    have h1 : K0 ≤ M0 := le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans h1 (Nat.le_mul_of_pos_left M0 (Nat.one_le_pow r 2 (by decide))))
  have hzr := abs_Zbar_le_RMS Q (2 ^ r * M0) (Nat.mul_pos (Nat.one_le_pow r 2 (by decide)) (by omega))
  have hzr_le : (Zsum Q (2 ^ r * M0) : ℝ) / ((2 ^ r * M0 : ℕ) : ℝ) ≤
      Real.sqrt ((E2sq Q (2 ^ r * M0) : ℝ) / ((2 ^ r * M0 : ℕ) : ℝ)) :=
    le_trans (le_abs_self _) hzr
  have hlog_eq : Real.log ((2 ^ r * M0 : ℕ) : ℝ) / Real.log 2 =
      (r : ℝ) + Real.log (M0 : ℝ) / Real.log 2 := by
    have hM0pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (show 0 < M0 by omega)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (pow_ne_zero r (by norm_num)) hM0pos.ne', Real.log_pow]
    field_simp [hlog2_pos.ne']
  rw [hlog_eq] at hK0r
  have hmul : (r : ℝ) * (ε / 2) >
      α * (Real.log (M0 : ℝ) / Real.log 2) - (Zsum Q M0 : ℝ) / (M0 : ℝ) := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp (by linarith only [hr] :
      (α * (Real.log (M0 : ℝ) / Real.log 2) - (Zsum Q M0 : ℝ) / (M0 : ℝ)) / (ε / 2) < (r : ℝ))
    linarith only [h1]
  linarith only [htr, hzr_le, hK0r, hmul]

/-- **Korollar 4C-2A.1c' (Beschränktes `L²`-RMS erzwingt lineare Kausal-Varianz `V_in(2M)/(2M) ≥ 9/(4 C^2)`):** -/
theorem thm_4C2A_bounded_RMS_forces_linear_causal_variance
    (Q : ℕ → ℕ) (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (C : ℝ) (hC : 0 < C)
    (hRMS : ∀ N, 1 ≤ N → Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ)) ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∀ M0 : ℕ, ∃ M : ℕ, M0 ≤ M ∧
      9 / (4 * C ^ 2) - δ < (causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ) := by
  intro δ hδ M0
  -- Nutze δ' := min δ (1 / (4 C^2)) > 0, sodass keine Fallunterscheidung nach δ ≥ 9/(4C^2) nötig ist!
  set δ' : ℝ := min δ (1 / (4 * C ^ 2))
  have hδ'pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  set ε : ℝ := min (1 / 4) (δ' * C ^ 2 / 6)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  set α : ℝ := min (1 / 8) (ε / 2)
  have hα0 : 0 ≤ α := le_min (by norm_num) (by positivity)
  have hα : α < 3 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hheis := thm_4C2A_unconditional_L2_heisenberg_dichotomy Q hQ1 hQ2 hQleg
    α (ε / 2) hα0 hα (by positivity)
  rcases hheis with hlog | hprod
  · exfalso
    have hαpos : 0 < α := lt_min (by norm_num) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_gt (C / α + 1)
    obtain ⟨N, hNge, hNlt⟩ := hlog (max 1 (2 ^ k))
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hNge
    have hN2k : 2 ^ k ≤ N := le_trans (le_max_right _ _) hNge
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN : (k : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have h1 : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hN2k)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1; linarith only [h1]
    have hCbd := hRMS N hN1
    have hmul : C < α * (k : ℝ) := by
      have h1 := (div_lt_iff₀ hαpos).mp (by linarith only [hk] : C / α < (k : ℝ))
      linarith only [h1]
    have hmul2 : α * (k : ℝ) ≤ α * (Real.log (N : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogN hα0
    linarith only [hNlt, hCbd, hmul, hmul2]
  · obtain ⟨M, hMge, hMlt⟩ := hprod (max 2 M0)
    refine ⟨M, le_trans (le_max_right _ _) hMge, ?_⟩
    have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hMge
    have hNpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    set Zbar : ℝ := (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)
    have hStd_le_RMS : Real.sqrt ((∑ j ∈ Finset.Icc 1 (2 * M), ((Zval Q j : ℝ) - Zbar) ^ 2) /
        ((2 * M : ℕ) : ℝ)) ≤ C := by
      have hsum_le : ∑ j ∈ Finset.Icc 1 (2 * M), ((Zval Q j : ℝ) - Zbar) ^ 2 ≤ (E2sq Q (2 * M) : ℝ) := by
        have hexp : ∑ j ∈ Finset.Icc 1 (2 * M), ((Zval Q j : ℝ) - Zbar) ^ 2 =
            (E2sq Q (2 * M) : ℝ) - 2 * Zbar * (Zsum Q (2 * M) : ℝ) + ((2 * M : ℕ) : ℝ) * Zbar ^ 2 := by
          have hpt : ∀ j ∈ Finset.Icc 1 (2 * M), ((Zval Q j : ℝ) - Zbar) ^ 2 =
              (Zval Q j : ℝ) ^ 2 - 2 * Zbar * (Zval Q j : ℝ) + Zbar ^ 2 := fun _ _ => by ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hE : (E2sq Q (2 * M) : ℝ) = ∑ j ∈ Finset.Icc 1 (2 * M), (Zval Q j : ℝ) ^ 2 := by
            dsimp only [E2sq]; push_cast; rfl
          have hZ : (Zsum Q (2 * M) : ℝ) = ∑ j ∈ Finset.Icc 1 (2 * M), (Zval Q j : ℝ) := by
            dsimp only [Zsum]; push_cast; rfl
          have hc : ((2 * M + 1 - 1 : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) := by rw [Nat.add_sub_cancel]
          rw [← hE, ← hZ, hc]
        have hZeq : (Zsum Q (2 * M) : ℝ) = ((2 * M : ℕ) : ℝ) * Zbar := by
          dsimp only [Zbar]; field_simp [hNpos.ne']
        rw [hexp, hZeq]; nlinarith only [sq_nonneg Zbar, hNpos]
      have h1 : Real.sqrt ((∑ j ∈ Finset.Icc 1 (2 * M), ((Zval Q j : ℝ) - Zbar) ^ 2) / ((2 * M : ℕ) : ℝ)) ≤
          Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum_le hNpos.le)
      exact le_trans h1 (hRMS (2 * M) (by omega))
    have hα_le : α ≤ ε / 2 := min_le_right _ _
    have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
    have hε_le2 : ε ≤ δ' * C ^ 2 / 6 := min_le_right _ _
    have hsig_gt : (3 / 4 - ε) < (1 / 2) * Real.sqrt ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) * C := by
      have hmul := mul_le_mul_of_nonneg_left hStd_le_RMS (by positivity :
        0 ≤ (1 / 2) * Real.sqrt ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)))
      linarith only [hMlt, hmul, hα_le]
    have hVin_nn : 0 ≤ (causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ) := by
      refine div_nonneg ?_ hNpos.le
      have hnn : (0 : ℤ) ≤ causalInVar Q M := by
        dsimp only [causalInVar]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact_mod_cast hnn
    have hsq_gt : (3 / 4 - ε) ^ 2 < (1 / 4) * ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) * C ^ 2 := by
      have h1 : (3 / 4 - ε) ^ 2 < ((1 / 2) * Real.sqrt ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) * C) ^ 2 :=
        pow_lt_pow_left₀ hsig_gt (by linarith only [hε_le1]) (by norm_num)
      have h2 : ((1 / 2) * Real.sqrt ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) * C) ^ 2 =
          (1 / 4) * ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) * C ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hVin_nn]; ring
      linarith only [h1, h2]
    have hC2pos : 0 < C ^ 2 := pow_pos hC 2
    have hdiv_gt : 4 * (3 / 4 - ε) ^ 2 / C ^ 2 < (causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hC2pos]; linarith only [hsq_gt]
    have hcmp : 9 / (4 * C ^ 2) - δ' ≤ 4 * (3 / 4 - ε) ^ 2 / C ^ 2 := by
      rw [sub_le_iff_le_add]
      have hnum : 9 / 4 - δ' * C ^ 2 ≤ 4 * (3 / 4 - ε) ^ 2 := by
        have : 4 * (3 / 4 - ε) ^ 2 = 9 / 4 - 6 * ε + 4 * ε ^ 2 := by ring
        nlinarith only [this, hε_le2, sq_nonneg ε]
      have hdiv := div_le_div_of_nonneg_right hnum hC2pos.le
      have hrew : (9 / 4 - δ' * C ^ 2) / C ^ 2 = 9 / (4 * C ^ 2) - δ' := by field_simp [hC2pos.ne']
      linarith only [hdiv, hrew]
    linarith only [hdiv_gt, hcmp, hδ'_le]

private lemma card_sub_one_cube_le_three_sum_sq (T : Finset ℕ) :
    (T.card - 1) ^ 3 ≤ 3 * ∑ t ∈ T, t ^ 2 := by
  have hsum_ge : ∑ i ∈ Finset.range T.card, i ^ 2 ≤ ∑ t ∈ T, t ^ 2 := by
    induction hn : T.card generalizing T with
    | zero => simp
    | succ m ih =>
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let x := T.max' hne
      have hxT : x ∈ T := Finset.max'_mem T hne
      have hcard_er : (T.erase x).card = m := by rw [Finset.card_erase_of_mem hxT, hn]; omega
      have hih := ih (T.erase x) hcard_er
      have hsub : T ⊆ Finset.range (x + 1) := by
        intro y hy; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T y hy))
      have hm_le_x : m ≤ x := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hn] at hle; omega
      have hx2 : m ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hm_le_x 2
      have hsum_er : ∑ t ∈ T, t ^ 2 = x ^ 2 + ∑ t ∈ T.erase x, t ^ 2 :=
        (Finset.add_sum_erase T (fun t => t ^ 2) hxT).symm
      rw [Finset.sum_range_succ, hsum_er]; omega
  have hpoly : ∀ m : ℕ, (m - 1) ^ 3 ≤ 3 * ∑ i ∈ Finset.range m, i ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases k with _ | j
      · simp
      · have hstep : ((j + 1) ^ 3 : ℕ) ≤ j ^ 3 + 3 * (j + 1) ^ 2 := by
          have : (j + 1) ^ 3 = j ^ 3 + 3 * j ^ 2 + 3 * j + 1 := by ring
          have : 3 * (j + 1) ^ 2 = 3 * j ^ 2 + 6 * j + 3 := by ring
          omega
        simp only [Nat.add_sub_cancel] at ih ⊢
        omega
  exact le_trans (hpoly T.card) (Nat.mul_le_mul_left 3 hsum_ge)

private lemma cubic_overflow_le_three_E2sq
    (Q : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M) :
    ((((Finset.Icc 3 (2 * M)).filter (fun n => M < n - Q (n - 1))).card - 1 : ℕ) : ℤ) ^ 3 ≤
      3 * E2sq Q (2 * M) ∧
    ((((Finset.Icc 3 (2 * M)).filter (fun n => M < n - Q (n - 2))).card - 1 : ℕ) : ℤ) ^ 3 ≤
      3 * E2sq Q (2 * M) := by
  constructor
  · set Sa := (Finset.Icc 3 (2 * M)).filter (fun n => M < n - Q (n - 1))
    set Ta := Sa.image (fun n => 2 * M - (n - 1))
    have hinj : Set.InjOn (fun n => 2 * M - (n - 1)) (Sa : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Sa, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy; omega
    have hcard : Ta.card = Sa.card := Finset.card_image_of_injOn hinj
    have hcub := card_sub_one_cube_le_three_sum_sq Ta
    rw [hcard] at hcub
    have hsum_le : ((∑ t ∈ Ta, t ^ 2 : ℕ) : ℤ) ≤ E2sq Q (2 * M) := by
      rw [Finset.sum_image hinj]
      have hle_pt : ∀ n ∈ Sa, (((2 * M - (n - 1)) ^ 2 : ℕ) : ℤ) ≤ (Zval Q (n - 1)) ^ 2 := by
        intro n hn
        simp only [Sa, Finset.mem_filter, Finset.mem_Icc] at hn
        have hneg : ((2 * M - (n - 1) : ℕ) : ℤ) ≤ -Zval Q (n - 1) := by
          dsimp only [Zval]; omega
        have hnn : (0 : ℤ) ≤ ((2 * M - (n - 1) : ℕ) : ℤ) := Nat.cast_nonneg _
        push_cast; nlinarith only [hneg, hnn]
      have h1 : ((∑ n ∈ Sa, (2 * M - (n - 1)) ^ 2 : ℕ) : ℤ) ≤
          ∑ n ∈ Sa, (Zval Q (n - 1)) ^ 2 := by
        push_cast; exact Finset.sum_le_sum hle_pt
      have h2 : ∑ n ∈ Sa, (Zval Q (n - 1)) ^ 2 ≤ E2sq Q (2 * M) := by
        dsimp only [E2sq]
        have hinj2 : Set.InjOn (fun n => n - 1) (Sa : Set ℕ) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Sa, Finset.mem_filter, Finset.mem_Icc] at hx hy
          dsimp only at hxy; omega
        have himg : Sa.image (fun n => n - 1) ⊆ Finset.Icc 1 (2 * M) := by
          intro k hk; simp only [Finset.mem_image, Sa, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          rcases hk with ⟨n, hn, rfl⟩; omega
        calc ∑ n ∈ Sa, (Zval Q (n - 1)) ^ 2
            = ∑ k ∈ Sa.image (fun n => n - 1), (Zval Q k) ^ 2 :=
              (Finset.sum_image (f := fun k => (Zval Q k) ^ 2) hinj2).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 (2 * M), (Zval Q k) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
      exact le_trans h1 h2
    have hcubZ : (((Sa.card - 1 : ℕ) : ℤ) ^ 3) ≤ 3 * ((∑ t ∈ Ta, t ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hcub
    linarith only [hcubZ, hsum_le]
  · set Sb := (Finset.Icc 3 (2 * M)).filter (fun n => M < n - Q (n - 2))
    set Tb := Sb.image (fun n => 2 * M - n)
    have hinj : Set.InjOn (fun n => 2 * M - n) (Sb : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Sb, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy; omega
    have hcard : Tb.card = Sb.card := Finset.card_image_of_injOn hinj
    have hcub := card_sub_one_cube_le_three_sum_sq Tb
    rw [hcard] at hcub
    have hsum_le : ((∑ t ∈ Tb, t ^ 2 : ℕ) : ℤ) ≤ E2sq Q (2 * M) := by
      rw [Finset.sum_image hinj]
      have hle_pt : ∀ n ∈ Sb, (((2 * M - n) ^ 2 : ℕ) : ℤ) ≤ (Zval Q (n - 2)) ^ 2 := by
        intro n hn
        simp only [Sb, Finset.mem_filter, Finset.mem_Icc] at hn
        have hneg : ((2 * M - n : ℕ) : ℤ) ≤ -Zval Q (n - 2) := by
          dsimp only [Zval]; omega
        have hnn : (0 : ℤ) ≤ ((2 * M - n : ℕ) : ℤ) := Nat.cast_nonneg _
        push_cast; nlinarith only [hneg, hnn]
      have h1 : ((∑ n ∈ Sb, (2 * M - n) ^ 2 : ℕ) : ℤ) ≤
          ∑ n ∈ Sb, (Zval Q (n - 2)) ^ 2 := by
        push_cast; exact Finset.sum_le_sum hle_pt
      have h2 : ∑ n ∈ Sb, (Zval Q (n - 2)) ^ 2 ≤ E2sq Q (2 * M) := by
        dsimp only [E2sq]
        have hinj2 : Set.InjOn (fun n => n - 2) (Sb : Set ℕ) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Sb, Finset.mem_filter, Finset.mem_Icc] at hx hy
          dsimp only at hxy; omega
        have himg : Sb.image (fun n => n - 2) ⊆ Finset.Icc 1 (2 * M) := by
          intro k hk; simp only [Finset.mem_image, Sb, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          rcases hk with ⟨n, hn, rfl⟩; omega
        calc ∑ n ∈ Sb, (Zval Q (n - 2)) ^ 2
            = ∑ k ∈ Sb.image (fun n => n - 2), (Zval Q k) ^ 2 :=
              (Finset.sum_image (f := fun k => (Zval Q k) ^ 2) hinj2).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 (2 * M), (Zval Q k) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
      exact le_trans h1 h2
    have hcubZ : (((Sb.card - 1 : ℕ) : ℤ) ^ 3) ≤ 3 * ((∑ t ∈ Tb, t ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hcub
    linarith only [hcubZ, hsum_le]

private lemma fiber_var_le_overflow_and_quad_excess
    (M : ℕ) (hM : 2 ≤ M) (g : ℕ → ℕ)
    (himg : ∀ n ∈ Finset.Icc 3 (2 * M), 1 ≤ g n ∧ g n ≤ 2 * M) :
    let c : ℕ → ℕ := fun j => ((Finset.Icc 3 (2 * M)).filter (fun n => g n = j)).card
    let Eov : ℕ := ((Finset.Icc 3 (2 * M)).filter (fun n => M < g n)).card
    ∑ j ∈ Finset.Icc 1 (2 * M), ((c j : ℤ) - if j ≤ M then 2 else 0) ^ 2 ≤
      4 * (Eov : ℤ) + 4 + 3 * ∑ j ∈ Finset.Icc 1 (2 * M), (((c j - 2 : ℕ) : ℤ) ^ 2) := by
  intro c Eov
  have hsplit : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have htot : ∑ j ∈ Finset.Icc 1 (2 * M), c j = 2 * M - 2 := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 3 (2 * M)) (t := Finset.Icc 1 (2 * M))
      (g := g) (f := fun _ => (1 : ℕ)) (fun n hn => Finset.mem_Icc.mpr (himg n hn))
    simpa [c, Nat.card_Icc] using h1
  have hhi_sum : ∑ j ∈ Finset.Icc (M + 1) (2 * M), c j = Eov := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 3 (2 * M)).filter (fun n => M < g n)) (t := Finset.Icc (M + 1) (2 * M))
      (g := g) (f := fun _ => (1 : ℕ))
      (fun n hn => by
        simp only [Finset.mem_filter] at hn; have := himg n hn.1; exact Finset.mem_Icc.mpr (by omega))
    have hcongr : ∑ j ∈ Finset.Icc (M + 1) (2 * M),
        (((Finset.Icc 3 (2 * M)).filter (fun n => M < g n)).filter (fun n => g n = j)).card =
        ∑ j ∈ Finset.Icc (M + 1) (2 * M), c j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlo := (Finset.mem_Icc.mp hj).1
      congr 1; ext n; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hn, _⟩, hgn⟩; exact ⟨hn, hgn⟩
      · rintro ⟨hn, hgn⟩; exact ⟨⟨hn, by omega⟩, hgn⟩
    simpa [Eov, hcongr] using h1
  have hlo_sum : (∑ j ∈ Finset.Icc 1 M, (c j : ℤ)) + (Eov : ℤ) = 2 * (M : ℤ) - 2 := by
    have hnat : (∑ j ∈ Finset.Icc 1 M, c j) + Eov = 2 * M - 2 := by
      rw [← hhi_sum, ← Finset.sum_union hdisj, ← hsplit]; exact htot
    have hZ : ((∑ j ∈ Finset.Icc 1 M, c j : ℕ) : ℤ) + (Eov : ℤ) = ((2 * M - 2 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    have hcast : ∑ j ∈ Finset.Icc 1 M, (c j : ℤ) = ((∑ j ∈ Finset.Icc 1 M, c j : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast]; omega
  have hlo_pt : ∀ j ∈ Finset.Icc 1 M,
      ((c j : ℤ) - if j ≤ M then 2 else 0) ^ 2 ≤
        2 * (2 - (c j : ℤ)) + 3 * (((c j - 2 : ℕ) : ℤ) ^ 2) := by
    intro j hj
    simp only [(Finset.mem_Icc.mp hj).2, ↓reduceIte]
    rcases lt_or_ge (c j) 3 with hlt | hge
    · interval_cases (c j) <;> norm_num
    · have hsub : ((c j - 2 : ℕ) : ℤ) = (c j : ℤ) - 2 := by omega
      rw [hsub]; nlinarith [show (1 : ℤ) ≤ (c j : ℤ) - 2 by omega]
  have hhi_pt : ∀ j ∈ Finset.Icc (M + 1) (2 * M),
      ((c j : ℤ) - if j ≤ M then 2 else 0) ^ 2 ≤
        2 * (c j : ℤ) + 3 * (((c j - 2 : ℕ) : ℤ) ^ 2) := by
    intro j hj
    have hnot : ¬ j ≤ M := by have := (Finset.mem_Icc.mp hj).1; omega
    simp only [hnot, ↓reduceIte, sub_zero]
    rcases lt_or_ge (c j) 3 with hlt | hge
    · interval_cases (c j) <;> norm_num
    · have hsub : ((c j - 2 : ℕ) : ℤ) = (c j : ℤ) - 2 := by omega
      rw [hsub]; nlinarith [show (3 : ℤ) ≤ (c j : ℤ) by omega]
  have hlo := Finset.sum_le_sum hlo_pt
  have hhi := Finset.sum_le_sum hhi_pt
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hlo hhi
  have h2M : ∑ _j ∈ Finset.Icc 1 M, (2 : ℤ) = 2 * (M : ℤ) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; omega
  have hhi_Z : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) = (Eov : ℤ) := by exact_mod_cast hhi_sum
  rw [h2M] at hlo; rw [hhi_Z] at hhi
  linarith only [hlo, hhi, hlo_sum]

private lemma Zsum_le_three_M_add_two_M_dualExcessR
    (Q : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hQpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (hQle : ∀ k, 1 ≤ k → Q k ≤ k) :
    Zsum Q (2 * M) ≤ 3 * (M : ℤ) + 2 * (M : ℤ) * (dualExcessR Q (2 * M) : ℤ) := by
  have h2R : 2 * ∑ k ∈ Finset.Icc 1 (2 * M), (Rshift Q k : ℤ) =
      2 * (M : ℤ) ^ 2 + 5 * (M : ℤ) - Zsum Q (2 * M) := by
    have hpt : ∀ k ∈ Finset.Icc 1 (2 * M), 2 * (Rshift Q k : ℤ) = (k : ℤ) + 2 - Zval Q k := by
      intro k hk; dsimp only [Rshift, Zval]; have := hQle k (Finset.mem_Icc.mp hk).1; omega
    have hs := Finset.sum_congr rfl hpt
    rw [← Finset.mul_sum] at hs
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul] at hs
    have hlin : (∑ k ∈ Finset.Icc 1 (2 * M), (k : ℤ)) = (M : ℤ) * (2 * (M : ℤ) + 1) := by
      have h1 := two_mul_sum_Icc_nat (2 * M)
      have h2 : 2 * (∑ k ∈ Finset.Icc 1 (2 * M), (k : ℤ)) = 2 * (M : ℤ) * (2 * (M : ℤ) + 1) := by
        have hcast := congrArg (Nat.cast (R := ℤ)) h1
        push_cast at hcast; linarith only [hcast]
      linarith only [h2]
    have hcard : ((2 * M + 1 - 1 : ℕ) : ℤ) = 2 * (M : ℤ) := by omega
    dsimp only [Zsum]; rw [hlin, hcard] at hs; linarith only [hs]
  have hfib : ∑ k ∈ Finset.Icc 1 (2 * M), (Rshift Q k : ℤ) =
      ∑ j ∈ Finset.Icc 1 (2 * M), (j : ℤ) * (multR Q (2 * M) j : ℤ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 (2 * M)) (t := Finset.Icc 1 (2 * M))
      (g := Rshift Q) (f := fun k => (Rshift Q k : ℤ))
      (fun k hk => by
        simp only [Finset.mem_Icc] at hk ⊢
        have := hQle k hk.1; have := hQpos k hk.1; dsimp only [Rshift]; omega)
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ∑ x ∈ (Finset.Icc 1 (2 * M)).filter (fun k => Rshift Q k = j), (Rshift Q x : ℤ) =
        ∑ _x ∈ (Finset.Icc 1 (2 * M)).filter (fun k => Rshift Q k = j), (j : ℤ) :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]; dsimp only [multR]; ring
  have htot : ∑ j ∈ Finset.Icc 1 (2 * M), (multR Q (2 * M) j : ℤ) = 2 * (M : ℤ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 (2 * M)) (t := Finset.Icc 1 (2 * M))
      (g := Rshift Q) (f := fun _ => (1 : ℕ))
      (fun k hk => by
        simp only [Finset.mem_Icc] at hk ⊢
        have := hQle k hk.1; have := hQpos k hk.1; dsimp only [Rshift]; omega)
    have hnat : ∑ j ∈ Finset.Icc 1 (2 * M), multR Q (2 * M) j = 2 * M := by
      simpa [multR, Nat.card_Icc] using h1
    exact_mod_cast hnat
  have hbase : 2 * ∑ j ∈ Finset.Icc 1 M, (j : ℤ) = (M : ℤ) * ((M : ℤ) + 1) := by
    have hcast := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_Icc_nat M)
    push_cast at hcast; exact hcast
  have hpt_bnd : ∀ j ∈ Finset.Icc 1 (2 * M),
      ((M : ℤ) - (j : ℤ)) * ((multR Q (2 * M) j : ℤ) - if j ≤ M then 2 else 0) ≤
        (M : ℤ) * ((multR Q (2 * M) j - 2 : ℕ) : ℤ) := by
    intro j hj
    by_cases hle : j ≤ M
    · simp only [hle, ↓reduceIte]
      by_cases hc : multR Q (2 * M) j ≤ 2
      · have h0 : multR Q (2 * M) j - 2 = 0 := by omega
        rw [h0]; simp only [Nat.cast_zero, mul_zero]
        nlinarith [show (0 : ℤ) ≤ (M : ℤ) - (j : ℤ) by omega,
                   show (multR Q (2 * M) j : ℤ) - 2 ≤ 0 by omega]
      · have hsub : ((multR Q (2 * M) j - 2 : ℕ) : ℤ) = (multR Q (2 * M) j : ℤ) - 2 := by omega
        rw [hsub]
        have hjpos : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        nlinarith [show (0 : ℤ) ≤ (multR Q (2 * M) j : ℤ) - 2 by omega]
    · simp only [hle, ↓reduceIte, sub_zero]
      have h1 : ((M : ℤ) - (j : ℤ)) * (multR Q (2 * M) j : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by omega) (Nat.cast_nonneg _)
      have h2 : (0 : ℤ) ≤ (M : ℤ) * ((multR Q (2 * M) j - 2 : ℕ) : ℤ) := by positivity
      linarith only [h1, h2]
  have hsum_bnd := Finset.sum_le_sum hpt_bnd
  have hlhs_eq : 2 * ∑ j ∈ Finset.Icc 1 (2 * M),
      ((M : ℤ) - (j : ℤ)) * ((multR Q (2 * M) j : ℤ) - if j ≤ M then 2 else 0) =
      Zsum Q (2 * M) - 3 * (M : ℤ) := by
    have hsplit_s : ∑ j ∈ Finset.Icc 1 (2 * M),
        ((M : ℤ) - (j : ℤ)) * ((multR Q (2 * M) j : ℤ) - if j ≤ M then 2 else 0) =
        (M : ℤ) * (∑ j ∈ Finset.Icc 1 (2 * M), (multR Q (2 * M) j : ℤ)) -
        (∑ j ∈ Finset.Icc 1 (2 * M), (j : ℤ) * (multR Q (2 * M) j : ℤ)) -
        (M : ℤ) * (∑ j ∈ Finset.Icc 1 (2 * M), (if j ≤ M then (2 : ℤ) else 0)) +
        (∑ j ∈ Finset.Icc 1 (2 * M), (j : ℤ) * (if j ≤ M then (2 : ℤ) else 0)) := by
      have hexp : ∀ j ∈ Finset.Icc 1 (2 * M),
          ((M : ℤ) - (j : ℤ)) * ((multR Q (2 * M) j : ℤ) - if j ≤ M then 2 else 0) =
          (M : ℤ) * (multR Q (2 * M) j : ℤ) - (j : ℤ) * (multR Q (2 * M) j : ℤ) -
          (M : ℤ) * (if j ≤ M then (2 : ℤ) else 0) + (j : ℤ) * (if j ≤ M then (2 : ℤ) else 0) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hI2 : ∑ j ∈ Finset.Icc 1 (2 * M), (if j ≤ M then (2 : ℤ) else 0) = 2 * (M : ℤ) := by
      rw [sum_Icc_split_int (fun j => if j ≤ M then (2 : ℤ) else 0) 1 M (2 * M) (by omega) (by omega)]
      have h1 : ∑ j ∈ Finset.Icc 1 M, (if j ≤ M then (2 : ℤ) else 0) = 2 * (M : ℤ) := by
        have : ∑ j ∈ Finset.Icc 1 M, (if j ≤ M then (2 : ℤ) else 0) = ∑ _j ∈ Finset.Icc 1 M, (2 : ℤ) :=
          Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Icc.mp hj).2]
        rw [this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; omega
      have h2 : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (if j ≤ M then (2 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by have := (Finset.mem_Icc.mp hj).1; simp [show ¬ j ≤ M by omega]
      rw [h1, h2, add_zero]
    have hIj2 : ∑ j ∈ Finset.Icc 1 (2 * M), (j : ℤ) * (if j ≤ M then (2 : ℤ) else 0) =
        (M : ℤ) * ((M : ℤ) + 1) := by
      rw [sum_Icc_split_int (fun j => (j : ℤ) * (if j ≤ M then (2 : ℤ) else 0)) 1 M (2 * M) (by omega) (by omega)]
      have h1 : ∑ j ∈ Finset.Icc 1 M, (j : ℤ) * (if j ≤ M then (2 : ℤ) else 0) =
          2 * ∑ j ∈ Finset.Icc 1 M, (j : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        simp [(Finset.mem_Icc.mp hj).2]; ring
      have h2 : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (j : ℤ) * (if j ≤ M then (2 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by have := (Finset.mem_Icc.mp hj).1; simp [show ¬ j ≤ M by omega]
      rw [h1, h2, add_zero, hbase]
    rw [hsplit_s, htot, hI2, hIj2]
    rw [hfib] at h2R
    linarith only [h2R]
  have hrhs_eq : ∑ j ∈ Finset.Icc 1 (2 * M), (M : ℤ) * ((multR Q (2 * M) j - 2 : ℕ) : ℤ) =
      (M : ℤ) * (dualExcessR Q (2 * M) : ℤ) := by
    rw [← Finset.mul_sum]; dsimp only [dualExcessR]; push_cast; rfl
  rw [hrhs_eq] at hsum_bnd
  linarith only [hlhs_eq, hsum_bnd]

private lemma geom_sum_inv_fourth_root2_le_seven (r : ℕ) :
    ∑ j ∈ Finset.range r, ((1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ j) ≤ 7 := by
  set q : ℝ := 1 / Real.sqrt (Real.sqrt 2)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs4_pos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hs2_pos
  have hq_nn : 0 ≤ q := by positivity
  have h7q : 7 * q ≤ 6 := by
    dsimp only [q]
    rw [mul_one_div, div_le_iff₀ hs4_pos]
    have hpow : Real.sqrt (Real.sqrt 2) ^ 4 = 2 := by
      calc Real.sqrt (Real.sqrt 2) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt hs2_pos.le]
        _ = 2 := Real.sq_sqrt (by norm_num)
    by_contra hgt; push_neg at hgt
    have h1 : (6 * Real.sqrt (Real.sqrt 2)) ^ 4 < 7 ^ 4 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have h2 : (6 * Real.sqrt (Real.sqrt 2)) ^ 4 = 1296 * Real.sqrt (Real.sqrt 2) ^ 4 := by ring
    rw [h2, hpow] at h1; norm_num at h1
  have haux : ∀ k : ℕ, ∑ j ∈ Finset.range k, q ^ j ≤ 7 * (1 - q ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hpow_nn : 0 ≤ q ^ k := pow_nonneg hq_nn k
      nlinarith only [ih, h7q, hpow_nn]
  have h1 := haux r
  have hpow_nn : 0 ≤ q ^ r := pow_nonneg hq_nn r
  linarith only [h1, hpow_nn]

/-- Normierter `L²`-`N^(1/4)`-Dyadenschritt für Satz 4C-2A.1d. -/
private lemma thm_4C2A_n_quarter_dyadic_step
    (Q : ℕ → ℕ) (M : ℕ) (c T : ℝ)
    (hM : 2 ≤ M) (hc0 : 0 ≤ c) (hTpos : 0 < T) (hT3 : 3 * c ^ 2 ≤ T ^ 3)
    (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hE2 : (E2sq Q (2 * M) : ℝ) ≤ c ^ 2 * ((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ)) :
    (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ) - (Zsum Q M : ℝ) / (M : ℝ) ≥
      (3 / 4 - 2 * c * Real.sqrt T) -
        ((3 * c + Real.sqrt 5 / 4 * c + 1) / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) -
        (Real.sqrt 3 * c / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) *
          Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by
  have hQle : ∀ k, 1 ≤ k → Q k ≤ k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    have := (hQleg k (by omega)).2.1; omega
  have hQpos : ∀ k, 1 ≤ k → 1 ≤ Q k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    exact (hQleg k (by omega)).1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
  have hNcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  have hE2nn : 0 ≤ (E2sq Q (2 * M) : ℝ) := by exact_mod_cast E2sq_nonneg Q (2 * M)
  have hsN : 0 < Real.sqrt ((2 * M : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
  have hs4N : 0 < Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := Real.sqrt_pos.mpr hsN
  have hs4N_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by
    have h1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * M by omega)
    have h2 : (1 : ℝ) ≤ Real.sqrt ((2 * M : ℕ) : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
  have hE2_rt : Real.sqrt (E2sq Q (2 * M) : ℝ) ≤
      c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by
    have hrhs_nn : 0 ≤ c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    calc (E2sq Q (2 * M) : ℝ)
        ≤ c ^ 2 * ((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ) := hE2
      _ = c ^ 2 * (Real.sqrt ((2 * M : ℕ) : ℝ) ^ 2) * (Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) ^ 2) := by
          rw [Real.sq_sqrt hNpos.le, Real.sq_sqrt hsN.le]
      _ = (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) ^ 2 := by ring
  obtain ⟨hcub_a, hcub_b⟩ := cubic_overflow_le_three_E2sq Q M hM
  set Ea := ((Finset.Icc 3 (2 * M)).filter (fun n => M < n - Q (n - 1))).card
  set Eb := ((Finset.Icc 3 (2 * M)).filter (fun n => M < n - Q (n - 2))).card
  have hE_le : ∀ E : ℕ, (((E - 1 : ℕ) : ℤ) ^ 3 ≤ 3 * E2sq Q (2 * M)) →
      (E : ℝ) ≤ T * Real.sqrt ((2 * M : ℕ) : ℝ) + 1 := by
    intro E hcub
    have hcubR : (((E - 1 : ℕ) : ℝ) ^ 3) ≤ 3 * (E2sq Q (2 * M) : ℝ) := by exact_mod_cast hcub
    have hTcub : 3 * (E2sq Q (2 * M) : ℝ) ≤ (T * Real.sqrt ((2 * M : ℕ) : ℝ)) ^ 3 := by
      have h1 : 3 * (E2sq Q (2 * M) : ℝ) ≤
          (3 * c ^ 2) * (((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ)) := by linarith only [hE2]
      have h2 : (3 * c ^ 2) * (((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ)) ≤
          T ^ 3 * (((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hT3 (by positivity)
      have h3 : (T * Real.sqrt ((2 * M : ℕ) : ℝ)) ^ 3 =
          T ^ 3 * (((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ)) := by
        calc (T * Real.sqrt ((2 * M : ℕ) : ℝ)) ^ 3
            = T ^ 3 * (Real.sqrt ((2 * M : ℕ) : ℝ) ^ 2 * Real.sqrt ((2 * M : ℕ) : ℝ)) := by ring
          _ = T ^ 3 * (((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ)) := by rw [Real.sq_sqrt hNpos.le]
      linarith only [h1, h2, h3]
    have hEm1 : ((E - 1 : ℕ) : ℝ) ≤ T * Real.sqrt ((2 * M : ℕ) : ℝ) := by
      by_contra hgt; push_neg at hgt
      have hpow : (T * Real.sqrt ((2 * M : ℕ) : ℝ)) ^ 3 < ((E - 1 : ℕ) : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      linarith only [hcubR, hTcub, hpow]
    rcases E with _ | E'
    · simp; positivity
    · simp only [Nat.add_sub_cancel] at hEm1; rw [Nat.cast_succ]; linarith only [hEm1]
  have hEa_le := hE_le Ea hcub_a
  have hEb_le := hE_le Eb hcub_b
  have hidZ := thm_4C2A_exact_causal_indegree_identity Q M hM hQ1 hQ2 hQleg
  set Va : ℤ := ∑ j ∈ Finset.Icc 1 (2 * M), ((multA Q (2 * M) j : ℤ) - if j ≤ M then 2 else 0) ^ 2
  set Vb : ℤ := ∑ j ∈ Finset.Icc 1 (2 * M), ((multB Q (2 * M) j : ℤ) - if j ≤ M then 2 else 0) ^ 2
  have ha_img : ∀ n ∈ Finset.Icc 3 (2 * M), 1 ≤ n - Q (n - 1) ∧ n - Q (n - 1) ≤ 2 * M := by
    intro n hn; simp only [Finset.mem_Icc] at hn
    have := hQle (n - 1) (by omega); have := hQpos (n - 1) (by omega); omega
  have hb_img : ∀ n ∈ Finset.Icc 3 (2 * M), 1 ≤ n - Q (n - 2) ∧ n - Q (n - 2) ≤ 2 * M := by
    intro n hn; simp only [Finset.mem_Icc] at hn
    have := hQle (n - 2) (by omega); have := hQpos (n - 2) (by omega); omega
  have hVa_exc : Va ≤ 4 * (Ea : ℤ) + 4 + 3 * (quadDualExcessR Q (2 * M) : ℤ) := by
    have h1 := fiber_var_le_overflow_and_quad_excess M hM (fun n => n - Q (n - 1)) ha_img
    have h2 : ∑ j ∈ Finset.Icc 1 (2 * M), ((multA Q (2 * M) j - 2 : ℕ) ^ 2) ≤
        quadDualExcessR Q (2 * M) := by
      dsimp only [quadDualExcessR]
      refine Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (Nat.sub_le_sub_right ?_ 2) 2
      refine Finset.card_le_card_of_injOn (fun n => n - 1) ?_ ?_
      · intro n hn; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        have := hQle (n - 1) (by omega); dsimp only [Rshift]; omega
      · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
        dsimp only at hxy; omega
    have h2Z : ∑ j ∈ Finset.Icc 1 (2 * M), (((multA Q (2 * M) j - 2 : ℕ) : ℤ) ^ 2) ≤
        (quadDualExcessR Q (2 * M) : ℤ) := by exact_mod_cast h2
    dsimp only [Va, Ea, multA] at h1 h2Z ⊢; linarith only [h1, h2Z]
  have hVb_exc : Vb ≤ 4 * (Eb : ℤ) + 4 + 3 * (quadDualExcessR Q (2 * M) : ℤ) := by
    have h1 := fiber_var_le_overflow_and_quad_excess M hM (fun n => n - Q (n - 2)) hb_img
    have h2 : ∑ j ∈ Finset.Icc 1 (2 * M), ((multB Q (2 * M) j - 2 : ℕ) ^ 2) ≤
        quadDualExcessR Q (2 * M) := by
      dsimp only [quadDualExcessR]
      have hsplit1 : Finset.Icc 1 (2 * M) = insert 1 (Finset.Icc 2 (2 * M)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hj1 : multB Q (2 * M) 1 = 0 := by
        dsimp only [multB]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro n hn; simp only [Finset.mem_Icc] at hn; have := hQle (n - 2) (by omega); omega
      have hlhs : ∑ j ∈ Finset.Icc 1 (2 * M), (multB Q (2 * M) j - 2) ^ 2 =
          ∑ j ∈ Finset.Icc 2 (2 * M), (multB Q (2 * M) j - 2) ^ 2 := by
        rw [hsplit1, Finset.sum_insert (by simp), hj1]; simp
      rw [hlhs]
      calc ∑ j ∈ Finset.Icc 2 (2 * M), (multB Q (2 * M) j - 2) ^ 2
          ≤ ∑ j ∈ Finset.Icc 2 (2 * M), (multR Q (2 * M) (j - 1) - 2) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => Nat.pow_le_pow_left (Nat.sub_le_sub_right ?_ 2) 2
            have hj2 := (Finset.mem_Icc.mp hj).1
            refine Finset.card_le_card_of_injOn (fun n => n - 2) ?_ ?_
            · intro n hn; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              have := hQle (n - 2) (by omega); dsimp only [Rshift]; omega
            · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
              dsimp only at hxy; omega
        _ = ∑ m ∈ Finset.Icc 1 (2 * M - 1), (multR Q (2 * M) m - 2) ^ 2 := by
            refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro x hx y hy hxy; dsimp only at hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
            · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm
              exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
            · intro _ _; rfl
        _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M), (multR Q (2 * M) m - 2) ^ 2 :=
            Finset.sum_le_sum_of_subset fun x hx => by simp only [Finset.mem_Icc] at hx ⊢; omega
    have h2Z : ∑ j ∈ Finset.Icc 1 (2 * M), (((multB Q (2 * M) j - 2 : ℕ) : ℤ) ^ 2) ≤
        (quadDualExcessR Q (2 * M) : ℤ) := by exact_mod_cast h2
    dsimp only [Vb, Eb, multB] at h1 h2Z ⊢; linarith only [h1, h2Z]
  have hsqrt_V : ∀ (V : ℤ) (E : ℕ), (V ≤ 4 * (E : ℤ) + 4 + 3 * (quadDualExcessR Q (2 * M) : ℤ)) →
      ((E : ℝ) ≤ T * Real.sqrt ((2 * M : ℕ) : ℝ) + 1) →
      Real.sqrt (V : ℝ) ≤
        2 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) + 3 +
          Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by
    intro V E hVE hEL
    have hVR : (V : ℝ) ≤ 4 * T * Real.sqrt ((2 * M : ℕ) : ℝ) + 8 +
        3 * (quadDualExcessR Q (2 * M) : ℝ) := by
      have h1 : (V : ℝ) ≤ 4 * (E : ℝ) + 4 + 3 * (quadDualExcessR Q (2 * M) : ℝ) := by exact_mod_cast hVE
      linarith only [h1, hEL]
    have hrhs_nn : 0 ≤ 2 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) + 3 +
        Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : (2 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) ^ 2 =
        4 * T * Real.sqrt ((2 * M : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hTpos.le, Real.sq_sqrt hsN.le]; ring
    have hsq2 : (Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ)) ^ 2 =
        3 * (quadDualExcessR Q (2 * M) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnonneg1 : 0 ≤ 2 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by positivity
    have hnonneg2 : 0 ≤ Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by positivity
    nlinarith only [hVR, hsq1, hsq2, hnonneg1, hnonneg2]
  have hsVa := hsqrt_V Va Ea hVa_exc hEa_le
  have hsVb := hsqrt_V Vb Eb hVb_exc hEb_le
  have hCS_ab : -(Real.sqrt (Va : ℝ) + Real.sqrt (Vb : ℝ)) * Real.sqrt (E2sq Q (2 * M) : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 (2 * M),
        ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * (Zval Q j : ℝ) := by
    have hsplit_ip : ∑ j ∈ Finset.Icc 1 (2 * M),
        ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * (Zval Q j : ℝ) =
        (∑ j ∈ Finset.Icc 1 (2 * M), ((multA Q (2 * M) j : ℝ) - if j ≤ M then 2 else 0) * (Zval Q j : ℝ)) +
        (∑ j ∈ Finset.Icc 1 (2 * M), ((multB Q (2 * M) j : ℝ) - if j ≤ M then 2 else 0) * (Zval Q j : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [multIn]; split_ifs <;> push_cast <;> ring
    have hE_eq : (E2sq Q (2 * M) : ℝ) = ∑ j ∈ Finset.Icc 1 (2 * M), (Zval Q j : ℝ) ^ 2 := by
      dsimp only [E2sq]; push_cast; rfl
    have hCS_one : ∀ (f : ℕ → ℕ) (V : ℤ),
        (V : ℝ) = ∑ j ∈ Finset.Icc 1 (2 * M), ((f j : ℝ) - if j ≤ M then 2 else 0) ^ 2 →
        -(Real.sqrt (V : ℝ) * Real.sqrt (E2sq Q (2 * M) : ℝ)) ≤
          ∑ j ∈ Finset.Icc 1 (2 * M), ((f j : ℝ) - if j ≤ M then 2 else 0) * (Zval Q j : ℝ) := by
      intro f V hV
      have hVnn : 0 ≤ (V : ℝ) := by rw [hV]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (∑ j ∈ Finset.Icc 1 (2 * M), ((f j : ℝ) - if j ≤ M then 2 else 0) * (Zval Q j : ℝ)) ^ 2 ≤
          (Real.sqrt (V : ℝ) * Real.sqrt (E2sq Q (2 * M) : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hVnn, Real.sq_sqrt hE2nn, hV, hE_eq]
        exact cauchy_schwarz_finset _ _ _
      have hrnn : 0 ≤ Real.sqrt (V : ℝ) * Real.sqrt (E2sq Q (2 * M) : ℝ) := by positivity
      have habs := sq_le_sq.mp hsq; rw [abs_of_nonneg hrnn] at habs
      exact (abs_le.mp habs).1
    have hVaR : (Va : ℝ) = ∑ j ∈ Finset.Icc 1 (2 * M), ((multA Q (2 * M) j : ℝ) - if j ≤ M then 2 else 0) ^ 2 := by
      dsimp only [Va]; push_cast; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
    have hVbR : (Vb : ℝ) = ∑ j ∈ Finset.Icc 1 (2 * M), ((multB Q (2 * M) j : ℝ) - if j ≤ M then 2 else 0) ^ 2 := by
      dsimp only [Vb]; push_cast; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
    have h1 := hCS_one (multA Q (2 * M)) Va hVaR
    have h2 := hCS_one (multB Q (2 * M)) Vb hVbR
    rw [hsplit_ip]; linarith only [h1, h2]
  have hbdry_ge : -(Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ)) ≤
      2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ) := by
    have hpair : (2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ)) ^ 2 ≤
        5 * ((Zval Q (2 * M) : ℝ) ^ 2 + (Zval Q (2 * M - 1) : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((Zval Q (2 * M) : ℝ) - 2 * (Zval Q (2 * M - 1) : ℝ))]
    have hsub : {2 * M, 2 * M - 1} ⊆ Finset.Icc 1 (2 * M) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢; omega
    have hne : 2 * M ≠ 2 * M - 1 := by omega
    have h2sum : (Zval Q (2 * M) : ℝ) ^ 2 + (Zval Q (2 * M - 1) : ℝ) ^ 2 ≤ (E2sq Q (2 * M) : ℝ) := by
      have hE : (E2sq Q (2 * M) : ℝ) = ∑ k ∈ Finset.Icc 1 (2 * M), (Zval Q k : ℝ) ^ 2 := by
        dsimp only [E2sq]; push_cast; rfl
      rw [hE]
      calc (Zval Q (2 * M) : ℝ) ^ 2 + (Zval Q (2 * M - 1) : ℝ) ^ 2
          = ∑ k ∈ ({2 * M, 2 * M - 1} : Finset ℕ), (Zval Q k : ℝ) ^ 2 := by rw [Finset.sum_pair hne]
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * M), (Zval Q k : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hrnn : 0 ≤ Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ) := by positivity
    have hsq : (2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ)) ^ 2 ≤
        (Real.sqrt 5 * Real.sqrt (E2sq Q (2 * M) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE2nn]; linarith only [hpair, h2sum]
    have habs := sq_le_sq.mp hsq; rw [abs_of_nonneg hrnn] at habs; exact (abs_le.mp habs).1
  have hidR : 4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ) =
      6 * (M : ℝ) - 3 + 2 * (Zval Q (2 * M) : ℝ) + (Zval Q (2 * M - 1) : ℝ) +
      2 * ∑ j ∈ Finset.Icc 1 (2 * M),
        ((multIn Q (2 * M) j : ℝ) - if j ≤ M then 4 else 0) * (Zval Q j : ℝ) := by
    have hite : ∀ j : ℕ, ((if j ≤ M then (4 : ℤ) else 0 : ℤ) : ℝ) = if j ≤ M then 4 else 0 :=
      fun j => by split_ifs <;> norm_num
    have hcast := congrArg (Int.cast (R := ℝ)) hidZ
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_sum, hite] at hcast
    exact hcast
  have hprod_ub : (2 * (Real.sqrt (Va : ℝ) + Real.sqrt (Vb : ℝ)) + Real.sqrt 5) *
        Real.sqrt (E2sq Q (2 * M) : ℝ) ≤
      (8 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) + 12 + Real.sqrt 5 +
        4 * Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ)) *
      (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) :=
    mul_le_mul (by linarith only [hsVa, hsVb]) hE2_rt (Real.sqrt_nonneg _) (by positivity)
  have h4N_eq : 8 * (M : ℝ) = 4 * ((2 * M : ℕ) : ℝ) := by rw [hNcast]; ring
  have hpow4 : Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) *
      Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) = ((2 * M : ℕ) : ℝ) := by
    calc Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) *
          Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))
        = Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) ^ 2 := by ring
      _ = Real.sqrt ((2 * M : ℕ) : ℝ) ^ 2 := by rw [Real.sq_sqrt hsN.le]; ring
      _ = ((2 * M : ℕ) : ℝ) := Real.sq_sqrt hNpos.le
  have hdiv_s4 : Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) /
      ((2 * M : ℕ) : ℝ) = 1 / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by
    field_simp [hNpos.ne', hs4N.ne']; linarith only [hpow4]
  have hstep8M : 4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ) ≥
      6 * (M : ℝ) - 3 -
        (8 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) + 12 + Real.sqrt 5 +
          4 * Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ)) *
        (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) := by
    rw [hidR]; linarith only [hCS_ab, hbdry_ge, hprod_ub]
  have hdiv := div_le_div_of_nonneg_right hstep8M (by positivity : (0 : ℝ) ≤ 8 * (M : ℝ))
  have hlhs : (4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ)) / (8 * (M : ℝ)) =
      (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ) - (Zsum Q M : ℝ) / (M : ℝ) := by
    rw [hNcast]; field_simp [hMpos.ne']; ring
  rw [hlhs] at hdiv
  have hT_term : (8 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) *
      (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) / (8 * (M : ℝ)) =
      2 * c * Real.sqrt T := by
    rw [h4N_eq]
    have : (8 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) *
        (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) =
        8 * c * Real.sqrt T * (Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) *
          Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) := by ring
    rw [this, hpow4]; field_simp [hNpos.ne']; ring
  have hC_term : (12 + Real.sqrt 5) *
      (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) / (8 * (M : ℝ)) =
      (3 * c + Real.sqrt 5 / 4 * c) / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by
    rw [h4N_eq]
    calc (12 + Real.sqrt 5) *
          (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) /
          (4 * ((2 * M : ℕ) : ℝ))
        = (3 * c + Real.sqrt 5 / 4 * c) *
          (Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) /
            ((2 * M : ℕ) : ℝ)) := by ring
      _ = (3 * c + Real.sqrt 5 / 4 * c) / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by
          rw [hdiv_s4]; ring
  have hE_term : (4 * Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ)) *
      (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) / (8 * (M : ℝ)) =
      (Real.sqrt 3 * c / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) *
        Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by
    rw [h4N_eq]
    calc (4 * Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ)) *
          (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) /
          (4 * ((2 * M : ℕ) : ℝ))
        = (Real.sqrt 3 * c) *
          (Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) /
            ((2 * M : ℕ) : ℝ)) * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by ring
      _ = (Real.sqrt 3 * c / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) *
            Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by rw [hdiv_s4]; ring
  have h3M : 3 / (8 * (M : ℝ)) ≤ 1 / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by
    have hle : Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) ≤ 2 * (M : ℝ) := by
      have h1 := Real.sq_sqrt hNpos.le
      have h2 := Real.sq_sqrt hsN.le
      have hle1 : Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) ≤ Real.sqrt ((2 * M : ℕ) : ℝ) := by
        nlinarith only [h2, hs4N_ge1]
      have hle2 : Real.sqrt ((2 * M : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
        nlinarith only [h1, hs4N_ge1, hle1]
      rw [← hNcast]; linarith only [hle1, hle2]
    calc 3 / (8 * (M : ℝ)) ≤ 1 / (2 * (M : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hMpos]
      _ ≤ 1 / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) hs4N hle
  have hrhs_split : (6 * (M : ℝ) - 3 -
      (8 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) + 12 + Real.sqrt 5 +
        4 * Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ)) *
      (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)))) / (8 * (M : ℝ)) =
      3 / 4 - 3 / (8 * (M : ℝ)) -
      (8 * Real.sqrt T * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) *
        (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) / (8 * (M : ℝ)) -
      (12 + Real.sqrt 5) *
        (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) / (8 * (M : ℝ)) -
      (4 * Real.sqrt 3 * Real.sqrt (quadDualExcessR Q (2 * M) : ℝ)) *
        (c * Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) / (8 * (M : ℝ)) := by
    field_simp [hMpos.ne']; ring
  rw [hrhs_split, hT_term, hC_term, hE_term] at hdiv
  have hsum_frac : (3 * c + Real.sqrt 5 / 4 * c) / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) +
      1 / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) =
      (3 * c + Real.sqrt 5 / 4 * c + 1) / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by ring
  linarith only [hdiv, h3M, hsum_frac]

/-- **Satz 4C-2A.1d (100 % Unbedingte `L²`-`N^(1/4)`-RMS-vs.-Quadratischer-Dual-Exzess-Dichotomie):**
Ohne jede `L^∞`-Schranke `B_{2M}` und ohne `N_R ≤ 2` gilt für **jede** globale legale Hofstadter-Lösung `Q`
und jedes `0 ≤ c` mit `c^8 < 243 / 262144` (`c < 3^(5/8) / 2^(9/4) ≈ 0,417718`):
1. **Entweder** `RMS_Z(N) > c · N^(1/4)` (äquivalent `E_2^2(N) > c^2 N^(3/2)`) unendlich oft,
2. **ODER** für jedes `ε > 0` wächst `quadDualExcessR Q N` schließlich mindestens wie
   `(α - ε) · (log N / log 2)` mit `α = 3/4 - 2 c √T > 0` (`T^3 = 3 c^2`). -/
theorem thm_4C2A_unconditional_L2_n_quarter_dichotomy
    (Q : ℕ → ℕ) (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (c : ℝ) (hc0 : 0 ≤ c) (hc8 : c ^ 8 < 243 / 262144) :
    (∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
      c * Real.sqrt (Real.sqrt (N : ℝ)) < Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ))) ∨
    (∃ α : ℝ, 0 < α ∧
      (∀ T : ℝ, 0 < T → T ^ 3 = 3 * c ^ 2 → α = 3 / 4 - 2 * c * Real.sqrt T) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
        (α - ε) * (Real.log (N : ℝ) / Real.log 2) ≤ (quadDualExcessR Q N : ℝ)) := by
  have hQle : ∀ k, 1 ≤ k → Q k ≤ k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    have := (hQleg k (by omega)).2.1; omega
  have hQpos : ∀ k, 1 ≤ k → 1 ≤ Q k := by
    intro k hk
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    exact (hQleg k (by omega)).1
  by_cases hio : ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
      c * Real.sqrt (Real.sqrt (N : ℝ)) < Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ))
  · exact Or.inl hio
  · right
    push_neg at hio
    obtain ⟨K0, hK0⟩ := hio
    -- Wähle T0 > 0 mit 3 * c^2 ≤ T0^3 und 2 * c * √T0 < 3/4 (ohne rpow via Real.exp/log!)
    set T0 : ℝ := if c = 0 then 1 else Real.exp (Real.log (3 * c ^ 2) / 3)
    have hT0_pos : 0 < T0 := by
      dsimp only [T0]; split_ifs
      · norm_num
      · exact Real.exp_pos _
    have hT0_cub : ∀ hne : c ≠ 0, T0 ^ 3 = 3 * c ^ 2 := by
      intro hne
      dsimp only [T0]; simp only [hne, ↓reduceIte]
      have h3c2 : 0 < 3 * c ^ 2 := by positivity
      calc Real.exp (Real.log (3 * c ^ 2) / 3) ^ 3
          = Real.exp (3 * (Real.log (3 * c ^ 2) / 3)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (Real.log (3 * c ^ 2)) := by congr 1; ring
        _ = 3 * c ^ 2 := Real.exp_log h3c2
    have hT0_ge : 3 * c ^ 2 ≤ T0 ^ 3 := by
      by_cases h0 : c = 0
      · subst h0; dsimp only [T0]; norm_num
      · rw [hT0_cub h0]
    set α : ℝ := 3 / 4 - 2 * c * Real.sqrt T0
    have hα_pos : 0 < α := by
      dsimp only [α]
      by_cases h0 : c = 0
      · subst h0; norm_num
      · have h6 : (2 * c * Real.sqrt T0) ^ 6 < (3 / 4 : ℝ) ^ 6 := by
          have hpow : (2 * c * Real.sqrt T0) ^ 6 = 64 * c ^ 6 * T0 ^ 3 := by
            calc (2 * c * Real.sqrt T0) ^ 6
                = 64 * c ^ 6 * (Real.sqrt T0 ^ 2) ^ 3 := by ring
              _ = 64 * c ^ 6 * T0 ^ 3 := by rw [Real.sq_sqrt hT0_pos.le]
          rw [hpow, hT0_cub h0]
          have h1 : 64 * c ^ 6 * (3 * c ^ 2) = 192 * c ^ 8 := by ring
          rw [h1]; linarith only [hc8]
        by_contra hle; push_neg at hle
        have hge : (3 / 4 : ℝ) ^ 6 ≤ (2 * c * Real.sqrt T0) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hle]) 6
        linarith only [h6, hge]
    have hα_uniq : ∀ T : ℝ, 0 < T → T ^ 3 = 3 * c ^ 2 → α = 3 / 4 - 2 * c * Real.sqrt T := by
      intro T hTp hT3
      by_cases h0 : c = 0
      · subst h0; exfalso; have : 0 < T ^ 3 := pow_pos hTp 3; linarith only [hT3, this]
      · have heq : T = T0 := by
          have h3 := hT0_cub h0
          rcases lt_trichotomy T T0 with hlt | heq | hgt
          · exfalso; have := pow_lt_pow_left₀ hlt hTp.le (by norm_num : 3 ≠ 0); linarith only [this, hT3, h3]
          · exact heq
          · exfalso; have := pow_lt_pow_left₀ hgt hT0_pos.le (by norm_num : 3 ≠ 0); linarith only [this, hT3, h3]
        rw [heq]
    refine ⟨α, hα_pos, hα_uniq, fun ε hε => ?_⟩
    by_cases hε_big : α ≤ ε
    · refine ⟨1, fun N hN => ?_⟩
      have hlog_nn : 0 ≤ Real.log (N : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (Real.log_pos (by norm_num)).le
      have h1 : (α - ε) * (Real.log (N : ℝ) / Real.log 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hε_big]) hlog_nn
      have h2 : (0 : ℝ) ≤ (quadDualExcessR Q N : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2]
    · push_neg at hε_big
      set C1 : ℝ := 3 * c + Real.sqrt 5 / 4 * c + 1
      set C2 : ℝ := Real.sqrt 3 * c
      set δ1 : ℝ := ε / (3 * α)
      have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
      have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; positivity
      have hδ1_pos : 0 < δ1 := by positivity
      set Rreq : ℝ := max (3 * C1 / ε + 1) (7 * C2 / δ1 + 1)
      obtain ⟨Mraw, hMraw⟩ := exists_nat_gt (Rreq ^ 4)
      set M0 : ℕ := max 2 (max K0 Mraw)
      have hM0_ge2 : 2 ≤ M0 := le_max_left _ _
      have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (show 0 < M0 by omega)
      have hs4_2M0_gt : Rreq < Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) := by
        have h1 : Rreq ^ 4 < ((2 * M0 : ℕ) : ℝ) := by
          have h1a : (Mraw : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
          have h1b : (M0 : ℝ) ≤ ((2 * M0 : ℕ) : ℝ) := by push_cast; linarith only [hM0_pos]
          linarith only [hMraw, h1a, h1b]
        have hpow : Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) ^ 4 = ((2 * M0 : ℕ) : ℝ) := by
          calc Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) ^ 4
              = (Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
            _ = (Real.sqrt ((2 * M0 : ℕ) : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
            _ = ((2 * M0 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        by_contra hle; push_neg at hle
        have hRpos : 0 < Rreq := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 4
        linarith only [h1, h2, hpow]
      -- Normierter Dyadenschritt für jedes M ≥ M0
      have hdyad : ∀ M : ℕ, M0 ≤ M →
          (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ) - (Zsum Q M : ℝ) / (M : ℝ) ≥
            (α - ε / 3) - (C2 / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) *
              Real.sqrt (quadDualExcessR Q (2 * M) : ℝ) := by
        intro M hM
        have hM2 : 2 ≤ M := le_trans hM0_ge2 hM
        have h2MK0 : K0 ≤ 2 * M := by
          have : K0 ≤ M0 := le_trans (le_max_left _ _) (le_max_right _ _); omega
        have hrms := hK0 (2 * M) h2MK0
        have hNpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
        have hE2_le : (E2sq Q (2 * M) : ℝ) ≤
            c ^ 2 * ((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ) := by
          have hsq : Real.sqrt ((E2sq Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) ^ 2 ≤
              (c * Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hrms 2
          rw [Real.sq_sqrt (div_nonneg (by exact_mod_cast E2sq_nonneg Q (2 * M)) hNpos.le),
              mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), div_le_iff₀ hNpos] at hsq
          linarith only [hsq]
        have hstep := thm_4C2A_n_quarter_dyadic_step Q M c T0 hM2 hc0 hT0_pos hT0_ge
          hQ1 hQ2 hQleg hE2_le
        have hs4_gt : 3 * C1 / ε < Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) := by
          have hmono : Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) ≤
              Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left 2 hM))
          have h1 : 3 * C1 / ε < Rreq := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          linarith only [h1, hs4_2M0_gt, hmono]
        have hC1_le : C1 / Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) ≤ ε / 3 := by
          have hspos : 0 < Real.sqrt (Real.sqrt ((2 * M : ℕ) : ℝ)) :=
            Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNpos)
          rw [div_le_iff₀ hspos]
          have hm := (div_lt_iff₀ hε).mp hs4_gt
          linarith only [hm]
        dsimp only [α, C1, C2] at hstep hC1_le ⊢
        linarith only [hstep, hC1_le]
      -- Teleskopieren über M_j = 2^j * M0
      have htele : ∀ r : ℕ, 1 ≤ r →
          (Zsum Q (2 ^ r * M0) : ℝ) / ((2 ^ r * M0 : ℕ) : ℝ) - (Zsum Q M0 : ℝ) / (M0 : ℝ) ≥
            (r : ℝ) * (α - ε / 3) - δ1 * Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by
        intro r hr1
        have hsum_step : (Zsum Q (2 ^ r * M0) : ℝ) / ((2 ^ r * M0 : ℕ) : ℝ) -
            (Zsum Q M0 : ℝ) / (M0 : ℝ) =
            ∑ j ∈ Finset.range r,
              ((Zsum Q (2 * (2 ^ j * M0)) : ℝ) / ((2 * (2 ^ j * M0) : ℕ) : ℝ) -
               (Zsum Q (2 ^ j * M0) : ℝ) / ((2 ^ j * M0 : ℕ) : ℝ)) := by
          clear hr1
          induction r with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ← ih, pow_succ, show 2 ^ k * 2 * M0 = 2 * (2 ^ k * M0) by ring]
            ring
        rw [hsum_step]
        have hterm : ∀ j ∈ Finset.range r,
            (α - ε / 3) - (C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ))) *
              Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) *
              ((1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ j) ≤
            (Zsum Q (2 * (2 ^ j * M0)) : ℝ) / ((2 * (2 ^ j * M0) : ℕ) : ℝ) -
              (Zsum Q (2 ^ j * M0) : ℝ) / ((2 ^ j * M0 : ℕ) : ℝ) := by
          intro j hj
          have hjlt : j < r := Finset.mem_range.mp hj
          have hgeM0 : M0 ≤ 2 ^ j * M0 := Nat.le_mul_of_pos_left M0 (Nat.one_le_pow j 2 (by decide))
          have hst := hdyad (2 ^ j * M0) hgeM0
          have hexc_le : Real.sqrt (quadDualExcessR Q (2 * (2 ^ j * M0)) : ℝ) ≤
              Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by
            refine Real.sqrt_le_sqrt ?_
            have hle : 2 * (2 ^ j * M0) ≤ 2 ^ r * M0 := by
              rw [show 2 * (2 ^ j * M0) = 2 ^ (j + 1) * M0 by rw [pow_succ]; ring]
              exact Nat.mul_le_mul_right M0 (Nat.pow_le_pow_right (by decide) (by omega))
            exact_mod_cast quadDualExcessR_mono Q hle
          have hs4_pow : Real.sqrt (Real.sqrt ((2 * (2 ^ j * M0) : ℕ) : ℝ)) =
              Real.sqrt (Real.sqrt 2) ^ j * Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) := by
            have hcast : ((2 * (2 ^ j * M0) : ℕ) : ℝ) = (2 : ℝ) ^ j * ((2 * M0 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                fourth_root_two_pow j]
          have hcoef_eq : C2 / Real.sqrt (Real.sqrt ((2 * (2 ^ j * M0) : ℕ) : ℝ)) =
              (C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ))) *
                ((1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ j) := by
            rw [hs4_pow, one_div_pow]; ring
          rw [hcoef_eq] at hst
          have hmul := mul_le_mul_of_nonneg_left hexc_le (by positivity :
            0 ≤ (C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ))) * ((1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ j))
          linarith only [hst, hmul]
        have hsum_ge := Finset.sum_le_sum hterm
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum] at hsum_ge
        have hgeom := geom_sum_inv_fourth_root2_le_seven r
        have h7C2 : 7 * C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) ≤ δ1 := by
          have hspos : 0 < Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) :=
            Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
          have hgt : 7 * C2 / δ1 < Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ)) := by
            have h1 : 7 * C2 / δ1 < Rreq := lt_of_lt_of_le (by linarith) (le_max_right _ _)
            linarith only [h1, hs4_2M0_gt]
          have hm := (div_lt_iff₀ hδ1_pos).mp hgt
          rw [div_le_iff₀ hspos]; linarith only [hm]
        have hcomb : (C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ))) *
              Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) *
              ∑ j ∈ Finset.range r, (1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ j ≤
            δ1 * Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hgeom (by positivity :
            0 ≤ (C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ))) *
              Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ))
          have h2 : (C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ))) *
              Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) * 7 =
              (7 * C2 / Real.sqrt (Real.sqrt ((2 * M0 : ℕ) : ℝ))) *
                Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by ring
          have h3 := mul_le_mul_of_nonneg_right h7C2
            (Real.sqrt_nonneg (quadDualExcessR Q (2 ^ r * M0) : ℝ))
          linarith only [h1, h2, h3]
        linarith only [hsum_ge, hcomb]
      -- Abschluss auf alle großen N ≥ N1 mit √x ≤ 1 + x und Z̄ ≤ 3/2 + quadDualExcessR
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      set Cshift : ℝ := (Real.log (2 * (M0 : ℝ)) / Real.log 2) * (α - ε / 3) +
                        |(Zsum Q M0 : ℝ) / (M0 : ℝ)| + 3 / 2 + δ1
      have hCshift_nn : 0 ≤ Cshift := by
        have hM0_ge2R : (2 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0_ge2
        have h1 : 0 ≤ Real.log (2 * (M0 : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by linarith only [hM0_ge2R])) hlog2_pos.le
        have h2 : 0 < α - ε / 3 := by linarith only [hε, hε_big]
        dsimp only [Cshift]; positivity
      obtain ⟨k_big, hk_big⟩ := exists_nat_gt (3 * Cshift / ε + 1)
      set N1 : ℕ := max (4 * M0) (2 ^ k_big)
      refine ⟨N1, fun N hN => ?_⟩
      have hN_ge4M0 : 4 * M0 ≤ N := le_trans (le_max_left _ _) hN
      have hN_ge2k : 2 ^ k_big ≤ N := le_trans (le_max_right _ _) hN
      have hex_r : ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r * M0 ≤ N ∧ N < 2 ^ (r + 1) * M0 := by
        have hbound : ∀ m : ℕ, 2 * M0 ≤ m → ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r * M0 ≤ m ∧ m < 2 ^ (r + 1) * M0 := by
          intro m hm
          induction m using Nat.strong_induction_on with
          | h m ih =>
            by_cases hlt : m < 4 * M0
            · exact ⟨1, le_rfl, by omega, by omega⟩
            · obtain ⟨r', hr'1, hr'lo, hr'hi⟩ := ih (m / 2) (by omega) (by omega)
              refine ⟨r' + 1, by omega, ?_, ?_⟩
              · rw [pow_succ, show 2 ^ r' * 2 * M0 = 2 * (2 ^ r' * M0) by ring]; omega
              · rw [pow_succ, show 2 ^ (r' + 1) * 2 * M0 = 2 * (2 ^ (r' + 1) * M0) by ring]; omega
        exact hbound N (by omega)
      obtain ⟨r, hr1, hrlo, hrhi⟩ := hex_r
      have htele_r := htele r hr1
      have hhalf_eq : 2 * (2 ^ (r - 1) * M0) = 2 ^ r * M0 := by
        rw [show 2 * (2 ^ (r - 1) * M0) = 2 ^ ((r - 1) + 1) * M0 by rw [pow_succ]; ring,
            show r - 1 + 1 = r by omega]
      have hub_int := Zsum_le_three_M_add_two_M_dualExcessR Q (2 ^ (r - 1) * M0)
        (Nat.mul_pos (Nat.one_le_pow (r - 1) 2 (by decide)) (by omega)) hQpos hQle
      rw [hhalf_eq] at hub_int
      have hq_ge_d : (dualExcessR Q (2 ^ r * M0) : ℝ) ≤ (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by
        exact_mod_cast dualExcessR_le_quadDualExcessR Q (2 ^ r * M0)
      have hub_real : (Zsum Q (2 ^ r * M0) : ℝ) / ((2 ^ r * M0 : ℕ) : ℝ) ≤
          3 / 2 + (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by
        have hposR : (0 : ℝ) < ((2 ^ r * M0 : ℕ) : ℝ) := by
          have : 0 < 2 ^ r * M0 := Nat.mul_pos (Nat.one_le_pow r 2 (by decide)) (by omega)
          exact_mod_cast this
        have hhalfR : ((2 ^ r * M0 : ℕ) : ℝ) = 2 * ((2 ^ (r - 1) * M0 : ℕ) : ℝ) := by
          exact_mod_cast hhalf_eq.symm
        rw [div_le_iff₀ hposR]
        have h1 : (Zsum Q (2 ^ r * M0) : ℝ) ≤
            3 * ((2 ^ (r - 1) * M0 : ℕ) : ℝ) +
              2 * ((2 ^ (r - 1) * M0 : ℕ) : ℝ) * (dualExcessR Q (2 ^ r * M0) : ℝ) := by
          exact_mod_cast hub_int
        have h2 : 2 * ((2 ^ (r - 1) * M0 : ℕ) : ℝ) * (dualExcessR Q (2 ^ r * M0) : ℝ) ≤
            2 * ((2 ^ (r - 1) * M0 : ℕ) : ℝ) * (quadDualExcessR Q (2 ^ r * M0) : ℝ) :=
          mul_le_mul_of_nonneg_left hq_ge_d (by positivity)
        rw [hhalfR]; linarith only [h1, h2]
      have hsqrt_le : Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) ≤
          1 + (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by
        have hnn : 0 ≤ (quadDualExcessR Q (2 ^ r * M0) : ℝ) := Nat.cast_nonneg _
        have hsq := Real.sq_sqrt hnn
        nlinarith only [hsq, Real.sqrt_nonneg (quadDualExcessR Q (2 ^ r * M0) : ℝ), hnn]
      have hlog_r : Real.log (N : ℝ) / Real.log 2 ≤ (r : ℝ) + Real.log (2 * (M0 : ℝ)) / Real.log 2 := by
        have hNlt : (N : ℝ) < (2 : ℝ) ^ r * (2 * (M0 : ℝ)) := by
          have h1 : (N : ℝ) < ((2 ^ (r + 1) * M0 : ℕ) : ℝ) := by exact_mod_cast hrhi
          have h2 : ((2 ^ (r + 1) * M0 : ℕ) : ℝ) = (2 : ℝ) ^ r * (2 * (M0 : ℝ)) := by
            push_cast; rw [pow_succ]; ring
          linarith only [h1, h2]
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hlog_lt := Real.log_lt_log hNpos hNlt
        rw [Real.log_mul (pow_ne_zero r (by norm_num)) (by positivity), Real.log_pow] at hlog_lt
        have hdiv := div_le_div_of_nonneg_right hlog_lt.le hlog2_pos.le
        have hrhs : ((r : ℝ) * Real.log 2 + Real.log (2 * (M0 : ℝ))) / Real.log 2 =
            (r : ℝ) + Real.log (2 * (M0 : ℝ)) / Real.log 2 := by field_simp [hlog2_pos.ne']
        linarith only [hdiv, hrhs]
      have hlog_big : (3 * Cshift / ε) < Real.log (N : ℝ) / Real.log 2 := by
        have h1 : (k_big : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]
          have hle := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ k_big : ℕ) : ℝ))
            (by exact_mod_cast hN_ge2k : ((2 ^ k_big : ℕ) : ℝ) ≤ (N : ℝ))
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle; linarith only [hle]
        linarith only [hk_big, h1]
      have hCshift_le : Cshift ≤ (ε / 3) * (Real.log (N : ℝ) / Real.log 2) := by
        have h1 := (div_lt_iff₀ hε).mp hlog_big; linarith only [h1]
      have hmonoN : (quadDualExcessR Q (2 ^ r * M0) : ℝ) ≤ (quadDualExcessR Q N : ℝ) := by
        exact_mod_cast quadDualExcessR_mono Q hrlo
      have h1_comb : (1 + δ1) * (quadDualExcessR Q N : ℝ) ≥
          (α - 2 * ε / 3) * (Real.log (N : ℝ) / Real.log 2) := by
        have hzm0 : -((Zsum Q M0 : ℝ) / (M0 : ℝ)) ≤ |(Zsum Q M0 : ℝ) / (M0 : ℝ)| :=
          neg_le_abs ((Zsum Q M0 : ℝ) / (M0 : ℝ))
        have hr_mul : (α - ε / 3) * (Real.log (N : ℝ) / Real.log 2) ≤
            (r : ℝ) * (α - ε / 3) + (Real.log (2 * (M0 : ℝ)) / Real.log 2) * (α - ε / 3) := by
          have := mul_le_mul_of_nonneg_right hlog_r (by linarith only [hε, hε_big] : 0 ≤ α - ε / 3)
          linarith only [this]
        have hδ_mul : δ1 * Real.sqrt (quadDualExcessR Q (2 ^ r * M0) : ℝ) ≤
            δ1 + δ1 * (quadDualExcessR Q (2 ^ r * M0) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsqrt_le hδ1_pos.le; linarith only [this]
        have hq_mul : (1 + δ1) * (quadDualExcessR Q (2 ^ r * M0) : ℝ) ≤
            (1 + δ1) * (quadDualExcessR Q N : ℝ) :=
          mul_le_mul_of_nonneg_left hmonoN (by positivity)
        dsimp only [Cshift] at hCshift_le
        linarith only [htele_r, hub_real, hzm0, hr_mul, hδ_mul, hq_mul, hCshift_le]
      -- (1 + δ1) * (α - ε) = α - ε + ε/3 - ε^2/(3α) ≤ α - 2ε/3
      have hfactor : (1 + δ1) * (α - ε) ≤ α - 2 * ε / 3 := by
        have heq : (1 + δ1) * (α - ε) = α - 2 * ε / 3 - ε ^ 2 / (3 * α) := by
          dsimp only [δ1]; field_simp [hα_pos.ne']; ring
        have hnn : 0 ≤ ε ^ 2 / (3 * α) := by positivity
        linarith only [heq, hnn]
      have hlog_nn : 0 ≤ Real.log (N : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) hlog2_pos.le
      have hmul_f : (1 + δ1) * ((α - ε) * (Real.log (N : ℝ) / Real.log 2)) ≤
          (1 + δ1) * (quadDualExcessR Q N : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hfactor hlog_nn
        linarith only [h1, h1_comb]
      exact le_of_mul_le_mul_left hmul_f (by positivity : (0 : ℝ) < 1 + δ1)

-- ============================================================================
-- TEIL 2 (ZIEL 4C-2B): REKURSIVE 2-SCHRITT-KOMPOSITIONS-KOLLISIONSUNGLEICHUNG
-- ============================================================================

/-- Elementares 5.-Potenz-Teleskop (0 Analysis, 0 Integrale):
Für jedes `α > 0` und jede endliche Menge `V ⊆ ℕ≥1` gilt strikt
`∑ v ∈ V, (max (1 - α * v) 0) ^ 4 < 1 / (5 * α)`. -/
private lemma sum_fourth_pow_pos_part_lt_inv_five_alpha
    (V : Finset ℕ) (hV : ∀ v ∈ V, 1 ≤ v) (α : ℝ) (hα : 0 < α) :
    ∑ v ∈ V, (max (1 - α * (v : ℝ)) 0) ^ 4 < 1 / (5 * α) := by
  set K : ℕ := Nat.floor (1 / α)
  -- Alle Terme mit v > K verschwinden
  have hzero : ∀ v ∈ V, K < v → (max (1 - α * (v : ℝ)) 0) ^ 4 = 0 := by
    intro v _ hgt
    have hlt : 1 / α < (v : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
    have h1 : 1 < α * (v : ℝ) := by
      have := (div_lt_iff₀ hα).mp hlt; linarith only [this]
    rw [max_eq_right (by linarith only [h1])]; norm_num
  have hsub_sum : ∑ v ∈ V, (max (1 - α * (v : ℝ)) 0) ^ 4 ≤
      ∑ v ∈ Finset.Icc 1 K, (1 - α * (v : ℝ)) ^ 4 := by
    have hflt : ∑ v ∈ V, (max (1 - α * (v : ℝ)) 0) ^ 4 =
        ∑ v ∈ V.filter (fun v => v ≤ K), (max (1 - α * (v : ℝ)) 0) ^ 4 := by
      rw [← Finset.sum_filter_add_sum_filter_not V (fun v => v ≤ K)]
      have h0 : ∑ v ∈ V.filter (fun v => ¬ v ≤ K), (max (1 - α * (v : ℝ)) 0) ^ 4 = 0 :=
        Finset.sum_eq_zero fun v hv => by
          simp only [Finset.mem_filter] at hv; exact hzero v hv.1 (by omega)
      linarith only [h0]
    rw [hflt]
    have hcongr : ∑ v ∈ V.filter (fun v => v ≤ K), (max (1 - α * (v : ℝ)) 0) ^ 4 =
        ∑ v ∈ V.filter (fun v => v ≤ K), (1 - α * (v : ℝ)) ^ 4 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [Finset.mem_filter] at hv
      have hle : (v : ℝ) ≤ 1 / α := le_trans (by exact_mod_cast hv.2) (Nat.floor_le (by positivity))
      have h1 : α * (v : ℝ) ≤ 1 := by
        have := (le_div_iff₀ hα).mp hle; linarith only [this]
      rw [max_eq_left (by linarith only [h1])]
    rw [hcongr]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro v hv; simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
    exact ⟨hV v hv.1, hv.2⟩
  -- Striktes Teleskop auf [1..K]
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0] at hsub_sum
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.sum_empty] at hsub_sum
    have hpos : 0 < 1 / (5 * α) := by positivity
    linarith only [hsub_sum, hpos]
  · have htele : ∀ m : ℕ, 1 ≤ m → m ≤ K →
        5 * α * ∑ v ∈ Finset.Icc 1 m, (1 - α * (v : ℝ)) ^ 4 < 1 - (1 - α * (m : ℝ)) ^ 5 := by
      intro m hm1 hmK
      induction m with
      | zero => omega
      | succ k ih =>
        have hu_nn : 0 ≤ 1 - α * ((k + 1 : ℕ) : ℝ) := by
          have hle : ((k + 1 : ℕ) : ℝ) ≤ 1 / α :=
            le_trans (by exact_mod_cast hmK) (Nat.floor_le (by positivity))
          have h1 := (le_div_iff₀ hα).mp hle; linarith only [h1]
        have hstep_strict : ∀ u : ℝ, 0 ≤ u → 5 * α * u ^ 4 < (u + α) ^ 5 - u ^ 5 := by
          intro u hu
          have hexp : (u + α) ^ 5 - u ^ 5 - 5 * α * u ^ 4 =
              10 * α ^ 2 * u ^ 3 + 10 * α ^ 3 * u ^ 2 + 5 * α ^ 4 * u + α ^ 5 := by ring
          have h1 : 0 ≤ 10 * α ^ 2 * u ^ 3 := by positivity
          have h2 : 0 ≤ 10 * α ^ 3 * u ^ 2 := by positivity
          have h3 : 0 ≤ 5 * α ^ 4 * u := by positivity
          have h4 : 0 < α ^ 5 := pow_pos hα 5
          linarith only [hexp, h1, h2, h3, h4]
        rcases k with _ | j
        · simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one]
          have hs := hstep_strict (1 - α) (by simpa using hu_nn)
          have hadd : (1 - α) + α = 1 := by ring
          rw [hadd] at hs; norm_num at hs; linarith only [hs]
        · have hsplit : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hni : j + 2 ∉ Finset.Icc 1 (j + 1) := by simp
          rw [hsplit, Finset.sum_insert hni, mul_add]
          have hih := ih (by omega) (by omega)
          have hs := hstep_strict (1 - α * ((j + 2 : ℕ) : ℝ)) hu_nn
          have hadd : (1 - α * ((j + 2 : ℕ) : ℝ)) + α = 1 - α * ((j + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hadd] at hs
          linarith only [hih, hs]
    have hK := htele K hKpos le_rfl
    have hKnn : 0 ≤ 1 - α * (K : ℝ) := by
      have hle : (K : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
      have h1 := (le_div_iff₀ hα).mp hle; linarith only [h1]
    have hK5 : 0 ≤ (1 - α * (K : ℝ)) ^ 5 := pow_nonneg hKnn 5
    have hlt1 : 5 * α * ∑ v ∈ Finset.Icc 1 K, (1 - α * (v : ℝ)) ^ 4 < 1 := by
      linarith only [hK, hK5]
    have hlt_div : ∑ v ∈ Finset.Icc 1 K, (1 - α * (v : ℝ)) ^ 4 < 1 / (5 * α) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 5 * α)]; linarith only [hlt1]
    exact lt_of_le_of_lt hsub_sum hlt_div

/-- Elementare 2-Schritt-AM-GM ohne `sqrt` / `rpow`:
Aus `M^2 ≤ c * T` und `t, M, c, T ≥ 0`, `β, γ > 0` folgt
`t * M ≤ t^4 / (4 β γ) + γ / (4 β) * c^2 + β / 2 * T`. -/
private lemma twostep_amgm_no_sqrt {t M c T β γ : ℝ}
    (_ht : 0 ≤ t) (_hM : 0 ≤ M) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hβ : 0 < β) (hγ : 0 < γ) (hCS : M ^ 2 ≤ c * T) :
    t * M ≤ t ^ 4 / (4 * β * γ) + γ / (4 * β) * c ^ 2 + β / 2 * T := by
  have h1 : 2 * t * M ≤ t ^ 2 * c / β + β * T := by
    have hrhs_nn : 0 ≤ t ^ 2 * c / β + β * T := by positivity
    have hsq : (2 * t * M) ^ 2 ≤ (t ^ 2 * c / β + β * T) ^ 2 := by
      have hid : (t ^ 2 * c / β + β * T) ^ 2 - (2 * t * M) ^ 2 =
          (t ^ 2 * c / β - β * T) ^ 2 + 4 * t ^ 2 * (c * T - M ^ 2) := by
        field_simp [hβ.ne']; ring
      have hnn1 : 0 ≤ (t ^ 2 * c / β - β * T) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ 4 * t ^ 2 * (c * T - M ^ 2) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hCS)
      linarith only [hid, hnn1, hnn2]
    nlinarith only [hsq, hrhs_nn]
  have h2 : t ^ 2 * c ≤ t ^ 4 / (2 * γ) + γ / 2 * c ^ 2 := by
    have hid : 2 * γ * (t ^ 4 / (2 * γ) + γ / 2 * c ^ 2 - t ^ 2 * c) = (t ^ 2 - γ * c) ^ 2 := by
      field_simp [hγ.ne']; ring
    have hnn : 0 ≤ 2 * γ * (t ^ 4 / (2 * γ) + γ / 2 * c ^ 2 - t ^ 2 * c) := by
      rw [hid]; exact sq_nonneg _
    nlinarith only [hnn, hγ]
  have h2div : t ^ 2 * c / β ≤ t ^ 4 / (2 * β * γ) + γ / (2 * β) * c ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right h2 hβ.le
    have hr : (t ^ 4 / (2 * γ) + γ / 2 * c ^ 2) / β = t ^ 4 / (2 * β * γ) + γ / (2 * β) * c ^ 2 := by
      field_simp [hβ.ne', hγ.ne']
    linarith only [hdiv, hr]
  have hhalf : (t ^ 4 / (2 * β * γ) + γ / (2 * β) * c ^ 2 + β * T) / 2 =
      t ^ 4 / (4 * β * γ) + γ / (4 * β) * c ^ 2 + β / 2 * T := by ring
  linarith only [h1, h2div, hhalf]

/-- **Satz 4C-2B.2a (Universelle strikte 2-Schritt-Kompositions-Kollisionsungleichung, 0 Fehlerterm):**
Für jede nichtleere endliche Menge `I` (`A = |I| ≥ 1`), jede Abbildung `g : I → [1..N]` und jede
positive Funktion `f : [1..N] → ℕ≥1` gilt strikt und asymptotisch scharf (Verhältnis `→ 1`):
`256 * A^5 < 625 * (∑ k ∈ I, f (g k)) * S_2(g, I)^2 * S_2(f, [1..N])`. -/
theorem thm_4C2B_universal_twostep_composition_collision
    (I : Finset ℕ) (N : ℕ) (g f : ℕ → ℕ)
    (hA : 1 ≤ I.card)
    (hg : ∀ k ∈ I, 1 ≤ g k ∧ g k ≤ N)
    (hf : ∀ j ∈ Finset.Icc 1 N, 1 ≤ f j) :
    256 * I.card ^ 5 <
      625 * (∑ k ∈ I, f (g k)) * (collS2 I g) ^ 2 * collS2 (Finset.Icc 1 N) f := by
  set J := Finset.Icc 1 N
  set V := J.image f
  let cg : ℕ → ℕ := fun j => (I.filter (fun k => g k = j)).card
  let cf : ℕ → ℕ := fun v => (J.filter (fun j => f j = v)).card
  let Mv : ℕ → ℕ := fun v => ∑ j ∈ J.filter (fun j => f j = v), cg j
  let Tv : ℕ → ℕ := fun v => ∑ j ∈ J.filter (fun j => f j = v), cg j ^ 2
  set A : ℕ := I.card
  set W : ℕ := ∑ k ∈ I, f (g k)
  set Sg : ℕ := collS2 I g
  set Sf : ℕ := collS2 J f
  -- Exakte Faser-Identitäten
  have hsum_cg : ∑ j ∈ J, cg j = A := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := I) (t := J) (g := g) (f := fun _ => (1 : ℕ))
      (fun k hk => Finset.mem_Icc.mpr (hg k hk))
    simpa [cg, A] using h1
  have hsum_Mv : ∑ v ∈ V, Mv v = A := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := J) (t := V) (g := f) (f := cg)
      (fun j hj => Finset.mem_image_of_mem f hj)
    rw [← hsum_cg]; exact h1
  have hsum_vMv : ∑ v ∈ V, v * Mv v = W := by
    have h1 : ∑ v ∈ V, v * Mv v = ∑ j ∈ J, f j * cg j := by
      have h2 := Finset.sum_fiberwise_of_maps_to (s := J) (t := V) (g := f) (f := fun j => f j * cg j)
        (fun j hj => Finset.mem_image_of_mem f hj)
      rw [← h2]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [Mv]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    have h3 : ∑ j ∈ J, f j * cg j = W := by
      have h4 := Finset.sum_fiberwise_of_maps_to (s := I) (t := J) (g := g) (f := fun k => f (g k))
        (fun k hk => Finset.mem_Icc.mpr (hg k hk))
      dsimp only [W]; rw [← h4]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : ∑ k ∈ I.filter (fun k => g k = j), f (g k) =
          ∑ _k ∈ I.filter (fun k => g k = j), f j :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h3]
  have hsum_Tv : ∑ v ∈ V, Tv v = Sg := by
    have h1 : ∑ v ∈ V, Tv v = ∑ j ∈ J, cg j ^ 2 :=
      Finset.sum_fiberwise_of_maps_to (s := J) (t := V) (g := f) (f := fun j => cg j ^ 2)
        (fun j hj => Finset.mem_image_of_mem f hj)
    have hsub : I.image g ⊆ J := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      exact Finset.mem_Icc.mpr (hg k hk)
    have h2 : ∑ j ∈ J, cg j ^ 2 = ∑ j ∈ I.image g, cg j ^ 2 := by
      symm; refine Finset.sum_subset hsub fun j _ hj_not => ?_
      have hc0 : cg j = 0 := by
        dsimp only [cg]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk hgk; exact hj_not (Finset.mem_image.mpr ⟨k, hk, hgk⟩)
      simp [hc0]
    rw [h1, h2]; rfl
  have hsum_cf2 : ∑ v ∈ V, cf v ^ 2 = Sf := rfl
  -- Positivität von A, W, Sg, Sf
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hgk0 : g k0 ∈ J := Finset.mem_Icc.mpr (hg k0 hk0)
  have hW_pos : 1 ≤ W := le_trans (hf (g k0) hgk0)
    (Finset.single_le_sum (f := fun k => f (g k)) (fun _ _ => Nat.zero_le _) hk0)
  have hSg_pos : 1 ≤ Sg := by
    have hle : A ≤ Sg := by
      rw [← hsum_cg, ← hsum_Tv]
      have h1 : ∑ j ∈ J, cg j = ∑ v ∈ V, Mv v := hsum_cg.trans hsum_Mv.symm
      rw [h1]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => ?_
      simpa [sq] using Nat.le_mul_self (cg j)
    omega
  have hSf_pos : 1 ≤ Sf := by
    have hv0 : f (g k0) ∈ V := Finset.mem_image_of_mem f hgk0
    have hc1 : 1 ≤ cf (f (g k0)) :=
      Finset.card_pos.mpr ⟨g k0, Finset.mem_filter.mpr ⟨hgk0, rfl⟩⟩
    have hc2 : 1 ≤ cf (f (g k0)) ^ 2 := by nlinarith only [hc1]
    exact le_trans hc2 (Finset.single_le_sum (f := fun v => cf v ^ 2) (fun _ _ => Nat.zero_le _) hv0)
  -- Faserweises Cauchy-Schwarz: Mv^2 ≤ cf * Tv
  have hCS_v : ∀ v ∈ V, (Mv v : ℝ) ^ 2 ≤ (cf v : ℝ) * (Tv v : ℝ) := by
    intro v _
    have h1 := cauchy_schwarz_finset (J.filter (fun j => f j = v))
      (fun _ => (1 : ℝ)) (fun j => (cg j : ℝ))
    have hcard : ∑ _j ∈ J.filter (fun j => f j = v), (1 : ℝ) ^ 2 = (cf v : ℝ) := by
      simp [cf]
    have hM : ∑ j ∈ J.filter (fun j => f j = v), (1 : ℝ) * (cg j : ℝ) = (Mv v : ℝ) := by
      dsimp only [Mv]; push_cast; simp
    have hT : ∑ j ∈ J.filter (fun j => f j = v), (cg j : ℝ) ^ 2 = (Tv v : ℝ) := by
      dsimp only [Tv]; push_cast; rfl
    rw [hcard, hM, hT] at h1; exact h1
  -- Explizite rationale Parameter α, β, γ > 0
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hSgR : (0 : ℝ) < (Sg : ℝ) := by exact_mod_cast (show 0 < Sg by omega)
  have hSfR : (0 : ℝ) < (Sf : ℝ) := by exact_mod_cast (show 0 < Sf by omega)
  set α : ℝ := (A : ℝ) / (5 * (W : ℝ))
  set β : ℝ := 4 * (A : ℝ) / (5 * (Sg : ℝ))
  set γ : ℝ := 16 * (A : ℝ) ^ 2 / (25 * (Sg : ℝ) * (Sf : ℝ))
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have hγ : 0 < γ := by positivity
  -- Punktweise Schranke für jedes v ∈ V
  have hpt : ∀ v ∈ V, (Mv v : ℝ) ≤
      α * ((v : ℝ) * (Mv v : ℝ)) +
      (max (1 - α * (v : ℝ)) 0) ^ 4 / (4 * β * γ) +
      γ / (4 * β) * (cf v : ℝ) ^ 2 +
      β / 2 * (Tv v : ℝ) := by
    intro v hv
    have h1 : (Mv v : ℝ) ≤ α * ((v : ℝ) * (Mv v : ℝ)) + max (1 - α * (v : ℝ)) 0 * (Mv v : ℝ) := by
      have hle : (1 : ℝ) ≤ α * (v : ℝ) + max (1 - α * (v : ℝ)) 0 := by
        have := le_max_left (1 - α * (v : ℝ)) 0; linarith only [this]
      have hm := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (Mv v))
      linarith only [hm]
    have h2 := twostep_amgm_no_sqrt (le_max_right (1 - α * (v : ℝ)) 0) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hβ hγ (hCS_v v hv)
    linarith only [h1, h2]
  have hsum_le := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum_le
  have hMvR : ∑ v ∈ V, (Mv v : ℝ) = (A : ℝ) := by exact_mod_cast hsum_Mv
  have hWR_eq : ∑ v ∈ V, (v : ℝ) * (Mv v : ℝ) = (W : ℝ) := by exact_mod_cast hsum_vMv
  have hTvR : ∑ v ∈ V, (Tv v : ℝ) = (Sg : ℝ) := by exact_mod_cast hsum_Tv
  have hcf2R : ∑ v ∈ V, (cf v : ℝ) ^ 2 = (Sf : ℝ) := by exact_mod_cast hsum_cf2
  rw [hMvR, hWR_eq, hTvR, hcf2R] at hsum_le
  have hV_pos : ∀ v ∈ V, 1 ≤ v := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact hf j hj
  have htele := sum_fourth_pow_pos_part_lt_inv_five_alpha V hV_pos α hα
  have hdiv_lt : (∑ v ∈ V, (max (1 - α * (v : ℝ)) 0) ^ 4) / (4 * β * γ) <
      (1 / (5 * α)) / (4 * β * γ) := div_lt_div_of_pos_right htele (by positivity)
  have hterm_W : α * (W : ℝ) = (A : ℝ) / 5 := by dsimp only [α]; field_simp [hWR.ne']
  have hterm_Sg : β / 2 * (Sg : ℝ) = 2 * (A : ℝ) / 5 := by dsimp only [β]; field_simp [hSgR.ne']; ring
  have hterm_Sf : γ / (4 * β) * (Sf : ℝ) = (A : ℝ) / 5 := by
    dsimp only [β, γ]; field_simp [hAR.ne', hSgR.ne', hSfR.ne']; ring
  have hterm_main : (1 / (5 * α)) / (4 * β * γ) =
      125 * (W : ℝ) * (Sg : ℝ) ^ 2 * (Sf : ℝ) / (256 * (A : ℝ) ^ 4) := by
    dsimp only [α, β, γ]; field_simp [hAR.ne', hWR.ne', hSgR.ne', hSfR.ne']; ring
  have hA_lt : (A : ℝ) / 5 < 125 * (W : ℝ) * (Sg : ℝ) ^ 2 * (Sf : ℝ) / (256 * (A : ℝ) ^ 4) := by
    linarith only [hsum_le, hdiv_lt, hterm_W, hterm_Sg, hterm_Sf, hterm_main]
  have hreal : 256 * (A : ℝ) ^ 5 < 625 * (W : ℝ) * (Sg : ℝ) ^ 2 * (Sf : ℝ) := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 256 * (A : ℝ) ^ 4)).mp hA_lt
    linarith only [hmul]
  exact_mod_cast hreal

/-- Monotonie von `collS2` unter Injektion in den Zielbereich (`g(k) = h(φ(k)) + d`). -/
private lemma collS2_le_of_inj_shift
    (I J : Finset ℕ) (g h : ℕ → ℕ) (φ : ℕ → ℕ) (d : ℕ)
    (hφ_maps : ∀ k ∈ I, φ k ∈ J)
    (hφ_inj : Set.InjOn φ (I : Set ℕ))
    (hgh : ∀ k ∈ I, g k = h (φ k) + d) :
    collS2 I g ≤ collS2 J h := by
  dsimp only [collS2]
  have hcard_le : ∀ v ∈ I.image g,
      (I.filter (fun k => g k = v)).card ≤ (J.filter (fun j => h j = v - d)).card := by
    intro v _
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter] at hk ⊢
      refine ⟨hφ_maps k hk.1, ?_⟩
      have := hgh k hk.1; omega
    · intro x hx y hy hxy
      exact hφ_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have himg_maps : ∀ v ∈ I.image g, v - d ∈ J.image h := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have := hgh k hk
    exact Finset.mem_image.mpr ⟨φ k, hφ_maps k hk, by omega⟩
  have himg_inj : Set.InjOn (fun v => v - d) (I.image g : Set ℕ) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨ky, hky, rfl⟩
    have hx_eq := hgh kx hkx; have hy_eq := hgh ky hky
    dsimp only at hxy; omega
  calc ∑ v ∈ I.image g, (I.filter (fun k => g k = v)).card ^ 2
      ≤ ∑ v ∈ I.image g, (J.filter (fun j => h j = v - d)).card ^ 2 :=
        Finset.sum_le_sum fun v hv => Nat.pow_le_pow_left (hcard_le v hv) 2
    _ = ∑ u ∈ (I.image g).image (fun v => v - d), (J.filter (fun j => h j = u)).card ^ 2 :=
        (Finset.sum_image (f := fun u => (J.filter (fun j => h j = u)).card ^ 2) himg_inj).symm
    _ ≤ ∑ u ∈ J.image h, (J.filter (fun j => h j = u)).card ^ 2 :=
        Finset.sum_le_sum_of_subset fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩; exact himg_maps v hv

/-- **Satz 4C-2B.2b (Direkte Hofstadter-Rekursions-Kopplung, Form I, Form II & `S_Q`-Elimination):**
Für jede legale Hofstadter-Lösung `Q` auf `[1..N]` (`N ≥ 3`) mit `S_Q := ∑_{k=1}^N Q(k)`,
`S_2(Q) := collS2 [1..N] Q` und `S_2(R') := collS2 [1..N] R'` gelten:
1. **(Form I, `f = Q`):** `512 (N - 2)^5 < 625 (S_Q - 2) · S_2(R')^2 · S_2(Q)`,
2. **(Exakte Dual-Rekursions-Identität):** `3 S_Q + ∑_{n=3}^N (R'(a_n) + R'(b_n)) = N(N + 3) + 2 Q(N) + Q(N - 1) - 7`,
3. **(Form II, `f = R'`):** `512 (N - 2)^5 < 625 (N(N + 3) + 2 Q(N) + Q(N - 1) - 7 - 3 S_Q) · S_2(R')^3`,
4. **(Elimination von `S_Q`):**
   `512 (N - 2)^5 (3 S_2(R') + S_2(Q)) < 625 (N(N + 3) + 2 Q(N) + Q(N - 1) - 13) · S_2(R')^3 · S_2(Q)`. -/
theorem thm_4C2B_hofstadter_recursive_collision_forms
    (Q : ℕ → ℕ) (N : ℕ) (hN : 3 ≤ N)
    (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → n ≤ N → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    let SQ := ∑ k ∈ Finset.Icc 1 N, Q k
    let W' := ∑ n ∈ Finset.Icc 3 N, (Rshift Q (n - Q (n - 1)) + Rshift Q (n - Q (n - 2)))
    let S2Q := collS2 (Finset.Icc 1 N) Q
    let S2R := collS2 (Finset.Icc 1 N) (Rshift Q)
    512 * (N - 2) ^ 5 < 625 * (SQ - 2) * S2R ^ 2 * S2Q ∧
    3 * SQ + W' = N * (N + 3) + 2 * Q N + Q (N - 1) - 7 ∧
    512 * (N - 2) ^ 5 < 625 * W' * S2R ^ 3 ∧
    512 * (N - 2) ^ 5 * (3 * S2R + S2Q) <
      625 * (N * (N + 3) + 2 * Q N + Q (N - 1) - 13) * S2R ^ 3 * S2Q := by
  intro SQ W' S2Q S2R
  have hQle : ∀ k, 1 ≤ k → k ≤ N → Q k ≤ k := by
    intro k hk1 hkN
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    have := (hQleg k (by omega) hkN).2.1; omega
  have hQpos : ∀ k, 1 ≤ k → k ≤ N → 1 ≤ Q k := by
    intro k hk1 hkN
    by_cases h1 : k = 1; · subst h1; omega
    by_cases h2 : k = 2; · subst h2; omega
    exact (hQleg k (by omega) hkN).1
  have hIcard : (Finset.Icc 3 N).card = N - 2 := by rw [Nat.card_Icc]; omega
  have ha_rng : ∀ n ∈ Finset.Icc 3 N, 1 ≤ n - Q (n - 1) ∧ n - Q (n - 1) ≤ N := by
    intro n hn; simp only [Finset.mem_Icc] at hn
    have := hQle (n - 1) (by omega) (by omega); have := hQpos (n - 1) (by omega) (by omega); omega
  have hb_rng : ∀ n ∈ Finset.Icc 3 N, 1 ≤ n - Q (n - 2) ∧ n - Q (n - 2) ≤ N := by
    intro n hn; simp only [Finset.mem_Icc] at hn
    have := hQle (n - 2) (by omega) (by omega); have := hQpos (n - 2) (by omega) (by omega); omega
  have hR_pos : ∀ j ∈ Finset.Icc 1 N, 1 ≤ Rshift Q j := by
    intro j hj; simp only [Finset.mem_Icc] at hj; have := hQle j hj.1 hj.2; dsimp only [Rshift]; omega
  have hSa_le : collS2 (Finset.Icc 3 N) (fun n => n - Q (n - 1)) ≤ S2R := by
    refine collS2_le_of_inj_shift (Finset.Icc 3 N) (Finset.Icc 1 N)
      (fun n => n - Q (n - 1)) (Rshift Q) (fun n => n - 1) 0 ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp only at hxy; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn
      have := hQle (n - 1) (by omega) (by omega); dsimp only [Rshift]; omega
  have hSb_le : collS2 (Finset.Icc 3 N) (fun n => n - Q (n - 2)) ≤ S2R := by
    refine collS2_le_of_inj_shift (Finset.Icc 3 N) (Finset.Icc 1 N)
      (fun n => n - Q (n - 2)) (Rshift Q) (fun n => n - 2) 1 ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp only at hxy; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn
      have := hQle (n - 2) (by omega) (by omega); dsimp only [Rshift]; omega
  -- Form I (f = Q)
  have hI_a := thm_4C2B_universal_twostep_composition_collision (Finset.Icc 3 N) N
    (fun n => n - Q (n - 1)) Q (by rw [hIcard]; omega) ha_rng (fun j hj => hQpos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have hI_b := thm_4C2B_universal_twostep_composition_collision (Finset.Icc 3 N) N
    (fun n => n - Q (n - 2)) Q (by rw [hIcard]; omega) hb_rng (fun j hj => hQpos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  rw [hIcard] at hI_a hI_b
  have hI_a' : 256 * (N - 2) ^ 5 < 625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 1))) * S2R ^ 2 * S2Q := by
    calc 256 * (N - 2) ^ 5
        < 625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 1))) *
            (collS2 (Finset.Icc 3 N) (fun n => n - Q (n - 1))) ^ 2 * S2Q := hI_a
      _ ≤ 625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 1))) * S2R ^ 2 * S2Q :=
          Nat.mul_le_mul_right S2Q (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSa_le 2))
  have hI_b' : 256 * (N - 2) ^ 5 < 625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 2))) * S2R ^ 2 * S2Q := by
    calc 256 * (N - 2) ^ 5
        < 625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 2))) *
            (collS2 (Finset.Icc 3 N) (fun n => n - Q (n - 2))) ^ 2 * S2Q := hI_b
      _ ≤ 625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 2))) * S2R ^ 2 * S2Q :=
          Nat.mul_le_mul_right S2Q (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSb_le 2))
  have hSQ_tail : (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 1))) +
      (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 2))) = SQ - 2 := by
    rw [← Finset.sum_add_distrib]
    have hrec_sum : ∑ n ∈ Finset.Icc 3 N, (Q (n - Q (n - 1)) + Q (n - Q (n - 2))) =
        ∑ n ∈ Finset.Icc 3 N, Q n :=
      Finset.sum_congr rfl fun n hn => ((hQleg n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).2.2).symm
    rw [hrec_sum]
    have hs := sum_Icc_split_nat Q 1 2 N (by omega) (by omega)
    rw [show (2 + 1 : ℕ) = 3 by rfl] at hs
    have h12 : ∑ k ∈ Finset.Icc 1 2, Q k = 2 := by
      have : Finset.Icc 1 2 = {1, 2} := by decide
      rw [this, Finset.sum_pair (by decide), hQ1, hQ2]
    dsimp only [SQ]; omega
  have hFormI : 512 * (N - 2) ^ 5 < 625 * (SQ - 2) * S2R ^ 2 * S2Q := by
    have hadd := Nat.add_lt_add hI_a' hI_b'
    have hl : 256 * (N - 2) ^ 5 + 256 * (N - 2) ^ 5 = 512 * (N - 2) ^ 5 := by ring
    have hr : 625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 1))) * S2R ^ 2 * S2Q +
        625 * (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 2))) * S2R ^ 2 * S2Q =
        625 * ((∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 1))) +
               (∑ n ∈ Finset.Icc 3 N, Q (n - Q (n - 2)))) * S2R ^ 2 * S2Q := by ring
    rw [hl, hr, hSQ_tail] at hadd; exact hadd
  -- Exakte Dual-Rekursions-Identität
  have hDualId : 3 * SQ + W' = N * (N + 3) + 2 * Q N + Q (N - 1) - 7 := by
    have hpt : ∀ n ∈ Finset.Icc 3 N,
        Q n + Q (n - 1) + Q (n - 2) + (Rshift Q (n - Q (n - 1)) + Rshift Q (n - Q (n - 2))) = 2 * n + 2 := by
      intro n hn; simp only [Finset.mem_Icc] at hn
      have hrec := (hQleg n hn.1 hn.2).2.2
      have ha := ha_rng n (Finset.mem_Icc.mpr hn); have hb := hb_rng n (Finset.mem_Icc.mpr hn)
      have hqa := hQle (n - Q (n - 1)) ha.1 ha.2; have hqb := hQle (n - Q (n - 2)) hb.1 hb.2
      have hq1 := hQle (n - 1) (by omega) (by omega); have hq2 := hQle (n - 2) (by omega) (by omega)
      dsimp only [Rshift]; omega
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hsum
    have hsum_n : ∑ n ∈ Finset.Icc 3 N, Q n + 2 = SQ := by
      have hs := sum_Icc_split_nat Q 1 2 N (by omega) (by omega)
      rw [show (2 + 1 : ℕ) = 3 by rfl] at hs
      have h12 : ∑ k ∈ Finset.Icc 1 2, Q k = 2 := by
        have : Finset.Icc 1 2 = {1, 2} := by decide
        rw [this, Finset.sum_pair (by decide), hQ1, hQ2]
      dsimp only [SQ]; omega
    have hsum_n1 : ∑ n ∈ Finset.Icc 3 N, Q (n - 1) + Q N + 1 = SQ := by
      rw [sum_Icc_shift_nat Q 3 N 1 (by omega) (by omega), show (3 - 1 : ℕ) = 2 by rfl]
      have h1 := sum_Icc_split_nat Q 1 (N - 1) N (by omega) (by omega)
      have h2 := sum_Icc_split_nat Q 1 1 (N - 1) (by omega) (by omega)
      rw [show N - 1 + 1 = N by omega] at h1
      rw [show (1 + 1 : ℕ) = 2 by rfl] at h2
      simp only [Finset.Icc_self, Finset.sum_singleton, hQ1] at h1 h2
      dsimp only [SQ]; omega
    have hsum_n2 : ∑ n ∈ Finset.Icc 3 N, Q (n - 2) + Q N + Q (N - 1) = SQ := by
      rw [sum_Icc_shift_nat Q 3 N 2 (by omega) (by omega), show (3 - 2 : ℕ) = 1 by rfl]
      have h1 := sum_Icc_split_nat Q 1 (N - 1) N (by omega) (by omega)
      have h2 := sum_Icc_split_nat Q 1 (N - 2) (N - 1) (by omega) (by omega)
      rw [show N - 1 + 1 = N by omega] at h1
      rw [show N - 2 + 1 = N - 1 by omega] at h2
      simp only [Finset.Icc_self, Finset.sum_singleton] at h1 h2
      dsimp only [SQ]; omega
    have hlin : 2 * ∑ n ∈ Finset.Icc 3 N, n = N * (N + 1) - 6 := by
      have hs := sum_Icc_split_nat (fun k => k) 1 2 N (by omega) (by omega)
      dsimp only at hs; rw [show (2 + 1 : ℕ) = 3 by rfl] at hs
      have h12 : ∑ k ∈ Finset.Icc 1 2, k = 3 := by decide
      have htot := two_mul_sum_Icc_nat N
      omega
    have h2cnt : (N + 1 - 3) * 2 = 2 * N - 4 := by omega
    have hNN : N * (N + 3) = N * (N + 1) + 2 * N := by ring
    dsimp only [W'] at hsum ⊢
    have hW_eq : ∑ n ∈ Finset.Icc 3 N, (Rshift Q (n - Q (n - 1)) + Rshift Q (n - Q (n - 2))) =
        (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 1))) +
        (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 2))) := Finset.sum_add_distrib
    rw [← Finset.mul_sum, hlin, h2cnt] at hsum
    have hNge : 12 ≤ N * (N + 1) := by nlinarith only [hN]
    omega
  -- Form II (f = R')
  have hII_a := thm_4C2B_universal_twostep_composition_collision (Finset.Icc 3 N) N
    (fun n => n - Q (n - 1)) (Rshift Q) (by rw [hIcard]; omega) ha_rng hR_pos
  have hII_b := thm_4C2B_universal_twostep_composition_collision (Finset.Icc 3 N) N
    (fun n => n - Q (n - 2)) (Rshift Q) (by rw [hIcard]; omega) hb_rng hR_pos
  rw [hIcard] at hII_a hII_b
  have hII_a' : 256 * (N - 2) ^ 5 < 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 1))) * S2R ^ 3 := by
    calc 256 * (N - 2) ^ 5
        < 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 1))) *
            (collS2 (Finset.Icc 3 N) (fun n => n - Q (n - 1))) ^ 2 * S2R := hII_a
      _ ≤ 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 1))) * S2R ^ 2 * S2R :=
          Nat.mul_le_mul_right S2R (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSa_le 2))
      _ = 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 1))) * S2R ^ 3 := by ring
  have hII_b' : 256 * (N - 2) ^ 5 < 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 2))) * S2R ^ 3 := by
    calc 256 * (N - 2) ^ 5
        < 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 2))) *
            (collS2 (Finset.Icc 3 N) (fun n => n - Q (n - 2))) ^ 2 * S2R := hII_b
      _ ≤ 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 2))) * S2R ^ 2 * S2R :=
          Nat.mul_le_mul_right S2R (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSb_le 2))
      _ = 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 2))) * S2R ^ 3 := by ring
  have hFormII : 512 * (N - 2) ^ 5 < 625 * W' * S2R ^ 3 := by
    have hadd := Nat.add_lt_add hII_a' hII_b'
    have hl : 256 * (N - 2) ^ 5 + 256 * (N - 2) ^ 5 = 512 * (N - 2) ^ 5 := by ring
    have hr : 625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 1))) * S2R ^ 3 +
        625 * (∑ n ∈ Finset.Icc 3 N, Rshift Q (n - Q (n - 2))) * S2R ^ 3 =
        625 * W' * S2R ^ 3 := by dsimp only [W']; rw [Finset.sum_add_distrib]; ring
    rw [hl, hr] at hadd; exact hadd
  -- Elimination von SQ: 3 * S2R * FormI + S2Q * FormII
  have hS2Q_pos : 0 < S2Q := by
    have : 1 ≤ S2Q := by
      have h1 : Q 1 ∈ (Finset.Icc 1 N).image Q := Finset.mem_image_of_mem Q (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hc : 1 ≤ ((Finset.Icc 1 N).filter (fun k => Q k = Q 1)).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
      exact le_trans (by nlinarith only [hc]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1)
    omega
  have hS2R_pos : 0 < S2R := by
    have : 1 ≤ S2R := by
      have h1 : Rshift Q 1 ∈ (Finset.Icc 1 N).image (Rshift Q) :=
        Finset.mem_image_of_mem (Rshift Q) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hc : 1 ≤ ((Finset.Icc 1 N).filter (fun k => Rshift Q k = Rshift Q 1)).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
      exact le_trans (by nlinarith only [hc]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1)
    omega
  have hSQ_ge2 : 2 ≤ SQ := by
    have hs := sum_Icc_split_nat Q 1 2 N (by omega) (by omega)
    rw [show (2 + 1 : ℕ) = 3 by rfl] at hs
    have h12 : ∑ k ∈ Finset.Icc 1 2, Q k = 2 := by
      have : Finset.Icc 1 2 = {1, 2} := by decide
      rw [this, Finset.sum_pair (by decide), hQ1, hQ2]
    dsimp only [SQ]; omega
  have hElim : 512 * (N - 2) ^ 5 * (3 * S2R + S2Q) <
      625 * (N * (N + 3) + 2 * Q N + Q (N - 1) - 13) * S2R ^ 3 * S2Q := by
    have h1 := Nat.mul_lt_mul_of_pos_right hFormI (show 0 < 3 * S2R by omega)
    have h2 := Nat.mul_lt_mul_of_pos_right hFormII hS2Q_pos
    have hadd := Nat.add_lt_add h1 h2
    have hsum_coeff : 3 * (SQ - 2) + W' = N * (N + 3) + 2 * Q N + Q (N - 1) - 13 := by
      have hNge : 18 ≤ N * (N + 3) := by nlinarith only [hN]
      omega
    have hl : 512 * (N - 2) ^ 5 * (3 * S2R) + 512 * (N - 2) ^ 5 * S2Q =
        512 * (N - 2) ^ 5 * (3 * S2R + S2Q) := by ring
    have hr : 625 * (SQ - 2) * S2R ^ 2 * S2Q * (3 * S2R) + 625 * W' * S2R ^ 3 * S2Q =
        625 * (3 * (SQ - 2) + W') * S2R ^ 3 * S2Q := by ring
    rw [hl, hr, hsum_coeff] at hadd; exact hadd
  exact ⟨hFormI, hDualId, hFormII, hElim⟩

/-- **Satz 4C-2B.2c (Strikter Durchbruch durch `satz7`s `1/3`-Decke unter `S_2(R', N) ≤ λ N`):**
Erfüllt eine globale legale Hofstadter-Lösung `Q` schließlich `S_2(R', N) ≤ λ N` (`λ > 0`),
dann bricht `S_Q(N) / N^2` für jedes `ε > 0` schließlich strikt unter die `satz7`-Decke `1/3`:
`S_Q(N) / N^2 ≤ 1/3 - 512 / (1875 λ^3) + ε`. -/
theorem thm_4C2B_pareto_breakthrough_over_satz7
    (Q : ℕ → ℕ) (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (lam ε : ℝ) (hlam : 0 < lam) (hε : 0 < ε)
    (hS2R : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (collS2 (Finset.Icc 1 N) (Rshift Q) : ℝ) ≤ lam * (N : ℝ)) :
    ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      (∑ k ∈ Finset.Icc 1 N, (Q k : ℝ)) / ((N : ℝ) ^ 2) ≤
        1 / 3 - 512 / (1875 * lam ^ 3) + ε := by
  obtain ⟨N0, hN0⟩ := hS2R
  set Cerr : ℝ := 2 + 10 * (512 / (1875 * lam ^ 3))
  have hCerr : 0 < Cerr := by positivity
  obtain ⟨Nraw, hNraw⟩ := exists_nat_gt (Cerr / ε + 1)
  refine ⟨max 3 (max N0 Nraw), fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNN0 : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNNraw : Nraw ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hforms := thm_4C2B_hofstadter_recursive_collision_forms Q N hN3 hQ1 hQ2
    (fun n hn _ => hQleg n hn)
  obtain ⟨_, hDualId, hFormII, _⟩ := hforms
  set SQ : ℕ := ∑ k ∈ Finset.Icc 1 N, Q k
  set W' : ℕ := ∑ n ∈ Finset.Icc 3 N, (Rshift Q (n - Q (n - 1)) + Rshift Q (n - Q (n - 2)))
  set S2R : ℕ := collS2 (Finset.Icc 1 N) (Rshift Q)
  have hS2R_ub : (S2R : ℝ) ≤ lam * (N : ℝ) := hN0 N hNN0
  have hFormII_R : 512 * ((N - 2 : ℕ) : ℝ) ^ 5 < 625 * (W' : ℝ) * (S2R : ℝ) ^ 3 := by
    exact_mod_cast hFormII
  have hS2R3 : (S2R : ℝ) ^ 3 ≤ lam ^ 3 * (N : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg S2R) hS2R_ub 3
    rw [mul_pow] at h1; exact h1
  have hW_lb : 512 * ((N - 2 : ℕ) : ℝ) ^ 5 < 625 * (W' : ℝ) * (lam ^ 3 * (N : ℝ) ^ 3) := by
    have hmul := mul_le_mul_of_nonneg_left hS2R3 (by positivity : (0 : ℝ) ≤ 625 * (W' : ℝ))
    linarith only [hFormII_R, hmul]
  -- (N - 2)^5 ≥ N^5 - 10 N^4 (Bernoulli: (1 - 2/N)^5 ≥ 1 - 10/N)
  have hNm2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
  have hbern : (N : ℝ) ^ 5 - 10 * (N : ℝ) ^ 4 ≤ ((N : ℝ) - 2) ^ 5 := by
    have hdiff : ((N : ℝ) - 2) ^ 5 - ((N : ℝ) ^ 5 - 10 * (N : ℝ) ^ 4) =
        40 * (N : ℝ) ^ 3 - 80 * (N : ℝ) ^ 2 + 80 * (N : ℝ) - 32 := by ring
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have h1 : 0 ≤ 40 * (N : ℝ) ^ 2 * ((N : ℝ) - 2) := by nlinarith only [hN3R]
    have h2 : 0 ≤ 80 * (N : ℝ) - 32 := by linarith only [hN3R]
    linarith only [hdiff, h1, h2]
  rw [hNm2] at hW_lb
  have hW_div : 512 / (625 * lam ^ 3) * (1 - 10 / (N : ℝ)) ≤ (W' : ℝ) / (N : ℝ) ^ 2 := by
    have hden : 0 < 625 * lam ^ 3 * (N : ℝ) ^ 5 := by positivity
    rw [le_div_iff₀ (pow_pos hNpos 2)]
    have h1 : 512 * ((N : ℝ) ^ 5 - 10 * (N : ℝ) ^ 4) < 625 * (W' : ℝ) * (lam ^ 3 * (N : ℝ) ^ 3) := by
      linarith only [hW_lb, hbern]
    have h2 : 512 / (625 * lam ^ 3) * (1 - 10 / (N : ℝ)) * (N : ℝ) ^ 2 =
        512 * ((N : ℝ) ^ 5 - 10 * (N : ℝ) ^ 4) / (625 * lam ^ 3 * (N : ℝ) ^ 3) := by
      field_simp [hlam.ne', hNpos.ne']
    rw [h2, div_le_iff₀ (by positivity : (0 : ℝ) < 625 * lam ^ 3 * (N : ℝ) ^ 3)]
    linarith only [h1]
  -- Aus Dual-Identität: 3 SQ + W' ≤ N^2 + 6 N (da Q N < N und Q (N-1) ≤ N - 1)
  have hQN : Q N < N := (hQleg N hN3).2.1
  have hQN1 : Q (N - 1) ≤ N - 1 := by
    by_cases h2 : N - 1 = 2; · rw [h2, hQ2]; omega
    have := (hQleg (N - 1) (by omega)).2.1; omega
  have h3SQ_le : 3 * (SQ : ℝ) + (W' : ℝ) ≤ (N : ℝ) ^ 2 + 6 * (N : ℝ) := by
    have hnat : 3 * SQ + W' ≤ N * (N + 3) + 2 * Q N + Q (N - 1) := by omega
    have hnat2 : 3 * SQ + W' ≤ N * N + 6 * N := by
      have : N * (N + 3) = N * N + 3 * N := by ring
      omega
    have hcast : 3 * (SQ : ℝ) + (W' : ℝ) ≤ (N : ℝ) * (N : ℝ) + 6 * (N : ℝ) := by exact_mod_cast hnat2
    linarith only [hcast]
  have hSQ_div : (SQ : ℝ) / (N : ℝ) ^ 2 ≤ 1 / 3 - 512 / (1875 * lam ^ 3) + Cerr / (N : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right h3SQ_le (pow_pos hNpos 2).le
    have hl : (3 * (SQ : ℝ) + (W' : ℝ)) / (N : ℝ) ^ 2 = 3 * ((SQ : ℝ) / (N : ℝ) ^ 2) + (W' : ℝ) / (N : ℝ) ^ 2 := by
      ring
    have hr : ((N : ℝ) ^ 2 + 6 * (N : ℝ)) / (N : ℝ) ^ 2 = 1 + 6 / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [hl, hr] at hdiv
    have hrew : 512 / (625 * lam ^ 3) * (1 - 10 / (N : ℝ)) =
        3 * (512 / (1875 * lam ^ 3)) - 3 * (10 * (512 / (1875 * lam ^ 3))) / (N : ℝ) := by
      field_simp [hlam.ne', hNpos.ne']; ring
    dsimp only [Cerr]
    have hcerr_split : (2 + 10 * (512 / (1875 * lam ^ 3))) / (N : ℝ) =
        2 / (N : ℝ) + (10 * (512 / (1875 * lam ^ 3))) / (N : ℝ) := by ring
    have h3mul : 3 * ((10 * (512 / (1875 * lam ^ 3))) / (N : ℝ)) =
        3 * (10 * (512 / (1875 * lam ^ 3))) / (N : ℝ) := by ring
    have h6 : 3 * (2 / (N : ℝ)) = 6 / (N : ℝ) := by ring
    linarith only [hdiv, hW_div, hrew, hcerr_split, h3mul, h6]
  have hCerr_le : Cerr / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have hNgt : Cerr / ε < (N : ℝ) := by
      have : (Nraw : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNNraw
      linarith only [hNraw, this]
    have hm := (div_lt_iff₀ hε).mp hNgt
    linarith only [hm]
  have hSQ_cast : (∑ k ∈ Finset.Icc 1 N, (Q k : ℝ)) = (SQ : ℝ) := by dsimp only [SQ]; push_cast; rfl
  rw [hSQ_cast]
  linarith only [hSQ_div, hCerr_le]

-- ============================================================================
-- TEIL 3 (ZIEL 4C-2C): ALLGEMEINES m₀-SCHWELLEN-TODESHALS-THEOREM, ΔQ = 4-KASKADE
--                      & MINIMALER SCHÄRFEZEUGE MinWitnessD5 (by decide)
-- ============================================================================

/-- **Satz 4C-2C.3a (Allgemeines `m₀`-Schwellen-Todeshals-Theorem):**
Für beliebige Schwelle `m₀ ≥ 1`, Einsatzindex `k₀ ≥ 3` und Abstiegsschranke `D ≥ 0` gilt an jedem
ersten Tod `Q(n) ≥ n + 1` (`n ≥ 5`, `Q(1) = Q(2) = 1`, legal bis `n - 1`, rekursiv bei `n - 1` und `n`,
`Q(k) ≥ m₀` für `k₀ ≤ k ≤ n - 1`):
1. **Automatische Adress-Legalität:** `a_n ≥ 3`, `b_n ≥ 3` und `b_{n-1} ≥ 3` (ohne Zusatzhypothesen!).
2. **Schwellen-Sprungsatz:** Gilt `b_{n-1} ≥ k₀`, so gilt zwingend `Q(b_n) - Q(b_n - 1) ≥ m₀ + 2`.
3. **Exaktes 4-fach-Pinning & makroskopische 2-Schritt-Klippe bei Gleichheit (`b_{n-1} ≥ k₀`, `ΔQ(b_n) ≤ m₀ + 2`):**
   `ΔQ(b_n) = m₀ + 2`, `Q(b_{n-1}) = m₀`, `Q(a_n) = a_n - 1`, `Q(n) = n + 1`,
   `(Q(n-3) - Q(n-2)) + (Q(n-3) - Q(n-1)) ≥ n + 1 - 2 b_{n-1}`,
   und unter Abstiegen `≤ D`: `n ≤ 2 b_{n-1} + 3 D - 1`.
4. **Unbedingter endlicher Todeshorizont (OHNE `b_{n-1} ≥ k₀`!):**
   Gilt `ΔQ(b_n) ≤ m₀ + 1` und beide Abstiege bei `n - 2, n - 1` sind `≤ D`, dann gilt zwingend
   `b_{n-1} < k₀` **und** `n ≤ 2 k₀ + 3 D - 3`! -/
theorem thm_4C2C_general_threshold_death_neck
    (Q : ℕ → ℕ) (n m0 k0 D : ℕ)
    (hn : 5 ≤ n) (hm0 : 1 ≤ m0) (hk0 : 3 ≤ k0)
    (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hpos : ∀ k, 1 ≤ k → k ≤ n - 1 → 1 ≤ Q k)
    (hleg : ∀ k, 3 ≤ k → k ≤ n - 1 → Q k ≤ k - 1)
    (hrec_n : Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hrec_n1 : Q (n - 1) = Q ((n - 1) - Q (n - 2)) + Q ((n - 1) - Q (n - 3)))
    (hdead : n + 1 ≤ Q n)
    (hthresh : ∀ k, k0 ≤ k → k ≤ n - 1 → m0 ≤ Q k) :
    let a := n - Q (n - 1)
    let b := n - Q (n - 2)
    let bn1 := (n - 1) - Q (n - 3)
    -- (1) Automatische Adress-Untergrenzen
    (3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ bn1) ∧
    -- (2) Schwellen-Sprungsatz: b_{n-1} ≥ k0 ⇒ ΔQ(b_n) ≥ m0 + 2
    (k0 ≤ bn1 → m0 + 2 ≤ Q b - Q (b - 1)) ∧
    -- (3) Exaktes 4-fach-Pinning, makroskopische 2-Schritt-Klippe & Endlichkeitsgesetz
    (k0 ≤ bn1 → Q b - Q (b - 1) ≤ m0 + 2 →
      Q b - Q (b - 1) = m0 + 2 ∧ Q bn1 = m0 ∧ Q a = a - 1 ∧ Q n = n + 1 ∧
      ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 3) : ℤ) - (Q (n - 1) : ℤ)) ≥
        (n : ℤ) + 1 - 2 * (bn1 : ℤ) ∧
      ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ (D : ℤ) →
       (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ (D : ℤ) →
       n ≤ 2 * bn1 + 3 * D - 1)) ∧
    -- (4) Unbedingter Todeshorizont ohne b_{n-1} ≥ k0
    (Q b - Q (b - 1) ≤ m0 + 1 →
      (Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ (D : ℤ) →
      (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ (D : ℤ) →
      bn1 < k0 ∧ n ≤ 2 * k0 + 3 * D - 3) := by
  intro a b bn1
  have hQn1_le : Q (n - 1) ≤ n - 2 := hleg (n - 1) (by omega) (by omega)
  have hQn2_le : Q (n - 2) ≤ n - 3 := hleg (n - 2) (by omega) (by omega)
  have hQn3_le : Q (n - 3) ≤ n - 4 := by
    by_cases h5 : n = 5
    · subst h5; rw [show 5 - 3 = 2 by decide, hQ2]
    · exact hleg (n - 3) (by omega) (by omega)
  have hQn1_pos : 1 ≤ Q (n - 1) := hpos (n - 1) (by omega) (by omega)
  have hQn2_pos : 1 ≤ Q (n - 2) := hpos (n - 2) (by omega) (by omega)
  have hQn3_pos : 1 ≤ Q (n - 3) := hpos (n - 3) (by omega) (by omega)
  have ha_le : a ≤ n - 1 := by dsimp only [a]; omega
  have hb_le : b ≤ n - 1 := by dsimp only [b]; omega
  have hbn1_ge3 : 3 ≤ bn1 := by dsimp only [bn1]; omega
  have hbn1_le : bn1 ≤ n - 1 := by dsimp only [bn1]; omega
  -- Automatische Obergrenze Q k ≤ n - 2 für alle 1 ≤ k ≤ n - 1
  have hQk_ub : ∀ k, 1 ≤ k → k ≤ n - 1 → Q k ≤ n - 2 := by
    intro k hk1 hk2
    by_cases h1 : k = 1; · subst h1; rw [hQ1]; omega
    by_cases h2 : k = 2; · subst h2; rw [hQ2]; omega
    have := hleg k (by omega) hk2; omega
  have ha_ge3 : 3 ≤ a := by
    by_contra hlt; push_neg at hlt
    have ha_pos : 1 ≤ a := by dsimp only [a]; omega
    have hQa1 : Q a = 1 := by
      have : a = 1 ∨ a = 2 := by omega
      rcases this with h | h
      · rw [h, hQ1]
      · rw [h, hQ2]
    have hQb : Q b ≤ n - 2 := hQk_ub b (by dsimp only [b]; omega) hb_le
    have : Q n = Q a + Q b := hrec_n
    omega
  have hb_ge3 : 3 ≤ b := by
    by_contra hlt; push_neg at hlt
    have hb_pos : 1 ≤ b := by dsimp only [b]; omega
    have hQb1 : Q b = 1 := by
      have : b = 1 ∨ b = 2 := by omega
      rcases this with h | h
      · rw [h, hQ1]
      · rw [h, hQ2]
    have hQa : Q a ≤ n - 2 := hQk_ub a (by dsimp only [a]; omega) ha_le
    have : Q n = Q a + Q b := hrec_n
    omega
  have hQa_le : Q a ≤ a - 1 := hleg a ha_ge3 ha_le
  have hQb_le : Q b ≤ b - 1 := hleg b hb_ge3 hb_le
  have hshift : (n - 1) - Q (n - 2) = b - 1 := by dsimp only [b]; omega
  have hrec_n1' : Q (n - 1) = Q (b - 1) + Q bn1 := by rw [← hshift]; exact hrec_n1
  -- Exakte Todeshals-Identität: Q b = Q (b - 1) + Q bn1 + (a - Q a) + (Q n - n)
  have hneck : Q b = Q (b - 1) + Q bn1 + (a - Q a) + (Q n - n) := by
    have : Q n = Q a + Q b := hrec_n
    dsimp only [a, b] at *; omega
  have hsum_le : Q (n - 1) + Q (n - 2) ≤ n - 3 := by
    have : Q n = Q a + Q b := hrec_n
    dsimp only [a, b] at *; omega
  have hcliff : ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 3) : ℤ) - (Q (n - 1) : ℤ)) ≥
      (n : ℤ) + 1 - 2 * (bn1 : ℤ) := by
    have hQn3Z : (Q (n - 3) : ℤ) = (n : ℤ) - 1 - (bn1 : ℤ) := by dsimp only [bn1]; omega
    have hsumZ : (Q (n - 1) : ℤ) + (Q (n - 2) : ℤ) ≤ (n : ℤ) - 3 := by omega
    linarith only [hQn3Z, hsumZ]
  have hcliff_D : (Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ (D : ℤ) →
      (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ (D : ℤ) →
      n ≤ 2 * bn1 + 3 * D - 1 := by
    intro h1 h2
    have hrew : ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 3) : ℤ) - (Q (n - 1) : ℤ)) =
        2 * ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 2) : ℤ) - (Q (n - 1) : ℤ)) := by ring
    omega
  refine ⟨⟨ha_ge3, hb_ge3, hbn1_ge3⟩, ?_, ?_, ?_⟩
  · intro hk_bn1
    have hQbn1 : m0 ≤ Q bn1 := hthresh bn1 hk_bn1 hbn1_le
    omega
  · intro hk_bn1 hdQ
    have hQbn1 : m0 ≤ Q bn1 := hthresh bn1 hk_bn1 hbn1_le
    refine ⟨by omega, by omega, by omega, by omega, hcliff, hcliff_D⟩
  · intro hdQ hD1 hD2
    have hbn1_lt : bn1 < k0 := by
      by_contra hge; push_neg at hge
      have hQbn1 : m0 ≤ Q bn1 := hthresh bn1 hge hbn1_le
      omega
    have hnd := hcliff_D hD1 hD2
    exact ⟨hbn1_lt, by omega⟩

/-- **Satz 4C-2C.3b (Exakte `ΔQ = 4`-Dichotomie & 2-Schritt-Rekursions-Kaskade):**
Unter `Q(k) ≥ 2` (`3 ≤ k ≤ n - 1`) und `ΔQ(b_n) ≤ 4` gilt am ersten Tod `Q(n) ≥ n + 1`:
1. Exaktes 4-fach-Pinning: `ΔQ(b_n) = 4`, `Q(b_{n-1}) = 2`, `Q(a_n) = a_n - 1`, `Q(n) = n + 1`,
   und unter Abstiegen `≤ 4` gilt `n ≤ 2 b_{n-1} + 11`.
2. **2-Schritt-Kaskade:** Ist zusätzlich `Q` bei `b_{n-1}` rekursiv (`b_{n-1} ≥ 5`), so folgt `Q(b_{n-1}) ≥ 3`,
   Widerspruch! Also erzwingt Rekursivität bei `b_{n-1}` entweder `b_{n-1} ∈ {3, 4}` (und unter `|ΔQ| ≤ 4`
   die harte Endlichkeitsschranke **`n ≤ 19`**!), **oder** `ΔQ(b_n) ≥ 5`! -/
theorem thm_4C2C_dQ4_dichotomy_and_2step_cascade
    (Q : ℕ → ℕ) (n : ℕ) (hn : 5 ≤ n)
    (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hpos : ∀ k, 1 ≤ k → k ≤ n - 1 → 1 ≤ Q k)
    (hge2 : ∀ k, 3 ≤ k → k ≤ n - 1 → 2 ≤ Q k)
    (hleg : ∀ k, 3 ≤ k → k ≤ n - 1 → Q k ≤ k - 1)
    (hrec_n : Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hrec_n1 : Q (n - 1) = Q ((n - 1) - Q (n - 2)) + Q ((n - 1) - Q (n - 3)))
    (hdead : n + 1 ≤ Q n) :
    let a := n - Q (n - 1)
    let b := n - Q (n - 2)
    let bn1 := (n - 1) - Q (n - 3)
    -- (1) Unter ΔQ(b_n) ≤ 4: exaktes 4-fach-Pinning & n ≤ 2 b_{n-1} + 11
    (Q b - Q (b - 1) ≤ 4 →
      Q b - Q (b - 1) = 4 ∧ Q bn1 = 2 ∧ Q a = a - 1 ∧ Q n = n + 1 ∧
      ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ 4 →
       (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ 4 → n ≤ 2 * bn1 + 11)) ∧
    -- (2) 2-Schritt-Rekursions-Kaskade bei rekursivem b_{n-1}
    ((5 ≤ bn1 → Q bn1 = Q (bn1 - Q (bn1 - 1)) + Q (bn1 - Q (bn1 - 2))) →
      5 ≤ Q b - Q (b - 1) ∨
      ((bn1 = 3 ∨ bn1 = 4) ∧
        ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ 4 →
         (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ 4 → n ≤ 19))) := by
  intro a b bn1
  have hgen := thm_4C2C_general_threshold_death_neck Q n 2 3 4 hn (by decide) (by decide)
    hQ1 hQ2 hpos hleg hrec_n hrec_n1 hdead hge2
  obtain ⟨⟨ha3, hb3, hbn1_3⟩, hjump4, hpin4, _⟩ := hgen
  have hbn1_le : bn1 ≤ n - 1 := by
    have := hpos (n - 3) (by omega) (by omega); dsimp only [bn1]; omega
  constructor
  · intro hdQ4
    obtain ⟨p1, p2, p3, p4, _, hfin⟩ := hpin4 hbn1_3 hdQ4
    exact ⟨p1, p2, p3, p4, fun h1 h2 => by have := hfin h1 h2; omega⟩
  · intro hrec_bn1
    by_cases hd5 : 5 ≤ Q b - Q (b - 1)
    · exact Or.inl hd5
    · right
      have hdQ4 : Q b - Q (b - 1) ≤ 4 := by omega
      obtain ⟨_, hQbn1_eq2, _, _, _, hfin⟩ := hpin4 hbn1_3 hdQ4
      have hbn1_lt5 : bn1 < 5 := by
        by_contra hge5; push_neg at hge5
        have hrb := hrec_bn1 hge5
        have hq2_le : Q (bn1 - 2) ≤ (bn1 - 2) - 1 := hleg (bn1 - 2) (by omega) (by omega)
        have hbb_ge3 : 3 ≤ bn1 - Q (bn1 - 2) := by omega
        have hbb_le : bn1 - Q (bn1 - 2) ≤ n - 1 := by omega
        have hQbb : 2 ≤ Q (bn1 - Q (bn1 - 2)) := hge2 (bn1 - Q (bn1 - 2)) hbb_ge3 hbb_le
        have hq1_le : Q (bn1 - 1) ≤ (bn1 - 1) - 1 := hleg (bn1 - 1) (by omega) (by omega)
        have hab_pos : 1 ≤ bn1 - Q (bn1 - 1) := by omega
        have hQab : 1 ≤ Q (bn1 - Q (bn1 - 1)) := hpos (bn1 - Q (bn1 - 1)) hab_pos (by omega)
        rw [hQbn1_eq2] at hrb; omega
      refine ⟨by omega, fun h1 h2 => ?_⟩
      have := hfin h1 h2; omega

/-- **Satz 4C-2C.3c (Kausale Brücke: `Q(k) → ∞` + `|ΔQ| ≤ L` ⇒ globale Wohldefiniertheit):**
Erfüllt eine ab `N_0 ≥ 3` rekursive Hofstadter-Folge `Q` (mit `Q(1) = Q(2) = 1`):
- strikte Legalität `1 ≤ Q(k) ≤ k - 1` auf `[3 .. max N_0 (2 k_0 + 3 L - 2)]`,
- Schwellenbedingung `Q(k) ≥ L` ab `k_0 ≥ 3` (solange strikt legal),
- beidseitige Differenzschranke `|ΔQ(k)| ≤ L` (solange strikt legal),
dann bleibt `Q` **für alle `n ≥ 3` strikt legal** (`1 ≤ Q n ∧ Q n ≤ n - 1`) — stirbt also niemals! -/
theorem thm_4C2C_causal_bridge_global_well_defined
    (Q : ℕ → ℕ) (N0 k0 L : ℕ)
    (hN0 : 3 ≤ N0) (hk0 : 3 ≤ k0) (hL : 1 ≤ L)
    (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hrec : ∀ n, N0 ≤ n →
      (∀ k, 3 ≤ k → k < n → 1 ≤ Q k ∧ Q k ≤ k - 1) →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hinit : ∀ k, 3 ≤ k → k ≤ max N0 (2 * k0 + 3 * L - 2) → 1 ≤ Q k ∧ Q k ≤ k - 1)
    (hthresh : ∀ n, (∀ k, 3 ≤ k → k < n → 1 ≤ Q k ∧ Q k ≤ k - 1) →
      ∀ k, k0 ≤ k → k < n → L ≤ Q k)
    (hlip : ∀ n, (∀ k, 3 ≤ k → k < n → 1 ≤ Q k ∧ Q k ≤ k - 1) →
      ∀ k, 2 ≤ k → k < n →
        (Q k : ℤ) - (Q (k - 1) : ℤ) ≤ (L : ℤ) ∧ (Q (k - 1) : ℤ) - (Q k : ℤ) ≤ (L : ℤ)) :
    ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n ≤ n - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn3
    by_cases hle : n ≤ max N0 (2 * k0 + 3 * L - 2)
    · exact hinit n hn3 hle
    · push_neg at hle
      have hprev : ∀ k, 3 ≤ k → k < n → 1 ≤ Q k ∧ Q k ≤ k - 1 := fun k hk3 hkn => ih k hkn hk3
      have hpos : ∀ k, 1 ≤ k → k ≤ n - 1 → 1 ≤ Q k := by
        intro k hk1 hk2
        by_cases h1 : k = 1; · subst h1; rw [hQ1]
        by_cases h2 : k = 2; · subst h2; rw [hQ2]
        exact (hprev k (by omega) (by omega)).1
      have hleg : ∀ k, 3 ≤ k → k ≤ n - 1 → Q k ≤ k - 1 := fun k hk3 hk2 => (hprev k hk3 (by omega)).2
      have hN0_lt : N0 < n := lt_of_le_of_lt (le_max_left _ _) hle
      have hhor_lt : 2 * k0 + 3 * L - 2 < n := lt_of_le_of_lt (le_max_right _ _) hle
      have hn5 : 5 ≤ n := by omega
      have hrec_n : Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) := hrec n (by omega) hprev
      have hrec_n1 : Q (n - 1) = Q ((n - 1) - Q (n - 2)) + Q ((n - 1) - Q (n - 3)) :=
        hrec (n - 1) (by omega) (fun k hk3 hkn1 => hprev k hk3 (by omega))
      have hQn1_le : Q (n - 1) ≤ n - 2 := hleg (n - 1) (by omega) (by omega)
      have hQn2_le : Q (n - 2) ≤ n - 3 := hleg (n - 2) (by omega) (by omega)
      have hQn3_le : Q (n - 3) ≤ n - 4 := by
        by_cases h5 : n = 5
        · subst h5; rw [show 5 - 3 = 2 by decide, hQ2]
        · exact hleg (n - 3) (by omega) (by omega)
      have hQn1_pos : 1 ≤ Q (n - 1) := hpos (n - 1) (by omega) (by omega)
      have hQn2_pos : 1 ≤ Q (n - 2) := hpos (n - 2) (by omega) (by omega)
      have hQn3_pos : 1 ≤ Q (n - 3) := hpos (n - 3) (by omega) (by omega)
      have hQn_pos : 1 ≤ Q n := by
        have hqa := hpos (n - Q (n - 1)) (by omega) (by omega)
        omega
      refine ⟨hQn_pos, ?_⟩
      by_contra hbad; push_neg at hbad
      -- Nun gilt n ≤ Q n (erster Bruch von Q k ≤ k - 1)
      set a := n - Q (n - 1)
      set b := n - Q (n - 2)
      set bn1 := (n - 1) - Q (n - 3)
      have hQk_ub : ∀ k, 1 ≤ k → k ≤ n - 1 → Q k ≤ n - 2 := by
        intro k hk1 hk2
        by_cases h1 : k = 1; · subst h1; rw [hQ1]; omega
        by_cases h2 : k = 2; · subst h2; rw [hQ2]; omega
        have := hleg k (by omega) hk2; omega
      have ha_ge3 : 3 ≤ a := by
        by_contra hlt; push_neg at hlt
        have hQa1 : Q a = 1 := by
          have : a = 1 ∨ a = 2 := by omega
          rcases this with h | h
          · rw [h, hQ1]
          · rw [h, hQ2]
        have hQb : Q b ≤ n - 2 := hQk_ub b (by omega) (by omega)
        omega
      have hb_ge3 : 3 ≤ b := by
        by_contra hlt; push_neg at hlt
        have hQb1 : Q b = 1 := by
          have : b = 1 ∨ b = 2 := by omega
          rcases this with h | h
          · rw [h, hQ1]
          · rw [h, hQ2]
        have hQa : Q a ≤ n - 2 := hQk_ub a (by omega) (by omega)
        omega
      have hQa_le : Q a ≤ a - 1 := hleg a ha_ge3 (by omega)
      have hQb_le : Q b ≤ b - 1 := hleg b hb_ge3 (by omega)
      have hshift : (n - 1) - Q (n - 2) = b - 1 := by omega
      have hrec_n1' : Q (n - 1) = Q (b - 1) + Q bn1 := by rw [← hshift]; exact hrec_n1
      -- Exakte Identität: Q b = Q (b - 1) + Q bn1 + (a - Q a) + (Q n - n) ≥ Q (b - 1) + Q bn1 + 1
      have hneck : Q b = Q (b - 1) + Q bn1 + (a - Q a) + (Q n - n) := by omega
      have hup_b : (Q b : ℤ) - (Q (b - 1) : ℤ) ≤ (L : ℤ) := (hlip n hprev b (by omega) (by omega)).1
      have hbn1_lt_k0 : bn1 < k0 := by
        by_contra hge; push_neg at hge
        have hQbn1 : L ≤ Q bn1 := hthresh n hprev bn1 hge (by omega)
        omega
      -- Makroskopische 2-Schritt-Klippe: 2(Q(n-3)-Q(n-2)) + (Q(n-2)-Q(n-1)) ≥ n - 2 bn1
      have hsum_le : Q (n - 1) + Q (n - 2) ≤ n - 2 := by omega
      have hd1 : (Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ (L : ℤ) :=
        (hlip n hprev (n - 2) (by omega) (by omega)).2
      have hd2 : (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ (L : ℤ) :=
        (hlip n hprev (n - 1) (by omega) (by omega)).2
      have hQn3Z : (Q (n - 3) : ℤ) = (n : ℤ) - 1 - (bn1 : ℤ) := by omega
      have hrew : 2 * ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 2) : ℤ) - (Q (n - 1) : ℤ)) =
          2 * (Q (n - 3) : ℤ) - ((Q (n - 1) : ℤ) + (Q (n - 2) : ℤ)) := by ring
      omega

/-- **Minimaler Schärfezeuge `minWitnessD5` (`n = 13`, `T = 14`, `m_0 = 3`, `k_0 = 5`, `ΔQ = 5`, `max(-ΔQ) = 4`):**
Exakter Zeuge für `thm_4C2C_general_threshold_death_neck` bei `m_0 = 3, k_0 = 5`:
`Q[1..13] = [1, 1, 2, 2, 3, 3, 6, 3, 8, 4, 4, 6, 14]`, mit `b_{12} = 8 ≥ 5`, `Q(8) = 3`,
`Q(12) = Q(8) + Q(8) = 6`, `Q(13) = Q(7) + Q(9) = 14`, `ΔQ(9) = 5` und `|ΔQ| ≤ 5` auf `[2..12]`. -/
def minWitnessD5 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 6
  | 8 => 3
  | 9 => 8
  | 10 => 4
  | 11 => 4
  | 12 => 6
  | 13 => 14
  | _ => 0

/-- **Notwendigkeitszeuge `minWitnessD4_nec` für die Bedingung `b_{n-1} ≥ k_0`:**
`Q[1..11] = [1, 1, 2, 2, 3, 5, 3, 7, 3, 5, 12]` erfüllt `Q(k) ≥ 3` für alle `5 ≤ k ≤ 10`,
verletzt aber `b_{10} ≥ 5` (`b_{10} = 10 - Q(8) = 3 < 5`) und stirbt bereits bei `n = 11` (`T = 12`)
mit `|ΔQ| ≤ 4`! -/
def minWitnessD4_nec : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 5
  | 7 => 3
  | 8 => 7
  | 9 => 3
  | 10 => 5
  | 11 => 12
  | _ => 0

/-- **Satz 4C-2C.3d (`by decide`-Zertifizierung von `minWitnessD5` und Schärfe von `b_{n-1} ≥ k_0`):** -/
theorem thm_4C2C_min_witness_dQ5_and_necessity :
    -- (1) Schärfe von ΔQ(b_n) ≥ 5 ab Q(k) ≥ 3 (k ≥ 5) & b_{n-1} ≥ 5 durch minWitnessD5
    (minWitnessD5 1 = 1 ∧ minWitnessD5 2 = 1 ∧
     (∀ k, 3 ≤ k → k ≤ 12 → 2 ≤ minWitnessD5 k ∧ minWitnessD5 k ≤ k - 1) ∧
     (∀ k, 5 ≤ k → k ≤ 12 → 3 ≤ minWitnessD5 k) ∧
     minWitnessD5 12 = minWitnessD5 (12 - minWitnessD5 11) + minWitnessD5 (12 - minWitnessD5 10) ∧
     minWitnessD5 13 = minWitnessD5 (13 - minWitnessD5 12) + minWitnessD5 (13 - minWitnessD5 11) ∧
     minWitnessD5 13 = 14 ∧
     12 - minWitnessD5 10 = 8 ∧
     minWitnessD5 8 = 3 ∧
     13 - minWitnessD5 11 = 9 ∧
     minWitnessD5 9 - minWitnessD5 8 = 5 ∧
     (∀ k, 2 ≤ k → k ≤ 12 → (minWitnessD5 k : ℤ) - (minWitnessD5 (k - 1) : ℤ) ≤ 5 ∧
                             (minWitnessD5 (k - 1) : ℤ) - (minWitnessD5 k : ℤ) ≤ 4)) ∧
    -- (2) Scharfe Notwendigkeit von b_{n-1} ≥ k_0: ohne b_{10} ≥ 5 bleibt Tod bei T = 12 mit |ΔQ| ≤ 4 möglich!
    (minWitnessD4_nec 1 = 1 ∧ minWitnessD4_nec 2 = 1 ∧
     (∀ k, 5 ≤ k → k ≤ 10 → 3 ≤ minWitnessD4_nec k ∧ minWitnessD4_nec k ≤ k - 1) ∧
     minWitnessD4_nec 10 = minWitnessD4_nec (10 - minWitnessD4_nec 9) + minWitnessD4_nec (10 - minWitnessD4_nec 8) ∧
     minWitnessD4_nec 11 = minWitnessD4_nec (11 - minWitnessD4_nec 10) + minWitnessD4_nec (11 - minWitnessD4_nec 9) ∧
     minWitnessD4_nec 11 = 12 ∧
     10 - minWitnessD4_nec 8 = 3 ∧
     (∀ k, 2 ≤ k → k ≤ 10 → (minWitnessD4_nec k : ℤ) - (minWitnessD4_nec (k - 1) : ℤ) ≤ 4 ∧
                             (minWitnessD4_nec (k - 1) : ℤ) - (minWitnessD4_nec k : ℤ) ≤ 4)) := by
  refine ⟨⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, ?_⟩,
          ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, ?_⟩⟩
  · intro k hk3 hk12; interval_cases k <;> decide
  · intro k hk5 hk12; interval_cases k <;> decide
  · intro k hk2 hk12; interval_cases k <;> decide
  · intro k hk5 hk10; interval_cases k <;> decide
  · intro k hk2 hk10; interval_cases k <;> decide

-- ============================================================================
-- GEBÜNDELTE PHASE-4-HAUPTSÄTZE (ROLLE 4 — VEKTOR 4C-2)
-- ============================================================================

/-- **Phase-4-Hauptsatz 4C-2A:** Exakte kausale In-Grad-Identität, zentrierte Cauchy-Schwarz-Schranke,
`V_R`-Fehlwerte-Kollisions-Zerlegung, 100 % unbedingte 2-Wege-`L²`-Heisenberg-Dichotomie,
lineare Kausal-Varianz bei beschränktem `L²`-RMS sowie unbedingte `L²`-`N^(1/4)`-Dual-Exzess-Dichotomie
(`c < (3^5 / 2^18)^(1/8) ≈ 0,417718`) ohne `L^∞` und ohne `N_R ≤ 2`. -/
theorem satz_4C2A_l2_heisenberg_und_n_viertel_dual_exzess_dichotomie
    (Q : ℕ → ℕ) (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 1)
    (hQleg : ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    (∀ M, 2 ≤ M → 4 * Zsum Q (2 * M) - 8 * Zsum Q M =
      6 * (M : ℤ) - 3 + 2 * Zval Q (2 * M) + Zval Q (2 * M - 1) +
        2 * ∑ j ∈ Finset.Icc 1 (2 * M),
          ((multIn Q (2 * M) j : ℤ) - if j ≤ M then 4 else 0) * Zval Q j) ∧
    (∀ α ε : ℝ, 0 ≤ α → α < 3 / 4 → 0 < ε →
      (∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
        α * (Real.log (N : ℝ) / Real.log 2) < Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ))) ∨
      (∀ M0 : ℕ, ∃ M : ℕ, M0 ≤ M ∧
        3 / 4 - α - ε <
          (1 / 2) * Real.sqrt ((causalInVar Q M : ℝ) / ((2 * M : ℕ) : ℝ)) *
            Real.sqrt ((∑ j ∈ Finset.Icc 1 (2 * M),
              ((Zval Q j : ℝ) - (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ)) ^ 2) / ((2 * M : ℕ) : ℝ)))) ∧
    (∀ c : ℝ, 0 ≤ c → c ^ 8 < 243 / 262144 →
      (∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
        c * Real.sqrt (Real.sqrt (N : ℝ)) < Real.sqrt ((E2sq Q N : ℝ) / (N : ℝ))) ∨
      (∃ α : ℝ, 0 < α ∧
        (∀ T : ℝ, 0 < T → T ^ 3 = 3 * c ^ 2 → α = 3 / 4 - 2 * c * Real.sqrt T) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
          (α - ε) * (Real.log (N : ℝ) / Real.log 2) ≤ (quadDualExcessR Q N : ℝ))) :=
  ⟨fun M hM => thm_4C2A_exact_causal_indegree_identity Q M hM hQ1 hQ2 hQleg,
   fun α ε hα0 hα hε => thm_4C2A_unconditional_L2_heisenberg_dichotomy Q hQ1 hQ2 hQleg α ε hα0 hα hε,
   fun c hc0 hc8 => thm_4C2A_unconditional_L2_n_quarter_dichotomy Q hQ1 hQ2 hQleg c hc0 hc8⟩

/-- **Phase-4-Hauptsatz 4C-2B:** Universelle strikte 2-Schritt-Kompositions-Kollisionsungleichung
`256 A^5 < 625 W · S_2(g)^2 · S_2(f)`, direkte Hofstadter-Rekursions-Kopplung (Form I, Form II,
`S_Q`-Elimination) sowie strikter Pareto-Durchbruch durch `satz7`s `1/3`-Decke unter `S_2(R', N) ≤ λ N`. -/
theorem satz_4C2B_rekursive_zweischritt_kollisions_master_ungleichung_und_pareto_durchbruch :
    (∀ (I : Finset ℕ) (N : ℕ) (g f : ℕ → ℕ), 1 ≤ I.card →
      (∀ k ∈ I, 1 ≤ g k ∧ g k ≤ N) → (∀ j ∈ Finset.Icc 1 N, 1 ≤ f j) →
      256 * I.card ^ 5 < 625 * (∑ k ∈ I, f (g k)) * (collS2 I g) ^ 2 * collS2 (Finset.Icc 1 N) f) ∧
    (∀ (Q : ℕ → ℕ) (N : ℕ), 3 ≤ N → Q 1 = 1 → Q 2 = 1 →
      (∀ n, 3 ≤ n → n ≤ N → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      let S2Q := collS2 (Finset.Icc 1 N) Q
      let S2R := collS2 (Finset.Icc 1 N) (Rshift Q)
      512 * (N - 2) ^ 5 * (3 * S2R + S2Q) <
        625 * (N * (N + 3) + 2 * Q N + Q (N - 1) - 13) * S2R ^ 3 * S2Q) ∧
    (∀ (Q : ℕ → ℕ) (lam ε : ℝ), Q 1 = 1 → Q 2 = 1 →
      (∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n < n ∧ Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      0 < lam → 0 < ε →
      (∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (collS2 (Finset.Icc 1 N) (Rshift Q) : ℝ) ≤ lam * (N : ℝ)) →
      ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
        (∑ k ∈ Finset.Icc 1 N, (Q k : ℝ)) / ((N : ℝ) ^ 2) ≤ 1 / 3 - 512 / (1875 * lam ^ 3) + ε) :=
  ⟨fun I N g f hA hg hf => thm_4C2B_universal_twostep_composition_collision I N g f hA hg hf,
   fun Q N hN hQ1 hQ2 hleg => (thm_4C2B_hofstadter_recursive_collision_forms Q N hN hQ1 hQ2 hleg).2.2.2,
   fun Q lam ε hQ1 hQ2 hleg hlam hε hS2R =>
     thm_4C2B_pareto_breakthrough_over_satz7 Q hQ1 hQ2 hleg lam ε hlam hε hS2R⟩

/-- **Phase-4-Hauptsatz 4C-2C:** Allgemeines `m₀`-Schwellen-Todeshals-Theorem, exakte `ΔQ = 4`-Dichotomie
samt 2-Schritt-Rekursions-Kaskade (`n ≤ 19` oder `ΔQ(b_n) ≥ 5`), globale kausale Brücke
`Q(k) → ∞ ∧ |ΔQ| ≤ L ⇒ globale Wohldefiniertheit` und `by decide`-Schärfezeugen `minWitnessD5`
& `minWitnessD4_nec`. -/
theorem satz_4C2C_allgemeiner_schwellen_todeshals_dQ4_kaskade_und_min_witness_d5 :
    (∀ (Q : ℕ → ℕ) (n m0 k0 D : ℕ), 5 ≤ n → 1 ≤ m0 → 3 ≤ k0 → Q 1 = 1 → Q 2 = 1 →
      (∀ k, 1 ≤ k → k ≤ n - 1 → 1 ≤ Q k) →
      (∀ k, 3 ≤ k → k ≤ n - 1 → Q k ≤ k - 1) →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      Q (n - 1) = Q ((n - 1) - Q (n - 2)) + Q ((n - 1) - Q (n - 3)) →
      n + 1 ≤ Q n →
      (∀ k, k0 ≤ k → k ≤ n - 1 → m0 ≤ Q k) →
      (k0 ≤ (n - 1) - Q (n - 3) → m0 + 2 ≤ Q (n - Q (n - 2)) - Q (n - Q (n - 2) - 1)) ∧
      (Q (n - Q (n - 2)) - Q (n - Q (n - 2) - 1) ≤ m0 + 1 →
       (Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ (D : ℤ) →
       (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ (D : ℤ) →
       (n - 1) - Q (n - 3) < k0 ∧ n ≤ 2 * k0 + 3 * D - 3)) ∧
    (∀ (Q : ℕ → ℕ) (N0 k0 L : ℕ), 3 ≤ N0 → 3 ≤ k0 → 1 ≤ L → Q 1 = 1 → Q 2 = 1 →
      (∀ n, N0 ≤ n → (∀ k, 3 ≤ k → k < n → 1 ≤ Q k ∧ Q k ≤ k - 1) →
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ k, 3 ≤ k → k ≤ max N0 (2 * k0 + 3 * L - 2) → 1 ≤ Q k ∧ Q k ≤ k - 1) →
      (∀ n, (∀ k, 3 ≤ k → k < n → 1 ≤ Q k ∧ Q k ≤ k - 1) → ∀ k, k0 ≤ k → k < n → L ≤ Q k) →
      (∀ n, (∀ k, 3 ≤ k → k < n → 1 ≤ Q k ∧ Q k ≤ k - 1) → ∀ k, 2 ≤ k → k < n →
        (Q k : ℤ) - (Q (k - 1) : ℤ) ≤ (L : ℤ) ∧ (Q (k - 1) : ℤ) - (Q k : ℤ) ≤ (L : ℤ)) →
      ∀ n, 3 ≤ n → 1 ≤ Q n ∧ Q n ≤ n - 1) ∧
    (minWitnessD5 13 = 14 ∧ minWitnessD5 9 - minWitnessD5 8 = 5 ∧ 12 - minWitnessD5 10 = 8 ∧
     minWitnessD4_nec 11 = 12 ∧ 10 - minWitnessD4_nec 8 = 3) := by
  refine ⟨fun Q n m0 k0 D hn hm0 hk0 hQ1 hQ2 hpos hleg hrn hrn1 hdead hthr => ?_,
          fun Q N0 k0 L hN0 hk0 hL hQ1 hQ2 hrec hinit hthr hlip =>
            thm_4C2C_causal_bridge_global_well_defined Q N0 k0 L hN0 hk0 hL hQ1 hQ2 hrec hinit hthr hlip,
          by decide⟩
  have h := thm_4C2C_general_threshold_death_neck Q n m0 k0 D hn hm0 hk0 hQ1 hQ2 hpos hleg hrn hrn1 hdead hthr
  exact ⟨h.2.1, h.2.2.2⟩

end Erdos422Phase4Rolle4

-- ============================================================================
-- UNIFIED PHASE-4-HAUPTSATZ-FASSADE (12 REFEREE-FREIGEGEBENE HAUPTSÄTZE)
-- ============================================================================

namespace Phase4Erdos422

/-- Typerhaltende Projektion des Aussagetyps eines bereits bewiesenen Satzes. -/
abbrev StatementOf {P : Prop} (_ : P) : Prop := P

/-- **Phase 4, Satz 1 (Vektor 4A — 2-adische Midpoint-Clopen-Engine, Conolly-Charakterisierung & Basisverdopplung):**
    Bündelt die drei allgemeinen Strukturtheoreme der rein-natürlichen 2-adischen Midpoint-Clopen-Engine:
    1. All-`r`-Charakterisierung von Conolly `C` als 1-Blatt-Midpoint-Clopen-Automat (`D = 0`, zentrales Plateau `2^r`),
    2. exakte Basisverdopplung `B ↦ 2B` (`IsMidpointAutomaton.doubleBase`, `D ↦ D - 1`),
    3. allgemeines funktorielles Midpoint-Clopen-Hebungstheorem `u ↦ T(u)` (`thm_4A_midpoint_clopen_lift`, Zonen 1–3). -/
theorem satz1_midpoint_clopen_engine_conolly_und_basisverdopplung :
    StatementOf (@Erdos422Phase4Rolle2.conolly_isMidpointAutomaton) ∧
    StatementOf (@Erdos422Phase4Rolle2.IsMidpointAutomaton.doubleBase) ∧
    StatementOf (@Erdos422Phase4Rolle2.thm_4A_midpoint_clopen_lift) :=
  ⟨@Erdos422Phase4Rolle2.conolly_isMidpointAutomaton,
   @Erdos422Phase4Rolle2.IsMidpointAutomaton.doubleBase,
   @Erdos422Phase4Rolle2.thm_4A_midpoint_clopen_lift⟩

/-- **Phase 4, Satz 2 (Vektor 4A — All-`m`-Schockspitzen-Verdopplung & positiv dichter Clopen-Zylinder):**
    Hebt das dünne Zweierpotenz-Verdopplungsgesetz aus Phase 2 auf alle `q ≥ 1` an `L_C (2^m * q) + 1`
    mit exakter Abweichung `2^m - 1` und entlädt die Plateau-Voraussetzung über den Midpoint-Clopen-Turm
    erstmals automatisch auf dem **positiv dichten 2-adischen Zylinder `val2 k ≥ Dmax`**. -/
theorem satz2_all_m_schockspitzen_verdopplung_und_positiv_dichter_clopen_zylinder :
    StatementOf (@Erdos422Phase4Rolle2.thm_4A_all_m_shockwave_doubling) ∧
    StatementOf (@Erdos422Phase4Rolle2.thm_4A_midpoint_tower_shockwave_clopen) :=
  ⟨@Erdos422Phase4Rolle2.thm_4A_all_m_shockwave_doubling,
   @Erdos422Phase4Rolle2.thm_4A_midpoint_tower_shockwave_clopen⟩

/-- **Phase 4, Satz 3 (Vektor 4A — Vollbeweis von `T^4(C)`: Existenz, Fehlwertdichte `3969/16384`, Abstiegsdichte `43941/131072` & scharfe Schranke `|T_4 - C| ≤ 15`):**
    Erster unbedingter, vollständig maschinenverifizierter Beweis für den 4-fach iterierten
    Semi-Picard-Turm `T^4(C)` (11-Blatt-Midpoint-Clopen-Automat, exakte Zählformeln auf `1024`-Block-
    Superperioden, scharfe globale Abweichung `|T_4(n) - C(n)| ≤ 15 = 2^4 - 1`, unendlich oft an
    `L_C(256 * k) + 1` erreicht). -/
theorem satz3_T4_vollbeweis_existenz_fehlwerte_nichtmonotonie_und_scharfe_abweichung :
    StatementOf (@Erdos422Phase4Rolle2.satz_T4_vollbeweis_existenz_fehlwerte_und_nichtmonotonie) ∧
    StatementOf (@Erdos422Phase4Rolle2.satz_T4_dichte_brueche) :=
  ⟨@Erdos422Phase4Rolle2.satz_T4_vollbeweis_existenz_fehlwerte_und_nichtmonotonie,
   @Erdos422Phase4Rolle2.satz_T4_dichte_brueche⟩

/-- **Phase 4, Satz 4 (Vektor 4B — Universelle Conolly-Subadditivität, Intervallsteigung & Flachstellen-Dichtegesetz):**
    Beweist `popcount`- & Conolly-Subadditivität `C(a + L) ≤ C(a) + C(L + 1)` (scharf bei `a = 2^g`),
    scharfe dyadische Flachstellendichte `≥ 2^(k-1) - 1` pro `2^k`, Mersenne-Steigungsfamilie,
    schalenfreie `4/7`-Schranke `7 * (C(a + d) - C(a)) ≤ 4 * d + 8` und zweiseitige Intervall-Defizitschranken. -/
theorem satz4_conolly_subadditivitaet_intervallsteigung_und_flachdichte :
    StatementOf (@Erdos422Phase4Rolle3.satz1_conolly_intervallsteigung_subadditivitaet_und_flachdichte) :=
  @Erdos422Phase4Rolle3.satz1_conolly_intervallsteigung_subadditivitaet_und_flachdichte

/-- **Phase 4, Satz 5 (Vektor 4B — Multi-Schritt-Hexagon-Kontraktion & direkte Conolly-Block-Kopplung für `Q^(1)`):**
    Verallgemeinert den 3-Schritt-Kontraktionsschritt aus Phase 3 auf kontinuierliche 2-Schritt-Dissipation
    `1 - (1 - θ₁)(1 - θ₂)`, isolierte Flachstellen-Kontraktion, nicht-benachbarte Nilpotenz
    `B(0) ∘ B(1)^(3k) ∘ B(0) = 0`, allgemeine `(p, q, c)`-`3K`-Block-Kontraktion, direkte `(4/7)^K`- bzw.
    `(1/2)^K`-Kopplung an echtes `Q^(1)` mit verschärften Radien `6M + 8/3` bzw. `5M + g` sowie die
    explizite Bulk-Reduktion von `(C-Right)`/`(C-Left)`. -/
theorem satz5_q1_multischritt_hexagon_kontraktion_und_conolly_block_kopplung :
    StatementOf (@Erdos422Phase4Rolle3.satz2_q1_multischritt_hexagon_kontraktion_und_bulk_reduktion) ∧
    StatementOf (@Erdos422Phase4Rolle3.korollar_q1_conolly_block_kontraktion) :=
  ⟨@Erdos422Phase4Rolle3.satz2_q1_multischritt_hexagon_kontraktion_und_bulk_reduktion,
   @Erdos422Phase4Rolle3.korollar_q1_conolly_block_kontraktion⟩

/-- **Phase 4, Satz 6 (Vektor 4B — Exakter Erste-Hälfte-Lock-in & Schalenend-Reset `V_K(2^(g+1) - 1) = 2^g` ohne Schalendrift):**
    *(Referee-Abgrenzung: Teil A ist der kompakte Standalone-Recap aus `NeueMethodenPhase3`; Teile B–D sind
    100 % neu. Teil C setzt `(C-Right)` auf `R_g` explizit als Hypothese voraus — `V_K` eliminiert
    Schalendrift exakt, schließt `(C-Right)` aber noch nicht unbedingt.)* -/
theorem satz6_vk_erste_haelfte_lockin_schalenend_reset_und_driftfreiheit :
    StatementOf (@Erdos422Phase4Rolle3.satz3_vk_schalenend_reset_erste_haelfte_lockin_und_driftfreiheit) :=
  @Erdos422Phase4Rolle3.satz3_vk_schalenend_reset_erste_haelfte_lockin_und_driftfreiheit

/-- **Phase 4, Satz 7 (Vektor 4C-1 — Amplitudenfreie Unmöglichkeit gekoppelter Halbsteigungs-Perioden `P = 8`):**
    Überwindet die entkoppelten reellen `P = 8`-Gegenbeispiele aus Phase 3 durch gekoppelte `mod 8`-Residuen,
    Galois-Summenreduktion `F(k) = E(k) + E(k + 4)` und die universelle `4 × 4`-Kofaktor-Identität
    über alle 88 `mod 8`-Überlebenden (reines `by decide`, 0 `native_decide`). -/
theorem satz7_gekoppelte_periode_8_unmoeglichkeit :
    StatementOf (@Erdos422Phase4Rolle1.half_slope_period_8_impossible) :=
  @Erdos422Phase4Rolle1.half_slope_period_8_impossible

/-- **Phase 4, Satz 8 (Vektor 4C-1 — Amplitudenfreie Unmöglichkeit gekoppelter Halbsteigungs-Perioden `P = 10`):**
    Reduziert `5^10 = 9.765.625` via `2⁻¹ ≡ 3 (mod 5)` exakt auf `5^7 = 78.125` Tupel, filtert auf 11
    `mod 10`-Überlebende und widerlegt alle 11/11 durch 6 explizite 5D-Farkas-Vektoren (damit sind nun
    alle Perioden `P ≤ 11` amplitudenfrei ausgeschlossen). -/
theorem satz8_gekoppelte_periode_10_unmoeglichkeit :
    StatementOf (@Erdos422Phase4Rolle1.half_slope_period_10_impossible) :=
  @Erdos422Phase4Rolle1.half_slope_period_10_impossible

/-- **Phase 4, Satz 9 (Vektor 4C-1 — Unbedingtes aperiodisches Bandbreitenverbot `W = 6` und `W = 7`):**
    Verschärft das aperiodische Bandbreitenverbot aus Phase 3 (`W ≤ 5`) um zwei volle Stufen auf
    **`W ≤ 7`** (d. h. `limsup (2 Q(k) - k) - liminf (2 Q(k) - k) ≥ 8`) über den selbstreferentiellen
    2- und 5-Schritt-Fixpunkt-Bootstrap mit Großeltern-`Z`-Realisierbarkeit (reines `by decide`). -/
theorem satz9_aperiodisches_bandbreitenverbot_w6_und_w7 :
    StatementOf (@Erdos422Phase4Rolle1.bandbreite_w6_elim_zero) ∧
    StatementOf (@Erdos422Phase4Rolle1.bandbreite_w7_elim_zero) ∧
    StatementOf (@Erdos422Phase4Rolle1.bandbreite_w6_unmoeglich) ∧
    StatementOf (@Erdos422Phase4Rolle1.bandbreite_w7_unmoeglich) ∧
    StatementOf (@Erdos422Phase4Rolle1.bandbreite_w7_nat_unmoeglich) :=
  ⟨@Erdos422Phase4Rolle1.bandbreite_w6_elim_zero,
   @Erdos422Phase4Rolle1.bandbreite_w7_elim_zero,
   @Erdos422Phase4Rolle1.bandbreite_w6_unmoeglich,
   @Erdos422Phase4Rolle1.bandbreite_w7_unmoeglich,
   @Erdos422Phase4Rolle1.bandbreite_w7_nat_unmoeglich⟩

/-- **Phase 4, Satz 10 (Vektor 4C-2 — 100 % Unbedingte `L²`-Heisenberg- & `N^(1/4)`-Dual-Exzess-Dichotomie ohne `L^∞` und ohne `N_R ≤ 2`):**
    Exportiert alle 5 Theoreme von Block 4C-2A:
    1. Exakte kausale In-Grad-Master-Identität (0 Fehlerterm),
    2. exakte zentrierte Cauchy-Schwarz-Dyaden-Ungleichung & `V_R`-Fehlwerte-Zerlegung,
    3. 100 % unbedingte 2-Wege-`L²`-Heisenberg-Dichotomie *(Hinweis: die Schnittstellenbedingung `hα : α < 3/4`
       ist der exakte Nicht-Trivialitäts-Wächter, da die zweite Disjunktionsseite genau für `α < 3/4`
       eine strikt positive untere Schranke `3/4 - α - ε > 0` trägt)*,
    4. beschränktes `L²`-RMS `≤ C` erzwingt lineare Kausal-Varianz `limsup V_in(2M)/(2M) ≥ 9 / (4 C²)`,
    5. 100 % unbedingte `L²`-`N^(1/4)`-RMS-vs.-Quadratischer-Dual-Exzess-Dichotomie mit scharfer Konstante
       `c_{L²}^* = (243 / 262144)^(1/8) ≈ 0,417718`. -/
theorem satz10_unbedingte_l2_heisenberg_und_n_viertel_dual_exzess_dichotomie :
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2A_exact_causal_indegree_identity) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2A_centered_cs_step_and_VR_decomp) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2A_unconditional_L2_heisenberg_dichotomy) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2A_bounded_RMS_forces_linear_causal_variance) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2A_unconditional_L2_n_quarter_dichotomy) :=
  ⟨@Erdos422Phase4Rolle4.thm_4C2A_exact_causal_indegree_identity,
   @Erdos422Phase4Rolle4.thm_4C2A_centered_cs_step_and_VR_decomp,
   @Erdos422Phase4Rolle4.thm_4C2A_unconditional_L2_heisenberg_dichotomy,
   @Erdos422Phase4Rolle4.thm_4C2A_bounded_RMS_forces_linear_causal_variance,
   @Erdos422Phase4Rolle4.thm_4C2A_unconditional_L2_n_quarter_dichotomy⟩

/-- **Phase 4, Satz 11 (Vektor 4C-2 — Rekursive 2-Schritt-Kompositions-Kollisions-Master-Ungleichung & Pareto-Durchbruch durch `1/3`):**
    Exportiert alle 3 Theoreme von Block 4C-2B:
    1. Universelle strikte 2-Schritt-Kompositions-Kollisionsungleichung `256 A^5 < 625 W · S_2(g)^2 · S_2(f)`
       (0 Fehlerterm; Konstante `256/625 = 0,4096` ist exakt asymptotisch scharf),
    2. direkte Hofstadter-Rekursions-Kopplung (Form I mit `f = Q`, exakte Dual-Rekursions-Identität,
       Form II mit `f = R'` sowie `S_Q`-Elimination),
    3. strikter Durchbruch unter Phase 3 `satz7`s `1/3`-Decke: `S_2(R', N) ≤ λ N ⇒ S_Q(N)/N^2 ≤ 1/3 - 512/(1875 λ^3) + ε`
       (z. B. bei `λ = 2`: `187/625 = 0,2992 < 1/3`). -/
theorem satz11_rekursive_zweischritt_kollisions_master_ungleichung_und_pareto_durchbruch :
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2B_universal_twostep_composition_collision) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2B_hofstadter_recursive_collision_forms) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2B_pareto_breakthrough_over_satz7) :=
  ⟨@Erdos422Phase4Rolle4.thm_4C2B_universal_twostep_composition_collision,
   @Erdos422Phase4Rolle4.thm_4C2B_hofstadter_recursive_collision_forms,
   @Erdos422Phase4Rolle4.thm_4C2B_pareto_breakthrough_over_satz7⟩

/-- **Phase 4, Satz 12 (Vektor 4C-2 — Allgemeines `m₀`-Schwellen-Todeshals-Theorem, `ΔQ = 4`-Kaskade, kausale Brücke & `MinWitnessD5`):**
    Exportiert alle 4 Theoreme von Block 4C-2C:
    1. Allgemeines `m₀`-Schwellen-Todeshals-Theorem (automatisches `a_n, b_n ≥ 3`, `ΔQ(b_n) ≥ m_0 + 2`,
       4-fach-Pinning, makroskopische Klippe, unbedingter Todeshorizont `n ≤ 2 k_0 + 3 D - 3`),
    2. exakte `ΔQ = 4`-Dichotomie & 2-Schritt-Rekursions-Kaskade (`ΔQ(b_n) ≥ 5` oder `n ≤ 19`),
    3. nicht-zirkuläre globale kausale Brücke (`L ≤ Q k` ab `k_0` + `|ΔQ| ≤ L` + strikte Legalität bis
       `max N0 (2 * k0 + 3 * L - 2)` ⇒ globale strikte Legalität `1 ≤ Q n ≤ n - 1` für alle `n ≥ 3`;
       *Hinweis: klassisches Hofstadter-`Q` erfüllt kein uniformes `|ΔQ| ≤ L`, sodass Frage A offen bleibt*),
    4. `by decide`-Zertifizierung der minimalen Schärfezeugen `minWitnessD5` (`n = 13`, `T = 14`, `ΔQ = 5`)
       und `minWitnessD4_nec` (`T = 12`, Schärfe von `b_{n-1} ≥ k_0`). -/
theorem satz12_allgemeiner_schwellen_todeshals_dQ4_kaskade_kausale_bruecke_und_min_witness_d5 :
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2C_general_threshold_death_neck) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2C_dQ4_dichotomy_and_2step_cascade) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2C_causal_bridge_global_well_defined) ∧
    StatementOf (@Erdos422Phase4Rolle4.thm_4C2C_min_witness_dQ5_and_necessity) :=
  ⟨@Erdos422Phase4Rolle4.thm_4C2C_general_threshold_death_neck,
   @Erdos422Phase4Rolle4.thm_4C2C_dQ4_dichotomy_and_2step_cascade,
   @Erdos422Phase4Rolle4.thm_4C2C_causal_bridge_global_well_defined,
   @Erdos422Phase4Rolle4.thm_4C2C_min_witness_dQ5_and_necessity⟩

end Phase4Erdos422

-- Vollständiges Axiom-Audit aller 12 Phase-4-Hauptsätze
#print axioms Phase4Erdos422.satz1_midpoint_clopen_engine_conolly_und_basisverdopplung
#print axioms Phase4Erdos422.satz2_all_m_schockspitzen_verdopplung_und_positiv_dichter_clopen_zylinder
#print axioms Phase4Erdos422.satz3_T4_vollbeweis_existenz_fehlwerte_nichtmonotonie_und_scharfe_abweichung
#print axioms Phase4Erdos422.satz4_conolly_subadditivitaet_intervallsteigung_und_flachdichte
#print axioms Phase4Erdos422.satz5_q1_multischritt_hexagon_kontraktion_und_conolly_block_kopplung
#print axioms Phase4Erdos422.satz6_vk_erste_haelfte_lockin_schalenend_reset_und_driftfreiheit
#print axioms Phase4Erdos422.satz7_gekoppelte_periode_8_unmoeglichkeit
#print axioms Phase4Erdos422.satz8_gekoppelte_periode_10_unmoeglichkeit
#print axioms Phase4Erdos422.satz9_aperiodisches_bandbreitenverbot_w6_und_w7
#print axioms Phase4Erdos422.satz10_unbedingte_l2_heisenberg_und_n_viertel_dual_exzess_dichotomie
#print axioms Phase4Erdos422.satz11_rekursive_zweischritt_kollisions_master_ungleichung_und_pareto_durchbruch
#print axioms Phase4Erdos422.satz12_allgemeiner_schwellen_todeshals_dQ4_kaskade_kausale_bruecke_und_min_witness_d5
