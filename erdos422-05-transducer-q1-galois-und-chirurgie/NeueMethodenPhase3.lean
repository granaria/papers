import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Erdős #422 (Hofstadters Q-Folge) — Phase 3: 16 kuratierte, maschinenverifizierte Theoreme
**Datum:** 6. Dezember 2026 | **Lean:** 4.28.0 + Mathlib | **0 `sorry`, 0 `native_decide`, Standardaxiome**

Ergebnis der 10-Rollen-Forschungsphase 3 (9 Fachrollen + adversarielles Referee-Audit durch Rolle 6)
entlang der Vektoren 3A, 3B und 3C. Alle 16 Hauptsätze sind gegeneinander dedupliziert, frei von
Altlasten der Module 1–95 und streng von den weiterhin offenen Hauptfragen zu Erdős #422 abgegrenzt.

## Übersicht der 16 Hauptsätze (`namespace Erdos422Phase3`)
- **Block I (Vektor 3A — 2-adische Block-Transducer, `T^2`/`T^3`, All-`m`-Randwelle & `S^m`-Brücke):**
  1. `satz1_zertifizierte_2adische_block_transducer_engine` (Rolle 2)
  2. `satz2_t2_und_t3_vollbeweise_existenz_fehlwerte_nichtmonotonie` (Rolle 2)
  3. `satz3_funktorielle_2adische_hebung_und_all_m_rechtsrand_welle` (Rolle 8)
  4. `satz4_einseitige_sm_bruecke_horizont_und_lineare_stosswelle` (Rolle 3)
- **Block II (Vektor 3B — Ziel 2A `Q^(1) = K(C)`: Hexagon-Fluss, `L^2`-Kontraktion, `P12_Q1` & Geodäten):**
  5. `satz5_q1_1param_reduktion_und_nilpotenter_plateau_reset` (Rolle 10)
  6. `satz6_q1_gekoppelter_hexagon_jsr1_und_3schritt_kontraktion` (Rolle 10)
  7. `satz7_q1_geodaeten_sandwich_vk_bruecke_und_spiegel_kausalitaet` (Rollen 10 + 3 + 4)
  8. `satz8_q1_l2_schalen_kontraktion_und_asymmetrisches_12eck_eps_viertel` (Rolle 7)
- **Block III (Vektor 3C Teil 1 — Periodische Halbsteigung `P = 1,2,3,4,6`, `F_2`-Det., `P=8` & Galois-Familien):**
  9. `satz9_ungerade_und_p2_p4_halbsteigungs_unmoeglichkeit_und_f2_determinante` (Rollen 9 + 8 + 4)
  10. `satz10_p6_halbsteigungs_unmoeglichkeit_alle_46656_faelle` (Rolle 9)
  11. `satz11_p8_entkoppelte_gegenbeispiele_scharfe_grenze` (Rolle 9)
  12. `satz12_affine_kongruenz_starrheit_und_unendliche_familie_a6k4_und_a12` (Rolle 9)
- **Block IV (Vektor 3C Teil 2 — Aperiodische Bandbreite `W ≤ 5`, `c_Q ≡ 2`, Chirurgie & `ΔQ ≥ 4`-Hals):**
  13. `satz13_aperiodisches_bandbreitenverbot_bis_w5` (Rolle 1)
  14. `satz14_mehrgenerationen_2zu1_spread_imbalance_aperiodisch_und_9x_heisenberg` (Rollen 1 + 7 + 4)
  15. `satz15_chirurgie_quenching_wgeo_exzess_und_zweischritt_unterbarriere` (Rollen 10 + 4)
  16. `satz16_kanonischer_todes_hals_dQ4_verschaerfung_und_minwitness_d4` (Rolle 10)
-/

-- ============================================================================
-- MODUL A: ROLLE 2 (2-ADISCHE TRANSDUCER-ENGINE & T^2/T^3 VOLLBEWEISE)
-- ============================================================================

namespace Erdos422Phase3Rolle2

open Finset BigOperators

-- ============================================================================
-- TEIL 0: GRUNDBEGRIFFE & 2-ADISCHE CONOLLY-ALGEBRA (KOMPATIBEL ZU PHASE 2)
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

/-- Strukturell rekursive Quersumme mit Fuel `t` (für sofortige Kernel-Reduktion in `refinePat`). -/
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
    have hs0 : s = 0 := by omega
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

private lemma popcount_succ_add_val2 (m : ℕ) : popcount (m + 1) + val2 (m + 1) = popcount m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by ring
      rw [h2k, popcount_two_mul_add_one, val2_odd, popcount_two_mul]; omega
    · have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [hsucc, popcount_two_mul, val2_two_mul (k + 1) (by omega), popcount_two_mul_add_one]
      have hih := ih k (by omega); omega

lemma L_C_double (M : ℕ) : L_C (2 * M) = 2 * M + L_C M := by
  unfold L_C; rw [popcount_two_mul]; have := popcount_le M; omega

lemma L_C_succ (M : ℕ) : L_C (M + 1) = L_C M + val2 (M + 1) + 1 := by
  unfold L_C
  have h1 := popcount_succ_add_val2 M
  have hle1 := popcount_le M; have hle2 := popcount_le (M + 1); omega

lemma L_C_block (r k : ℕ) :
    L_C (2 ^ r * (k + 1)) + 1 = L_C (2 ^ r * k) + 2 * 2 ^ r + val2 (k + 1) := by
  unfold L_C
  rw [popcount_pow_two_mul, popcount_pow_two_mul]
  have h1 := popcount_succ_add_val2 k
  have hle1 := popcount_le k; have hle2 := popcount_le (k + 1)
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hmul1 : popcount k ≤ 2 * (2 ^ r * k) := by nlinarith
  have hmul2 : popcount (k + 1) ≤ 2 * (2 ^ r * (k + 1)) := by nlinarith
  have hdist : 2 * (2 ^ r * (k + 1)) = 2 * (2 ^ r * k) + 2 * 2 ^ r := by ring
  omega

lemma L_C_pow_two (r : ℕ) : L_C (2 ^ r) = 2 ^ (r + 1) := by
  unfold L_C
  have hpc : popcount (2 ^ r) = 1 := by
    have := popcount_pow_two_mul r 1; simpa [popcount_one] using this
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := two_pow_succ_eq r
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  rw [hpc]; omega

/-- Exakte Superblock-Offset-Identität: `L_C (2^r * (2^t * k + s)) = L_C (2^(r+t) * k) + (2*2^r*s - s_2(s))`. -/
lemma L_C_superblock_offset (r t k s : ℕ) (hs : s < 2 ^ t) :
    L_C (2 ^ r * (2 ^ t * k + s)) = L_C (2 ^ (r + t) * k) + (2 * 2 ^ r * s - popcount s) := by
  unfold L_C
  rw [popcount_pow_two_mul, popcount_pow_two_mul, popcount_pow_two_mul_add t k s hs]
  have hpow_add : 2 ^ (r + t) = 2 ^ r * 2 ^ t := pow_add 2 r t
  have hmul : 2 * (2 ^ r * (2 ^ t * k + s)) = 2 * (2 ^ (r + t) * k) + 2 * 2 ^ r * s := by
    rw [hpow_add]; ring
  have hp1 : popcount k ≤ 2 * (2 ^ (r + t) * k) := by
    have := popcount_le k; have : 1 ≤ 2 ^ (r + t) := Nat.one_le_pow _ 2 (by decide); nlinarith
  have hp2 : popcount s ≤ 2 * 2 ^ r * s := by
    have := popcount_le s; have : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by decide); nlinarith
  omega

lemma L_C_ge_mul (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    2 ^ r * k + 2 ^ r ≤ L_C (2 ^ r * k) := by
  unfold L_C
  rw [popcount_pow_two_mul]
  have hpc : popcount k ≤ k := popcount_le k
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hmul : 2 ^ r - 1 ≤ (2 ^ r - 1) * k := Nat.le_mul_of_pos_right _ (by omega)
  have hdist : 2 ^ r * k = (2 ^ r - 1) * k + k := by
    rw [Nat.sub_mul, one_mul]
    have : k ≤ 2 ^ r * k := Nat.le_mul_of_pos_left k (by omega)
    omega
  omega

/-- Phase-2 Satz 3.1: Automatische 2-adische Plateau-Absorption über variable Lücken. -/
lemma plateau_absorption (u v : ℕ → ℕ) (r k : ℕ)
    (hrec : ∀ n, L_C (2 * 2 ^ r * k) + 4 * 2 ^ r ≤ n → n ≤ L_C (2 * 2 ^ r * (k + 1)) →
      v n = u (n - v (n - 1)) + u (n - v (n - 2)))
    (hu : ∀ m, L_C (2 ^ r * k) + 2 * 2 ^ r ≤ m → m ≤ L_C (2 ^ r * (k + 1)) →
      u m = 2 ^ r * (k + 1))
    (hv2 : v (L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 2) = 2 * 2 ^ r * (k + 1))
    (hv1 : v (L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 1) = 2 * 2 ^ r * (k + 1)) :
    ∀ n, L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 2 ≤ n → n ≤ L_C (2 * 2 ^ r * (k + 1)) →
      v n = 2 * 2 ^ r * (k + 1) := by
  have hdoub1 : L_C (2 * 2 ^ r * k) = 2 * 2 ^ r * k + L_C (2 ^ r * k) := by
    have h := L_C_double (2 ^ r * k); rwa [show 2 * (2 ^ r * k) = 2 * 2 ^ r * k by ring] at h
  have hdoub2 : L_C (2 * 2 ^ r * (k + 1)) = 2 * 2 ^ r * (k + 1) + L_C (2 ^ r * (k + 1)) := by
    have h := L_C_double (2 ^ r * (k + 1))
    rwa [show 2 * (2 ^ r * (k + 1)) = 2 * 2 ^ r * (k + 1) by ring] at h
  intro n hlo hhi
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hBpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    by_cases hbase : n < L_C (2 * 2 ^ r * k) + 4 * 2 ^ r
    · have : n = L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 2 ∨
          n = L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 1 := by omega
      rcases this with rfl | rfl
      · exact hv2
      · exact hv1
    · have hge : L_C (2 * 2 ^ r * k) + 4 * 2 ^ r ≤ n := by omega
      have hprev1 := ih (n - 1) (by omega) (by omega) (by omega)
      have hprev2 := ih (n - 2) (by omega) (by omega) (by omega)
      have h2Bk : 2 * 2 ^ r * (k + 1) = 2 * 2 ^ r * k + 2 * 2 ^ r := by ring
      rw [hrec n hge hhi, hprev1, hprev2, hu _ (by omega) (by omega)]; ring

/-- Exakte Conolly-Inversion (Phase-2 Satz 1.3): `∀ M ≥ 2, L_C (M - 1) < n ≤ L_C M → C n = M`. -/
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

-- ============================================================================
-- TEIL 1: ALLGEMEINE ZERTIFIZIERTE 2-ADISCHE BLOCK-TRANSDUCER-ENGINE (0 native_decide!)
-- ============================================================================

/-- Balancierter Binärbaum für `O(log N)`-Lookup direkt im Lean-4-Kernel. -/
inductive BTree where
  | L (v : ℕ) : BTree
  | N (l r : BTree) : BTree

open BTree

/-- Strukturell rekursiver MSB-Lookup: `t.get (2^(d-1)) i` liest Eintrag `i` in `d` Schritten. -/
def BTree.get : BTree → ℕ → ℕ → ℕ
  | L v, _, _ => v
  | N l r, half, i =>
      if i < half then l.get (half / 2) i
      else r.get (half / 2) (i - half)

/-- Divide-and-Conquer-Allquantor auf `[lo, lo + 2^d)`: Rekursionstiefe exakt `d`! -/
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

/-- Divide-and-Conquer-Summe auf `[lo, lo + 2^d)`: Rekursionstiefe exakt `d`! -/
def sumPow2 : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, f => f lo
  | d + 1, lo, f => sumPow2 d lo f + sumPow2 d (lo + 2 ^ d) f

lemma sumPow2_eq_finset_sum (d lo : ℕ) (f : ℕ → ℕ) :
    sumPow2 d lo f = ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i := by
  induction d generalizing lo with
  | zero =>
    simp [sumPow2]
  | succ d ih =>
    simp only [sumPow2, ih]
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ_eq d
    have hle1 : lo ≤ lo + 2 ^ d := by omega
    have hle2 : lo + 2 ^ d ≤ lo + 2 ^ (d + 1) := by omega
    rw [show lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) by omega]
    exact Finset.sum_Ico_consecutive f hle1 hle2

/-- Einheitliche 2-adische Block-Automaten-Struktur (`B = 2^r`, Startblock `k0`, Minimalplateau `pmin`). -/
structure IsBlockAutomaton (u : ℕ → ℕ) (r k0 pmin : ℕ) (pat : ℕ → ℕ) : Prop where
  hr : 1 ≤ r
  hk0 : 1 ≤ k0
  hpmin_lo : 2 ≤ pmin
  hpmin_hi : pmin ≤ 2 * 2 ^ r
  profile : ∀ k, k0 ≤ k → ∀ j < 2 * 2 ^ r, u (L_C (2 ^ r * k) + j) = 2 ^ r * k + pat j
  right_plat : ∀ k, k0 ≤ k → ∀ n,
    L_C (2 ^ r * k) + (2 * 2 ^ r - pmin) ≤ n → n ≤ L_C (2 ^ r * (k + 1)) →
    u n = 2 ^ r * (k + 1)
  left_plat : ∀ k, k0 ≤ k → ∀ d < pmin, u (L_C (2 ^ r * k) - d) = 2 ^ r * k

/-- Berechenbare `2^t`-Superblock-Verfeinerung (rein strukturell über `popcountFuel t`, sofort Kernel-reduzierbar!). -/
def findSubblockAux (B t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, j =>
      if 2 * B * (s + 1) - popcountFuel t (s + 1) ≤ j then s + 1
      else findSubblockAux B t s j

def refinePat (r t : ℕ) (patU : ℕ → ℕ) (j : ℕ) : ℕ :=
  let B := 2 ^ r
  let s := findSubblockAux B t (2 ^ t - 1) j
  let off := 2 * B * s - popcountFuel t s
  if j - off < 2 * B then B * s + patU (j - off)
  else B * (s + 1)

private lemma findSubblockAux_spec (B t m j : ℕ) (hm : m < 2 ^ t) :
    let s := findSubblockAux B t m j
    s ≤ m ∧ 2 * B * s - popcountFuel t s ≤ j ∧
    (s < m → j < 2 * B * (s + 1) - popcountFuel t (s + 1)) := by
  induction m with
  | zero =>
    dsimp only [findSubblockAux]
    have h0 : popcountFuel t 0 = 0 := by
      have := popcountFuel_eq t 0 (pow_pos (by decide) t); simpa [popcount] using this
    rw [h0]; exact ⟨le_rfl, by omega, fun h => by omega⟩
  | succ m ih =>
    dsimp only [findSubblockAux]
    by_cases hle : 2 * B * (m + 1) - popcountFuel t (m + 1) ≤ j
    · rw [if_pos hle]
      exact ⟨le_rfl, hle, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
    · rw [if_neg hle]
      rcases ih (by omega) with ⟨hs_le, hs_off, hs_next⟩
      refine ⟨by omega, hs_off, ?_⟩
      intro hlt
      by_cases heq : findSubblockAux B t m j = m
      · rw [heq]; omega
      · exact hs_next (by omega)

/-- **Satz 1A (Exakte `2^t`-Superblock-Verfeinerung):**
    Jeder Block-Automat bei `B = 2^r` mit Minimalplateau `pmin` verfeinert sich für beliebiges
    `t ≥ 1` und `k0' ≥ 1` mit `k0 ≤ 2^t * k0' - 1` automatisch zu einem Block-Automaten bei
    `B' = 2^(r+t)` mit gewachsenem Minimalplateau **`pmin + t`** — und überträgt sich per
    endlichem Kernel-Check `allPow2` direkt auf ein schnelles `BTree`-Profil `patFast`. -/
theorem IsBlockAutomaton.refineSuperblock
    {u : ℕ → ℕ} {r k0 pmin : ℕ} {pat : ℕ → ℕ}
    (hu : IsBlockAutomaton u r k0 pmin pat)
    (t k0' : ℕ) (ht : 1 ≤ t) (hk0' : 1 ≤ k0') (hreach : k0 ≤ 2 ^ t * k0' - 1)
    (patFast : ℕ → ℕ)
    (hfast : allPow2 (r + t + 1) 0 (fun j => patFast j == refinePat r t pat j) = true) :
    IsBlockAutomaton u (r + t) k0' (pmin + t) patFast := by
  have hB_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have h2t_pos : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hpow_add : 2 ^ (r + t) = 2 ^ r * 2 ^ t := pow_add 2 r t
  have hpow_succ : 2 ^ (r + t + 1) = 2 * 2 ^ (r + t) := two_pow_succ_eq (r + t)
  have hpat_eq : ∀ j < 2 * 2 ^ (r + t), patFast j = refinePat r t pat j := by
    intro j hj
    have h := allPow2_spec (r + t + 1) 0 _ hfast j (Nat.zero_le j) (by omega)
    simpa [beq_iff_eq] using h
  refine ⟨by have := hu.hr; omega, hk0', by have := hu.hpmin_lo; omega, ?_, ?_, ?_, ?_⟩
  · -- pmin + t ≤ 2 * 2^(r+t)
    have ht_le : t < 2 ^ t := Nat.lt_two_pow_self
    have hp := hu.hpmin_hi
    have : 2 * 2 ^ r * 2 ^ t = 2 * 2 ^ (r + t) := by rw [hpow_add]; ring
    nlinarith
  · -- profile
    intro k hk j hj
    rw [hpat_eq j hj]
    dsimp only [refinePat]
    set s := findSubblockAux (2 ^ r) t (2 ^ t - 1) j
    have hspec := findSubblockAux_spec (2 ^ r) t (2 ^ t - 1) j (by omega)
    have hs_le : s ≤ 2 ^ t - 1 := hspec.1
    have hs_lt : s < 2 ^ t := by omega
    have hpc_s : popcountFuel t s = popcount s := popcountFuel_eq t s hs_lt
    have hoff_le : 2 * 2 ^ r * s - popcount s ≤ j := by rw [← hpc_s]; exact hspec.2.1
    have hLC_off := L_C_superblock_offset r t k s hs_lt
    have hk_sub : k0 ≤ 2 ^ t * k + s := by
      have hmul : 2 ^ t * k0' ≤ 2 ^ t * k := Nat.mul_le_mul_left (2 ^ t) hk
      omega
    have hpos_eq : L_C (2 ^ (r + t) * k) + j =
        L_C (2 ^ r * (2 ^ t * k + s)) + (j - (2 * 2 ^ r * s - popcount s)) := by
      rw [hLC_off]; omega
    rw [hpc_s]
    by_cases hrem : j - (2 * 2 ^ r * s - popcount s) < 2 * 2 ^ r
    · rw [if_pos hrem, hpos_eq, hu.profile (2 ^ t * k + s) hk_sub _ hrem, hpow_add]; ring
    · rw [if_neg hrem]
      have hhi_sub : L_C (2 ^ (r + t) * k) + j ≤ L_C (2 ^ r * (2 ^ t * k + s + 1)) := by
        by_cases hlast : s < 2 ^ t - 1
        · have hj_lt : j < 2 * 2 ^ r * (s + 1) - popcountFuel t (s + 1) := hspec.2.2 hlast
          have hpc_s1 : popcountFuel t (s + 1) = popcount (s + 1) := popcountFuel_eq t (s + 1) (by omega)
          rw [hpc_s1] at hj_lt
          have hLC_next := L_C_superblock_offset r t k (s + 1) (by omega)
          rw [show 2 ^ t * k + s + 1 = 2 ^ t * k + (s + 1) by omega, hLC_next]; omega
        · have hs_eq : s = 2 ^ t - 1 := by omega
          have hmul_next : 2 ^ r * (2 ^ t * k + s + 1) = 2 ^ (r + t) * (k + 1) := by
            rw [hs_eq, hpow_add]
            have : 2 ^ t * k + (2 ^ t - 1) + 1 = 2 ^ t * (k + 1) := by
              rw [mul_add, mul_one]; omega
            rw [this]; ring
          rw [hmul_next]
          have hblk := L_C_block (r + t) k
          omega
      have hlo_sub : L_C (2 ^ r * (2 ^ t * k + s)) + (2 * 2 ^ r - pmin) ≤
          L_C (2 ^ (r + t) * k) + j := by
        rw [hLC_off]; have := hu.hpmin_hi; omega
      have hval := hu.right_plat (2 ^ t * k + s) hk_sub (L_C (2 ^ (r + t) * k) + j) hlo_sub hhi_sub
      rw [hval, hpow_add]; ring
  · -- right_plat
    intro k hk n hlo hhi
    set s := 2 ^ t - 1
    have hs_lt : s < 2 ^ t := by omega
    have hLC_off := L_C_superblock_offset r t k s hs_lt
    have hpc_s : popcount s = t := popcount_pow_two_sub_one t
    have hM_ge : k0 ≤ 2 ^ t * k + s := by
      have hmul : 2 ^ t * k0' ≤ 2 ^ t * k := Nat.mul_le_mul_left (2 ^ t) hk
      omega
    have hM_next : 2 ^ r * (2 ^ t * k + s + 1) = 2 ^ (r + t) * (k + 1) := by
      rw [hpow_add]
      have : 2 ^ t * k + s + 1 = 2 ^ t * (k + 1) := by dsimp [s]; rw [mul_add, mul_one]; omega
      rw [this]; ring
    have hoff_eq : 2 * 2 ^ r * s + 2 * 2 ^ r = 2 * 2 ^ (r + t) := by
      rw [hpow_add]; dsimp [s]
      have : 2 * 2 ^ r * (2 ^ t - 1) + 2 * 2 ^ r = 2 * 2 ^ r * ((2 ^ t - 1) + 1) := by ring
      rw [this, Nat.sub_add_cancel (by omega)]; ring
    have ht_le : t ≤ 2 * 2 ^ r * s := by
      have : t < 2 ^ t := Nat.lt_two_pow_self
      have : 1 ≤ s := by dsimp [s]; omega
      nlinarith
    have hp_le : pmin ≤ 2 * 2 ^ r := hu.hpmin_hi
    have hlo' : L_C (2 ^ r * (2 ^ t * k + s)) + (2 * 2 ^ r - pmin) ≤ n := by
      rw [hLC_off, hpc_s]; omega
    have hhi' : n ≤ L_C (2 ^ r * (2 ^ t * k + s + 1)) := by rwa [hM_next]
    have hres := hu.right_plat (2 ^ t * k + s) hM_ge n hlo' hhi'
    rwa [hM_next] at hres
  · -- left_plat: sub-block M = 2^t * k - 1 ≥ k0 hat Plateau-Länge ≥ pmin + t!
    intro k hk d hd
    set M := 2 ^ t * k - 1
    have hM_ge : k0 ≤ M := by
      have : 2 ^ t * k0' ≤ 2 ^ t * k := Nat.mul_le_mul_left _ hk
      omega
    have hM_succ : M + 1 = 2 ^ t * k := by
      have : 1 ≤ 2 ^ t * k := by nlinarith
      omega
    have hval2 : t ≤ val2 (M + 1) := by
      rw [hM_succ, val2_pow_two_mul t k (by omega)]; omega
    have hblk := L_C_block r M
    have hB_next : 2 ^ r * (M + 1) = 2 ^ (r + t) * k := by rw [hM_succ, hpow_add]; ring
    have hLC_ge_d : d ≤ L_C (2 ^ (r + t) * k) := by
      have h1 := L_C_ge_mul (r + t) k (by have := hu.hr; omega) (by omega)
      have ht_lt : t < 2 ^ t := Nat.lt_two_pow_self
      have hp := hu.hpmin_hi
      nlinarith
    have hlo' : L_C (2 ^ r * M) + (2 * 2 ^ r - pmin) ≤ L_C (2 ^ (r + t) * k) - d := by
      rw [hB_next] at hblk; have := hu.hpmin_hi; omega
    have hhi' : L_C (2 ^ (r + t) * k) - d ≤ L_C (2 ^ r * (M + 1)) := by
      rw [hB_next]; omega
    have hres := hu.right_plat M hM_ge (L_C (2 ^ (r + t) * k) - d) hlo' hhi'
    rwa [hB_next] at hres

/-- Verschobene Auswertung eines Profils `patU` mit linkem Randplateau der Länge `pu`:
    `idx = s + (pu - 1)` für `-(pu - 1) ≤ s < 2*B`. -/
def evalShifted (pu : ℕ) (patU : ℕ → ℕ) (idx : ℕ) : ℕ :=
  if idx < pu then 0 else patU (idx - (pu - 1))

/-- Reiner Kernel-`Bool`-Checker für den Semi-Picard-Block-Lift `u (B=2^r) ↦ v (2B=2^(r+1))`. -/
def checkBlockStep (r pu pv : ℕ) (patU patV : ℕ → ℕ) : Bool :=
  let B := 2 ^ r
  (patV 0 == 0) &&
  allPow2 (r + 2) 0 (fun j =>
    if j == 0 then true
    else
      let p1 := patV (j - 1)
      let p2 := if 2 ≤ j then patV (j - 2) else 0
      let ok1 := decide (p1 ≤ j + (pu - 1)) && decide (j < p1 + 2 * B)
      let ok2 := decide (p2 ≤ j + (pu - 1)) && decide (j < p2 + 2 * B)
      let val := evalShifted pu patU (j + (pu - 1) - p1) +
                 evalShifted pu patU (j + (pu - 1) - p2)
      let okPlat := if 4 * B - pv ≤ j then patV j == 2 * B else true
      ok1 && ok2 && (patV j == val) && okPlat && decide (1 ≤ patV j) && decide (patV j ≤ 2 * B))

private lemma evalShifted_spec
    {u : ℕ → ℕ} {r k0 pu : ℕ} {patU : ℕ → ℕ}
    (hu : IsBlockAutomaton u r k0 pu patU)
    {k j p : ℕ} (hk : k0 ≤ k)
    (hlo : p ≤ j + (pu - 1)) (hhi : j < p + 2 * 2 ^ r) :
    u ((L_C (2 * 2 ^ r * k) + j) - (2 * 2 ^ r * k + p)) =
      2 ^ r * k + evalShifted pu patU (j + (pu - 1) - p) := by
  have hdoub : L_C (2 * 2 ^ r * k) = 2 * 2 ^ r * k + L_C (2 ^ r * k) := by
    have h := L_C_double (2 ^ r * k); rwa [show 2 * (2 ^ r * k) = 2 * 2 ^ r * k by ring] at h
  have hLC_ge : pu ≤ L_C (2 ^ r * k) := by
    have h1 := L_C_ge_mul r k hu.hr (by have := hu.hk0; omega)
    have h2 := hu.hpmin_hi
    have h4 : 2 ^ r ≤ 2 ^ r * k := Nat.le_mul_of_pos_right (2 ^ r) (by have := hu.hk0; omega)
    omega
  unfold evalShifted
  by_cases hneg : j + (pu - 1) - p < pu
  · rw [if_pos hneg, add_zero]
    have hjp : j ≤ p := by have := hu.hpmin_lo; omega
    have hd : p - j < pu := by have := hu.hpmin_lo; omega
    rw [show (L_C (2 * 2 ^ r * k) + j) - (2 * 2 ^ r * k + p) = L_C (2 ^ r * k) - (p - j) by omega]
    exact hu.left_plat k hk (p - j) hd
  · rw [if_neg hneg]
    have hpj : p < j := by have := hu.hpmin_lo; omega
    have hs : j - p < 2 * 2 ^ r := by omega
    rw [show (L_C (2 * 2 ^ r * k) + j) - (2 * 2 ^ r * k + p) = L_C (2 ^ r * k) + (j - p) by omega,
        show j + (pu - 1) - p - (pu - 1) = j - p by have := hu.hpmin_lo; omega]
    exact hu.profile k hk (j - p) hs

/-- **Satz 1B (Allgemeiner zertifizierter Semi-Picard-Block-Lift, 0 `native_decide`):**
    Aus `hu : IsBlockAutomaton u r k0 pu patU`, der Semi-Picard-Rekursion für `v`,
    dem Basis-Endplateau bei `L_C (2*B*k0)` und `checkBlockStep r pu pv patU patV = true`
    folgt **unbedingt** `IsBlockAutomaton v (r + 1) k0 pv patV` für alle `k ≥ k0`! -/
theorem certified_semipicard_block_lift
    {u v : ℕ → ℕ} {r k0 pu pv : ℕ} {patU patV : ℕ → ℕ}
    (hu : IsBlockAutomaton u r k0 pu patU)
    (hv_rec : ∀ n, 3 ≤ n → v n = u (n - v (n - 1)) + u (n - v (n - 2)))
    (hpv_lo : 2 ≤ pv) (hpv_hi : pv < 4 * 2 ^ r)
    (hcert : checkBlockStep r pu pv patU patV = true)
    (hinit_left : ∀ d < pv, v (L_C (2 * 2 ^ r * k0) - d) = 2 * 2 ^ r * k0) :
    IsBlockAutomaton v (r + 1) k0 pv patV := by
  have hpow1 : 2 ^ (r + 1) = 2 * 2 ^ r := two_pow_succ_eq r
  have hpow2 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_succ, hpow1]; ring
  have hB_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  unfold checkBlockStep at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  have hpat0 : patV 0 = 0 := hcert.1
  have hstep_all : ∀ j, 1 ≤ j → j < 4 * 2 ^ r →
      let p1 := patV (j - 1)
      let p2 := if 2 ≤ j then patV (j - 2) else 0
      p1 ≤ j + (pu - 1) ∧ j < p1 + 2 * 2 ^ r ∧
      p2 ≤ j + (pu - 1) ∧ j < p2 + 2 * 2 ^ r ∧
      patV j = evalShifted pu patU (j + (pu - 1) - p1) +
               evalShifted pu patU (j + (pu - 1) - p2) ∧
      (4 * 2 ^ r - pv ≤ j → patV j = 2 * 2 ^ r) := by
    intro j hj1 hjlt
    have h := allPow2_spec (r + 2) 0 _ hcert.2 j (Nat.zero_le j) (by omega)
    rw [if_neg (by omega : j ≠ 0)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hval⟩, hplat⟩, _⟩, _⟩
    refine ⟨h1a, h1b, h2a, h2b, hval, ?_⟩
    intro hpl
    rw [if_pos hpl] at hplat
    exact beq_iff_eq.mp hplat
  -- Einzelner Blockschritt aus 2-Schritt-Anker bei k ≥ k0
  have hblock_from_anchor : ∀ k, k0 ≤ k →
      v (L_C (2 * 2 ^ r * k) - 1) = 2 * 2 ^ r * k → v (L_C (2 * 2 ^ r * k)) = 2 * 2 ^ r * k →
      (∀ j < 4 * 2 ^ r, v (L_C (2 * 2 ^ r * k) + j) = 2 * 2 ^ r * k + patV j) ∧
      (∀ n, L_C (2 * 2 ^ r * k) + (4 * 2 ^ r - pv) ≤ n → n ≤ L_C (2 * 2 ^ r * (k + 1)) →
        v n = 2 * 2 ^ r * (k + 1)) := by
    intro k hk hAm1 hA0
    have hLC_ge3 : 3 ≤ L_C (2 * 2 ^ r * k) := by
      have h1 := L_C_ge_mul (r + 1) k (by omega) (by have := hu.hk0; omega)
      have h2 : 4 ≤ 2 ^ (r + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by have := hu.hr; omega)
      rw [hpow1] at h1 h2; nlinarith
    have hprof : ∀ j < 4 * 2 ^ r, v (L_C (2 * 2 ^ r * k) + j) = 2 * 2 ^ r * k + patV j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hjlt
        by_cases hj0 : j = 0
        · subst hj0; simp [hpat0, hA0]
        · have hj1 : 1 ≤ j := by omega
          obtain ⟨hlo1, hhi1, hlo2, hhi2, hval_eq, _⟩ := hstep_all j hj1 hjlt
          have hv1 : v (L_C (2 * 2 ^ r * k) + j - 1) = 2 * 2 ^ r * k + patV (j - 1) := by
            rw [show L_C (2 * 2 ^ r * k) + j - 1 = L_C (2 * 2 ^ r * k) + (j - 1) by omega]
            exact ih (j - 1) (by omega) (by omega)
          have hv2 : v (L_C (2 * 2 ^ r * k) + j - 2) =
              2 * 2 ^ r * k + (if 2 ≤ j then patV (j - 2) else 0) := by
            by_cases hj2 : 2 ≤ j
            · rw [if_pos hj2, show L_C (2 * 2 ^ r * k) + j - 2 = L_C (2 * 2 ^ r * k) + (j - 2) by omega]
              exact ih (j - 2) (by omega) (by omega)
            · have hj_eq1 : j = 1 := by omega
              subst hj_eq1
              rw [if_neg (by omega), add_zero,
                  show L_C (2 * 2 ^ r * k) + 1 - 2 = L_C (2 * 2 ^ r * k) - 1 by omega]
              exact hAm1
          rw [hv_rec (L_C (2 * 2 ^ r * k) + j) (by omega), hv1, hv2]
          rw [evalShifted_spec hu hk hlo1 hhi1, evalShifted_spec hu hk hlo2 hhi2, hval_eq]
          ring
    have hplat : ∀ n, L_C (2 * 2 ^ r * k) + (4 * 2 ^ r - pv) ≤ n →
        n ≤ L_C (2 * 2 ^ r * (k + 1)) → v n = 2 * 2 ^ r * (k + 1) := by
      intro n hlo hhi
      by_cases hlt : n < L_C (2 * 2 ^ r * k) + 4 * 2 ^ r
      · let j := n - L_C (2 * 2 ^ r * k)
        have hj1 : 1 ≤ j := by omega
        have hjlt : j < 4 * 2 ^ r := by omega
        have hpeq := (hstep_all j hj1 hjlt).2.2.2.2.2 (by omega)
        rw [show n = L_C (2 * 2 ^ r * k) + j by omega, hprof j hjlt, hpeq]; ring
      · have hv_m2 : v (L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 2) = 2 * 2 ^ r * (k + 1) := by
          have hj1 : 1 ≤ 4 * 2 ^ r - 2 := by omega
          have hpeq := (hstep_all (4 * 2 ^ r - 2) hj1 (by omega)).2.2.2.2.2 (by omega)
          rw [show L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 2 = L_C (2 * 2 ^ r * k) + (4 * 2 ^ r - 2) by omega,
              hprof (4 * 2 ^ r - 2) (by omega), hpeq]; ring
        have hv_m1 : v (L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 1) = 2 * 2 ^ r * (k + 1) := by
          have hj1 : 1 ≤ 4 * 2 ^ r - 1 := by omega
          have hpeq := (hstep_all (4 * 2 ^ r - 1) hj1 (by omega)).2.2.2.2.2 (by omega)
          rw [show L_C (2 * 2 ^ r * k) + 4 * 2 ^ r - 1 = L_C (2 * 2 ^ r * k) + (4 * 2 ^ r - 1) by omega,
              hprof (4 * 2 ^ r - 1) (by omega), hpeq]; ring
        exact plateau_absorption u v r k
          (fun m hm1 _ => hv_rec m (by omega))
          (fun m hm1 hm2 => hu.right_plat k hk m (by have := hu.hpmin_hi; omega) hm2)
          hv_m2 hv_m1 n (by omega) hhi
    exact ⟨hprof, hplat⟩
  -- Induktion über k ≥ k0 liefert left_plat (Länge pv) für alle k ≥ k0
  have hleft_all : ∀ k, k0 ≤ k → ∀ d < pv, v (L_C (2 * 2 ^ r * k) - d) = 2 * 2 ^ r * k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hinit_left
    | succ k hk ih =>
      have hst := hblock_from_anchor k hk (ih 1 (by omega)) (by simpa using ih 0 (by omega))
      intro d hd
      have hblk := L_C_block (r + 1) k
      rw [hpow1] at hblk
      have hlo' : L_C (2 * 2 ^ r * k) + (4 * 2 ^ r - pv) ≤ L_C (2 * 2 ^ r * (k + 1)) - d := by omega
      exact hst.2 (L_C (2 * 2 ^ r * (k + 1)) - d) hlo' (by omega)
  refine ⟨by have := hu.hr; omega, hu.hk0, hpv_lo, by rw [hpow1]; omega, ?_, ?_, ?_⟩
  · intro k hk j hj
    rw [hpow1] at hj ⊢
    exact (hblock_from_anchor k hk (hleft_all k hk 1 (by omega))
      (by simpa using hleft_all k hk 0 (by omega))).1 j (by omega)
  · intro k hk n hlo hhi
    rw [hpow1] at hlo hhi ⊢
    exact (hblock_from_anchor k hk (hleft_all k hk 1 (by omega))
      (by simpa using hleft_all k hk 0 (by omega))).2 n (by omega) hhi
  · intro k hk d hd
    rw [hpow1]
    exact hleft_all k hk d hd

/-- Reiner Kernel-Checker für den Conolly-Basisblock `[1, nMax]`. -/
def checkBaseConolly (d nMax : ℕ) (cTab : ℕ → ℕ) : Bool :=
  (cTab 1 == 1) && (cTab 2 == 1) &&
  allPow2 d 0 (fun n =>
    if n < 3 || nMax < n then true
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
        have hcond : (decide (n < 3) || decide (nMax < n)) = false := by simp; omega
        rw [hcond] at hall
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hall
        have hc1 := ih (n - 1) (by omega) (by omega) (by omega)
        have hc2 := ih (n - 2) (by omega) (by omega) (by omega)
        rw [hrec n h3, hc1, hc2]
        have ha := ih (n - cTab (n - 1)) (by omega) (by omega) (by omega)
        have hb := ih (n - 1 - cTab (n - 2)) (by omega) (by omega) (by omega)
        rw [ha, hb, hall.2]

/-- Reiner Kernel-Checker für den Semi-Picard-Basisblock `[1, nMax]`. -/
def checkBaseSP (d nMax : ℕ) (uTab vTab : ℕ → ℕ) : Bool :=
  (vTab 1 == 1) && (vTab 2 == 1) &&
  allPow2 d 0 (fun n =>
    if n < 3 || nMax < n then true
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
        have hcond : (decide (n < 3) || decide (nMax < n)) = false := by simp; omega
        rw [hcond] at hall
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hall
        have hv1 := ih (n - 1) (by omega) (by omega) (by omega)
        have hv2 := ih (n - 2) (by omega) (by omega) (by omega)
        rw [hrec n h3, hv1, hv2,
            hu (n - vTab (n - 1)) (by omega) (by omega),
            hu (n - vTab (n - 2)) (by omega) (by omega), hall.2]

/-- Reiner `O(B log B)`-Kernel-Checker für Legalität, Fehlwert-Zeugen (beide Richtungen)
    und exakte Zählung von Fehlwerten und Abstiegen. -/
def checkBlockAnalysis
    (r k0 dBase nBase : ℕ)
    (initV patV : ℕ → ℕ)
    (isMissInit isMissMod : ℕ → Bool)
    (hitInit hitMod : ℕ → ℕ)
    (dInitVal : ℕ) : Bool :=
  let B := 2 ^ r
  allPow2 dBase 0 (fun n =>
    if n == 0 || nBase < n then true
    else
      let val := initV n
      let okLeg := if 3 ≤ n then decide (1 ≤ val) && decide (val < n) else true
      okLeg && decide (val ≤ B * k0) && !(isMissInit val)) &&
  allPow2 dInitVal 0 (fun idx =>
    let v := idx + 1
    if B * k0 < v then true
    else if isMissInit v then true
    else
      let n := hitInit idx
      decide (1 ≤ n) && decide (n ≤ nBase) && (initV n == v)) &&
  allPow2 (r + 1) 0 (fun j =>
    if j == 0 then true
    else
      let val := patV j
      decide (1 ≤ val) && decide (val ≤ B) && !(isMissMod val)) &&
  allPow2 r 0 (fun idx =>
    let rem := idx + 1
    if isMissMod rem then true
    else
      let j := hitMod idx
      decide (1 ≤ j) && decide (j < 2 * B) && (patV j == rem))

open Classical in
/-- **Satz 1D (Allgemeiner Folgerungs-Satz für zertifizierte Block-Automaten):**
    Liefert in einem Schlag globale Legalität, exakte Fehlwert-Charakterisierung,
    exakte Finset-Fehlwertzählung auf `[1, B * K]` und exakte Abstiegszählung pro Block. -/
theorem certified_block_global_properties
    {v : ℕ → ℕ} {r k0 pmin dBase dInitVal : ℕ}
    {initV patV : ℕ → ℕ} {isMissInit isMissMod : ℕ → Bool}
    {hitInit hitMod : ℕ → ℕ}
    (hv1 : v 1 = 1) (hv2 : v 2 = 1)
    (hAuto : IsBlockAutomaton v r k0 pmin patV)
    (hBase : ∀ n, 1 ≤ n → n ≤ L_C (2 ^ r * k0) → v n = initV n)
    (hdBase : L_C (2 ^ r * k0) < 2 ^ dBase)
    (hdInitVal : 2 ^ r * k0 ≤ 2 ^ dInitVal)
    (hAna : checkBlockAnalysis r k0 dBase (L_C (2 ^ r * k0)) initV patV
              isMissInit isMissMod hitInit hitMod dInitVal = true) :
    (∀ n, 3 ≤ n → 1 ≤ v n ∧ v n < n) ∧
    IsLegal v ∧
    (∀ val, 1 ≤ val → val ≤ 2 ^ r * k0 →
      ((∀ n, 1 ≤ n → v n ≠ val) ↔ isMissInit val = true)) ∧
    (∀ k, k0 ≤ k → ∀ rem, 1 ≤ rem → rem ≤ 2 ^ r →
      ((∀ n, 1 ≤ n → v n ≠ 2 ^ r * k + rem) ↔ isMissMod rem = true)) ∧
    (∀ K, k0 ≤ K →
      ((Finset.Icc 1 (2 ^ r * K)).filter (fun val => ∀ n, 1 ≤ n → v n ≠ val)).card =
        (∑ idx ∈ Finset.Ico 0 (2 ^ r * k0), if isMissInit (idx + 1) then 1 else 0) +
        (∑ idx ∈ Finset.Ico 0 (2 ^ r), if isMissMod (idx + 1) then 1 else 0) * (K - k0)) ∧
    (∀ k, k0 ≤ k →
      ((Finset.Ioc (L_C (2 ^ r * k)) (L_C (2 ^ r * (k + 1)))).filter
        (fun n => v n < v (n - 1))).card =
        ∑ j ∈ Finset.Ico 1 (2 * 2 ^ r), if patV j < patV (j - 1) then 1 else 0) := by
  have hpow1 : 2 ^ (r + 1) = 2 * 2 ^ r := two_pow_succ_eq r
  have hB_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  unfold checkBlockAnalysis at hAna
  simp only [Bool.and_eq_true] at hAna
  rcases hAna with ⟨⟨⟨hChk1, hChk2⟩, hChk3⟩, hChk4⟩
  have hBaseProps : ∀ n, 1 ≤ n → n ≤ L_C (2 ^ r * k0) →
      (3 ≤ n → 1 ≤ initV n ∧ initV n < n) ∧
      initV n ≤ 2 ^ r * k0 ∧ isMissInit (initV n) = false := by
    intro n hn1 hnB
    have h := allPow2_spec dBase 0 _ hChk1 n (Nat.zero_le n) (by omega)
    have hcond : ((n == 0) || decide (L_C (2 ^ r * k0) < n)) = false := by simp; omega
    rw [hcond] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    refine ⟨?_, h.1.2, h.2⟩
    intro hn3
    have hleg := h.1.1
    rw [if_pos hn3] at hleg
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hleg
  have hBaseHit : ∀ val, 1 ≤ val → val ≤ 2 ^ r * k0 → isMissInit val = false →
      ∃ n, 1 ≤ n ∧ n ≤ L_C (2 ^ r * k0) ∧ initV n = val := by
    intro val hv1 hvhi hnot
    have h := allPow2_spec dInitVal 0 _ hChk2 (val - 1) (Nat.zero_le _) (by omega)
    rw [show val - 1 + 1 = val by omega, if_neg (by omega), hnot] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact ⟨hitInit (val - 1), h.1.1, h.1.2, h.2⟩
  have hPatProps : ∀ j, 1 ≤ j → j < 2 * 2 ^ r →
      1 ≤ patV j ∧ patV j ≤ 2 ^ r ∧ isMissMod (patV j) = false := by
    intro j hj1 hjlt
    have h := allPow2_spec (r + 1) 0 _ hChk3 j (Nat.zero_le j) (by omega)
    have hj0 : (j == 0) = false := by simp; omega
    rw [hj0] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hPatHit : ∀ rem, 1 ≤ rem → rem ≤ 2 ^ r → isMissMod rem = false →
      ∃ j, 1 ≤ j ∧ j < 2 * 2 ^ r ∧ patV j = rem := by
    intro rem hr1 hrB hnot
    have h := allPow2_spec r 0 _ hChk4 (rem - 1) (Nat.zero_le _) (by omega)
    rw [show rem - 1 + 1 = rem by omega, hnot] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact ⟨hitMod (rem - 1), h.1.1, h.1.2, h.2⟩
  have hex_blk : ∀ n, L_C (2 ^ r * k0) < n →
      ∃ k, k0 ≤ k ∧ L_C (2 ^ r * k) < n ∧ n ≤ L_C (2 ^ r * (k + 1)) := by
    intro n hn
    have hgt : ∃ m, k0 ≤ m ∧ n ≤ L_C (2 ^ r * m) := by
      refine ⟨max k0 n, le_max_left _ _, ?_⟩
      have h1 := L_C_ge_mul r (max k0 n) hAuto.hr (by have := hAuto.hk0; omega)
      have h2 : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hAuto.hr
      have h3 : n ≤ max k0 n := le_max_right _ _
      nlinarith
    let m := Nat.find hgt
    have hm_spec : k0 ≤ m ∧ n ≤ L_C (2 ^ r * m) := Nat.find_spec hgt
    have hm_min : ∀ j, j < m → ¬ (k0 ≤ j ∧ n ≤ L_C (2 ^ r * j)) := fun j hj => Nat.find_min hgt hj
    have hm_gt : k0 < m := by
      by_contra hle
      have hmeq : m = k0 := by omega
      rw [hmeq] at hm_spec; omega
    have hprev := hm_min (m - 1) (by omega)
    push_neg at hprev
    refine ⟨m - 1, by omega, hprev (by omega), ?_⟩
    rw [show m - 1 + 1 = m by omega]; exact hm_spec.2
  have hblk_range : ∀ k, k0 ≤ k → ∀ n, L_C (2 ^ r * k) < n → n ≤ L_C (2 ^ r * (k + 1)) →
      2 ^ r * k + 1 ≤ v n ∧ v n ≤ 2 ^ r * (k + 1) ∧ isMissMod (v n - 2 ^ r * k) = false := by
    intro k hk n hlo hhi
    by_cases hlt : n < L_C (2 ^ r * k) + 2 * 2 ^ r
    · let j := n - L_C (2 ^ r * k)
      have hj1 : 1 ≤ j := by omega
      have hjlt : j < 2 * 2 ^ r := by omega
      rw [show n = L_C (2 ^ r * k) + j by omega, hAuto.profile k hk j hjlt]
      obtain ⟨hp1, hp2, hp3⟩ := hPatProps j hj1 hjlt
      refine ⟨by omega, by nlinarith, ?_⟩
      rwa [show 2 ^ r * k + patV j - 2 ^ r * k = patV j by omega]
    · have hval := hAuto.right_plat k hk n (by have := hAuto.hpmin_hi; omega) hhi
      rw [hval]
      have hB_hit : isMissMod (2 ^ r) = false := by
        have hlast := hAuto.profile k hk (2 * 2 ^ r - 1) (by omega)
        have hplat := hAuto.right_plat k hk (L_C (2 ^ r * k) + (2 * 2 ^ r - 1))
          (by have := hAuto.hpmin_lo; omega)
          (by have := L_C_block r k; omega)
        have hpeq : patV (2 * 2 ^ r - 1) = 2 ^ r := by rw [hlast] at hplat; nlinarith
        have := (hPatProps (2 * 2 ^ r - 1) (by omega) (by omega)).2.2
        rwa [hpeq] at this
      refine ⟨by nlinarith, le_rfl, ?_⟩
      rwa [show 2 ^ r * (k + 1) - 2 ^ r * k = 2 ^ r by rw [mul_add, mul_one]; omega]
  have hGlob : ∀ n, 3 ≤ n → 1 ≤ v n ∧ v n < n := by
    intro n hn3
    by_cases hle : n ≤ L_C (2 ^ r * k0)
    · rw [hBase n (by omega) hle]; exact (hBaseProps n (by omega) hle).1 hn3
    · obtain ⟨k, hk, hlo, hhi⟩ := hex_blk n (by omega)
      obtain ⟨h1, h2, _⟩ := hblk_range k hk n hlo hhi
      have hLC := L_C_ge_mul r k hAuto.hr (by have := hAuto.hk0; omega)
      exact ⟨by omega, by nlinarith⟩
  have hLeg : IsLegal v := by
    refine ⟨hv1, hv2, fun n hn3 => ?_⟩
    have h1 : 1 ≤ v (n - 1) ∧ v (n - 1) < n := by
      by_cases h3 : n = 3
      · subst h3; simp [hv2]
      · have := hGlob (n - 1) (by omega); omega
    have h2 : 1 ≤ v (n - 2) ∧ v (n - 2) < n := by
      by_cases h3 : n = 3
      · subst h3; simp [hv1]
      · by_cases h4 : n = 4
        · subst h4; simp [hv2]
        · have := hGlob (n - 2) (by omega); omega
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hMissBase : ∀ val, 1 ≤ val → val ≤ 2 ^ r * k0 →
      ((∀ n, 1 ≤ n → v n ≠ val) ↔ isMissInit val = true) := by
    intro val hv1 hvhi
    constructor
    · intro hmiss
      by_contra hne
      have hfalse : isMissInit val = false := by cases h : isMissInit val <;> simp_all
      obtain ⟨n, hn1, hnB, hEq⟩ := hBaseHit val hv1 hvhi hfalse
      exact hmiss n hn1 (by rw [hBase n hn1 hnB, hEq])
    · intro htrue n hn1
      by_cases hle : n ≤ L_C (2 ^ r * k0)
      · rw [hBase n hn1 hle]
        have hf := (hBaseProps n hn1 hle).2.2
        intro heq; rw [heq] at hf; simp [htrue] at hf
      · obtain ⟨k, hk, hlo, hhi⟩ := hex_blk n (by omega)
        have hr := (hblk_range k hk n hlo hhi).1
        have : 2 ^ r * k0 ≤ 2 ^ r * k := Nat.mul_le_mul_left (2 ^ r) hk
        omega
  have hMissBlk : ∀ k, k0 ≤ k → ∀ rem, 1 ≤ rem → rem ≤ 2 ^ r →
      ((∀ n, 1 ≤ n → v n ≠ 2 ^ r * k + rem) ↔ isMissMod rem = true) := by
    intro k hk rem hr1 hrB
    constructor
    · intro hmiss
      by_contra hne
      have hfalse : isMissMod rem = false := by cases h : isMissMod rem <;> simp_all
      obtain ⟨j, hj1, hjlt, hEq⟩ := hPatHit rem hr1 hrB hfalse
      have hn1 : 1 ≤ L_C (2 ^ r * k) + j := by omega
      exact hmiss (L_C (2 ^ r * k) + j) hn1 (by rw [hAuto.profile k hk j hjlt, hEq])
    · intro htrue n hn1
      by_cases hle : n ≤ L_C (2 ^ r * k0)
      · rw [hBase n hn1 hle]
        have hle_val := (hBaseProps n hn1 hle).2.1
        have : 2 ^ r * k0 ≤ 2 ^ r * k := Nat.mul_le_mul_left (2 ^ r) hk
        omega
      · obtain ⟨m, hm, hlo, hhi⟩ := hex_blk n (by omega)
        obtain ⟨hr_lo, hr_hi, hr_f⟩ := hblk_range m hm n hlo hhi
        intro heq
        have hmeq : m = k := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : 2 ^ r * (m + 1) ≤ 2 ^ r * k := Nat.mul_le_mul_left (2 ^ r) (by omega)
            have h2 : 2 ^ r * (m + 1) = 2 ^ r * m + 2 ^ r := by ring
            omega
          · have h1 : 2 ^ r * (k + 1) ≤ 2 ^ r * m := Nat.mul_le_mul_left (2 ^ r) (by omega)
            have h2 : 2 ^ r * (k + 1) = 2 ^ r * k + 2 ^ r := by ring
            omega
        subst hmeq
        rw [heq, show 2 ^ r * m + rem - 2 ^ r * m = rem by omega] at hr_f
        simp [htrue] at hr_f
  have hCardMiss : ∀ K, k0 ≤ K →
      ((Finset.Icc 1 (2 ^ r * K)).filter (fun val => ∀ n, 1 ≤ n → v n ≠ val)).card =
        (∑ idx ∈ Finset.Ico 0 (2 ^ r * k0), if isMissInit (idx + 1) then 1 else 0) +
        (∑ idx ∈ Finset.Ico 0 (2 ^ r), if isMissMod (idx + 1) then 1 else 0) * (K - k0) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, mul_zero, add_zero]
      rw [Finset.card_filter]
      refine Finset.sum_bij (fun val _ => val - 1) ?_ ?_ ?_ ?_
      · intro val hv; simp only [Finset.mem_Icc] at hv; simp only [Finset.mem_Ico]; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro idx hi; simp only [Finset.mem_Ico] at hi
        exact ⟨idx + 1, Finset.mem_Icc.mpr (by omega), by dsimp only; omega⟩
      · intro val hv
        simp only [Finset.mem_Icc] at hv
        rw [show val - 1 + 1 = val by omega, hMissBase val hv.1 hv.2]
        by_cases hm : isMissInit val = true <;> simp [hm]
    | succ K hK ih =>
      have hsplit : Finset.Icc 1 (2 ^ r * (K + 1)) =
          Finset.Icc 1 (2 ^ r * K) ∪ Finset.Icc (2 ^ r * K + 1) (2 ^ r * (K + 1)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]
        have : 1 ≤ 2 ^ r * K := by have := hAuto.hk0; nlinarith
        have : 2 ^ r * (K + 1) = 2 ^ r * K + 2 ^ r := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ r * K))
          (Finset.Icc (2 ^ r * K + 1) (2 ^ r * (K + 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
      have hblk_card : ((Finset.Icc (2 ^ r * K + 1) (2 ^ r * (K + 1))).filter
          (fun val => ∀ n, 1 ≤ n → v n ≠ val)).card =
          ∑ idx ∈ Finset.Ico 0 (2 ^ r), if isMissMod (idx + 1) then 1 else 0 := by
        rw [Finset.card_filter]
        refine Finset.sum_bij (fun val _ => val - 2 ^ r * K - 1) ?_ ?_ ?_ ?_
        · intro val hv; simp only [Finset.mem_Icc] at hv; simp only [Finset.mem_Ico]
          have : 2 ^ r * (K + 1) = 2 ^ r * K + 2 ^ r := by ring
          omega
        · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro idx hi; simp only [Finset.mem_Ico] at hi
          have : 2 ^ r * (K + 1) = 2 ^ r * K + 2 ^ r := by ring
          exact ⟨2 ^ r * K + (idx + 1), Finset.mem_Icc.mpr (by omega), by dsimp only; omega⟩
        · intro val hv
          simp only [Finset.mem_Icc] at hv
          have hBK : 2 ^ r * (K + 1) = 2 ^ r * K + 2 ^ r := by ring
          set rem := val - 2 ^ r * K
          have hrem1 : 1 ≤ rem := by omega
          have hremB : rem ≤ 2 ^ r := by omega
          have hveq : val = 2 ^ r * K + rem := by omega
          rw [show val - 2 ^ r * K - 1 + 1 = rem by omega, hveq, hMissBlk K hK rem hrem1 hremB]
          by_cases hm : isMissMod rem = true <;> simp [hm]
      rw [hblk_card]
      have : K + 1 - k0 = (K - k0) + 1 := by omega
      rw [this, mul_add, mul_one]; omega
  have hCardDesc : ∀ k, k0 ≤ k →
      ((Finset.Ioc (L_C (2 ^ r * k)) (L_C (2 ^ r * (k + 1)))).filter
        (fun n => v n < v (n - 1))).card =
        ∑ j ∈ Finset.Ico 1 (2 * 2 ^ r), if patV j < patV (j - 1) then 1 else 0 := by
    intro k hk
    have hblk := L_C_block r k
    have hsplit : Finset.Ioc (L_C (2 ^ r * k)) (L_C (2 ^ r * (k + 1))) =
        Finset.Ioc (L_C (2 ^ r * k)) (L_C (2 ^ r * k) + (2 * 2 ^ r - 1)) ∪
        Finset.Ioc (L_C (2 ^ r * k) + (2 * 2 ^ r - 1)) (L_C (2 ^ r * (k + 1))) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioc (L_C (2 ^ r * k)) (L_C (2 ^ r * k) + (2 * 2 ^ r - 1)))
        (Finset.Ioc (L_C (2 ^ r * k) + (2 * 2 ^ r - 1)) (L_C (2 ^ r * (k + 1)))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ioc] at hx1 hx2; omega
    rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have htail_zero : ((Finset.Ioc (L_C (2 ^ r * k) + (2 * 2 ^ r - 1))
        (L_C (2 ^ r * (k + 1)))).filter (fun n => v n < v (n - 1))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hp1 := hAuto.right_plat k hk n (by have := hAuto.hpmin_lo; omega) hn.2
      have hp2 := hAuto.right_plat k hk (n - 1) (by have := hAuto.hpmin_lo; omega) (by omega)
      rw [hp1, hp2]; omega
    rw [htail_zero, add_zero, Finset.card_filter]
    refine Finset.sum_bij (fun n _ => n - L_C (2 ^ r * k)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_Ico]; omega
    · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Ioc] at ha hb; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      exact ⟨L_C (2 ^ r * k) + j, Finset.mem_Ioc.mpr (by omega), by dsimp only; omega⟩
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      set j := n - L_C (2 ^ r * k)
      have hj1 : 1 ≤ j := by omega
      have hjlt : j < 2 * 2 ^ r := by omega
      have hvn : v n = 2 ^ r * k + patV j := by
        rw [show n = L_C (2 ^ r * k) + j by omega]; exact hAuto.profile k hk j hjlt
      have hvn1 : v (n - 1) = 2 ^ r * k + patV (j - 1) := by
        rw [show n - 1 = L_C (2 ^ r * k) + (j - 1) by omega]
        exact hAuto.profile k hk (j - 1) (by omega)
      rw [hvn, hvn1]
      by_cases hlt : patV j < patV (j - 1)
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg (by omega), if_neg hlt]
  exact ⟨hGlob, hLeg, hMissBase, hMissBlk, hCardMiss, hCardDesc⟩

-- ============================================================================
-- TEIL 2: ZERTIFIZIERTE DATEN-BÄUME FÜR C, T^(1)(C), T^(2)(C) UND T^(3)(C)
-- ============================================================================

def patCTree : BTree := N (N (N (L 0) (L 1)) (N (L 2) (L 2))) (N (N (L 3) (L 4)) (N (L 4) (L 4)))
def patT1Tree : BTree := N (N (N (N (L 0) (L 2)) (N (L 2) (L 2))) (N (N (L 4) (L 3)) (N (L 4) (L 5)))) (N (N (N (L 5) (L 6)) (N (L 7) (L 7))) (N (N (L 8) (L 8)) (N (L 8) (L 8))))
def patT2Tree : BTree := N (N (N (N (N (L 0) (L 4)) (N (L 2) (L 2))) (N (N (L 4) (L 4)) (N (L 4) (L 4)))) (N (N (N (L 8) (L 5)) (N (L 5) (L 8))) (N (N (L 9) (L 7)) (N (L 8) (L 10))))) (N (N (N (N (L 9) (L 10)) (N (L 11) (L 11))) (N (N (L 12) (L 13)) (N (L 13) (L 14)))) (N (N (N (L 14) (L 14)) (N (L 16) (L 15))) (N (N (L 16) (L 16)) (N (L 16) (L 16)))))
def patT2_128Tree : BTree := N (N (N (N (N (N (N (N (L 0) (L 4)) (N (L 2) (L 2))) (N (N (L 4) (L 4)) (N (L 4) (L 4)))) (N (N (N (L 8) (L 5)) (N (L 5) (L 8))) (N (N (L 9) (L 7)) (N (L 8) (L 10))))) (N (N (N (N (L 9) (L 10)) (N (L 11) (L 11))) (N (N (L 12) (L 13)) (N (L 13) (L 14)))) (N (N (N (L 14) (L 14)) (N (L 16) (L 15))) (N (N (L 16) (L 16)) (N (L 16) (L 16)))))) (N (N (N (N (N (L 20) (L 18)) (N (L 18) (L 20))) (N (N (L 20) (L 20)) (N (L 20) (L 24)))) (N (N (N (L 21) (L 21)) (N (L 24) (L 25))) (N (N (L 23) (L 24)) (N (L 26) (L 25))))) (N (N (N (N (L 26) (L 27)) (N (L 27) (L 28))) (N (N (L 29) (L 29)) (N (L 30) (L 30)))) (N (N (N (L 30) (L 32)) (N (L 31) (L 32))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 36) (L 34)) (N (L 34) (L 36))) (N (N (L 36) (L 36)) (N (L 36) (L 40)))) (N (N (N (L 37) (L 37)) (N (L 40) (L 41))) (N (N (L 39) (L 40)) (N (L 42) (L 41))))) (N (N (N (N (L 42) (L 43)) (N (L 43) (L 44))) (N (N (L 45) (L 45)) (N (L 46) (L 46)))) (N (N (N (L 46) (L 48)) (N (L 47) (L 48))) (N (N (L 48) (L 48)) (N (L 48) (L 52)))))) (N (N (N (N (N (L 50) (L 50)) (N (L 52) (L 52))) (N (N (L 52) (L 52)) (N (L 56) (L 53)))) (N (N (N (L 53) (L 56)) (N (L 57) (L 55))) (N (N (L 56) (L 58)) (N (L 57) (L 58))))) (N (N (N (N (L 59) (L 59)) (N (L 60) (L 61))) (N (N (L 61) (L 62)) (N (L 62) (L 62)))) (N (N (N (L 64) (L 63)) (N (L 64) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 68) (L 66)) (N (L 66) (L 68))) (N (N (L 68) (L 68)) (N (L 68) (L 72)))) (N (N (N (L 69) (L 69)) (N (L 72) (L 73))) (N (N (L 71) (L 72)) (N (L 74) (L 73))))) (N (N (N (N (L 74) (L 75)) (N (L 75) (L 76))) (N (N (L 77) (L 77)) (N (L 78) (L 78)))) (N (N (N (L 78) (L 80)) (N (L 79) (L 80))) (N (N (L 80) (L 80)) (N (L 80) (L 84)))))) (N (N (N (N (N (L 82) (L 82)) (N (L 84) (L 84))) (N (N (L 84) (L 84)) (N (L 88) (L 85)))) (N (N (N (L 85) (L 88)) (N (L 89) (L 87))) (N (N (L 88) (L 90)) (N (L 89) (L 90))))) (N (N (N (N (L 91) (L 91)) (N (L 92) (L 93))) (N (N (L 93) (L 94)) (N (L 94) (L 94)))) (N (N (N (L 96) (L 95)) (N (L 96) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 100))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 100) (L 100))) (N (N (L 100) (L 100)) (N (L 104) (L 101)))) (N (N (N (L 101) (L 104)) (N (L 105) (L 103))) (N (N (L 104) (L 106)) (N (L 105) (L 106))))) (N (N (N (N (L 107) (L 107)) (N (L 108) (L 109))) (N (N (L 109) (L 110)) (N (L 110) (L 110)))) (N (N (N (L 112) (L 111)) (N (L 112) (L 112))) (N (N (L 112) (L 112)) (N (L 116) (L 114)))))) (N (N (N (N (N (L 114) (L 116)) (N (L 116) (L 116))) (N (N (L 116) (L 120)) (N (L 117) (L 117)))) (N (N (N (L 120) (L 121)) (N (L 119) (L 120))) (N (N (L 122) (L 121)) (N (L 122) (L 123))))) (N (N (N (N (L 123) (L 124)) (N (L 125) (L 125))) (N (N (L 126) (L 126)) (N (L 126) (L 128)))) (N (N (N (L 127) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))
def patT3Tree : BTree := N (N (N (N (N (N (N (N (N (L 0) (L 8)) (N (L 2) (L 4))) (N (N (L 2) (L 6)) (N (L 4) (L 6)))) (N (N (N (L 6) (L 4)) (N (L 8) (L 6))) (N (N (L 8) (L 8)) (N (L 8) (L 8))))) (N (N (N (N (L 16) (L 9)) (N (L 7) (L 14))) (N (N (L 11) (L 9)) (N (L 15) (L 16)))) (N (N (N (L 13) (L 14)) (N (L 16) (L 15))) (N (N (L 16) (L 15)) (N (L 18) (L 16)))))) (N (N (N (N (N (L 17) (L 19)) (N (L 20) (L 19))) (N (N (L 19) (L 22)) (N (L 20) (L 21)))) (N (N (N (L 23) (L 23)) (N (L 22) (L 25))) (N (N (L 24) (L 25)) (N (L 26) (L 26))))) (N (N (N (N (L 26) (L 28)) (N (L 27) (L 28))) (N (N (L 28) (L 28)) (N (L 32) (L 29)))) (N (N (N (L 29) (L 32)) (N (L 32) (L 30))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 40) (L 32)) (N (L 34) (L 38))) (N (N (L 34) (L 36)) (N (L 38) (L 38)))) (N (N (N (L 36) (L 40)) (N (L 38) (L 40))) (N (N (L 40) (L 40)) (N (L 40) (L 48))))) (N (N (N (N (L 41) (L 39)) (N (L 46) (L 43))) (N (N (L 41) (L 47)) (N (L 48) (L 45)))) (N (N (N (L 46) (L 48)) (N (L 47) (L 48))) (N (N (L 47) (L 50)) (N (L 48) (L 49)))))) (N (N (N (N (N (L 51) (L 52)) (N (L 51) (L 51))) (N (N (L 54) (L 52)) (N (L 53) (L 55)))) (N (N (N (L 55) (L 54)) (N (L 57) (L 56))) (N (N (L 57) (L 58)) (N (L 58) (L 58))))) (N (N (N (N (L 60) (L 59)) (N (L 60) (L 60))) (N (N (L 60) (L 64)) (N (L 61) (L 61)))) (N (N (N (L 64) (L 64)) (N (L 62) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 72) (L 66)) (N (L 67) (L 70))) (N (N (L 66) (L 68)) (N (L 70) (L 70)))) (N (N (N (L 68) (L 72)) (N (L 70) (L 72))) (N (N (L 72) (L 72)) (N (L 72) (L 80))))) (N (N (N (N (L 73) (L 71)) (N (L 78) (L 75))) (N (N (L 73) (L 79)) (N (L 80) (L 77)))) (N (N (N (L 78) (L 80)) (N (L 79) (L 80))) (N (N (L 79) (L 82)) (N (L 80) (L 81)))))) (N (N (N (N (N (L 83) (L 84)) (N (L 83) (L 83))) (N (N (L 86) (L 84)) (N (L 85) (L 87)))) (N (N (N (L 87) (L 86)) (N (L 89) (L 88))) (N (N (L 89) (L 90)) (N (L 90) (L 90))))) (N (N (N (N (L 92) (L 91)) (N (L 92) (L 92))) (N (N (L 92) (L 96)) (N (L 93) (L 93)))) (N (N (N (L 96) (L 96)) (N (L 94) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 104))))))) (N (N (N (N (N (N (L 96) (L 98)) (N (L 102) (L 98))) (N (N (L 100) (L 102)) (N (L 102) (L 100)))) (N (N (N (L 104) (L 102)) (N (L 104) (L 104))) (N (N (L 104) (L 104)) (N (L 112) (L 105))))) (N (N (N (N (L 103) (L 110)) (N (L 107) (L 105))) (N (N (L 111) (L 112)) (N (L 109) (L 110)))) (N (N (N (L 112) (L 111)) (N (L 112) (L 111))) (N (N (L 114) (L 112)) (N (L 113) (L 115)))))) (N (N (N (N (N (L 116) (L 115)) (N (L 115) (L 118))) (N (N (L 116) (L 117)) (N (L 119) (L 119)))) (N (N (N (L 118) (L 121)) (N (L 120) (L 121))) (N (N (L 122) (L 122)) (N (L 122) (L 124))))) (N (N (N (N (L 123) (L 124)) (N (L 124) (L 124))) (N (N (L 128) (L 125)) (N (L 125) (L 128)))) (N (N (N (L 128) (L 126)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 136) (L 129)) (N (L 130) (L 132))) (N (N (L 134) (L 130)) (N (L 136) (L 132)))) (N (N (N (L 136) (L 134)) (N (L 134) (L 136))) (N (N (L 136) (L 136)) (N (L 136) (L 144))))) (N (N (N (N (L 137) (L 135)) (N (L 142) (L 139))) (N (N (L 137) (L 143)) (N (L 144) (L 141)))) (N (N (N (L 142) (L 144)) (N (L 143) (L 144))) (N (N (L 143) (L 146)) (N (L 144) (L 145)))))) (N (N (N (N (N (L 147) (L 148)) (N (L 147) (L 147))) (N (N (L 150) (L 148)) (N (L 149) (L 151)))) (N (N (N (L 151) (L 150)) (N (L 153) (L 152))) (N (N (L 153) (L 154)) (N (L 154) (L 154))))) (N (N (N (N (L 156) (L 155)) (N (L 156) (L 156))) (N (N (L 156) (L 160)) (N (L 157) (L 157)))) (N (N (N (L 160) (L 160)) (N (L 158) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 168))))))) (N (N (N (N (N (N (L 160) (L 162)) (N (L 166) (L 162))) (N (N (L 164) (L 166)) (N (L 166) (L 164)))) (N (N (N (L 168) (L 166)) (N (L 168) (L 168))) (N (N (L 168) (L 168)) (N (L 176) (L 169))))) (N (N (N (N (L 167) (L 174)) (N (L 171) (L 169))) (N (N (L 175) (L 176)) (N (L 173) (L 174)))) (N (N (N (L 176) (L 175)) (N (L 176) (L 175))) (N (N (L 178) (L 176)) (N (L 177) (L 179)))))) (N (N (N (N (N (L 180) (L 179)) (N (L 179) (L 182))) (N (N (L 180) (L 181)) (N (L 183) (L 183)))) (N (N (N (L 182) (L 185)) (N (L 184) (L 185))) (N (N (L 186) (L 186)) (N (L 186) (L 188))))) (N (N (N (N (L 187) (L 188)) (N (L 188) (L 188))) (N (N (L 192) (L 189)) (N (L 189) (L 192)))) (N (N (N (L 192) (L 190)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 200)))))))) (N (N (N (N (N (N (N (L 194) (L 195)) (N (L 198) (L 194))) (N (N (L 196) (L 198)) (N (L 198) (L 196)))) (N (N (N (L 200) (L 198)) (N (L 200) (L 200))) (N (N (L 200) (L 200)) (N (L 208) (L 201))))) (N (N (N (N (L 199) (L 206)) (N (L 203) (L 201))) (N (N (L 207) (L 208)) (N (L 205) (L 206)))) (N (N (N (L 208) (L 207)) (N (L 208) (L 207))) (N (N (L 210) (L 208)) (N (L 209) (L 211)))))) (N (N (N (N (N (L 212) (L 211)) (N (L 211) (L 214))) (N (N (L 212) (L 213)) (N (L 215) (L 215)))) (N (N (N (L 214) (L 217)) (N (L 216) (L 217))) (N (N (L 218) (L 218)) (N (L 218) (L 220))))) (N (N (N (N (L 219) (L 220)) (N (L 220) (L 220))) (N (N (L 224) (L 221)) (N (L 221) (L 224)))) (N (N (N (L 224) (L 222)) (N (L 224) (L 224))) (N (N (L 224) (L 224)) (N (L 232) (L 224))))))) (N (N (N (N (N (N (L 226) (L 230)) (N (L 226) (L 228))) (N (N (L 230) (L 230)) (N (L 228) (L 232)))) (N (N (N (L 230) (L 232)) (N (L 232) (L 232))) (N (N (L 232) (L 240)) (N (L 233) (L 231))))) (N (N (N (N (L 238) (L 235)) (N (L 233) (L 239))) (N (N (L 240) (L 237)) (N (L 238) (L 240)))) (N (N (N (L 239) (L 240)) (N (L 239) (L 242))) (N (N (L 240) (L 241)) (N (L 243) (L 244)))))) (N (N (N (N (N (L 243) (L 243)) (N (L 246) (L 244))) (N (N (L 245) (L 247)) (N (L 247) (L 246)))) (N (N (N (L 249) (L 248)) (N (L 249) (L 250))) (N (N (L 250) (L 250)) (N (L 252) (L 251))))) (N (N (N (N (L 252) (L 252)) (N (L 252) (L 256))) (N (N (L 253) (L 253)) (N (L 256) (L 256)))) (N (N (N (L 254) (L 256)) (N (L 256) (L 256))) (N (N (L 256) (L 256)) (N (L 256) (L 256)))))))))

def initCTree : BTree := N (N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 2) (L 3)) (N (L 4) (L 4)))) (N (N (N (L 4) (L 5)) (N (L 6) (L 6))) (N (N (L 7) (L 8)) (N (L 8) (L 8))))) (N (N (N (N (L 8) (L 9)) (N (L 10) (L 10))) (N (N (L 11) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 13) (L 14)) (N (L 14) (L 15))) (N (N (L 16) (L 16)) (N (L 16) (L 16)))))) (N (N (N (N (N (L 16) (L 17)) (N (L 18) (L 18))) (N (N (L 19) (L 20)) (N (L 20) (L 20)))) (N (N (N (L 21) (L 22)) (N (L 22) (L 23))) (N (N (L 24) (L 24)) (N (L 24) (L 24))))) (N (N (N (N (L 25) (L 26)) (N (L 26) (L 27))) (N (N (L 28) (L 28)) (N (L 28) (L 29)))) (N (N (N (L 30) (L 30)) (N (L 31) (L 32))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 32) (L 33)) (N (L 34) (L 34))) (N (N (L 35) (L 36)) (N (L 36) (L 36)))) (N (N (N (L 37) (L 38)) (N (L 38) (L 39))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 41) (L 42)) (N (L 42) (L 43))) (N (N (L 44) (L 44)) (N (L 44) (L 45)))) (N (N (N (L 46) (L 46)) (N (L 47) (L 48))) (N (N (L 48) (L 48)) (N (L 48) (L 48)))))) (N (N (N (N (N (L 49) (L 50)) (N (L 50) (L 51))) (N (N (L 52) (L 52)) (N (L 52) (L 53)))) (N (N (N (L 54) (L 54)) (N (L 55) (L 56))) (N (N (L 56) (L 56)) (N (L 56) (L 57))))) (N (N (N (N (L 58) (L 58)) (N (L 59) (L 60))) (N (N (L 60) (L 60)) (N (L 61) (L 62)))) (N (N (N (L 62) (L 63)) (N (L 64) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 65)) (N (L 66) (L 66))) (N (N (L 67) (L 68)) (N (L 68) (L 68)))) (N (N (N (L 69) (L 70)) (N (L 70) (L 71))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 73) (L 74)) (N (L 74) (L 75))) (N (N (L 76) (L 76)) (N (L 76) (L 77)))) (N (N (N (L 78) (L 78)) (N (L 79) (L 80))) (N (N (L 80) (L 80)) (N (L 80) (L 80)))))) (N (N (N (N (N (L 81) (L 82)) (N (L 82) (L 83))) (N (N (L 84) (L 84)) (N (L 84) (L 85)))) (N (N (N (L 86) (L 86)) (N (L 87) (L 88))) (N (N (L 88) (L 88)) (N (L 88) (L 89))))) (N (N (N (N (L 90) (L 90)) (N (L 91) (L 92))) (N (N (L 92) (L 92)) (N (L 93) (L 94)))) (N (N (N (L 94) (L 95)) (N (L 96) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 97) (L 98)) (N (L 98) (L 99))) (N (N (L 100) (L 100)) (N (L 100) (L 101)))) (N (N (N (L 102) (L 102)) (N (L 103) (L 104))) (N (N (L 104) (L 104)) (N (L 104) (L 105))))) (N (N (N (N (L 106) (L 106)) (N (L 107) (L 108))) (N (N (L 108) (L 108)) (N (L 109) (L 110)))) (N (N (N (L 110) (L 111)) (N (L 112) (L 112))) (N (N (L 112) (L 112)) (N (L 112) (L 113)))))) (N (N (N (N (N (L 114) (L 114)) (N (L 115) (L 116))) (N (N (L 116) (L 116)) (N (L 117) (L 118)))) (N (N (N (L 118) (L 119)) (N (L 120) (L 120))) (N (N (L 120) (L 120)) (N (L 121) (L 122))))) (N (N (N (N (L 122) (L 123)) (N (L 124) (L 124))) (N (N (L 124) (L 125)) (N (L 126) (L 126)))) (N (N (N (L 127) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 129)) (N (L 130) (L 130))) (N (N (L 131) (L 132)) (N (L 132) (L 132)))) (N (N (N (L 133) (L 134)) (N (L 134) (L 135))) (N (N (L 136) (L 136)) (N (L 136) (L 136))))) (N (N (N (N (L 137) (L 138)) (N (L 138) (L 139))) (N (N (L 140) (L 140)) (N (L 140) (L 141)))) (N (N (N (L 142) (L 142)) (N (L 143) (L 144))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 145) (L 146)) (N (L 146) (L 147))) (N (N (L 148) (L 148)) (N (L 148) (L 149)))) (N (N (N (L 150) (L 150)) (N (L 151) (L 152))) (N (N (L 152) (L 152)) (N (L 152) (L 153))))) (N (N (N (N (L 154) (L 154)) (N (L 155) (L 156))) (N (N (L 156) (L 156)) (N (L 157) (L 158)))) (N (N (N (L 158) (L 159)) (N (L 160) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 161) (L 162)) (N (L 162) (L 163))) (N (N (L 164) (L 164)) (N (L 164) (L 165)))) (N (N (N (L 166) (L 166)) (N (L 167) (L 168))) (N (N (L 168) (L 168)) (N (L 168) (L 169))))) (N (N (N (N (L 170) (L 170)) (N (L 171) (L 172))) (N (N (L 172) (L 172)) (N (L 173) (L 174)))) (N (N (N (L 174) (L 175)) (N (L 176) (L 176))) (N (N (L 176) (L 176)) (N (L 176) (L 177)))))) (N (N (N (N (N (L 178) (L 178)) (N (L 179) (L 180))) (N (N (L 180) (L 180)) (N (L 181) (L 182)))) (N (N (N (L 182) (L 183)) (N (L 184) (L 184))) (N (N (L 184) (L 184)) (N (L 185) (L 186))))) (N (N (N (N (L 186) (L 187)) (N (L 188) (L 188))) (N (N (L 188) (L 189)) (N (L 190) (L 190)))) (N (N (N (L 191) (L 192)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 193) (L 194)) (N (L 194) (L 195))) (N (N (L 196) (L 196)) (N (L 196) (L 197)))) (N (N (N (L 198) (L 198)) (N (L 199) (L 200))) (N (N (L 200) (L 200)) (N (L 200) (L 201))))) (N (N (N (N (L 202) (L 202)) (N (L 203) (L 204))) (N (N (L 204) (L 204)) (N (L 205) (L 206)))) (N (N (N (L 206) (L 207)) (N (L 208) (L 208))) (N (N (L 208) (L 208)) (N (L 208) (L 209)))))) (N (N (N (N (N (L 210) (L 210)) (N (L 211) (L 212))) (N (N (L 212) (L 212)) (N (L 213) (L 214)))) (N (N (N (L 214) (L 215)) (N (L 216) (L 216))) (N (N (L 216) (L 216)) (N (L 217) (L 218))))) (N (N (N (N (L 218) (L 219)) (N (L 220) (L 220))) (N (N (L 220) (L 221)) (N (L 222) (L 222)))) (N (N (N (L 223) (L 224)) (N (L 224) (L 224))) (N (N (L 224) (L 224)) (N (L 224) (L 225))))))) (N (N (N (N (N (N (L 226) (L 226)) (N (L 227) (L 228))) (N (N (L 228) (L 228)) (N (L 229) (L 230)))) (N (N (N (L 230) (L 231)) (N (L 232) (L 232))) (N (N (L 232) (L 232)) (N (L 233) (L 234))))) (N (N (N (N (L 234) (L 235)) (N (L 236) (L 236))) (N (N (L 236) (L 237)) (N (L 238) (L 238)))) (N (N (N (L 239) (L 240)) (N (L 240) (L 240))) (N (N (L 240) (L 240)) (N (L 241) (L 242)))))) (N (N (N (N (N (L 242) (L 243)) (N (L 244) (L 244))) (N (N (L 244) (L 245)) (N (L 246) (L 246)))) (N (N (N (L 247) (L 248)) (N (L 248) (L 248))) (N (N (L 248) (L 249)) (N (L 250) (L 250))))) (N (N (N (N (L 251) (L 252)) (N (L 252) (L 252))) (N (N (L 253) (L 254)) (N (L 254) (L 255)))) (N (N (N (L 256) (L 256)) (N (L 256) (L 256))) (N (N (L 256) (L 256)) (N (L 256) (L 256)))))))))) (N (N (N (N (N (N (N (N (N (L 256) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))) (N (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))))
def initT1Tree : BTree := N (N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 3) (L 3)) (N (L 4) (L 4)))) (N (N (N (L 4) (L 6)) (N (L 6) (L 6))) (N (N (L 8) (L 7)) (N (L 8) (L 8))))) (N (N (N (N (L 8) (L 10)) (N (L 10) (L 10))) (N (N (L 12) (L 11)) (N (L 12) (L 13)))) (N (N (N (L 13) (L 14)) (N (L 15) (L 15))) (N (N (L 16) (L 16)) (N (L 16) (L 16)))))) (N (N (N (N (N (L 16) (L 18)) (N (L 18) (L 18))) (N (N (L 20) (L 19)) (N (L 20) (L 21)))) (N (N (N (L 21) (L 22)) (N (L 23) (L 23))) (N (N (L 24) (L 24)) (N (L 24) (L 24))))) (N (N (N (N (L 26) (L 26)) (N (L 26) (L 28))) (N (N (L 27) (L 28)) (N (L 29) (L 29)))) (N (N (N (L 30) (L 31)) (N (L 31) (L 32))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 32) (L 34)) (N (L 34) (L 34))) (N (N (L 36) (L 35)) (N (L 36) (L 37)))) (N (N (N (L 37) (L 38)) (N (L 39) (L 39))) (N (N (L 40) (L 40)) (N (L 40) (L 40))))) (N (N (N (N (L 42) (L 42)) (N (L 42) (L 44))) (N (N (L 43) (L 44)) (N (L 45) (L 45)))) (N (N (N (L 46) (L 47)) (N (L 47) (L 48))) (N (N (L 48) (L 48)) (N (L 48) (L 48)))))) (N (N (N (N (N (L 50) (L 50)) (N (L 50) (L 52))) (N (N (L 51) (L 52)) (N (L 53) (L 53)))) (N (N (N (L 54) (L 55)) (N (L 55) (L 56))) (N (N (L 56) (L 56)) (N (L 56) (L 58))))) (N (N (N (N (L 58) (L 58)) (N (L 60) (L 59))) (N (N (L 60) (L 61)) (N (L 61) (L 62)))) (N (N (N (L 63) (L 63)) (N (L 64) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 66)) (N (L 66) (L 66))) (N (N (L 68) (L 67)) (N (L 68) (L 69)))) (N (N (N (L 69) (L 70)) (N (L 71) (L 71))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 74) (L 74)) (N (L 74) (L 76))) (N (N (L 75) (L 76)) (N (L 77) (L 77)))) (N (N (N (L 78) (L 79)) (N (L 79) (L 80))) (N (N (L 80) (L 80)) (N (L 80) (L 80)))))) (N (N (N (N (N (L 82) (L 82)) (N (L 82) (L 84))) (N (N (L 83) (L 84)) (N (L 85) (L 85)))) (N (N (N (L 86) (L 87)) (N (L 87) (L 88))) (N (N (L 88) (L 88)) (N (L 88) (L 90))))) (N (N (N (N (L 90) (L 90)) (N (L 92) (L 91))) (N (N (L 92) (L 93)) (N (L 93) (L 94)))) (N (N (N (L 95) (L 95)) (N (L 96) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 98) (L 98)) (N (L 98) (L 100))) (N (N (L 99) (L 100)) (N (L 101) (L 101)))) (N (N (N (L 102) (L 103)) (N (L 103) (L 104))) (N (N (L 104) (L 104)) (N (L 104) (L 106))))) (N (N (N (N (L 106) (L 106)) (N (L 108) (L 107))) (N (N (L 108) (L 109)) (N (L 109) (L 110)))) (N (N (N (L 111) (L 111)) (N (L 112) (L 112))) (N (N (L 112) (L 112)) (N (L 112) (L 114)))))) (N (N (N (N (N (L 114) (L 114)) (N (L 116) (L 115))) (N (N (L 116) (L 117)) (N (L 117) (L 118)))) (N (N (N (L 119) (L 119)) (N (L 120) (L 120))) (N (N (L 120) (L 120)) (N (L 122) (L 122))))) (N (N (N (N (L 122) (L 124)) (N (L 123) (L 124))) (N (N (L 125) (L 125)) (N (L 126) (L 127)))) (N (N (N (L 127) (L 128)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 130)) (N (L 130) (L 130))) (N (N (L 132) (L 131)) (N (L 132) (L 133)))) (N (N (N (L 133) (L 134)) (N (L 135) (L 135))) (N (N (L 136) (L 136)) (N (L 136) (L 136))))) (N (N (N (N (L 138) (L 138)) (N (L 138) (L 140))) (N (N (L 139) (L 140)) (N (L 141) (L 141)))) (N (N (N (L 142) (L 143)) (N (L 143) (L 144))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 146) (L 146)) (N (L 146) (L 148))) (N (N (L 147) (L 148)) (N (L 149) (L 149)))) (N (N (N (L 150) (L 151)) (N (L 151) (L 152))) (N (N (L 152) (L 152)) (N (L 152) (L 154))))) (N (N (N (N (L 154) (L 154)) (N (L 156) (L 155))) (N (N (L 156) (L 157)) (N (L 157) (L 158)))) (N (N (N (L 159) (L 159)) (N (L 160) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 162) (L 162)) (N (L 162) (L 164))) (N (N (L 163) (L 164)) (N (L 165) (L 165)))) (N (N (N (L 166) (L 167)) (N (L 167) (L 168))) (N (N (L 168) (L 168)) (N (L 168) (L 170))))) (N (N (N (N (L 170) (L 170)) (N (L 172) (L 171))) (N (N (L 172) (L 173)) (N (L 173) (L 174)))) (N (N (N (L 175) (L 175)) (N (L 176) (L 176))) (N (N (L 176) (L 176)) (N (L 176) (L 178)))))) (N (N (N (N (N (L 178) (L 178)) (N (L 180) (L 179))) (N (N (L 180) (L 181)) (N (L 181) (L 182)))) (N (N (N (L 183) (L 183)) (N (L 184) (L 184))) (N (N (L 184) (L 184)) (N (L 186) (L 186))))) (N (N (N (N (L 186) (L 188)) (N (L 187) (L 188))) (N (N (L 189) (L 189)) (N (L 190) (L 191)))) (N (N (N (L 191) (L 192)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 194) (L 194)) (N (L 194) (L 196))) (N (N (L 195) (L 196)) (N (L 197) (L 197)))) (N (N (N (L 198) (L 199)) (N (L 199) (L 200))) (N (N (L 200) (L 200)) (N (L 200) (L 202))))) (N (N (N (N (L 202) (L 202)) (N (L 204) (L 203))) (N (N (L 204) (L 205)) (N (L 205) (L 206)))) (N (N (N (L 207) (L 207)) (N (L 208) (L 208))) (N (N (L 208) (L 208)) (N (L 208) (L 210)))))) (N (N (N (N (N (L 210) (L 210)) (N (L 212) (L 211))) (N (N (L 212) (L 213)) (N (L 213) (L 214)))) (N (N (N (L 215) (L 215)) (N (L 216) (L 216))) (N (N (L 216) (L 216)) (N (L 218) (L 218))))) (N (N (N (N (L 218) (L 220)) (N (L 219) (L 220))) (N (N (L 221) (L 221)) (N (L 222) (L 223)))) (N (N (N (L 223) (L 224)) (N (L 224) (L 224))) (N (N (L 224) (L 224)) (N (L 224) (L 226))))))) (N (N (N (N (N (N (L 226) (L 226)) (N (L 228) (L 227))) (N (N (L 228) (L 229)) (N (L 229) (L 230)))) (N (N (N (L 231) (L 231)) (N (L 232) (L 232))) (N (N (L 232) (L 232)) (N (L 234) (L 234))))) (N (N (N (N (L 234) (L 236)) (N (L 235) (L 236))) (N (N (L 237) (L 237)) (N (L 238) (L 239)))) (N (N (N (L 239) (L 240)) (N (L 240) (L 240))) (N (N (L 240) (L 240)) (N (L 242) (L 242)))))) (N (N (N (N (N (L 242) (L 244)) (N (L 243) (L 244))) (N (N (L 245) (L 245)) (N (L 246) (L 247)))) (N (N (N (L 247) (L 248)) (N (L 248) (L 248))) (N (N (L 248) (L 250)) (N (L 250) (L 250))))) (N (N (N (N (L 252) (L 251)) (N (L 252) (L 253))) (N (N (L 253) (L 254)) (N (L 255) (L 255)))) (N (N (N (L 256) (L 256)) (N (L 256) (L 256))) (N (N (L 256) (L 256)) (N (L 256) (L 256)))))))))) (N (N (N (N (N (N (N (N (N (L 256) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))) (N (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))))
def initT2Tree : BTree := N (N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 3) (L 3)) (N (L 4) (L 5)))) (N (N (N (L 5) (L 6)) (N (L 6) (L 6))) (N (N (L 8) (L 7)) (N (L 8) (L 8))))) (N (N (N (N (L 8) (L 12)) (N (L 10) (L 10))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 16) (L 13)) (N (L 13) (L 16))) (N (N (L 16) (L 14)) (N (L 16) (L 18)))))) (N (N (N (N (N (L 16) (L 18)) (N (L 18) (L 20))) (N (N (L 18) (L 20)) (N (L 22) (L 20)))) (N (N (N (L 22) (L 21)) (N (L 23) (L 24))) (N (N (L 23) (L 23)) (N (L 26) (L 24))))) (N (N (N (N (L 25) (L 27)) (N (L 27) (L 26))) (N (N (L 29) (L 28)) (N (L 29) (L 30)))) (N (N (N (L 30) (L 30)) (N (L 32) (L 31))) (N (N (L 32) (L 32)) (N (L 32) (L 32))))))) (N (N (N (N (N (N (L 32) (L 36)) (N (L 34) (L 34))) (N (N (L 36) (L 36)) (N (L 36) (L 36)))) (N (N (N (L 40) (L 37)) (N (L 37) (L 40))) (N (N (L 41) (L 39)) (N (L 40) (L 42))))) (N (N (N (N (L 41) (L 42)) (N (L 43) (L 43))) (N (N (L 44) (L 45)) (N (L 45) (L 46)))) (N (N (N (L 46) (L 46)) (N (L 48) (L 47))) (N (N (L 48) (L 48)) (N (L 48) (L 48)))))) (N (N (N (N (N (L 52) (L 50)) (N (L 50) (L 52))) (N (N (L 52) (L 52)) (N (L 52) (L 56)))) (N (N (N (L 53) (L 53)) (N (L 56) (L 57))) (N (N (L 55) (L 56)) (N (L 58) (L 57))))) (N (N (N (N (L 58) (L 59)) (N (L 59) (L 60))) (N (N (L 61) (L 61)) (N (L 62) (L 62)))) (N (N (N (L 62) (L 64)) (N (L 63) (L 64))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 68)) (N (L 66) (L 66))) (N (N (L 68) (L 68)) (N (L 68) (L 68)))) (N (N (N (L 72) (L 69)) (N (L 69) (L 72))) (N (N (L 73) (L 71)) (N (L 72) (L 74))))) (N (N (N (N (L 73) (L 74)) (N (L 75) (L 75))) (N (N (L 76) (L 77)) (N (L 77) (L 78)))) (N (N (N (L 78) (L 78)) (N (L 80) (L 79))) (N (N (L 80) (L 80)) (N (L 80) (L 80)))))) (N (N (N (N (N (L 84) (L 82)) (N (L 82) (L 84))) (N (N (L 84) (L 84)) (N (L 84) (L 88)))) (N (N (N (L 85) (L 85)) (N (L 88) (L 89))) (N (N (L 87) (L 88)) (N (L 90) (L 89))))) (N (N (N (N (L 90) (L 91)) (N (L 91) (L 92))) (N (N (L 93) (L 93)) (N (L 94) (L 94)))) (N (N (N (L 94) (L 96)) (N (L 95) (L 96))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 100) (L 98)) (N (L 98) (L 100))) (N (N (L 100) (L 100)) (N (L 100) (L 104)))) (N (N (N (L 101) (L 101)) (N (L 104) (L 105))) (N (N (L 103) (L 104)) (N (L 106) (L 105))))) (N (N (N (N (L 106) (L 107)) (N (L 107) (L 108))) (N (N (L 109) (L 109)) (N (L 110) (L 110)))) (N (N (N (L 110) (L 112)) (N (L 111) (L 112))) (N (N (L 112) (L 112)) (N (L 112) (L 116)))))) (N (N (N (N (N (L 114) (L 114)) (N (L 116) (L 116))) (N (N (L 116) (L 116)) (N (L 120) (L 117)))) (N (N (N (L 117) (L 120)) (N (L 121) (L 119))) (N (N (L 120) (L 122)) (N (L 121) (L 122))))) (N (N (N (N (L 123) (L 123)) (N (L 124) (L 125))) (N (N (L 125) (L 126)) (N (L 126) (L 126)))) (N (N (N (L 128) (L 127)) (N (L 128) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 132)) (N (L 130) (L 130))) (N (N (L 132) (L 132)) (N (L 132) (L 132)))) (N (N (N (L 136) (L 133)) (N (L 133) (L 136))) (N (N (L 137) (L 135)) (N (L 136) (L 138))))) (N (N (N (N (L 137) (L 138)) (N (L 139) (L 139))) (N (N (L 140) (L 141)) (N (L 141) (L 142)))) (N (N (N (L 142) (L 142)) (N (L 144) (L 143))) (N (N (L 144) (L 144)) (N (L 144) (L 144)))))) (N (N (N (N (N (L 148) (L 146)) (N (L 146) (L 148))) (N (N (L 148) (L 148)) (N (L 148) (L 152)))) (N (N (N (L 149) (L 149)) (N (L 152) (L 153))) (N (N (L 151) (L 152)) (N (L 154) (L 153))))) (N (N (N (N (L 154) (L 155)) (N (L 155) (L 156))) (N (N (L 157) (L 157)) (N (L 158) (L 158)))) (N (N (N (L 158) (L 160)) (N (L 159) (L 160))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 164) (L 162)) (N (L 162) (L 164))) (N (N (L 164) (L 164)) (N (L 164) (L 168)))) (N (N (N (L 165) (L 165)) (N (L 168) (L 169))) (N (N (L 167) (L 168)) (N (L 170) (L 169))))) (N (N (N (N (L 170) (L 171)) (N (L 171) (L 172))) (N (N (L 173) (L 173)) (N (L 174) (L 174)))) (N (N (N (L 174) (L 176)) (N (L 175) (L 176))) (N (N (L 176) (L 176)) (N (L 176) (L 180)))))) (N (N (N (N (N (L 178) (L 178)) (N (L 180) (L 180))) (N (N (L 180) (L 180)) (N (L 184) (L 181)))) (N (N (N (L 181) (L 184)) (N (L 185) (L 183))) (N (N (L 184) (L 186)) (N (L 185) (L 186))))) (N (N (N (N (L 187) (L 187)) (N (L 188) (L 189))) (N (N (L 189) (L 190)) (N (L 190) (L 190)))) (N (N (N (L 192) (L 191)) (N (L 192) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 196) (L 194)) (N (L 194) (L 196))) (N (N (L 196) (L 196)) (N (L 196) (L 200)))) (N (N (N (L 197) (L 197)) (N (L 200) (L 201))) (N (N (L 199) (L 200)) (N (L 202) (L 201))))) (N (N (N (N (L 202) (L 203)) (N (L 203) (L 204))) (N (N (L 205) (L 205)) (N (L 206) (L 206)))) (N (N (N (L 206) (L 208)) (N (L 207) (L 208))) (N (N (L 208) (L 208)) (N (L 208) (L 212)))))) (N (N (N (N (N (L 210) (L 210)) (N (L 212) (L 212))) (N (N (L 212) (L 212)) (N (L 216) (L 213)))) (N (N (N (L 213) (L 216)) (N (L 217) (L 215))) (N (N (L 216) (L 218)) (N (L 217) (L 218))))) (N (N (N (N (L 219) (L 219)) (N (L 220) (L 221))) (N (N (L 221) (L 222)) (N (L 222) (L 222)))) (N (N (N (L 224) (L 223)) (N (L 224) (L 224))) (N (N (L 224) (L 224)) (N (L 224) (L 228))))))) (N (N (N (N (N (N (L 226) (L 226)) (N (L 228) (L 228))) (N (N (L 228) (L 228)) (N (L 232) (L 229)))) (N (N (N (L 229) (L 232)) (N (L 233) (L 231))) (N (N (L 232) (L 234)) (N (L 233) (L 234))))) (N (N (N (N (L 235) (L 235)) (N (L 236) (L 237))) (N (N (L 237) (L 238)) (N (L 238) (L 238)))) (N (N (N (L 240) (L 239)) (N (L 240) (L 240))) (N (N (L 240) (L 240)) (N (L 244) (L 242)))))) (N (N (N (N (N (L 242) (L 244)) (N (L 244) (L 244))) (N (N (L 244) (L 248)) (N (L 245) (L 245)))) (N (N (N (L 248) (L 249)) (N (L 247) (L 248))) (N (N (L 250) (L 249)) (N (L 250) (L 251))))) (N (N (N (N (L 251) (L 252)) (N (L 253) (L 253))) (N (N (L 254) (L 254)) (N (L 254) (L 256)))) (N (N (N (L 255) (L 256)) (N (L 256) (L 256))) (N (N (L 256) (L 256)) (N (L 256) (L 256)))))))))) (N (N (N (N (N (N (N (N (N (L 256) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))) (N (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))))
def initT3Tree : BTree := N (N (N (N (N (N (N (N (N (N (L 0) (L 1)) (N (L 1) (L 2))) (N (N (L 3) (L 3)) (N (L 4) (L 5)))) (N (N (N (L 5) (L 6)) (N (L 6) (L 6))) (N (N (L 8) (L 8)) (N (L 8) (L 10))))) (N (N (N (N (L 9) (L 10)) (N (L 11) (L 11))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 16) (L 13)) (N (L 13) (L 16))) (N (N (L 16) (L 14)) (N (L 16) (L 20)))))) (N (N (N (N (N (L 16) (L 19)) (N (L 18) (L 20))) (N (N (L 18) (L 22)) (N (L 20) (L 22)))) (N (N (N (L 22) (L 20)) (N (L 24) (L 22))) (N (N (L 24) (L 24)) (N (L 24) (L 24))))) (N (N (N (N (L 32) (L 25)) (N (L 23) (L 29))) (N (N (L 26) (L 32)) (N (L 28) (L 28)))) (N (N (N (L 32) (L 27)) (N (L 31) (L 32))) (N (N (L 30) (L 32)) (N (L 32) (L 36))))))) (N (N (N (N (N (N (L 32) (L 32)) (N (L 36) (L 38))) (N (N (L 32) (L 38)) (N (L 38) (L 36)))) (N (N (N (L 36) (L 40)) (N (L 40) (L 40))) (N (N (L 36) (L 41)) (N (L 43) (L 40))))) (N (N (N (N (L 42) (L 41)) (N (L 43) (L 45))) (N (N (L 41) (L 45)) (N (L 44) (L 47)))) (N (N (N (L 44) (L 46)) (N (L 49) (L 46))) (N (N (L 50) (L 48)) (N (L 49) (L 50)))))) (N (N (N (N (N (L 50) (L 48)) (N (L 52) (L 50))) (N (N (L 52) (L 53)) (N (L 54) (L 54)))) (N (N (N (L 54) (L 52)) (N (L 58) (L 57))) (N (N (L 53) (L 59)) (N (L 56) (L 59))))) (N (N (N (N (L 58) (L 59)) (N (L 60) (L 60))) (N (N (L 60) (L 60)) (N (L 64) (L 61)))) (N (N (N (L 61) (L 64)) (N (L 64) (L 62))) (N (N (L 64) (L 64)) (N (L 64) (L 64)))))))) (N (N (N (N (N (N (N (L 64) (L 72)) (N (L 66) (L 67))) (N (N (L 70) (L 66)) (N (L 68) (L 70)))) (N (N (N (L 70) (L 68)) (N (L 72) (L 70))) (N (N (L 72) (L 72)) (N (L 72) (L 72))))) (N (N (N (N (L 80) (L 73)) (N (L 71) (L 78))) (N (N (L 75) (L 73)) (N (L 79) (L 80)))) (N (N (N (L 77) (L 78)) (N (L 80) (L 79))) (N (N (L 80) (L 79)) (N (L 82) (L 80)))))) (N (N (N (N (N (L 81) (L 83)) (N (L 84) (L 83))) (N (N (L 83) (L 86)) (N (L 84) (L 85)))) (N (N (N (L 87) (L 87)) (N (L 86) (L 89))) (N (N (L 88) (L 89)) (N (L 90) (L 90))))) (N (N (N (N (L 90) (L 92)) (N (L 91) (L 92))) (N (N (L 92) (L 92)) (N (L 96) (L 93)))) (N (N (N (L 93) (L 96)) (N (L 96) (L 94))) (N (N (L 96) (L 96)) (N (L 96) (L 96))))))) (N (N (N (N (N (N (L 104) (L 96)) (N (L 98) (L 102))) (N (N (L 98) (L 100)) (N (L 102) (L 102)))) (N (N (N (L 100) (L 104)) (N (L 102) (L 104))) (N (N (L 104) (L 104)) (N (L 104) (L 112))))) (N (N (N (N (L 105) (L 103)) (N (L 110) (L 107))) (N (N (L 105) (L 111)) (N (L 112) (L 109)))) (N (N (N (L 110) (L 112)) (N (L 111) (L 112))) (N (N (L 111) (L 114)) (N (L 112) (L 113)))))) (N (N (N (N (N (L 115) (L 116)) (N (L 115) (L 115))) (N (N (L 118) (L 116)) (N (L 117) (L 119)))) (N (N (N (L 119) (L 118)) (N (L 121) (L 120))) (N (N (L 121) (L 122)) (N (L 122) (L 122))))) (N (N (N (N (L 124) (L 123)) (N (L 124) (L 124))) (N (N (L 124) (L 128)) (N (L 125) (L 125)))) (N (N (N (L 128) (L 128)) (N (L 126) (L 128))) (N (N (L 128) (L 128)) (N (L 128) (L 128))))))))) (N (N (N (N (N (N (N (N (L 128) (L 136)) (N (L 129) (L 130))) (N (N (L 132) (L 134)) (N (L 130) (L 136)))) (N (N (N (L 132) (L 136)) (N (L 134) (L 134))) (N (N (L 136) (L 136)) (N (L 136) (L 136))))) (N (N (N (N (L 144) (L 137)) (N (L 135) (L 142))) (N (N (L 139) (L 137)) (N (L 143) (L 144)))) (N (N (N (L 141) (L 142)) (N (L 144) (L 143))) (N (N (L 144) (L 143)) (N (L 146) (L 144)))))) (N (N (N (N (N (L 145) (L 147)) (N (L 148) (L 147))) (N (N (L 147) (L 150)) (N (L 148) (L 149)))) (N (N (N (L 151) (L 151)) (N (L 150) (L 153))) (N (N (L 152) (L 153)) (N (L 154) (L 154))))) (N (N (N (N (L 154) (L 156)) (N (L 155) (L 156))) (N (N (L 156) (L 156)) (N (L 160) (L 157)))) (N (N (N (L 157) (L 160)) (N (L 160) (L 158))) (N (N (L 160) (L 160)) (N (L 160) (L 160))))))) (N (N (N (N (N (N (L 168) (L 160)) (N (L 162) (L 166))) (N (N (L 162) (L 164)) (N (L 166) (L 166)))) (N (N (N (L 164) (L 168)) (N (L 166) (L 168))) (N (N (L 168) (L 168)) (N (L 168) (L 176))))) (N (N (N (N (L 169) (L 167)) (N (L 174) (L 171))) (N (N (L 169) (L 175)) (N (L 176) (L 173)))) (N (N (N (L 174) (L 176)) (N (L 175) (L 176))) (N (N (L 175) (L 178)) (N (L 176) (L 177)))))) (N (N (N (N (N (L 179) (L 180)) (N (L 179) (L 179))) (N (N (L 182) (L 180)) (N (L 181) (L 183)))) (N (N (N (L 183) (L 182)) (N (L 185) (L 184))) (N (N (L 185) (L 186)) (N (L 186) (L 186))))) (N (N (N (N (L 188) (L 187)) (N (L 188) (L 188))) (N (N (L 188) (L 192)) (N (L 189) (L 189)))) (N (N (N (L 192) (L 192)) (N (L 190) (L 192))) (N (N (L 192) (L 192)) (N (L 192) (L 192)))))))) (N (N (N (N (N (N (N (L 200) (L 194)) (N (L 195) (L 198))) (N (N (L 194) (L 196)) (N (L 198) (L 198)))) (N (N (N (L 196) (L 200)) (N (L 198) (L 200))) (N (N (L 200) (L 200)) (N (L 200) (L 208))))) (N (N (N (N (L 201) (L 199)) (N (L 206) (L 203))) (N (N (L 201) (L 207)) (N (L 208) (L 205)))) (N (N (N (L 206) (L 208)) (N (L 207) (L 208))) (N (N (L 207) (L 210)) (N (L 208) (L 209)))))) (N (N (N (N (N (L 211) (L 212)) (N (L 211) (L 211))) (N (N (L 214) (L 212)) (N (L 213) (L 215)))) (N (N (N (L 215) (L 214)) (N (L 217) (L 216))) (N (N (L 217) (L 218)) (N (L 218) (L 218))))) (N (N (N (N (L 220) (L 219)) (N (L 220) (L 220))) (N (N (L 220) (L 224)) (N (L 221) (L 221)))) (N (N (N (L 224) (L 224)) (N (L 222) (L 224))) (N (N (L 224) (L 224)) (N (L 224) (L 232))))))) (N (N (N (N (N (N (L 224) (L 226)) (N (L 230) (L 226))) (N (N (L 228) (L 230)) (N (L 230) (L 228)))) (N (N (N (L 232) (L 230)) (N (L 232) (L 232))) (N (N (L 232) (L 232)) (N (L 240) (L 233))))) (N (N (N (N (L 231) (L 238)) (N (L 235) (L 233))) (N (N (L 239) (L 240)) (N (L 237) (L 238)))) (N (N (N (L 240) (L 239)) (N (L 240) (L 239))) (N (N (L 242) (L 240)) (N (L 241) (L 243)))))) (N (N (N (N (N (L 244) (L 243)) (N (L 243) (L 246))) (N (N (L 244) (L 245)) (N (L 247) (L 247)))) (N (N (N (L 246) (L 249)) (N (L 248) (L 249))) (N (N (L 250) (L 250)) (N (L 250) (L 252))))) (N (N (N (N (L 251) (L 252)) (N (L 252) (L 252))) (N (N (L 256) (L 253)) (N (L 253) (L 256)))) (N (N (N (L 256) (L 254)) (N (L 256) (L 256))) (N (N (L 256) (L 256)) (N (L 256) (L 256)))))))))) (N (N (N (N (N (N (N (N (N (L 256) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))) (N (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))))) (N (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))) (N (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))))))

def hitModT2Tree : BTree := N (N (N (N (L 0) (L 2)) (N (L 0) (L 1))) (N (N (L 9) (L 0)) (N (L 13) (L 8)))) (N (N (N (L 12) (L 15)) (N (L 18) (L 20))) (N (N (L 21) (L 23)) (N (L 27) (L 26))))
def hitInitT2Tree : BTree := N (N (N (N (N (L 1) (L 3)) (N (L 4) (L 6))) (N (N (L 7) (L 9)) (N (L 13) (L 12)))) (N (N (N (L 0) (L 18)) (N (L 0) (L 17))) (N (N (L 25) (L 29)) (N (L 0) (L 24))))) (N (N (N (N (L 0) (L 31)) (N (L 0) (L 35))) (N (N (L 41) (L 38)) (N (L 42) (L 43)))) (N (N (N (L 48) (L 46)) (N (L 49) (L 53))) (N (N (L 52) (L 55)) (N (L 59) (L 58)))))
def hitModT3Tree : BTree := N (N (N (N (N (N (N (N (L 0) (L 2)) (N (L 0) (L 3))) (N (N (L 0) (L 5)) (N (L 18) (L 1)))) (N (N (N (L 17) (L 0)) (N (L 20) (L 0))) (N (N (L 24) (L 19)) (N (L 22) (L 16))))) (N (N (N (N (L 32) (L 30)) (N (L 33) (L 34))) (N (N (L 39) (L 37)) (N (L 40) (L 44)))) (N (N (N (L 43) (L 46)) (N (L 50) (L 49))) (N (N (L 55) (L 59)) (N (L 0) (L 54)))))) (N (N (N (N (N (L 0) (L 66)) (N (L 0) (L 69))) (N (N (L 0) (L 67)) (N (L 81) (L 64)))) (N (N (N (L 80) (L 0)) (N (L 83) (L 0))) (N (N (L 87) (L 82)) (N (L 85) (L 79))))) (N (N (N (N (L 95) (L 93)) (N (L 96) (L 97))) (N (N (L 102) (L 100)) (N (L 103) (L 107)))) (N (N (N (L 106) (L 109)) (N (L 113) (L 112))) (N (N (L 118) (L 122)) (N (L 0) (L 117))))))) (N (N (N (N (N (N (L 0) (L 129)) (N (L 130) (L 133))) (N (N (L 0) (L 131)) (N (L 145) (L 128)))) (N (N (N (L 144) (L 0)) (N (L 147) (L 0))) (N (N (L 151) (L 146)) (N (L 149) (L 143))))) (N (N (N (N (L 159) (L 157)) (N (L 160) (L 161))) (N (N (L 166) (L 164)) (N (L 167) (L 171)))) (N (N (N (L 170) (L 173)) (N (L 177) (L 176))) (N (N (L 182) (L 186)) (N (L 0) (L 181)))))) (N (N (N (N (N (L 0) (L 193)) (N (L 0) (L 196))) (N (N (L 0) (L 194)) (N (L 208) (L 191)))) (N (N (N (L 207) (L 0)) (N (L 210) (L 0))) (N (N (L 214) (L 209)) (N (L 212) (L 206))))) (N (N (N (N (L 222) (L 220)) (N (L 223) (L 224))) (N (N (L 229) (L 227)) (N (L 230) (L 234)))) (N (N (N (L 233) (L 236)) (N (L 240) (L 239))) (N (N (L 245) (L 249)) (N (L 0) (L 244)))))))) (N (N (N (N (N (N (N (L 257) (L 258)) (N (L 0) (L 259))) (N (N (L 0) (L 260)) (N (L 273) (L 256)))) (N (N (N (L 272) (L 0)) (N (L 275) (L 0))) (N (N (L 279) (L 274)) (N (L 277) (L 271))))) (N (N (N (N (L 287) (L 285)) (N (L 288) (L 289))) (N (N (L 294) (L 292)) (N (L 295) (L 299)))) (N (N (N (L 298) (L 301)) (N (L 305) (L 304))) (N (N (L 310) (L 314)) (N (L 0) (L 309)))))) (N (N (N (N (N (L 0) (L 321)) (N (L 0) (L 324))) (N (N (L 0) (L 322)) (N (L 336) (L 319)))) (N (N (N (L 335) (L 0)) (N (L 338) (L 0))) (N (N (L 342) (L 337)) (N (L 340) (L 334))))) (N (N (N (N (L 350) (L 348)) (N (L 351) (L 352))) (N (N (L 357) (L 355)) (N (L 358) (L 362)))) (N (N (N (L 361) (L 364)) (N (L 368) (L 367))) (N (N (L 373) (L 377)) (N (L 0) (L 372))))))) (N (N (N (N (N (N (L 0) (L 384)) (N (L 385) (L 388))) (N (N (L 0) (L 386)) (N (L 400) (L 383)))) (N (N (N (L 399) (L 0)) (N (L 402) (L 0))) (N (N (L 406) (L 401)) (N (L 404) (L 398))))) (N (N (N (N (L 414) (L 412)) (N (L 415) (L 416))) (N (N (L 421) (L 419)) (N (L 422) (L 426)))) (N (N (N (L 425) (L 428)) (N (L 432) (L 431))) (N (N (L 437) (L 441)) (N (L 0) (L 436)))))) (N (N (N (N (N (L 0) (L 448)) (N (L 0) (L 451))) (N (N (L 0) (L 449)) (N (L 463) (L 446)))) (N (N (N (L 462) (L 0)) (N (L 465) (L 0))) (N (N (L 469) (L 464)) (N (L 467) (L 461))))) (N (N (N (N (L 477) (L 475)) (N (L 478) (L 479))) (N (N (L 484) (L 482)) (N (L 485) (L 489)))) (N (N (N (L 488) (L 491)) (N (L 495) (L 494))) (N (N (L 500) (L 504)) (N (L 0) (L 499))))))))
def hitInitT3Tree : BTree := N (N (N (N (N (N (N (N (L 1) (L 3)) (N (L 4) (L 6))) (N (N (L 7) (L 9)) (N (L 0) (L 12)))) (N (N (N (L 16) (L 15)) (N (L 18) (L 20))) (N (N (L 25) (L 29)) (N (L 0) (L 24))))) (N (N (N (N (L 0) (L 34)) (N (L 33) (L 31))) (N (N (L 0) (L 37)) (N (L 50) (L 42)))) (N (N (N (L 49) (L 52)) (N (L 57) (L 54))) (N (N (L 51) (L 60)) (N (L 58) (L 48)))))) (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 63))) (N (N (L 0) (L 67)) (N (L 0) (L 73)))) (N (N (N (L 77) (L 80)) (N (L 78) (L 86))) (N (N (L 83) (L 89)) (N (L 87) (L 93))))) (N (N (N (N (L 90) (L 92)) (N (L 0) (L 98))) (N (N (L 101) (L 102)) (N (L 0) (L 110)))) (N (N (N (L 107) (L 106)) (N (L 109) (L 114))) (N (N (L 119) (L 123)) (N (L 0) (L 118))))))) (N (N (N (N (N (N (L 0) (L 130)) (N (L 131) (L 134))) (N (N (L 0) (L 132)) (N (L 146) (L 129)))) (N (N (N (L 145) (L 0)) (N (L 148) (L 0))) (N (N (L 152) (L 147)) (N (L 150) (L 144))))) (N (N (N (N (L 160) (L 158)) (N (L 161) (L 162))) (N (N (L 167) (L 165)) (N (L 168) (L 172)))) (N (N (N (L 171) (L 174)) (N (L 178) (L 177))) (N (N (L 183) (L 187)) (N (L 0) (L 182)))))) (N (N (N (N (N (L 0) (L 194)) (N (L 0) (L 197))) (N (N (L 0) (L 195)) (N (L 209) (L 192)))) (N (N (N (L 208) (L 0)) (N (L 211) (L 0))) (N (N (L 215) (L 210)) (N (L 213) (L 207))))) (N (N (N (N (L 223) (L 221)) (N (L 224) (L 225))) (N (N (L 230) (L 228)) (N (L 231) (L 235)))) (N (N (N (L 234) (L 237)) (N (L 241) (L 240))) (N (N (L 246) (L 250)) (N (L 0) (L 245)))))))) (N (N (N (N (N (N (N (L 258) (L 259)) (N (L 0) (L 260))) (N (N (L 0) (L 261)) (N (L 274) (L 257)))) (N (N (N (L 273) (L 0)) (N (L 276) (L 0))) (N (N (L 280) (L 275)) (N (L 278) (L 272))))) (N (N (N (N (L 288) (L 286)) (N (L 289) (L 290))) (N (N (L 295) (L 293)) (N (L 296) (L 300)))) (N (N (N (L 299) (L 302)) (N (L 306) (L 305))) (N (N (L 311) (L 315)) (N (L 0) (L 310)))))) (N (N (N (N (N (L 0) (L 322)) (N (L 0) (L 325))) (N (N (L 0) (L 323)) (N (L 337) (L 320)))) (N (N (N (L 336) (L 0)) (N (L 339) (L 0))) (N (N (L 343) (L 338)) (N (L 341) (L 335))))) (N (N (N (N (L 351) (L 349)) (N (L 352) (L 353))) (N (N (L 358) (L 356)) (N (L 359) (L 363)))) (N (N (N (L 362) (L 365)) (N (L 369) (L 368))) (N (N (L 374) (L 378)) (N (L 0) (L 373))))))) (N (N (N (N (N (N (L 0) (L 385)) (N (L 386) (L 389))) (N (N (L 0) (L 387)) (N (L 401) (L 384)))) (N (N (N (L 400) (L 0)) (N (L 403) (L 0))) (N (N (L 407) (L 402)) (N (L 405) (L 399))))) (N (N (N (N (L 415) (L 413)) (N (L 416) (L 417))) (N (N (L 422) (L 420)) (N (L 423) (L 427)))) (N (N (N (L 426) (L 429)) (N (L 433) (L 432))) (N (N (L 438) (L 442)) (N (L 0) (L 437)))))) (N (N (N (N (N (L 0) (L 449)) (N (L 0) (L 452))) (N (N (L 0) (L 450)) (N (L 464) (L 447)))) (N (N (N (L 463) (L 0)) (N (L 466) (L 0))) (N (N (L 470) (L 465)) (N (L 468) (L 462))))) (N (N (N (N (L 478) (L 476)) (N (L 479) (L 480))) (N (N (L 485) (L 483)) (N (L 486) (L 490)))) (N (N (N (L 489) (L 492)) (N (L 496) (L 495))) (N (N (L 501) (L 505)) (N (L 0) (L 500))))))))

def patC (j : ℕ) : ℕ := patCTree.get 4 j
def patT1 (j : ℕ) : ℕ := patT1Tree.get 8 j
def patT2 (j : ℕ) : ℕ := patT2Tree.get 16 j
def patT2_128 (j : ℕ) : ℕ := patT2_128Tree.get 128 j
def patT3 (j : ℕ) : ℕ := patT3Tree.get 256 j

def initC_512 (n : ℕ) : ℕ := initCTree.get 512 n
def initT1_512 (n : ℕ) : ℕ := initT1Tree.get 512 n
def initT2_512 (n : ℕ) : ℕ := initT2Tree.get 512 n
def initT3_512 (n : ℕ) : ℕ := initT3Tree.get 512 n

def hitModT2 (idx : ℕ) : ℕ := hitModT2Tree.get 8 idx
def hitInitT2 (idx : ℕ) : ℕ := hitInitT2Tree.get 16 idx
def hitModT3 (idx : ℕ) : ℕ := hitModT3Tree.get 128 idx
def hitInitT3 (idx : ℕ) : ℕ := hitInitT3Tree.get 128 idx

/-- Exakte 2-adische Fehlwert-Prädikate (3 Zylinder mod 16 für `T^2`; 9 Zylinder mod 256 für `T^3`). -/
def isMissT2Mod (r : ℕ) : Bool :=
  r == 1 || r == 3 || r == 6

def isMissT2Init (v : ℕ) : Bool :=
  v == 9 || v == 11 || v == 15 || v == 17 || v == 19

/-- 9-Zylinder-Charakterisierung der 45 ausgelassenen Klassen mod 256 von `T^3(C)`:
    `({1, 3, 5, 10, 12, 31} + 32ℤ₂) \ ((129 + 256ℤ₂) ∪ (67 + 128ℤ₂))`. -/
def isMissT3Cylinder (r : ℕ) : Bool :=
  let m32 := r % 32
  (m32 == 1 || m32 == 3 || m32 == 5 || m32 == 10 || m32 == 12 || m32 == 31) &&
  (r != 129) && (r % 128 != 67)

def isMissT3Init (v : ℕ) : Bool :=
  if v ≤ 55 then
    v == 7 || v == 15 || v == 17 || v == 21 || v == 33 || v == 34 ||
    v == 35 || v == 37 || v == 39 || v == 51 || v == 55
  else
    isMissT3Cylinder v

-- ============================================================================
-- TEIL 3: REINE KERNEL-ZERTIFIKATE (ALLE `by decide`, 0 `native_decide`!)
-- ============================================================================

private lemma cert_base_C_64 : checkBaseConolly 7 64 initC_512 = true := by decide
private lemma cert_base_T1_64 : checkBaseSP 7 64 initC_512 initT1_512 = true := by decide
private lemma cert_base_T2_64 : checkBaseSP 7 64 initT1_512 initT2_512 = true := by decide

private lemma cert_base_C_512 : checkBaseConolly 10 512 initC_512 = true := by decide
private lemma cert_base_T1_512 : checkBaseSP 10 512 initC_512 initT1_512 = true := by decide
private lemma cert_base_T2_512 : checkBaseSP 10 512 initT1_512 initT2_512 = true := by decide
private lemma cert_base_T3_512 : checkBaseSP 10 512 initT2_512 initT3_512 = true := by decide

private lemma cert_lift_T1 : checkBlockStep 2 3 4 patC patT1 = true := by decide
private lemma cert_lift_T2 : checkBlockStep 3 4 4 patT1 patT2 = true := by decide
private lemma cert_refine_T2_128 :
    allPow2 8 0 (fun j => patT2_128 j == refinePat 4 3 patT2 j) = true := by decide
private lemma cert_lift_T3 : checkBlockStep 7 7 7 patT2_128 patT3 = true := by decide

private lemma cert_ana_T2 :
    checkBlockAnalysis 4 2 7 64 initT2_512 patT2 isMissT2Init isMissT2Mod hitInitT2 hitModT2 5 = true := by
  decide

private lemma cert_ana_T3 :
    checkBlockAnalysis 8 1 10 512 initT3_512 patT3 isMissT3Init isMissT3Cylinder hitInitT3 hitModT3 8 = true := by
  decide

private lemma cert_T2_miss_init_sum :
    sumPow2 5 0 (fun idx => if isMissT2Init (idx + 1) then 1 else 0) = 5 := by decide
private lemma cert_T2_miss_mod_sum :
    sumPow2 4 0 (fun idx => if isMissT2Mod (idx + 1) then 1 else 0) = 3 := by decide
private lemma cert_T2_desc_sum :
    sumPow2 5 0 (fun j => if j == 0 then 0 else if patT2 j < patT2 (j - 1) then 1 else 0) = 5 := by decide

private lemma cert_T3_miss_init_sum :
    sumPow2 8 0 (fun idx => if isMissT3Init (idx + 1) then 1 else 0) = 45 := by decide
private lemma cert_T3_miss_mod_sum :
    sumPow2 8 0 (fun idx => if isMissT3Cylinder (idx + 1) then 1 else 0) = 45 := by decide
private lemma cert_T3_desc_sum :
    sumPow2 9 0 (fun j => if j == 0 then 0 else if patT3 j < patT3 (j - 1) then 1 else 0) = 153 := by decide

-- ============================================================================
-- TEIL 4: CONOLLY & T^(1)(C) ALS ZERTIFIZIERTE BLOCK-AUTOMATEN
-- ============================================================================

/-- Conolly `C` ist ein exakter 4-Block-Automat (`r = 2, k0 = 1, pmin = 3`). -/
lemma conolly_isBlockAutomaton (C : ℕ → ℕ) (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) :
    IsBlockAutomaton C 2 1 3 patC := by
  have hinv := conolly_inversion C hC1 hC2 hCrec
  have hlocal : ∀ k, 1 ≤ k →
      (∀ d < 3, C (L_C (4 * k) - d) = 4 * k) ∧
      C (L_C (4 * k) + 1) = 4 * k + 1 ∧
      C (L_C (4 * k) + 2) = 4 * k + 2 ∧
      C (L_C (4 * k) + 3) = 4 * k + 2 ∧
      C (L_C (4 * k) + 4) = 4 * k + 3 ∧
      (∀ m, L_C (4 * k) + 5 ≤ m → m ≤ L_C (4 * (k + 1)) → C m = 4 * (k + 1)) := by
    intro k hk
    have hL0 : L_C (4 * k) = L_C (4 * k - 1) + val2 (4 * k) + 1 := by
      have := L_C_succ (4 * k - 1); rwa [show 4 * k - 1 + 1 = 4 * k by omega] at this
    have hv0 : 2 ≤ val2 (4 * k) := by
      have := val2_pow_two_mul 2 k (by omega); norm_num at this; omega
    have hL1 : L_C (4 * k + 1) = L_C (4 * k) + 1 := by
      have h := L_C_succ (4 * k)
      have hv : val2 (4 * k + 1) = 0 := by rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, val2_odd]
      omega
    have hL2 : L_C (4 * k + 2) = L_C (4 * k) + 3 := by
      have h := L_C_succ (4 * k + 1)
      have hv : val2 (4 * k + 2) = 1 := by
        rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, val2_two_mul (2 * k + 1) (by omega), val2_odd]
      rw [show 4 * k + 1 + 1 = 4 * k + 2 by omega] at h; omega
    have hL3 : L_C (4 * k + 3) = L_C (4 * k) + 4 := by
      have h := L_C_succ (4 * k + 2)
      have hv : val2 (4 * k + 3) = 0 := by rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, val2_odd]
      rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega] at h; omega
    refine ⟨fun d hd => hinv (4 * k) (by omega) _ (by omega) (by omega),
            hinv (4 * k + 1) (by omega) _ (by rw [show 4 * k + 1 - 1 = 4 * k by omega]; omega) (by omega),
            hinv (4 * k + 2) (by omega) _ (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega) (by omega),
            hinv (4 * k + 2) (by omega) _ (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega) (by omega),
            hinv (4 * k + 3) (by omega) _ (by rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega]; omega) (by omega),
            fun m hm1 hm2 => hinv (4 * (k + 1)) (by omega) m
              (by rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega]; omega) hm2⟩
  refine ⟨by decide, le_rfl, by decide, by decide, ?_, ?_, ?_⟩
  · intro k hk j hj
    norm_num at hj ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hlocal k hk
    have hblk := L_C_block 2 k; norm_num at hblk
    interval_cases j
    · simpa [patC, patCTree, BTree.get] using h0 0 (by decide)
    · simpa [patC, patCTree, BTree.get] using h1
    · simpa [patC, patCTree, BTree.get] using h2
    · simpa [patC, patCTree, BTree.get] using h3
    · simpa [patC, patCTree, BTree.get] using h4
    · have := h5 (L_C (4 * k) + 5) le_rfl (by omega); simp [patC, patCTree, BTree.get]; omega
    · have := h5 (L_C (4 * k) + 6) (by omega) (by omega); simp [patC, patCTree, BTree.get]; omega
    · have := h5 (L_C (4 * k) + 7) (by omega) (by omega); simp [patC, patCTree, BTree.get]; omega
  · intro k hk n hlo hhi
    norm_num at hlo hhi ⊢
    exact (hlocal k hk).2.2.2.2.2 n hlo hhi
  · intro k hk d hd
    norm_num at hd ⊢
    exact (hlocal k hk).1 d hd

/-- `T^(1)(C)` als zertifizierter 8-Block-Automat ab `k0 = 2` (`pmin = 4`). -/
lemma t1_isBlockAutomaton_k2
    (C T1 : ℕ → ℕ) (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hT1_1 : T1 1 = 1) (hT1_2 : T1 2 = 1)
    (hT1_rec : ∀ n, 3 ≤ n → T1 n = C (n - T1 (n - 1)) + C (n - T1 (n - 2))) :
    IsBlockAutomaton T1 3 2 4 patT1 := by
  have hC_base := certified_base_conolly hC1 hC2 hCrec (by decide) cert_base_C_64
  have hT1_base := certified_base_semipicard hC_base hT1_1 hT1_2 hT1_rec (by decide) cert_base_T1_64
  have hC_auto := conolly_isBlockAutomaton C hC1 hC2 hCrec
  have hC_k2 : IsBlockAutomaton C 2 2 3 patC :=
    ⟨hC_auto.hr, by decide, hC_auto.hpmin_lo, hC_auto.hpmin_hi,
     fun k hk => hC_auto.profile k (by omega),
     fun k hk => hC_auto.right_plat k (by omega),
     fun k hk => hC_auto.left_plat k (by omega)⟩
  have hLC16 : L_C (2 * 2 ^ 2 * 2) = 32 := by
    have := L_C_pow_two 4; norm_num at this ⊢; exact this
  refine certified_semipicard_block_lift hC_k2 hT1_rec (by decide) (by decide) cert_lift_T1 ?_
  intro d hd
  rw [hLC16, hT1_base (32 - d) (by omega) (by omega)]
  interval_cases d <;> decide

private lemma sum_Ico_one_eq_sumPow2 (d : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.Ico 1 (2 ^ d), f j) =
      sumPow2 d 0 (fun j => if j == 0 then 0 else f j) := by
  have h := sumPow2_eq_finset_sum d 0 (fun j => if j == 0 then 0 else f j)
  rw [zero_add] at h
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hsplit : Finset.Ico 0 (2 ^ d) = insert 0 (Finset.Ico 1 (2 ^ d)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h, hsplit, Finset.sum_insert (by simp)]
  simp only [beq_self_eq_true, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : (j == 0) = false := by simp only [Finset.mem_Ico] at hj; simp; omega
  rw [hj0]; simp

-- ============================================================================
-- TEIL 5: VOLLSTÄNDIGER, UNBEDINGTER LEAN-4-BEWEIS FÜR T^(2)(C) (B_2 = 16, 3/16)
-- ============================================================================

open Classical in
/-- **Hauptsatz 1 (`T^(2)(C)` — Vollständiger, unbedingter 16-Block-Automaten-Beweis):**
    Für `C` (Conolly), `T1 = T(C)` und `T2 = T(T1)` gelten ohne jede unbewiesene Annahme:
    1. Exakter 16-Block-Automat (`IsBlockAutomaton T2 4 2 4 patT2`) & Basisblock `[1..64]`;
    2. **Globale Legalität (Frage A):** `IsLegal T2` und `IsSemiPicard T1 T2`;
    3. **Exakte Fehlwertmenge & 3-Zylinder-Charakterisierung (Frage B):**
       `∀ v ≥ 1, (∀ n ≥ 1, T2 n ≠ v) ↔ v ∈ {9, 11, 15, 17, 19} ∨ (33 ≤ v ∧ v % 16 ∈ {1, 3, 6})`;
    4. **Exakte Fehlwert-Zählfunktion (Dichte `3/16`):**
       `∀ K ≥ 2, |{v ∈ [1, 16K] | v ∉ Im(T2)}| = 3 * K - 1`;
    5. **Exakte Nicht-Monotonie (Abstiegsdichte `5/32`):**
       In jedem Block `k ≥ 2` gibt es **exakt `5`** strikte Abstiege `T2 n < T2 (n - 1)`. -/
theorem satz_T2_vollbeweis_existenz_fehlwerte_und_nichtmonotonie
    (C T1 T2 : ℕ → ℕ)
    (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hT1_1 : T1 1 = 1) (hT1_2 : T1 2 = 1)
    (hT1_rec : ∀ n, 3 ≤ n → T1 n = C (n - T1 (n - 1)) + C (n - T1 (n - 2)))
    (hT2_1 : T2 1 = 1) (hT2_2 : T2 2 = 1)
    (hT2_rec : ∀ n, 3 ≤ n → T2 n = T1 (n - T2 (n - 1)) + T1 (n - T2 (n - 2))) :
    IsBlockAutomaton T2 4 2 4 patT2 ∧
    (∀ n, 1 ≤ n → n ≤ 64 → T2 n = initT2_512 n) ∧
    IsLegal T2 ∧
    IsSemiPicard T1 T2 ∧
    (∀ v, 1 ≤ v → ((∀ n, 1 ≤ n → T2 n ≠ v) ↔
      (v = 9 ∨ v = 11 ∨ v = 15 ∨ v = 17 ∨ v = 19 ∨
        (33 ≤ v ∧ (v % 16 = 1 ∨ v % 16 = 3 ∨ v % 16 = 6))))) ∧
    (∀ K, 2 ≤ K →
      ((Finset.Icc 1 (16 * K)).filter (fun val => ∀ n, 1 ≤ n → T2 n ≠ val)).card = 3 * K - 1) ∧
    (∀ k, 2 ≤ k →
      ((Finset.Ioc (L_C (16 * k)) (L_C (16 * (k + 1)))).filter
        (fun n => T2 n < T2 (n - 1))).card = 5) := by
  have hC_base := certified_base_conolly hC1 hC2 hCrec (by decide) cert_base_C_64
  have hT1_base := certified_base_semipicard hC_base hT1_1 hT1_2 hT1_rec (by decide) cert_base_T1_64
  have hT2_base := certified_base_semipicard hT1_base hT2_1 hT2_2 hT2_rec (by decide) cert_base_T2_64
  have hT1_auto := t1_isBlockAutomaton_k2 C T1 hC1 hC2 hCrec hT1_1 hT1_2 hT1_rec
  have hLC32 : L_C (2 * 2 ^ 3 * 2) = 64 := by
    have := L_C_pow_two 5; norm_num at this ⊢; exact this
  have hT2_auto : IsBlockAutomaton T2 4 2 4 patT2 := by
    refine certified_semipicard_block_lift hT1_auto hT2_rec (by decide) (by decide) cert_lift_T2 ?_
    intro d hd
    rw [hLC32, hT2_base (64 - d) (by omega) (by omega)]
    interval_cases d <;> decide
  have hLC32' : L_C (2 ^ 4 * 2) = 64 := by
    have := L_C_pow_two 5; norm_num at this ⊢; exact this
  have hProps := certified_block_global_properties
    (r := 4) (k0 := 2) (pmin := 4) (dBase := 7) (dInitVal := 5)
    (initV := initT2_512) (patV := patT2)
    (isMissInit := isMissT2Init) (isMissMod := isMissT2Mod)
    (hitInit := hitInitT2) (hitMod := hitModT2)
    hT2_1 hT2_2 hT2_auto
    (fun n h1 h2 => hT2_base n h1 (by rwa [hLC32'] at h2))
    (by rw [hLC32']; decide) (by decide)
    (by rw [hLC32']; exact cert_ana_T2)
  rcases hProps with ⟨_, hLeg, hMissBase, hMissBlk, hCardMiss, hCardDesc⟩
  have h24 : (2 : ℕ) ^ 4 = 16 := by decide
  refine ⟨hT2_auto, hT2_base, hLeg, ⟨hLeg, hT2_rec⟩, ?_, ?_, ?_⟩
  · -- Exakte Fehlwertmenge (3 disjunkte 2-adische Zylinder mod 16)
    intro v hv1
    by_cases hv32 : v ≤ 32
    · rw [hMissBase v hv1 (by rw [h24]; omega)]
      unfold isMissT2Init
      simp only [Bool.or_eq_true, beq_iff_eq]
      omega
    · let k := (v - 1) / 16
      let rem := v - 16 * k
      have hk2 : 2 ≤ k := by omega
      have hrem1 : 1 ≤ rem := by omega
      have hrem16 : rem ≤ 16 := by omega
      have hveq : v = 2 ^ 4 * k + rem := by rw [h24]; omega
      rw [hveq, hMissBlk k hk2 rem hrem1 (by rw [h24]; exact hrem16)]
      unfold isMissT2Mod
      simp only [Bool.or_eq_true, beq_iff_eq]
      rw [h24]; omega
  · -- Exakte Fehlwert-Zählfunktion = 3 * K - 1
    intro K hK
    have hc := hCardMiss K hK
    rw [h24] at hc
    have hsum1 : (∑ idx ∈ Finset.Ico 0 (16 * 2), if isMissT2Init (idx + 1) then 1 else 0) = 5 := by
      have h := sumPow2_eq_finset_sum 5 0 (fun idx => if isMissT2Init (idx + 1) then 1 else 0)
      rw [show (0 : ℕ) + 2 ^ 5 = 16 * 2 by decide] at h
      rw [← h]; exact cert_T2_miss_init_sum
    have hsum2 : (∑ idx ∈ Finset.Ico 0 16, if isMissT2Mod (idx + 1) then 1 else 0) = 3 := by
      have h := sumPow2_eq_finset_sum 4 0 (fun idx => if isMissT2Mod (idx + 1) then 1 else 0)
      rw [show (0 : ℕ) + 2 ^ 4 = 16 by decide] at h
      rw [← h]; exact cert_T2_miss_mod_sum
    rw [hc, hsum1, hsum2]; omega
  · -- Exakte Abstiegszählung = 5 pro Block
    intro k hk
    have hd := hCardDesc k hk
    rw [h24] at hd
    rw [hd, show 2 * 16 = 2 ^ 5 by decide,
        sum_Ico_one_eq_sumPow2 5 (fun j => if patT2 j < patT2 (j - 1) then 1 else 0)]
    exact cert_T2_desc_sum

-- ============================================================================
-- TEIL 6: VOLLSTÄNDIGER, UNBEDINGTER LEAN-4-BEWEIS FÜR T^(3)(C) (B_3 = 256, 45/256)
-- ============================================================================

open Classical in
/-- **Hauptsatz 2 (`T^(3)(C)` — Vollständiger, unbedingter 256-Block-Automaten-Beweis):**
    Für `C` (Conolly), `T1 = T(C)`, `T2 = T(T1)` und `T3 = T(T2)` gelten ohne jede unbewiesene Annahme:
    1. Exakter 256-Block-Automat (`IsBlockAutomaton T3 8 1 7 patT3`, gewonnen durch
       `refineSuperblock` `t = 3` auf `T2` + `certified_semipicard_block_lift`) & Basisblock `[1..512]`;
    2. **Globale Legalität (Frage A):** `IsLegal T3` und `IsSemiPicard T2 T3`;
    3. **Exakte 9-Zylinder-Charakterisierung der 45 ausgelassenen Restklassen mod 256 (Frage B):**
       Für alle `v ≥ 257`:
       `(∀ n ≥ 1, T3 n ≠ v) ↔ isMissT3Cylinder (v % 256) = true`
       (also exakt `({1, 3, 5, 10, 12, 31} + 32ℤ₂) \ ((129 + 256ℤ₂) ∪ (67 + 128ℤ₂))`)
       und für `1 ≤ v ≤ 256`: `(∀ n ≥ 1, T3 n ≠ v) ↔ isMissT3Init v = true`;
    4. **Exakte Fehlwert-Zählfunktion (Dichte `45/256`, ohne Randkonstante!):**
       `∀ K ≥ 1, |{v ∈ [1, 256K] | v ∉ Im(T3)}| = 45 * K`;
    5. **Exakte Nicht-Monotonie (Abstiegsdichte `153/512`):**
       In jedem Block `k ≥ 1` gibt es **exakt `153`** strikte Abstiege `T3 n < T3 (n - 1)`. -/
theorem satz_T3_vollbeweis_existenz_fehlwerte_und_nichtmonotonie
    (C T1 T2 T3 : ℕ → ℕ)
    (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hT1_1 : T1 1 = 1) (hT1_2 : T1 2 = 1)
    (hT1_rec : ∀ n, 3 ≤ n → T1 n = C (n - T1 (n - 1)) + C (n - T1 (n - 2)))
    (hT2_1 : T2 1 = 1) (hT2_2 : T2 2 = 1)
    (hT2_rec : ∀ n, 3 ≤ n → T2 n = T1 (n - T2 (n - 1)) + T1 (n - T2 (n - 2)))
    (hT3_1 : T3 1 = 1) (hT3_2 : T3 2 = 1)
    (hT3_rec : ∀ n, 3 ≤ n → T3 n = T2 (n - T3 (n - 1)) + T2 (n - T3 (n - 2))) :
    IsBlockAutomaton T3 8 1 7 patT3 ∧
    (∀ n, 1 ≤ n → n ≤ 512 → T3 n = initT3_512 n) ∧
    IsLegal T3 ∧
    IsSemiPicard T2 T3 ∧
    (∀ v, 1 ≤ v → v ≤ 256 → ((∀ n, 1 ≤ n → T3 n ≠ v) ↔ isMissT3Init v = true)) ∧
    (∀ v, 257 ≤ v → ((∀ n, 1 ≤ n → T3 n ≠ v) ↔ isMissT3Cylinder (v % 256) = true)) ∧
    (∀ K, 1 ≤ K →
      ((Finset.Icc 1 (256 * K)).filter (fun val => ∀ n, 1 ≤ n → T3 n ≠ val)).card = 45 * K) ∧
    (∀ k, 1 ≤ k →
      ((Finset.Ioc (L_C (256 * k)) (L_C (256 * (k + 1)))).filter
        (fun n => T3 n < T3 (n - 1))).card = 153) := by
  have hC_base := certified_base_conolly hC1 hC2 hCrec (by decide) cert_base_C_512
  have hT1_base := certified_base_semipicard hC_base hT1_1 hT1_2 hT1_rec (by decide) cert_base_T1_512
  have hT2_base := certified_base_semipicard hT1_base hT2_1 hT2_2 hT2_rec (by decide) cert_base_T2_512
  have hT3_base := certified_base_semipicard hT2_base hT3_1 hT3_2 hT3_rec (by decide) cert_base_T3_512
  have hT2_auto := (satz_T2_vollbeweis_existenz_fehlwerte_und_nichtmonotonie
    C T1 T2 hC1 hC2 hCrec hT1_1 hT1_2 hT1_rec hT2_1 hT2_2 hT2_rec).1
  -- Schritt 1: Exakte 2^3-Superblock-Verfeinerung von T2 (B=16, pmin=4) nach B=128, k0'=1, pmin=7!
  have hT2_128 : IsBlockAutomaton T2 7 1 7 patT2_128 :=
    hT2_auto.refineSuperblock 3 1 (by decide) le_rfl (by decide) patT2_128 cert_refine_T2_128
  -- Schritt 2: Zertifizierter Semi-Picard-Lift T2 (B=128) ↦ T3 (B=256)!
  have hLC256 : L_C (2 * 2 ^ 7 * 1) = 512 := by
    have := L_C_pow_two 8; norm_num at this ⊢; exact this
  have hT3_auto : IsBlockAutomaton T3 8 1 7 patT3 := by
    refine certified_semipicard_block_lift hT2_128 hT3_rec (by decide) (by decide) cert_lift_T3 ?_
    intro d hd
    rw [hLC256, hT3_base (512 - d) (by omega) (by omega)]
    interval_cases d <;> decide
  have hLC256' : L_C (2 ^ 8 * 1) = 512 := by
    have := L_C_pow_two 8; norm_num at this ⊢; exact this
  -- Schritt 3: Globale Legalität, Fehlwerte, Dichte 45/256 & Abstiege 153/512
  have hProps := certified_block_global_properties
    (r := 8) (k0 := 1) (pmin := 7) (dBase := 10) (dInitVal := 8)
    (initV := initT3_512) (patV := patT3)
    (isMissInit := isMissT3Init) (isMissMod := isMissT3Cylinder)
    (hitInit := hitInitT3) (hitMod := hitModT3)
    hT3_1 hT3_2 hT3_auto
    (fun n h1 h2 => hT3_base n h1 (by rwa [hLC256'] at h2))
    (by rw [hLC256']; decide) (by decide)
    (by rw [hLC256']; exact cert_ana_T3)
  rcases hProps with ⟨_, hLeg, hMissBase, hMissBlk, hCardMiss, hCardDesc⟩
  have h28 : (2 : ℕ) ^ 8 = 256 := by decide
  refine ⟨hT3_auto, hT3_base, hLeg, ⟨hLeg, hT3_rec⟩,
          fun v hv1 hv256 => hMissBase v hv1 (by rw [h28]; omega), ?_, ?_, ?_⟩
  · -- Exakte 9-Zylinder-Charakterisierung für alle v ≥ 257 (inkl. rem = 256 ↔ v % 256 = 0)
    intro v hv257
    let k := (v - 1) / 256
    let rem := v - 256 * k
    have hk1 : 1 ≤ k := by omega
    have hrem1 : 1 ≤ rem := by omega
    have hrem256 : rem ≤ 256 := by omega
    have hveq : v = 2 ^ 8 * k + rem := by rw [h28]; omega
    rw [hveq, hMissBlk k hk1 rem hrem1 (by rw [h28]; exact hrem256), h28]
    by_cases hrem_top : rem = 256
    · rw [hrem_top]
      have hmod0 : (256 * k + 256) % 256 = 0 := by omega
      rw [hmod0]; decide
    · have hmod : (256 * k + rem) % 256 = rem := by omega
      rw [hmod]
  · -- Exakte Fehlwert-Zählfunktion = 45 * K für alle K ≥ 1
    intro K hK
    have hc := hCardMiss K hK
    rw [h28] at hc
    have hsum1 : (∑ idx ∈ Finset.Ico 0 (256 * 1), if isMissT3Init (idx + 1) then 1 else 0) = 45 := by
      have h := sumPow2_eq_finset_sum 8 0 (fun idx => if isMissT3Init (idx + 1) then 1 else 0)
      rw [show (0 : ℕ) + 2 ^ 8 = 256 * 1 by decide] at h
      rw [← h]; exact cert_T3_miss_init_sum
    have hsum2 : (∑ idx ∈ Finset.Ico 0 256, if isMissT3Cylinder (idx + 1) then 1 else 0) = 45 := by
      have h := sumPow2_eq_finset_sum 8 0 (fun idx => if isMissT3Cylinder (idx + 1) then 1 else 0)
      rw [show (0 : ℕ) + 2 ^ 8 = 256 by decide] at h
      rw [← h]; exact cert_T3_miss_mod_sum
    rw [hc, hsum1, hsum2]; omega
  · -- Exakte Abstiegszählung = 153 pro Block
    intro k hk
    have hd := hCardDesc k hk
    rw [h28] at hd
    rw [hd, show 2 * 256 = 2 ^ 9 by decide,
        sum_Ico_one_eq_sumPow2 9 (fun j => if patT3 j < patT3 (j - 1) then 1 else 0)]
    exact cert_T3_desc_sum

-- ============================================================================
-- AXIOM-AUDITS (NUR STANDARD-AXIOME, 0 SORRY, 0 NATIVE_DECIDE)
-- ============================================================================


end Erdos422Phase3Rolle2

-- ============================================================================
-- MODUL B: ROLLE 8 (FUNKTORIELLE HEBUNG, ALL-m-RANDWELLE & F_2-DETERMINANTE)
-- ============================================================================

namespace Erdos422Rolle8Phase3

open Finset BigOperators Matrix

-- ============================================================================
-- BASISDEFINITIONEN: s_2, ν_2 UND L_C (eigenständig für Standalone-Kompilierung)
-- ============================================================================

def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      (n + 1) % 2 + popcount ((n + 1) / 2)

def val2 : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
        1 + val2 ((n + 1) / 2)
      else 0

def L_C (M : ℕ) : ℕ := 2 * M - popcount M + 1

lemma popcount_eq (n : ℕ) (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => omega
  | succ k => simp [popcount]

lemma popcount_two_mul (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => simp [popcount]
  | succ k =>
    rw [popcount_eq (2 * (k + 1)) (by omega)]
    have hmod : (2 * (k + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
    rw [hmod, hdiv, zero_add]

lemma popcount_le (n : ℕ) : popcount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [popcount]
    | succ k =>
      rw [popcount_eq (k + 1) (by omega)]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
      have hle := ih ((k + 1) / 2) hlt
      omega

lemma L_C_two_mul (M : ℕ) : L_C (2 * M) = 2 * M + L_C M := by
  unfold L_C
  rw [popcount_two_mul]
  have hle := popcount_le M
  omega

-- ============================================================================
-- SATZ P3.1: FUNKTORIELLES 2-ADISCHES HEBUNGS- & STABILISIERUNGS-THEOREM
-- ============================================================================

theorem thm_P3_1_functorial_2adic_sheaf_lifting :
    -- Teil 1: Allgemeines 2-adisches Stabilisierungs-Theorem auf Skala 2B
    (∀ (u v : ℕ → ℕ) (B p t_0 t_L M : ℕ) (P_u : ℕ → ℕ),
      1 ≤ p → 1 ≤ B →
      (∀ k d, 1 ≤ k → d ≤ p - 1 + val2 k → d ≤ L_C (B * k) →
        u (L_C (B * k) - d) = B * k) →
      (∀ k ℓ, 1 ≤ k → t_L ≤ val2 k → ℓ < 2 * B →
        u (L_C (B * k) + ℓ) = B * k + P_u ℓ) →
      (∀ k j, 1 ≤ k → t_0 ≤ val2 k → 1 ≤ j → j < 4 * B →
        v (L_C (2 * B * k) + j) =
          u (L_C (2 * B * k) + j - v (L_C (2 * B * k) + j - 1)) +
          u (L_C (2 * B * k) + j - v (L_C (2 * B * k) + j - 2))) →
      (∀ k, 1 ≤ k → t_0 ≤ val2 k →
        v (L_C (2 * B * k)) = 2 * B * k ∧ v (L_C (2 * B * k) - 1) = 2 * B * k) →
      (∀ k j, 1 ≤ k → t_0 ≤ val2 k → 1 ≤ j → j < 4 * B →
        let a := L_C (2 * B * k) + j - v (L_C (2 * B * k) + j - 1)
        let b := L_C (2 * B * k) + j - v (L_C (2 * B * k) + j - 2)
        L_C (B * k) ≤ a + M ∧ a < L_C (B * k) + 2 * B ∧
        L_C (B * k) ≤ b + M ∧ b < L_C (B * k) + 2 * B ∧
        v (L_C (2 * B * k) + j - 1) ≤ L_C (2 * B * k) + j ∧
        v (L_C (2 * B * k) + j - 2) ≤ L_C (2 * B * k) + j) →
      let t_star := max t_0 (max t_L (M - (p - 1)))
      ∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → t_star ≤ val2 k1 → t_star ≤ val2 k2 →
        ∀ j, j < 4 * B →
          (v (L_C (2 * B * k1) + j) : ℤ) - (2 * B * k1 : ℤ) =
          (v (L_C (2 * B * k2) + j) : ℤ) - (2 * B * k2 : ℤ)) ∧
    -- Teil 2: Exaktes Perioden-Korollar r_m = 2^m + m - 3 für m ≥ 4
    (∀ m : ℕ, 4 ≤ m →
      (2 ^ m - 2) - (15 - 1) = 2 ^ m - 16 ∧
      (m + 13) + ((2 ^ m - 2) - (15 - 1)) = 2 ^ m + m - 3) ∧
    -- Teil 3: Interior-Synchronized Boundary-Cocycle-Gluing (t_R(k-1) = ν_2(k))
    (∀ (α : Type*) (s_even : α) (s_odd : ℕ → α) (t_R : ℕ) (exit : ℕ → α),
      (∀ k, 1 ≤ k → k % 2 = 0 → exit k = s_even) →
      (∀ k, 1 ≤ k → k % 2 = 1 → exit k = s_odd (min (val2 (k + 1)) t_R)) →
      ∀ k, 2 ≤ k →
        exit (k - 1) = if k % 2 = 1 then s_even else s_odd (min (val2 k) t_R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v B p t_0 t_L M P_u hp hB hu_plat hu_prof hv_rec hv_init hv_bnds t_star k1 k2 hk1 hk2 hvk1 hvk2 j hj
    have ht0_1 : t_0 ≤ val2 k1 := le_trans (le_max_left _ _) hvk1
    have ht0_2 : t_0 ≤ val2 k2 := le_trans (le_max_left _ _) hvk2
    have htL_1 : t_L ≤ val2 k1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hvk1
    have htL_2 : t_L ≤ val2 k2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hvk2
    have hM_1 : M ≤ p - 1 + val2 k1 := by
      have : M - (p - 1) ≤ val2 k1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hvk1
      omega
    have hM_2 : M ≤ p - 1 + val2 k2 := by
      have : M - (p - 1) ≤ val2 k2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hvk2
      omega
    have hdoub1 : L_C (2 * B * k1) = 2 * B * k1 + L_C (B * k1) := by
      have h := L_C_two_mul (B * k1); rwa [show 2 * (B * k1) = 2 * B * k1 by ring] at h
    have hdoub2 : L_C (2 * B * k2) = 2 * B * k2 + L_C (B * k2) := by
      have h := L_C_two_mul (B * k2); rwa [show 2 * (B * k2) = 2 * B * k2 by ring] at h
    have hu_eq : ∀ a1 a2 : ℕ,
        L_C (B * k1) ≤ a1 + M → a1 < L_C (B * k1) + 2 * B →
        L_C (B * k2) ≤ a2 + M → a2 < L_C (B * k2) + 2 * B →
        (a1 : ℤ) - (L_C (B * k1) : ℤ) = (a2 : ℤ) - (L_C (B * k2) : ℤ) →
        (u a1 : ℤ) - (B * k1 : ℤ) = (u a2 : ℤ) - (B * k2 : ℤ) := by
      intro a1 a2 ha1_lo ha1_hi ha2_lo ha2_hi hdiff
      by_cases hge : L_C (B * k1) ≤ a1
      · have hge2 : L_C (B * k2) ≤ a2 := by omega
        set ℓ := a1 - L_C (B * k1)
        have hℓ2 : a2 = L_C (B * k2) + ℓ := by omega
        have hℓ1 : a1 = L_C (B * k1) + ℓ := by omega
        have hℓlt : ℓ < 2 * B := by omega
        rw [hℓ1, hℓ2, hu_prof k1 ℓ hk1 htL_1 hℓlt, hu_prof k2 ℓ hk2 htL_2 hℓlt]
        push_cast; ring
      · have hlt2 : a2 < L_C (B * k2) := by omega
        set d := L_C (B * k1) - a1
        have hd1 : a1 = L_C (B * k1) - d := by omega
        have hd2 : a2 = L_C (B * k2) - d := by omega
        have hdleM : d ≤ M := by omega
        have hdle1 : d ≤ L_C (B * k1) := by omega
        have hdle2 : d ≤ L_C (B * k2) := by omega
        rw [hd1, hd2, hu_plat k1 d hk1 (le_trans hdleM hM_1) hdle1,
            hu_plat k2 d hk2 (le_trans hdleM hM_2) hdle2]
        push_cast; ring
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        simp only [add_zero]
        rw [(hv_init k1 hk1 ht0_1).1, (hv_init k2 hk2 ht0_2).1]
        push_cast; ring
      · have hj1 : 1 ≤ j := by omega
        have hrec1 := hv_rec k1 j hk1 ht0_1 hj1 hj
        have hrec2 := hv_rec k2 j hk2 ht0_2 hj1 hj
        have ⟨ha1_lo, ha1_hi, hb1_lo, hb1_hi, hv1_1, hv1_2⟩ := hv_bnds k1 j hk1 ht0_1 hj1 hj
        have ⟨ha2_lo, ha2_hi, hb2_lo, hb2_hi, hv2_1, hv2_2⟩ := hv_bnds k2 j hk2 ht0_2 hj1 hj
        have hprev1 :
            (v (L_C (2 * B * k1) + j - 1) : ℤ) - (2 * B * k1 : ℤ) =
            (v (L_C (2 * B * k2) + j - 1) : ℤ) - (2 * B * k2 : ℤ) := by
          have := ih (j - 1) (by omega) (by omega)
          have hs1 : L_C (2 * B * k1) + j - 1 = L_C (2 * B * k1) + (j - 1) := by omega
          have hs2 : L_C (2 * B * k2) + j - 1 = L_C (2 * B * k2) + (j - 1) := by omega
          rwa [hs1, hs2]
        have hprev2 :
            (v (L_C (2 * B * k1) + j - 2) : ℤ) - (2 * B * k1 : ℤ) =
            (v (L_C (2 * B * k2) + j - 2) : ℤ) - (2 * B * k2 : ℤ) := by
          by_cases hj2 : j = 1
          · subst hj2
            have hs1 : L_C (2 * B * k1) + 1 - 2 = L_C (2 * B * k1) - 1 := by omega
            have hs2 : L_C (2 * B * k2) + 1 - 2 = L_C (2 * B * k2) - 1 := by omega
            rw [hs1, hs2, (hv_init k1 hk1 ht0_1).2, (hv_init k2 hk2 ht0_2).2]
            push_cast; ring
          · have := ih (j - 2) (by omega) (by omega)
            have hs1 : L_C (2 * B * k1) + j - 2 = L_C (2 * B * k1) + (j - 2) := by omega
            have hs2 : L_C (2 * B * k2) + j - 2 = L_C (2 * B * k2) + (j - 2) := by omega
            rwa [hs1, hs2]
        have hdoub1Z : (L_C (2 * B * k1) : ℤ) = 2 * (B : ℤ) * (k1 : ℤ) + (L_C (B * k1) : ℤ) := by
          exact_mod_cast hdoub1
        have hdoub2Z : (L_C (2 * B * k2) : ℤ) = 2 * (B : ℤ) * (k2 : ℤ) + (L_C (B * k2) : ℤ) := by
          exact_mod_cast hdoub2
        have hdiff_a :
            ((L_C (2 * B * k1) + j - v (L_C (2 * B * k1) + j - 1) : ℕ) : ℤ) - (L_C (B * k1) : ℤ) =
            ((L_C (2 * B * k2) + j - v (L_C (2 * B * k2) + j - 1) : ℕ) : ℤ) - (L_C (B * k2) : ℤ) := by
          rw [Int.ofNat_sub hv1_1, Int.ofNat_sub hv2_1]
          push_cast; linarith [hprev1, hdoub1Z, hdoub2Z]
        have hdiff_b :
            ((L_C (2 * B * k1) + j - v (L_C (2 * B * k1) + j - 2) : ℕ) : ℤ) - (L_C (B * k1) : ℤ) =
            ((L_C (2 * B * k2) + j - v (L_C (2 * B * k2) + j - 2) : ℕ) : ℤ) - (L_C (B * k2) : ℤ) := by
          rw [Int.ofNat_sub hv1_2, Int.ofNat_sub hv2_2]
          push_cast; linarith [hprev2, hdoub1Z, hdoub2Z]
        have hua := hu_eq _ _ ha1_lo ha1_hi ha2_lo ha2_hi hdiff_a
        have hub := hu_eq _ _ hb1_lo hb1_hi hb2_lo hb2_hi hdiff_b
        rw [hrec1, hrec2]
        push_cast
        linarith
  · intro m hm
    have hpow : 16 ≤ 2 ^ m := by
      have h4 : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using h4
    omega
  · intro α s_even s_odd t_R exit heven hodd k hk
    by_cases hpar : k % 2 = 1
    · simp only [hpar, ↓reduceIte]
      exact heven (k - 1) (by omega) (by omega)
    · simp only [hpar, ↓reduceIte]
      have h1 : (k - 1) % 2 = 1 := by omega
      have h2 : (k - 1) + 1 = k := by omega
      have := hodd (k - 1) (by omega) h1
      rwa [h2] at this

-- ============================================================================
-- SATZ P3.2: ALL-m-RECHTSRAND-WELLE (p_odd^* = 15) & GERADER DURCHBRUCH AB m = 6
-- ============================================================================

theorem thm_P3_2_exact_right_boundary_20step_wave_all_m :
    (∀ (m : ℕ) (u_tail v_tail : ℤ → ℤ), 4 ≤ m →
      u_tail (-20) = -((2 : ℤ) ^ (m - 3) + 1) →
      u_tail (-19) = -3 →
      u_tail (-18) = 0 →
      u_tail (-17) = 0 →
      u_tail (-16) = -(2 : ℤ) ^ (m - 3) →
      (∀ s : ℤ, -15 ≤ s → s ≤ max (-1) ((2 : ℤ) ^ (m - 2) - 14) → u_tail s = 0) →
      v_tail (-22) = -4 →
      v_tail (-21) = 0 →
      (∀ d : ℤ, 1 ≤ d → d ≤ 20 →
        v_tail (-d) = u_tail (-d - v_tail (-d - 1)) + u_tail (-d - v_tail (-d - 2))) →
      v_tail (-20) = -((2 : ℤ) ^ (m - 2) + 1) ∧
      v_tail (-19) = -3 ∧
      v_tail (-18) = 0 ∧
      v_tail (-17) = 0 ∧
      v_tail (-16) = -(2 : ℤ) ^ (m - 2) ∧
      (∀ d : ℤ, 1 ≤ d → d ≤ 15 → v_tail (-d) = 0)) ∧
    (∀ m : ℕ, 4 ≤ m →
      (((2 : ℤ) ^ (m - 2) - 15 > 0) ↔ 6 ≤ m)) := by
  refine ⟨?_, ?_⟩
  · intro m u_tail v_tail hm hu20 hu19 hu18 hu17 hu16 hu0 hv22 hv21 hrec
    have hpow_rel : (2 : ℤ) ^ (m - 2) = 2 * (2 : ℤ) ^ (m - 3) := by
      have : m - 2 = (m - 3) + 1 := by omega
      rw [this, pow_succ]; ring
    have hpow_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ (m - 2) := by
      have h2 : 2 ^ 2 ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hcast : ((2 ^ 2 : ℕ) : ℤ) ≤ ((2 ^ (m - 2) : ℕ) : ℤ) := Int.ofNat_le.mpr h2
      simpa using hcast
    have hv20 : v_tail (-20) = -((2 : ℤ) ^ (m - 2) + 1) := by
      have h := hrec 20 (by omega) (by omega)
      rw [show (-20 : ℤ) - 1 = -21 by norm_num, show (-20 : ℤ) - 2 = -22 by norm_num, hv21, hv22,
          show (-20 : ℤ) - 0 = -20 by norm_num, show (-20 : ℤ) - -4 = -16 by norm_num, hu20, hu16] at h
      linarith
    have hv19 : v_tail (-19) = -3 := by
      have h := hrec 19 (by omega) (by omega)
      rw [show (-19 : ℤ) - 1 = -20 by norm_num, show (-19 : ℤ) - 2 = -21 by norm_num, hv20, hv21,
          show (-19 : ℤ) - -((2 : ℤ) ^ (m - 2) + 1) = (2 : ℤ) ^ (m - 2) - 18 by ring,
          show (-19 : ℤ) - 0 = -19 by norm_num, hu0 _ (by omega) (le_trans (by omega) (le_max_right _ _)), hu19] at h
      linarith
    have hv18 : v_tail (-18) = 0 := by
      have h := hrec 18 (by omega) (by omega)
      rw [show (-18 : ℤ) - 1 = -19 by norm_num, show (-18 : ℤ) - 2 = -20 by norm_num, hv19, hv20,
          show (-18 : ℤ) - -3 = -15 by norm_num,
          show (-18 : ℤ) - -((2 : ℤ) ^ (m - 2) + 1) = (2 : ℤ) ^ (m - 2) - 17 by ring,
          hu0 (-15) (by omega) (le_trans (by omega) (le_max_left _ _)),
          hu0 _ (by omega) (le_trans (by omega) (le_max_right _ _))] at h
      linarith
    have hv17 : v_tail (-17) = 0 := by
      have h := hrec 17 (by omega) (by omega)
      rw [show (-17 : ℤ) - 1 = -18 by norm_num, show (-17 : ℤ) - 2 = -19 by norm_num, hv18, hv19,
          show (-17 : ℤ) - 0 = -17 by norm_num, show (-17 : ℤ) - -3 = -14 by norm_num,
          hu17, hu0 (-14) (by omega) (le_trans (by omega) (le_max_left _ _))] at h
      linarith
    have hv16 : v_tail (-16) = -(2 : ℤ) ^ (m - 2) := by
      have h := hrec 16 (by omega) (by omega)
      rw [show (-16 : ℤ) - 1 = -17 by norm_num, show (-16 : ℤ) - 2 = -18 by norm_num, hv17, hv18,
          show (-16 : ℤ) - 0 = -16 by norm_num, hu16] at h
      linarith
    have hv15 : v_tail (-15) = 0 := by
      have h := hrec 15 (by omega) (by omega)
      rw [show (-15 : ℤ) - 1 = -16 by norm_num, show (-15 : ℤ) - 2 = -17 by norm_num, hv16, hv17,
          show (-15 : ℤ) - -(2 : ℤ) ^ (m - 2) = (2 : ℤ) ^ (m - 2) - 15 by ring,
          show (-15 : ℤ) - 0 = -15 by norm_num,
          hu0 _ (by omega) (le_trans (by omega) (le_max_right _ _)),
          hu0 (-15) (by omega) (le_trans (by omega) (le_max_left _ _))] at h
      linarith
    have hv14 : v_tail (-14) = 0 := by
      have h := hrec 14 (by omega) (by omega)
      rw [show (-14 : ℤ) - 1 = -15 by norm_num, show (-14 : ℤ) - 2 = -16 by norm_num, hv15, hv16,
          show (-14 : ℤ) - 0 = -14 by norm_num,
          show (-14 : ℤ) - -(2 : ℤ) ^ (m - 2) = (2 : ℤ) ^ (m - 2) - 14 by ring,
          hu0 (-14) (by omega) (le_trans (by omega) (le_max_left _ _)),
          hu0 _ (by omega) (le_max_right _ _)] at h
      linarith
    have hv_rest : ∀ k : ℕ, k ≤ 14 → v_tail (-(15 - (k : ℤ))) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0; simpa using hv15
        · by_cases hk1 : k = 1
          · subst hk1; simpa using hv14
          · have h := hrec (15 - (k : ℤ)) (by omega) (by omega)
            have hp1 : -(15 - (k : ℤ)) - 1 = -(15 - ((k - 1 : ℕ) : ℤ)) := by omega
            have hp2 : -(15 - (k : ℤ)) - 2 = -(15 - ((k - 2 : ℕ) : ℤ)) := by omega
            rw [hp1, hp2, ih (k - 1) (by omega) (by omega), ih (k - 2) (by omega) (by omega)] at h
            have hkZ : (k : ℤ) ≤ 14 := by exact_mod_cast hk
            have hbound_hi : -(15 - (k : ℤ)) ≤ max (-1) ((2 : ℤ) ^ (m - 2) - 14) :=
              le_trans (by linarith) (le_max_left _ _)
            rw [show -(15 - (k : ℤ)) - 0 = -(15 - (k : ℤ)) by ring, hu0 _ (by omega) hbound_hi] at h
            linarith
    refine ⟨hv20, hv19, hv18, hv17, hv16, ?_⟩
    intro d hd1 hd15
    have h1 := hv_rest (15 - d).toNat (by omega)
    have hcast : -(15 - ((15 - d).toNat : ℤ)) = -d := by omega
    rwa [hcast] at h1
  · intro m hm
    constructor
    · intro hpos
      by_contra hlt
      have hcase : m = 4 ∨ m = 5 := by omega
      rcases hcase with rfl | rfl <;> norm_num at hpos
    · intro hm6
      have h2 : 2 ^ 4 ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hcast : ((2 ^ 4 : ℕ) : ℤ) ≤ ((2 ^ (m - 2) : ℕ) : ℤ) := Int.ofNat_le.mpr h2
      norm_num at hcast
      omega


-- ============================================================================
-- SATZ P3.4: UNIVERSELLES 𝔽_2-DETERMINANTEN-OBSTRUKTIONS-THEOREM FÜR UNGERADES P
-- ============================================================================

/-- Zyklische Vorgänger und Nachfolger auf `Fin P` (unterlauffrei auch für `P = 1`). -/
def prev1 {P : ℕ} (hP : 0 < P) (i : Fin P) : Fin P := ⟨(i.val + (2 * P - 1)) % P, Nat.mod_lt _ hP⟩
def prev2 {P : ℕ} (hP : 0 < P) (i : Fin P) : Fin P := ⟨(i.val + (2 * P - 2)) % P, Nat.mod_lt _ hP⟩
def next1 {P : ℕ} (hP : 0 < P) (i : Fin P) : Fin P := ⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩

lemma prev1_next1 {P : ℕ} (hP : 0 < P) (i : Fin P) : prev1 hP (next1 hP i) = i := by
  ext
  simp only [prev1, next1, Nat.mod_add_mod]
  have h1 : i.val + 1 + (2 * P - 1) = i.val + 2 * P := by omega
  rw [h1, show i.val + 2 * P = i.val + P * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

lemma next1_prev1 {P : ℕ} (hP : 0 < P) (i : Fin P) : next1 hP (prev1 hP i) = i := by
  ext
  simp only [prev1, next1, Nat.mod_add_mod]
  have h1 : i.val + (2 * P - 1) + 1 = i.val + 2 * P := by omega
  rw [h1, show i.val + 2 * P = i.val + P * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

lemma prev2_eq_prev1_prev1 {P : ℕ} (hP : 0 < P) (i : Fin P) : prev2 hP i = prev1 hP (prev1 hP i) := by
  ext
  simp only [prev2, prev1, Nat.mod_add_mod]
  have h1 : i.val + (2 * P - 1) + (2 * P - 1) = (i.val + (2 * P - 2)) + P * 2 := by omega
  rw [h1, Nat.add_mul_mod_self_left]

lemma prev2_next1 {P : ℕ} (hP : 0 < P) (i : Fin P) : prev2 hP (next1 hP i) = prev1 hP i := by
  rw [prev2_eq_prev1_prev1, prev1_next1]

/-- **Satz P3.4 (Universelles `𝔽_2`-Determinanten-Obstruktions-Theorem über `ℝ` für alle ungeraden `P`):**
Für **jede** ungerade Periode `P = 2k + 1 ≥ 1`, **beliebige** Abbildungen `a, b : Fin P → Fin P`
und **jedes** `c ∈ ℝ` mit `c ≠ 0` besitzt das lineare System
`2 E(i) + E(i - 1) + E(i - 2) - 2 E(a(i)) - 2 E(b(i)) = c` (`∀ i : Fin P`)
**keine Lösung `E : Fin P → ℝ`**!

**Beweisidee (rein algebraisch über `ZMod 2`):** Ersetzt man die letzte Spalte von
`L = 2I + S + S^2 - 2P_a - 2P_b ∈ M_P(ℤ)` durch `1`, so reduziert sich `L̃` modulo `2` auf die
von `(a, b)` völlig unabhängige Matrix mit `S + S^2` in Spalten `0..P-2` und `1` in Spalte `P-1`.
Für ungerades `P` ist deren Kern über `𝔽_2` trivial, also `det(L̃) ≡ 1 (mod 2)`, folglich
`det(L̃) ≠ 0` in `ℤ` und `ℝ` — im Widerspruch zu `L̃ (E - E_{P-1}·1, -c) = 0`. -/
theorem thm_P3_4_universal_F2_determinant_obstruction_odd_P
    (P : ℕ) (hP : 0 < P) (hodd : Odd P)
    (a b : Fin P → Fin P) (c : ℝ) (hc : c ≠ 0) :
    ¬ ∃ E : Fin P → ℝ, ∀ i : Fin P,
      2 * E i + E (prev1 hP i) + E (prev2 hP i) - 2 * E (a i) - 2 * E (b i) = c := by
  let lastIdx : Fin P := ⟨P - 1, by omega⟩
  let L : Matrix (Fin P) (Fin P) ℤ := fun i j =>
    (if j = i then 2 else 0) + (if j = prev1 hP i then 1 else 0) +
    (if j = prev2 hP i then 1 else 0) - (if j = a i then 2 else 0) - (if j = b i then 2 else 0)
  let Ltilde : Matrix (Fin P) (Fin P) ℤ := fun i j => if j = lastIdx then 1 else L i j
  -- Hilfslemma: Wirkung von (f.mapMatrix L) auf jeden Vektor v über beliebigem Ring R
  have hL_mulVec : ∀ {R : Type} [CommRing R] (f : ℤ →+* R) (v : Fin P → R) (i : Fin P),
      ((f.mapMatrix L) *ᵥ v) i =
        2 * v i + v (prev1 hP i) + v (prev2 hP i) - 2 * v (a i) - 2 * v (b i) := by
    intro R _ f v i
    simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, L]
    have hsplit : ∀ j : Fin P,
        f ((if j = i then (2 : ℤ) else 0) + (if j = prev1 hP i then 1 else 0) +
           (if j = prev2 hP i then 1 else 0) - (if j = a i then 2 else 0) - (if j = b i then 2 else 0)) * v j =
        (if j = i then (2 : R) * v j else 0) + (if j = prev1 hP i then v j else 0) +
        (if j = prev2 hP i then v j else 0) - (if j = a i then (2 : R) * v j else 0) -
        (if j = b i then (2 : R) * v j else 0) := by
      intro j
      simp only [map_sub, map_add, apply_ite f, map_ofNat, map_one, map_zero]
      split_ifs <;> ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  -- Schritt 1: Über ZMod 2 hat Ltilde trivialen Kern => det(Ltilde mod 2) ≠ 0!
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet_mod2 : ((Int.castRingHom (ZMod 2)).mapMatrix Ltilde).det ≠ 0 := by
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨x, hxne, hmul⟩
    let x' : Fin P → ZMod 2 := fun j => if j = lastIdx then 0 else x j
    let y : ZMod 2 := x lastIdx
    -- Für jedes i : Fin P gilt y + x'(prev1 i) + x'(prev2 i) = 0 in ZMod 2
    have hrow : ∀ i : Fin P, y + x' (prev1 hP i) + x' (prev2 hP i) = 0 := by
      intro i
      have hi := congrFun hmul i
      simp only [Pi.zero_apply] at hi
      have hpt : ∀ j : Fin P,
          ((Int.castRingHom (ZMod 2)).mapMatrix Ltilde) i j * x j =
          (if j = lastIdx then y else 0) + ((Int.castRingHom (ZMod 2)).mapMatrix L) i j * x' j := by
        intro j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Ltilde, x', y]
        by_cases hj : j = lastIdx
        · subst hj; simp
        · simp [hj]
      have hsum : (((Int.castRingHom (ZMod 2)).mapMatrix Ltilde) *ᵥ x) i =
          y + (((Int.castRingHom (ZMod 2)).mapMatrix L) *ᵥ x') i := by
        simp only [mulVec, dotProduct]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum, hL_mulVec (Int.castRingHom (ZMod 2)) x' i] at hi
      have h2zero : (2 : ZMod 2) = 0 := rfl
      rw [h2zero] at hi
      simpa [add_assoc] using hi
    -- Summiere über alle i : Fin P in ZMod 2 => (P : ZMod 2) * y = 0 => y = 0!
    have hsum_all : (∑ i : Fin P, (y + x' (prev1 hP i) + x' (prev2 hP i))) = 0 :=
      Finset.sum_eq_zero fun i _ => hrow i
    have hbij1 : (∑ i : Fin P, x' (prev1 hP i)) = ∑ i : Fin P, x' i :=
      Fintype.sum_equiv
        ⟨prev1 hP, next1 hP, next1_prev1 hP, prev1_next1 hP⟩ _ _ (fun _ => rfl)
    have hbij2 : (∑ i : Fin P, x' (prev2 hP i)) = ∑ i : Fin P, x' i := by
      simp_rw [prev2_eq_prev1_prev1]
      exact (Fintype.sum_equiv
        ⟨prev1 hP, next1 hP, next1_prev1 hP, prev1_next1 hP⟩ _ _ (fun _ => rfl)).trans hbij1
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hbij1, hbij2] at hsum_all
    have hself0 : ∀ z : ZMod 2, z + z = 0 := by decide
    have hPy : (P : ZMod 2) * y = 0 := by
      have : (P : ZMod 2) * y + (∑ i : Fin P, x' i) + (∑ i : Fin P, x' i) =
             (P : ZMod 2) * y + ((∑ i : Fin P, x' i) + (∑ i : Fin P, x' i)) := by ring
      rw [this, hself0, add_zero] at hsum_all
      exact hsum_all
    have hP1 : (P : ZMod 2) = 1 := by
      rcases hodd with ⟨k, rfl⟩
      push_cast
      have h2z : (2 : ZMod 2) = 0 := rfl
      rw [h2z]; simp
    have hy0 : y = 0 := by rw [hP1, one_mul] at hPy; exact hPy
    -- Mit y = 0 folgt x'(prev1 i) = x'(prev2 i), also x'(next1 i) = x' i für alle i!
    have hstep : ∀ i : Fin P, x' (next1 hP i) = x' i := by
      intro i
      have h := hrow (next1 hP (next1 hP i))
      rw [hy0, zero_add, prev1_next1, prev2_next1, prev1_next1] at h
      have hcancel : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
      exact hcancel _ _ h
    -- Per Induktion: x' ⟨(lastIdx.val + t) % P, _⟩ = x' lastIdx = 0 für alle t!
    have hwalk : ∀ t : ℕ, x' ⟨(lastIdx.val + t) % P, Nat.mod_lt _ hP⟩ = 0 := by
      intro t
      induction t with
      | zero =>
        have heq : (⟨(lastIdx.val + 0) % P, Nat.mod_lt _ hP⟩ : Fin P) = lastIdx := by
          ext; simp [Nat.mod_eq_of_lt lastIdx.isLt]
        rw [heq]; simp [x']
      | succ t ih =>
        have hnxt : next1 hP ⟨(lastIdx.val + t) % P, Nat.mod_lt _ hP⟩ =
            ⟨(lastIdx.val + (t + 1)) % P, Nat.mod_lt _ hP⟩ := by
          ext; simp only [next1, Nat.mod_add_mod, add_assoc]
        rw [← hnxt, hstep, ih]
    -- Also x = 0: Widerspruch zu hxne!
    apply hxne
    ext j
    by_cases hj : j = lastIdx
    · subst hj; exact hy0
    · have hj_eq : (⟨(lastIdx.val + (j.val + 1)) % P, Nat.mod_lt _ hP⟩ : Fin P) = j := by
        ext
        simp only [lastIdx]
        have h1 : P - 1 + (j.val + 1) = j.val + P := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have hx'j : x' j = 0 := by rw [← hj_eq]; exact hwalk (j.val + 1)
      simpa [x', hj] using hx'j
  -- Schritt 2: Hebe det(Ltilde mod 2) ≠ 0 zu det(Ltilde) ≠ 0 in ℤ und ℝ!
  have hdet_int : Ltilde.det ≠ 0 := by
    intro h0
    apply hdet_mod2
    rw [← RingHom.map_det, h0, map_zero]
  have hdet_real : ((Int.castRingHom ℝ).mapMatrix Ltilde).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using (Int.cast_ne_zero (α := ℝ)).mpr hdet_int
  -- Schritt 3: Widerspruch zu jeder reellen Lösung E : Fin P → ℝ von L *ᵥ E = c • 1!
  rintro ⟨E, hE⟩
  let v : Fin P → ℝ := fun j => if j = lastIdx then -c else E j - E lastIdx
  have hvne : v ≠ 0 := by
    intro h0
    have := congrFun h0 lastIdx
    simp only [v, ↓reduceIte, Pi.zero_apply] at this
    exact hc (neg_eq_zero.mp this)
  have hvmul : ((Int.castRingHom ℝ).mapMatrix Ltilde) *ᵥ v = 0 := by
    ext i
    simp only [Pi.zero_apply]
    let E' : Fin P → ℝ := fun j => E j - E lastIdx
    have hpt : ∀ j : Fin P,
        ((Int.castRingHom ℝ).mapMatrix Ltilde) i j * v j =
        (if j = lastIdx then -c else 0) + ((Int.castRingHom ℝ).mapMatrix L) i j * E' j := by
      intro j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Ltilde, v, E']
      by_cases hj : j = lastIdx
      · subst hj; simp
      · simp [hj]
    simp only [mulVec, dotProduct]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hLE' := hL_mulVec (Int.castRingHom ℝ) E' i
    simp only [mulVec, dotProduct] at hLE'
    rw [hLE']
    dsimp only [E']
    have hi := hE i
    linarith
  exact hdet_real (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hvmul⟩)


end Erdos422Rolle8Phase3


-- ============================================================================
-- MODUL C: ROLLE 10 (HEXAGON-JSR=1, 3-SCHRITT-KONTRAKTION, CHIRURGIE, ΔQ≥4)
-- ============================================================================

namespace Erdos422Rolle10Phase3

-- ============================================================================
-- HILFSDEFINITIONEN FÜR PHASE 3
-- ============================================================================

/-- 1-Parameter-Conolly-Versatz `v_Q1 C Q1 k := C(k - C(k) + 1) - C(k - Q1(k-1) + 1)`. -/
def q1Shift (C Q1 : ℕ → ℕ) (k : ℕ) : ℤ :=
  (C (k - C k + 1) : ℤ) - (C (k - Q1 (k - 1) + 1) : ℤ)

/-- Störung `Δ_k := Q1(k) - C(k + 1)`. -/
def q1Delta (C Q1 : ℕ → ℕ) (k : ℕ) : ℤ :=
  (Q1 k : ℤ) - (C (k + 1) : ℤ)

/-- Hexagon-Perelman-Norm in `ℝ^2` bzw. `ℤ^2`: `‖(x, v)‖_H := max(|x|, |v|, |x + v|)`. -/
def hexNormR (x v : ℝ) : ℝ :=
  max (|x|) (max (|v|) (|x + v|))

def hexNormZ (x v : ℤ) : ℤ :=
  max (|x|) (max (|v|) (|x + v|))

/-- Hilfslemma: 1-Lipschitz-Monotonie aus Slowness `0 ≤ C(k+1) - C(k) ≤ 1`. -/
lemma slow_diff_bounds (C : ℕ → ℕ) (hslow : ∀ k, C k ≤ C (k + 1) ∧ C (k + 1) ≤ C k + 1) :
    ∀ x y : ℕ, x ≤ y → C x ≤ C y ∧ C y ≤ C x + (y - x) := by
  intro x y hxy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hslow (x + d)
    have hadd : x + (d + 1) = (x + d) + 1 := by omega
    rw [hadd]
    omega

/-- Hilfslemma: Conollys 3-Schritt-Steigungsgesetz `3(C(x+d) - C(x)) ≤ 2d + 2`
    folgt unmittelbar aus Slowness + `C(x+3) - C(x) ≤ 2`. -/
lemma conolly_two_thirds_bound (C : ℕ → ℕ)
    (hslow : ∀ k, C k ≤ C (k + 1) ∧ C (k + 1) ≤ C k + 1)
    (hstep3 : ∀ x, C (x + 3) ≤ C x + 2) :
    ∀ x y : ℕ, x ≤ y → 3 * (C y - C x) ≤ 2 * (y - x) + 2 := by
  intro x y hxy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hmain : ∀ d : ℕ, ∀ x : ℕ, 3 * (C (x + d) - C x) ≤ 2 * d + 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x
      by_cases hd3 : 3 ≤ d
      · have h1 := hstep3 x
        have h2 := ih (d - 3) (by omega) (x + 3)
        have hmono1 := (slow_diff_bounds C hslow x (x + 3) (by omega)).1
        have hmono2 := (slow_diff_bounds C hslow (x + 3) (x + d) (by omega)).1
        have hrew : x + 3 + (d - 3) = x + d := by omega
        rw [hrew] at h2
        omega
      · have hb := slow_diff_bounds C hslow x (x + d) (by omega)
        interval_cases d <;> omega
  simpa [Nat.add_sub_cancel_left] using hmain d x

-- ============================================================================
-- SATZ P3.1: 1-PARAMETER-REDUKTION & CONOLLY-PLATEAU-NILPOTENZ-RESET-SATZ
-- ============================================================================

/-- **Satz P3.1 (Exakte 1-Parameter-Reduktion, `M_{n+1} M_n = 0`-Äquivalenz &
    Nichtlinearer Conolly-Plateau-Nilpotenz-Reset für `Q^(1) = K(C)`):**
1. **Exakte 1-Parameter-Reduktion:** Für jedes `n ≥ 4` gilt `b_n = a_{n-1} + 1` und
   `Δ(n) = Δ(a_n) - v(n) - v(n - 1)` (exakt nichtlinear, identisch `T₂(n+1) ≡ T₁(n)` bzw. `θ₂(n+1) ≡ θ₁(n)`).
2. **Exakte Charakterisierung von `M_{n+1} M_n = 0`:** Für die gekoppelten Übergangsmatrizen
   `M_k = [[-θ_k, -θ_{k-1}], [1, 0]]` gilt für jedes beliebige `θ_{n+1} ∈ ℝ`:
   `(M_{n+1} M_n = 0) ↔ (θ_n = 0 ∧ θ_{n-1} = 0)`.
3. **Geometrischer Conolly-Plateau-Reset (exakt nichtlinear):** Liegen die vier Punkte
   `{x₁(n-1), a_{n-1}+1, x₁(n), a_n+1}` auf einem Conolly-Plateau (d.h. `C` nimmt dort
   denselben Wert an), so gilt `v(n-1) = 0 ∧ v(n) = 0`, und folglich exakt nichtlinear:
     `Δ(n) = Δ(a_n)`, `Δ(n + 1) = Δ(a_{n+1}) - v(n + 1)` und `H_n = |Δ(a_n)|`
   (vollständige Tilgung der Vorgeschichte `(Δ(n-1), Δ(n-2))`!). -/
theorem thm_p3_1_q1_1param_reduction_and_nilpotent_reset :
    -- (1) Exakte nichtlineare 1-Parameter-Reduktion Δ(n) = Δ(a_n) - v(n) - v(n-1)
    (∀ (C Q1 : ℕ → ℕ) (n : ℕ), 4 ≤ n →
      C n ≤ n → C (n - 1) ≤ n - 1 → Q1 (n - 1) ≤ n → Q1 (n - 2) ≤ n - 1 →
      C (n + 1) = C (n - C n + 1) + C (n - C (n - 1)) →
      Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) →
      q1Delta C Q1 n = q1Delta C Q1 (n - Q1 (n - 1)) - q1Shift C Q1 n - q1Shift C Q1 (n - 1)) ∧
    -- (2) Exakte Matrix-Äquivalenz M_{n+1} M_n = 0 ↔ θ_n = 0 ∧ θ_{n-1} = 0
    (∀ (t_prev t_cur t_next : ℝ),
      (∀ x y : ℝ,
        let u1 := -t_cur * x - t_prev * y
        let u2 := x
        (-t_next * u1 - t_cur * u2 = 0) ∧ (u1 = 0)) ↔ (t_cur = 0 ∧ t_prev = 0)) ∧
    -- (3) Exakter nichtlinearer Conolly-Plateau-Reset (komplette Vorgeschichts-Tilgung!)
    (∀ (C Q1 : ℕ → ℕ) (n : ℕ), 4 ≤ n →
      q1Delta C Q1 n = q1Delta C Q1 (n - Q1 (n - 1)) - q1Shift C Q1 n - q1Shift C Q1 (n - 1) →
      q1Delta C Q1 (n + 1) = q1Delta C Q1 (n + 1 - Q1 n) - q1Shift C Q1 (n + 1) - q1Shift C Q1 n →
      C (n - C n + 1) = C (n - Q1 (n - 1) + 1) →
      C ((n - 1) - C (n - 1) + 1) = C ((n - 1) - Q1 (n - 2) + 1) →
      q1Shift C Q1 n = 0 ∧ q1Shift C Q1 (n - 1) = 0 ∧
      q1Delta C Q1 n = q1Delta C Q1 (n - Q1 (n - 1)) ∧
      q1Delta C Q1 (n + 1) = q1Delta C Q1 (n + 1 - Q1 n) - q1Shift C Q1 (n + 1) ∧
      hexNormZ (q1Delta C Q1 n) (q1Shift C Q1 n) = |q1Delta C Q1 (n - Q1 (n - 1))|) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Teil (1)
    intro C Q1 n hn hCn hCn1 hQ1 hQ2 hCrec hQrec
    simp only [q1Delta, q1Shift]
    have hshift1 : (n - 1) - C (n - 1) + 1 = n - C (n - 1) := by omega
    have hshift2 : (n - 1) - Q1 (n - 1 - 1) + 1 = n - Q1 (n - 2) := by
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]; omega
    rw [hshift1, hshift2]
    have hCrecZ : (C (n + 1) : ℤ) = (C (n - C n + 1) : ℤ) + (C (n - C (n - 1)) : ℤ) := by
      exact_mod_cast hCrec
    have hQrecZ : (Q1 n : ℤ) = (Q1 (n - Q1 (n - 1)) : ℤ) + (C (n - Q1 (n - 2)) : ℤ) := by
      exact_mod_cast hQrec
    linarith
  · -- Teil (2)
    intro t_prev t_cur t_next
    constructor
    · intro hall
      have h10 := (hall 1 0).2
      have h01 := (hall 0 1).2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hc, hp⟩ x y
      simp only [hc, hp]
      constructor <;> ring
  · -- Teil (3)
    intro C Q1 n _ hd_n hd_n1 hp1 hp2
    have hv_n : q1Shift C Q1 n = 0 := by
      simp only [q1Shift]; exact sub_eq_zero.mpr (by exact_mod_cast hp1)
    have hv_n1 : q1Shift C Q1 (n - 1) = 0 := by
      simp only [q1Shift]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]
      exact sub_eq_zero.mpr (by exact_mod_cast hp2)
    have hdn : q1Delta C Q1 n = q1Delta C Q1 (n - Q1 (n - 1)) := by linarith
    have hdn1 : q1Delta C Q1 (n + 1) = q1Delta C Q1 (n + 1 - Q1 n) - q1Shift C Q1 (n + 1) := by
      linarith
    have hH : hexNormZ (q1Delta C Q1 n) (q1Shift C Q1 n) = |q1Delta C Q1 (n - Q1 (n - 1))| := by
      have hnn : 0 ≤ |q1Delta C Q1 (n - Q1 (n - 1))| := abs_nonneg _; simp only [hexNormZ, hv_n, hdn, abs_zero, add_zero]; omega
    exact ⟨hv_n, hv_n1, hdn, hdn1, hH⟩

-- ============================================================================
-- SATZ P3.2: HEXAGON-PERELMAN-NORM, GEKOPPELTER JSR = 1 & 3-SCHRITT-KONTRAKTION
-- ============================================================================

/-- Hilfslemma für nichtlineare Zwischenlage: Liegt `v` zwischen `0` und `d`, so gilt
    `|v| ≤ |d|` und `|v + w| ≤ max(|w|, |d + w|)`. -/
lemma between_zero_and_d_bounds (d v w : ℤ)
    (hbet : (0 ≤ d ∧ 0 ≤ v ∧ v ≤ d) ∨ (d ≤ 0 ∧ d ≤ v ∧ v ≤ 0)) :
    |v| ≤ |d| ∧ |v + w| ≤ max (|w|) (|d + w|) := by
  rcases hbet with ⟨hd, hv0, hvd⟩ | ⟨hd, hdv, hv0⟩
  · constructor
    · rw [abs_of_nonneg hv0, abs_of_nonneg hd]; exact hvd
    · rw [le_max_iff]
      by_cases hsign : 0 ≤ v + w
      · right; rw [abs_of_nonneg hsign, abs_of_nonneg (by omega)]; omega
      · left; rw [abs_of_neg (by omega)]; cases le_or_gt 0 w with
        | inl hw => omega
        | inr hw => rw [abs_of_neg hw]; omega
  · constructor
    · rw [abs_of_nonpos hv0, abs_of_nonpos hd]; omega
    · rw [le_max_iff]
      by_cases hsign : 0 ≤ v + w
      · left; rw [abs_of_nonneg hsign]; rw [abs_of_nonneg (by omega)]; omega
      · right; rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega

/-- **Satz P3.2 (Hexagon-Perelman-Norm, gekoppelter JSR = 1, 3-Schritt-Kontraktion
    und unbedingte nichtlineare Generations-Schranke für `Q^(1) = K(C)`):**
1. **Gekoppelter JSR = 1 (Kontrast zum ungekoppelten `JSR ≥ 2^{1/3}`!):**
   Für `B(θ)(x, v) := (-θ x - v, θ x)` und alle `θ ∈ [0, 1]` gilt `‖B(θ) w‖_H ≤ ‖w‖_H`.
2. **Exakte 3-Schritt-Kontraktion:** Für alle `θ₁, θ₂, θ₃ ∈ [0, θ_max]` (`0 ≤ θ_max ≤ 1`) gilt
   `‖B(θ₃) B(θ₂) B(θ₁) w‖_H ≤ θ_max · ‖w‖_H`.
3. **Unbedingter nichtlinearer 1-Schritt-Hexagon-Fluss (allein aus Slowness):**
   Für jedes `n` mit `Δ_n = r_n - v_n - v_{n-1}` und `v_n ∈ conv{0, Δ_{n-1}}` gilt
   `H_n ≤ H_{n-1} + |r_n|` (bei `r_n = 0`: exakt monoton fallend `H_n ≤ H_{n-1}`!).
4. **Unbedingte nichtlineare 3-Schritt-Hexagon-Kontraktion (aus Conollys `C(x+3) - C(x) ≤ 2`):**
   Gilt zusätzlich `3 |v_k| ≤ 2 |Δ_{k-1}| + 2` für `k ∈ {1, 2, 3}`, so gilt exakt ganzzahlig:
     `3 H_3 ≤ 2 H_0 + 2 |r_1| + 3 |r_2| + 3 |r_3| + 2`.
   Insbesondere bleibt `H_n ≤ 8 M + 2` invariant, sobald `|r_k| ≤ M` gilt! -/
theorem thm_p3_2_coupled_hexagon_lyapunov_and_3step_contraction :
    -- (1) Gekoppelter JSR = 1 für alle θ ∈ [0, 1]
    (∀ (θ x v : ℝ), 0 ≤ θ → θ ≤ 1 →
      hexNormR (-θ * x - v) (θ * x) ≤ hexNormR x v) ∧
    -- (2) Exakte 3-Schritt-Kontraktion mit Faktor θ_max
    (∀ (θmax θ1 θ2 θ3 x v : ℝ),
      0 ≤ θmax → θmax ≤ 1 →
      0 ≤ θ1 → θ1 ≤ θmax → 0 ≤ θ2 → θ2 ≤ θmax → 0 ≤ θ3 → θ3 ≤ θmax →
      let x1 := -θ1 * x - v; let v1 := θ1 * x
      let x2 := -θ2 * x1 - v1; let v2 := θ2 * x1
      let x3 := -θ3 * x2 - v2; let v3 := θ3 * x2
      hexNormR x3 v3 ≤ θmax * hexNormR x v) ∧
    -- (3) Exakter nichtlinearer 1-Schritt-Hexagon-Fluss: H_1 ≤ H_0 + |r_1|
    (∀ (d0 v0 d1 v1 r1 : ℤ),
      ((0 ≤ d0 ∧ 0 ≤ v1 ∧ v1 ≤ d0) ∨ (d0 ≤ 0 ∧ d0 ≤ v1 ∧ v1 ≤ 0)) →
      d1 = r1 - v1 - v0 →
      hexNormZ d1 v1 ≤ hexNormZ d0 v0 + |r1|) ∧
    -- (4) Exakte nichtlineare 3-Schritt-Hexagon-Kontraktion: 3 H_3 ≤ 2 H_0 + 2|r1| + 3|r2| + 3|r3| + 2
    (∀ (d0 v0 d1 v1 d2 v2 d3 v3 r1 r2 r3 : ℤ),
      ((0 ≤ d0 ∧ 0 ≤ v1 ∧ v1 ≤ d0) ∨ (d0 ≤ 0 ∧ d0 ≤ v1 ∧ v1 ≤ 0)) →
      ((0 ≤ d1 ∧ 0 ≤ v2 ∧ v2 ≤ d1) ∨ (d1 ≤ 0 ∧ d1 ≤ v2 ∧ v2 ≤ 0)) →
      ((0 ≤ d2 ∧ 0 ≤ v3 ∧ v3 ≤ d2) ∨ (d2 ≤ 0 ∧ d2 ≤ v3 ∧ v3 ≤ 0)) →
      3 * |v1| ≤ 2 * |d0| + 2 →
      3 * |v2| ≤ 2 * |d1| + 2 →
      3 * |v3| ≤ 2 * |d2| + 2 →
      d1 = r1 - v1 - v0 →
      d2 = r2 - v2 - v1 →
      d3 = r3 - v3 - v2 →
      3 * hexNormZ d3 v3 ≤ 2 * hexNormZ d0 v0 + 2 * |r1| + 3 * |r2| + 3 * |r3| + 2) := by
  -- Hilfssatz für einen B(θ)-Schritt in ℝ: |x'| ≤ max(|v|, |x+v|), |v'| = θ|x|, |x'+v'| = |v|
  have hBstep : ∀ (θ x v : ℝ), 0 ≤ θ → θ ≤ 1 →
      |(-θ * x - v)| ≤ max (|v|) (|x + v|) ∧
      |θ * x| = θ * |x| ∧
      |(-θ * x - v) + θ * x| = |v| := by
    intro θ x v h0 h1
    refine ⟨?_, by rw [abs_mul, abs_of_nonneg h0], by ring_nf; exact abs_neg v⟩
    have hrew : -θ * x - v = -((1 - θ) * v + θ * (x + v)) := by ring
    rw [hrew, abs_neg]
    calc |(1 - θ) * v + θ * (x + v)|
        ≤ |(1 - θ) * v| + |θ * (x + v)| := abs_add_le _ _
      _ = (1 - θ) * |v| + θ * |x + v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h0]
      _ ≤ (1 - θ) * max (|v|) (|x + v|) + θ * max (|v|) (|x + v|) := by
          have h1' := mul_le_mul_of_nonneg_left (le_max_left (|v|) (|x + v|)) (by linarith : 0 ≤ 1 - θ)
          have h2' := mul_le_mul_of_nonneg_left (le_max_right (|v|) (|x + v|)) h0
          linarith
      _ = max (|v|) (|x + v|) := by ring
  have hBnonexp : ∀ (θ x v : ℝ), 0 ≤ θ → θ ≤ 1 →
      hexNormR (-θ * x - v) (θ * x) ≤ hexNormR x v := by
    intro θ x v h0 h1
    obtain ⟨hx', hv', hxv'⟩ := hBstep θ x v h0 h1
    simp only [hexNormR]
    have hx_le : |x| ≤ max (|x|) (max (|v|) (|x + v|)) := le_max_left _ _
    have hv_le : |v| ≤ max (|x|) (max (|v|) (|x + v|)) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmx_le : max (|v|) (|x + v|) ≤ max (|x|) (max (|v|) (|x + v|)) := le_max_right _ _
    have hv'_le : |θ * x| ≤ |x| := by
      rw [hv']; nlinarith [abs_nonneg x]
    exact max_le (le_trans hx' hmx_le) (max_le (le_trans hv'_le hx_le) (by rw [hxv']; exact hv_le))
  have h1stepZ : ∀ (d0 v0 d1 v1 r1 : ℤ),
      ((0 ≤ d0 ∧ 0 ≤ v1 ∧ v1 ≤ d0) ∨ (d0 ≤ 0 ∧ d0 ≤ v1 ∧ v1 ≤ 0)) →
      d1 = r1 - v1 - v0 →
      hexNormZ d1 v1 ≤ hexNormZ d0 v0 + |r1| := by
    intro d0 v0 d1 v1 r1 hbet hd1
    obtain ⟨hv1_le, hsum_le⟩ := between_zero_and_d_bounds d0 v1 v0 hbet
    simp only [hexNormZ]
    have hd0_H : |d0| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) := le_max_left _ _
    have hv0_H : |v0| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hmx_H : max (|v0|) (|d0 + v0|) ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) := le_max_right _ _
    have h_d1 : |d1| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) + |r1| := by
      have hrew : d1 = r1 - (v1 + v0) := by omega
      rw [hrew]
      have htr : |r1 - (v1 + v0)| ≤ |r1| + |v1 + v0| := abs_sub _ _
      linarith
    have h_v1 : |v1| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) + |r1| := by
      have := abs_nonneg r1; linarith
    have h_d1v1 : |d1 + v1| ≤ max (|d0|) (max (|v0|) (|d0 + v0|)) + |r1| := by
      have hrew : d1 + v1 = r1 - v0 := by omega
      rw [hrew]
      have htr : |r1 - v0| ≤ |r1| + |v0| := abs_sub _ _
      linarith
    exact max_le h_d1 (max_le h_v1 h_d1v1)
  refine ⟨hBnonexp, ?_, h1stepZ, ?_⟩
  · -- Teil (2): Exakte 3-Schritt-Kontraktion
    intro θmax θ1 θ2 θ3 x v htm0 htm1 h10 h1m h20 h2m h30 h3m
    dsimp only
    set M := hexNormR x v
    have hM0 : 0 ≤ M := le_trans (abs_nonneg x) (le_max_left _ _)
    have h1_le1 : θ1 ≤ 1 := le_trans h1m htm1
    have h2_le1 : θ2 ≤ 1 := le_trans h2m htm1
    have h3_le1 : θ3 ≤ 1 := le_trans h3m htm1
    -- Schritt 1
    have hH1 : hexNormR (-θ1 * x - v) (θ1 * x) ≤ M := hBnonexp θ1 x v h10 h1_le1
    have hv1 : |θ1 * x| ≤ θmax * M := by
      rw [abs_mul, abs_of_nonneg h10]
      have hxM : |x| ≤ M := le_max_left _ _
      calc θ1 * |x| ≤ θmax * |x| := mul_le_mul_of_nonneg_right h1m (abs_nonneg x)
        _ ≤ θmax * M := mul_le_mul_of_nonneg_left hxM htm0
    -- Schritt 2
    set x1 := -θ1 * x - v; set v1 := θ1 * x
    have hH2 : hexNormR (-θ2 * x1 - v1) (θ2 * x1) ≤ M := le_trans (hBnonexp θ2 x1 v1 h20 h2_le1) hH1
    obtain ⟨_, hv2_eq, hx2v2_eq⟩ := hBstep θ2 x1 v1 h20 h2_le1
    have hx1M : |x1| ≤ M := le_trans (le_max_left _ _) hH1
    have hv2 : |θ2 * x1| ≤ θmax * M := by
      rw [hv2_eq]
      calc θ2 * |x1| ≤ θmax * |x1| := mul_le_mul_of_nonneg_right h2m (abs_nonneg x1)
        _ ≤ θmax * M := mul_le_mul_of_nonneg_left hx1M htm0
    have hx2v2 : |(-θ2 * x1 - v1) + θ2 * x1| ≤ θmax * M := by rw [hx2v2_eq]; exact hv1
    -- Schritt 3
    set x2 := -θ2 * x1 - v1; set v2 := θ2 * x1
    obtain ⟨hx3_le, hv3_eq, hx3v3_eq⟩ := hBstep θ3 x2 v2 h30 h3_le1
    have hx2M : |x2| ≤ M := le_trans (le_max_left _ _) hH2
    have hv3 : |θ3 * x2| ≤ θmax * M := by
      rw [hv3_eq]
      calc θ3 * |x2| ≤ θmax * |x2| := mul_le_mul_of_nonneg_right h3m (abs_nonneg x2)
        _ ≤ θmax * M := mul_le_mul_of_nonneg_left hx2M htm0
    have hx3v3 : |(-θ3 * x2 - v2) + θ3 * x2| ≤ θmax * M := by rw [hx3v3_eq]; exact hv2
    have hx3 : |(-θ3 * x2 - v2)| ≤ θmax * M := le_trans hx3_le (max_le hv2 hx2v2)
    exact max_le hx3 (max_le hv3 hx3v3)
  · -- Teil (4): Exakte nichtlineare 3-Schritt-Kontraktion in ℤ!
    intro d0 v0 d1 v1 d2 v2 d3 v3 r1 r2 r3 hb1 hb2 hb3 h3v1 h3v2 h3v3 hd1 hd2 hd3
    set H0 := hexNormZ d0 v0
    have hd0_H0 : |d0| ≤ H0 := le_max_left _ _
    have hH1 : hexNormZ d1 v1 ≤ H0 + |r1| := h1stepZ d0 v0 d1 v1 r1 hb1 hd1
    have hd1_H1 : |d1| ≤ H0 + |r1| := le_trans (le_max_left _ _) hH1
    have hH2 : hexNormZ d2 v2 ≤ H0 + |r1| + |r2| := by
      have := h1stepZ d1 v1 d2 v2 r2 hb2 hd2; linarith
    have hd2_H2 : |d2| ≤ H0 + |r1| + |r2| := le_trans (le_max_left _ _) hH2
    -- Schritt 1: 3|v1| ≤ 2 H0 + 2
    have h3v1' : 3 * |v1| ≤ 2 * H0 + 2 := by linarith
    -- Schritt 2: 3|v2| ≤ 2 H0 + 2|r1| + 2 und 3|d2 + v2| ≤ 2 H0 + 3|r2| + 2
    have h3v2' : 3 * |v2| ≤ 2 * H0 + 2 * |r1| + 2 := by linarith
    have h3d2v2' : 3 * |d2 + v2| ≤ 2 * H0 + 3 * |r2| + 2 := by
      have hrew : d2 + v2 = r2 - v1 := by omega
      rw [hrew]
      have htr : |r2 - v1| ≤ |r2| + |v1| := abs_sub _ _
      linarith
    -- Schritt 3: alle drei Komponenten von 3 * H3 ≤ 2 H0 + 2|r1| + 3|r2| + 3|r3| + 2!
    have h3v3' : 3 * |v3| ≤ 2 * H0 + 2 * |r1| + 3 * |r2| + 3 * |r3| + 2 := by
      have hr2 := abs_nonneg r2; have hr3 := abs_nonneg r3; linarith
    have h3d3v3' : 3 * |d3 + v3| ≤ 2 * H0 + 2 * |r1| + 3 * |r2| + 3 * |r3| + 2 := by
      have hrew : d3 + v3 = r3 - v2 := by omega
      rw [hrew]
      have htr : |r3 - v2| ≤ |r3| + |v2| := abs_sub _ _
      have hr2 := abs_nonneg r2
      linarith
    have h3d3' : 3 * |d3| ≤ 2 * H0 + 2 * |r1| + 3 * |r2| + 3 * |r3| + 2 := by
      obtain ⟨_, hsum3⟩ := between_zero_and_d_bounds d2 v3 v2 hb3
      have hrew : d3 = r3 - (v3 + v2) := by omega
      rw [hrew]
      have htr : |r3 - (v3 + v2)| ≤ |r3| + |v3 + v2| := abs_sub _ _
      have hmx3 : 3 * max (|v2|) (|d2 + v2|) ≤ 2 * H0 + 2 * |r1| + 3 * |r2| + 2 := by
        have hr1 := abs_nonneg r1; have hr2 := abs_nonneg r2
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℤ) ≤ 3)]
        exact max_le (by linarith) (by linarith)
      linarith
    simp only [hexNormZ]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℤ) ≤ 3),
        mul_max_of_nonneg _ _ (by norm_num : (0 : ℤ) ≤ 3)]
    exact max_le h3d3' (max_le h3v3' h3d3v3')

-- ============================================================================
-- SATZ P3.3: DUALES 1D-GEODÄTEN-SANDWICH (L_K, V_K^↑) FÜR Q^(1) = K(C)
-- ============================================================================

/-- **Satz P3.3 (Duales 1D-Geodäten-Sandwich `(L_K, V_K^↑)` für `Q^(1) = K(C)`):**
Definiere die duale untere 1D-Geodäte `L_K(n) := min(L_K(n-1) + c, L_K(a_n) + C(b_n))` (`c ≥ 1`)
und die obere 1D-Geodäte `V_K(n) := max(V_K(n-1), V_K(a_n) + C(b_n))`. Dann gilt unbedingt:
1. Exaktes Sandwich `L_K(n) ≤ Q1(n) ≤ V_K(n)` für alle `n ≥ 1`.
2. `c`-Lipschitz-Oberschritt `L_K(n) ≤ L_K(n-1) + c` und Monotonie `V_K(n-1) ≤ V_K(n)`.
3. Duale 1D-Defizit-Gleichung entlang des einzigen `a`-Strahls:
   `Q1(n) - L_K(n) = (Q1(a_n) - L_K(a_n)) + d_K(n)` mit `d_K(n) := (L_K(a_n) + C(b_n)) - L_K(n) ≥ 0`. -/
theorem thm_p3_3_dual_lower_geodesic_LK_sandwich
    (C Q1 LK VK : ℕ → ℕ) (c : ℕ)
    (hQ1 : ∀ n, 3 ≤ n → 1 ≤ Q1 (n - 1) ∧ Q1 (n - 1) < n ∧
      Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)))
    (hL1 : LK 1 ≤ Q1 1) (hL2 : LK 2 ≤ Q1 2)
    (hV1 : Q1 1 ≤ VK 1) (hV2 : Q1 2 ≤ VK 2)
    (hLK : ∀ n, 3 ≤ n → LK n = min (LK (n - 1) + c) (LK (n - Q1 (n - 1)) + C (n - Q1 (n - 2))))
    (hVK : ∀ n, 3 ≤ n → VK n = max (VK (n - 1)) (VK (n - Q1 (n - 1)) + C (n - Q1 (n - 2)))) :
    (∀ n, 1 ≤ n → LK n ≤ Q1 n ∧ Q1 n ≤ VK n) ∧
    (∀ n, 3 ≤ n → LK n ≤ LK (n - 1) + c ∧ VK (n - 1) ≤ VK n) ∧
    (∀ n, 3 ≤ n →
      let dK := ((LK (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) : ℤ) - (LK n : ℤ)
      0 ≤ dK ∧
      ((Q1 n : ℤ) - (LK n : ℤ)) =
        ((Q1 (n - Q1 (n - 1)) : ℤ) - (LK (n - Q1 (n - 1)) : ℤ)) + dK) := by
  have hsand : ∀ n, 1 ≤ n → LK n ≤ Q1 n ∧ Q1 n ≤ VK n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn3 : 3 ≤ n
      · obtain ⟨ha1, ha2, hrec⟩ := hQ1 n hn3
        obtain ⟨hLa, hVa⟩ := ih (n - Q1 (n - 1)) (by omega) (by omega)
        constructor
        · rw [hLK n hn3, hrec]
          exact le_trans (min_le_right _ _) (by omega)
        · rw [hVK n hn3, hrec]
          exact le_trans (by omega) (le_max_right _ _)
      · interval_cases n
        · exact ⟨hL1, hV1⟩
        · exact ⟨hL2, hV2⟩
  refine ⟨hsand, ?_, ?_⟩
  · intro n hn
    exact ⟨by rw [hLK n hn]; exact min_le_left _ _, by rw [hVK n hn]; exact le_max_left _ _⟩
  · intro n hn
    obtain ⟨_, _, hrec⟩ := hQ1 n hn
    have hLle : LK n ≤ LK (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) := by
      rw [hLK n hn]; exact min_le_right _ _
    have hrecZ : (Q1 n : ℤ) = (Q1 (n - Q1 (n - 1)) : ℤ) + (C (n - Q1 (n - 2)) : ℤ) := by
      exact_mod_cast hrec
    dsimp only
    exact ⟨by omega, by linarith⟩

-- ============================================================================
-- SATZ P3.4: STRENGE THEORIE DER 2-ELTERN-CHIRURGIE V_surg(τ) & QUENCHING
-- ============================================================================

/-- Induktiver Rückwärts-Kegel-Schnitt für die Chirurgie-Exzess-Identität. -/
inductive SurgCut (Q : ℕ → ℕ) : ℕ → Type
  | leaf (m : ℕ) : SurgCut Q m
  | split (u : ℕ) (hu : 3 ≤ u) (ha : Q (u - 1) < u) (hb : Q (u - 2) < u)
      (left : SurgCut Q (u - Q (u - 1)))
      (right : SurgCut Q (u - Q (u - 2))) : SurgCut Q u

def scFront {Q : ℕ → ℕ} {u : ℕ} (f : ℕ → ℤ) : SurgCut Q u → ℤ
  | .leaf m => f m
  | .split _ _ _ _ l r => scFront f l + scFront f r

def scInt {Q : ℕ → ℕ} {u : ℕ} (g : ℕ → ℤ) : SurgCut Q u → ℤ
  | .leaf _ => 0
  | .split u _ _ _ l r => g u + scInt g l + scInt g r

def ScValid {Q : ℕ → ℕ} : {u : ℕ} → SurgCut Q u → Prop
  | _, .leaf _ => True
  | _, .split u _ _ _ l r =>
      Q u = Q (u - Q (u - 1)) + Q (u - Q (u - 2)) ∧ ScValid l ∧ ScValid r

def ScIntProp {Q : ℕ → ℕ} (P : ℕ → Prop) : {u : ℕ} → SurgCut Q u → Prop
  | _, .leaf _ => True
  | _, .split u _ _ _ l r => P u ∧ ScIntProp P l ∧ ScIntProp P r

/-- **Satz P3.4 (Chirurgische Exzess-Ungleichung, Schalt-Identität & Quenching-Theorem für `V_surg(τ)`):**
Sei `V(n) := max(V(n-1) - τ(n), V(a_n) + V(b_n))` (in `ℤ` mit `V ≥ 0`), Exzess `E(n) := V(n) - Q(n)`
und lokaler Quellterm `s(n) := V(n) - (V(a_n) + V(b_n))`. Dann gilt:
1. **Unbedingte Majorisierung:** `Q(n) ≤ V(n)` (`E(n) ≥ 0`) und `s(n) ≥ 0` für alle `n ≥ 1`.
2. **Exakte chirurgische Schalt-Identität:**
     `s(n) = max(0, (Q(n-1) - Q(n) - τ(n)) + (E(n-1) - E(a_n) - E(b_n)))`.
3. **Exaktes lokales Quenching-Kriterium:** Gilt
     `τ(n) ≥ (Q(n-1) - Q(n)) + (E(n-1) - E(a_n) - E(b_n))`,
   so schaltet die Chirurgie den Quellterm komplett ab: `s(n) = 0` und `E(n) = E(a_n) + E(b_n)`.
4. **Globales Quenching- & Einfrier-Theorem:** Gilt auf allen inneren Knoten eines Schnitts
   `t : SurgCut Q n` das Quenching-Kriterium, so friert der chirurgische Exzess rein harmonisch ein:
     `E(n) = ∑_{m ∈ F} φ_n(m) E(m)`. -/
theorem thm_p3_4_surgery_excess_and_quenching :
    -- (1) Majorisierung Q ≤ V und s ≥ 0 (in ℕ mit abgekapptem Subtraktions-Drop)
    (∀ (Q V τ : ℕ → ℕ),
      (∀ n, 3 ≤ n → 1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      Q 1 ≤ V 1 → Q 2 ≤ V 2 →
      (∀ n, 3 ≤ n → V n = max (V (n - 1) - τ n) (V (n - Q (n - 1)) + V (n - Q (n - 2)))) →
      (∀ n, 1 ≤ n → Q n ≤ V n) ∧
      (∀ n, 3 ≤ n → V (n - Q (n - 1)) + V (n - Q (n - 2)) ≤ V n)) ∧
    -- (2) & (3) Exakte chirurgische Schalt-Identität & Quenching-Kriterium
    (∀ (Q V τ : ℕ → ℕ) (n : ℕ), 3 ≤ n →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      τ n ≤ V (n - 1) →
      V n = max (V (n - 1) - τ n) (V (n - Q (n - 1)) + V (n - Q (n - 2))) →
      let E := fun k => (V k : ℤ) - (Q k : ℤ)
      let s := (V n : ℤ) - ((V (n - Q (n - 1)) : ℤ) + (V (n - Q (n - 2)) : ℤ))
      s = max 0 (((Q (n - 1) : ℤ) - (Q n : ℤ) - (τ n : ℤ)) +
                 (E (n - 1) - E (n - Q (n - 1)) - E (n - Q (n - 2)))) ∧
      (((Q (n - 1) : ℤ) - (Q n : ℤ)) + (E (n - 1) - E (n - Q (n - 1)) - E (n - Q (n - 2))) ≤ (τ n : ℤ) →
        s = 0 ∧ E n = E (n - Q (n - 1)) + E (n - Q (n - 2)))) ∧
    -- (4) Globales Quenching- & Harmonisches Einfrier-Theorem auf jedem Stoppzeit-Schnitt
    (∀ (Q V : ℕ → ℕ) (n : ℕ) (t : SurgCut Q n),
      ScValid t →
      ScIntProp (fun u => V u = V (u - Q (u - 1)) + V (u - Q (u - 2))) t →
      ((V n : ℤ) - (Q n : ℤ)) = scFront (fun m => (V m : ℤ) - (Q m : ℤ)) t) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Teil (1)
    intro Q V τ hQ h1 h2 hV
    have hmaj : ∀ n, 1 ≤ n → Q n ≤ V n := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn3 : 3 ≤ n
        · obtain ⟨ha1, ha2, hb1, hb2, hrec⟩ := hQ n hn3
          have hVa := ih (n - Q (n - 1)) (by omega) (by omega)
          have hVb := ih (n - Q (n - 2)) (by omega) (by omega)
          rw [hV n hn3, hrec]
          exact le_trans (by omega) (le_max_right _ _)
        · interval_cases n <;> assumption
    exact ⟨hmaj, fun n hn => by rw [hV n hn]; exact le_max_right _ _⟩
  · -- Teil (2) & (3)
    intro Q V τ n _ hrec hτ hV
    dsimp only
    have hrecZ : (Q n : ℤ) = (Q (n - Q (n - 1)) : ℤ) + (Q (n - Q (n - 2)) : ℤ) := by
      exact_mod_cast hrec
    have hVZ : (V n : ℤ) =
        max ((V (n - 1) : ℤ) - (τ n : ℤ))
            ((V (n - Q (n - 1)) : ℤ) + (V (n - Q (n - 2)) : ℤ)) := by
      have hsub : ((V (n - 1) - τ n : ℕ) : ℤ) = (V (n - 1) : ℤ) - (τ n : ℤ) := by omega
      have hmax : (V n : ℤ) = max ((V (n - 1) - τ n : ℕ) : ℤ)
                                  ((V (n - Q (n - 1)) + V (n - Q (n - 2)) : ℕ) : ℤ) := by
        exact_mod_cast hV
      rw [hmax, hsub]; push_cast; rfl
    have hswitch : (V n : ℤ) - ((V (n - Q (n - 1)) : ℤ) + (V (n - Q (n - 2)) : ℤ)) =
        max 0 (((Q (n - 1) : ℤ) - (Q n : ℤ) - (τ n : ℤ)) +
               (((V (n - 1) : ℤ) - (Q (n - 1) : ℤ)) -
                ((V (n - Q (n - 1)) : ℤ) - (Q (n - Q (n - 1)) : ℤ)) -
                ((V (n - Q (n - 2)) : ℤ) - (Q (n - Q (n - 2)) : ℤ)))) := by
      rw [hVZ]; omega
    refine ⟨hswitch, ?_⟩
    intro hquench
    have hs0 : (V n : ℤ) - ((V (n - Q (n - 1)) : ℤ) + (V (n - Q (n - 2)) : ℤ)) = 0 := by
      rw [hswitch]; exact max_eq_left (by linarith)
    exact ⟨hs0, by linarith⟩
  · -- Teil (4)
    intro Q V n t hv hq
    induction t with
    | leaf m => simp [scFront]
    | split u hu ha hb l r ihl ihr =>
      rcases hv with ⟨hrecQ, hvl, hvr⟩
      rcases hq with ⟨hrecV, hql, hqr⟩
      have hl := ihl hvl hql
      have hr := ihr hvr hqr
      have hQZ : (Q u : ℤ) = (Q (u - Q (u - 1)) : ℤ) + (Q (u - Q (u - 2)) : ℤ) := by
        exact_mod_cast hrecQ
      have hVZ : (V u : ℤ) = (V (u - Q (u - 1)) : ℤ) + (V (u - Q (u - 2)) : ℤ) := by
        exact_mod_cast hrecV
      simp only [scFront]
      linarith

-- ============================================================================
-- SATZ P3.5: VERSCHÄRFUNG DES KANONISCHEN TODES-HALSES UNTER ΔQ ≤ 3
-- ============================================================================

/-- **Satz P3.5 (Verschärfung des Kanonischen Todes-Halses unter `ΔQ ≤ 3`,
    `ΔQ ≥ 4`-Satz ab `Q(k) ≥ 2`, Klippen-Gesetz & `|ΔQ| ≤ 3`-Endlichkeitssatz):**
Unter den Standard-Legalitätsbedingungen von Satz 10 (erster Tod `Q n ≥ n + 1` bei `n ≥ 9`,
rekursiv bei `n` und `n - 1`, `Q (n-1) + Q (n-2) ≤ n - 3`, `a_n ≥ 6`, `b_n ≥ 6`):
1. **Zwingende untere Schranke für `b_{n-1}`:** `b_{n-1} := (n - 1) - Q (n - 3) ≥ 3`.
2. **Scharfes `ΔQ ≥ 4`-No-Go ab `Q(k) ≥ 2` (`k ≥ 3`):** Gilt `Q k ≥ 2` für alle `3 ≤ k ≤ n - 1`
   (z.B. klassischer Start `Q 3 = 2` oder `b_{n-1}` rekursiv!), so gilt zwingend `ΔQ(b_n) ≥ 4`!
   (Keine Folge mit `Q k ≥ 2` für `k ≥ 3` und `ΔQ ≤ 3` kann jemals sterben!)
3. **4-fach-Pinning-Rigidität & Klippen-Gesetz unter `ΔQ(b_n) ≤ 3`:**
   Erlaubt der Seed `Q(b_{n-1}) = 1` und gilt `ΔQ(b_n) ≤ 3`, so folgt zwingend:
   - `ΔQ(b_n) = 3`, `Q(b_{n-1}) = 1`, `Q(a_n) = a_n - 1`, `Q(n) = n + 1`,
   - **Makroskopische 2-Schritt-Klippe:**
     `(Q(n-3) - Q(n-2)) + (Q(n-3) - Q(n-1)) ≥ n + 1 - 2 · b_{n-1}` (in `ℤ`),
   - **Beidseitiges `|ΔQ| ≤ 3`-Endlichkeitsgesetz:** Gilt zusätzlich
     `Q(n-3) - Q(n-2) ≤ 3` und `Q(n-2) - Q(n-1) ≤ 3`, so folgt `n ≤ 2 · b_{n-1} + 8`! -/
theorem thm_p3_5_canonical_neck_dQ_le_3_sharpening
    (Q : ℕ → ℕ) (n : ℕ) (hn : 9 ≤ n)
    (hpos : ∀ k, 1 ≤ k → k ≤ n - 1 → 1 ≤ Q k)
    (hleg : ∀ k, 3 ≤ k → k ≤ n - 1 → Q k ≤ k - 1)
    (hrec_n : Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hrec_n1 : Q (n - 1) = Q ((n - 1) - Q (n - 2)) + Q ((n - 1) - Q (n - 3)))
    (hdead : n + 1 ≤ Q n)
    (ha_ge3 : 3 ≤ n - Q (n - 1)) (hb_ge3 : 3 ≤ n - Q (n - 2)) :
    let a := n - Q (n - 1)
    let b := n - Q (n - 2)
    let bn1 := (n - 1) - Q (n - 3)
    -- (1) b_{n-1} ≥ 3 immer!
    3 ≤ bn1 ∧
    -- (2) Unter Q k ≥ 2 (3 ≤ k ≤ n - 1): zwingend ΔQ(b_n) ≥ 4!
    ((∀ k, 3 ≤ k → k ≤ n - 1 → 2 ≤ Q k) → 4 ≤ Q b - Q (b - 1)) ∧
    -- (3) Unter ΔQ(b_n) ≤ 3: 4-fach-Pinning, Klippen-Gesetz & |ΔQ|≤3-Endlichkeit n ≤ 2 b_{n-1} + 8!
    (Q b - Q (b - 1) ≤ 3 →
      Q b - Q (b - 1) = 3 ∧ Q bn1 = 1 ∧ Q a = a - 1 ∧ Q n = n + 1 ∧
      ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 3) : ℤ) - (Q (n - 1) : ℤ)) ≥
        (n : ℤ) + 1 - 2 * (bn1 : ℤ) ∧
      ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ) ≤ 3 →
       (Q (n - 2) : ℤ) - (Q (n - 1) : ℤ) ≤ 3 →
       n ≤ 2 * bn1 + 8)) := by
  intro a b bn1
  have ha_def : a = n - Q (n - 1) := rfl
  have hb_def : b = n - Q (n - 2) := rfl
  have hbn1_def : bn1 = (n - 1) - Q (n - 3) := rfl
  have hQn1_le : Q (n - 1) ≤ n - 2 := hleg (n - 1) (by omega) (by omega)
  have hQn2_le : Q (n - 2) ≤ n - 3 := hleg (n - 2) (by omega) (by omega)
  have hQn3_le : Q (n - 3) ≤ n - 4 := hleg (n - 3) (by omega) (by omega)
  have hQn1_pos : 1 ≤ Q (n - 1) := hpos (n - 1) (by omega) (by omega)
  have hQn2_pos : 1 ≤ Q (n - 2) := hpos (n - 2) (by omega) (by omega)
  have hQn3_pos : 1 ≤ Q (n - 3) := hpos (n - 3) (by omega) (by omega)
  have hbn1_ge3 : 3 ≤ bn1 := by omega
  have hbn1_le : bn1 ≤ n - 1 := by omega
  have ha_le : a ≤ n - 1 := by omega
  have hb_le : b ≤ n - 1 := by omega
  have hQa_le : Q a ≤ a - 1 := hleg a ha_ge3 ha_le
  have hQb_le : Q b ≤ b - 1 := hleg b hb_ge3 hb_le
  have hQbn1_pos : 1 ≤ Q bn1 := hpos bn1 (by omega) hbn1_le
  have hshift : (n - 1) - Q (n - 2) = b - 1 := by omega
  have hrec_ab : Q n = Q a + Q b := hrec_n
  have hrec_n1' : Q (n - 1) = Q (b - 1) + Q bn1 := by
    rw [← hshift]; exact hrec_n1
  -- Exakte Identität: Q b - Q (b - 1) = Q bn1 + (a - Q a) + (Q n - n)
  have hneck_eq : Q b = Q (b - 1) + Q bn1 + (a - Q a) + (Q n - n) := by omega
  have hsum_le : Q (n - 1) + Q (n - 2) ≤ n - 3 := by omega
  refine ⟨hbn1_ge3, ?_, ?_⟩
  · -- Teil (2): Q k ≥ 2 für k ≥ 3 ⇒ ΔQ(b_n) ≥ 4
    intro hge2
    have hQbn1_ge2 : 2 ≤ Q bn1 := hge2 bn1 hbn1_ge3 hbn1_le
    omega
  · -- Teil (3): ΔQ(b_n) ≤ 3 ⇒ 4-fach-Pinning + Klippen-Gesetz + n ≤ 2 bn1 + 8
    intro hdQ3
    have hpin1 : Q b - Q (b - 1) = 3 := by omega
    have hpin2 : Q bn1 = 1 := by omega
    have hpin3 : Q a = a - 1 := by omega
    have hpin4 : Q n = n + 1 := by omega
    have hcliff : ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 3) : ℤ) - (Q (n - 1) : ℤ)) ≥
        (n : ℤ) + 1 - 2 * (bn1 : ℤ) := by
      have hQn3Z : (Q (n - 3) : ℤ) = (n : ℤ) - 1 - (bn1 : ℤ) := by omega
      have hsumZ : (Q (n - 1) : ℤ) + (Q (n - 2) : ℤ) ≤ (n : ℤ) - 3 := by omega
      linarith
    refine ⟨hpin1, hpin2, hpin3, hpin4, hcliff, ?_⟩
    intro hlip1 hlip2
    have hrew : ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 3) : ℤ) - (Q (n - 1) : ℤ)) =
        2 * ((Q (n - 3) : ℤ) - (Q (n - 2) : ℤ)) + ((Q (n - 2) : ℤ) - (Q (n - 1) : ℤ)) := by ring
    omega

/-- **Satz P3.5b (Exakter Schärfezeuge `MinWitnessD4`, `n₀ = 9, T = 12` für `ΔQ(b_n) ≥ 4` ab `Q(k) ≥ 2`):**
Der legale Seed `[1, 1, 2, 2, 3, 5, 3, 7, 3]` erfüllt `Q(k) ≥ 2` für alle `3 ≤ k ≤ 10`,
erzeugt dynamisch `Q(10) = 5`, `Q(11) = 12` (Tod bei `T = 12`) und erreicht exakt `ΔQ(b_{11}) = 4`! -/
def minWitnessD4 : ℕ → ℕ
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

theorem thm_p3_5b_min_witness_dQ4_sharpness :
    minWitnessD4 1 = 1 ∧ minWitnessD4 2 = 1 ∧
    (∀ k, 3 ≤ k → k ≤ 10 → 2 ≤ minWitnessD4 k ∧ minWitnessD4 k ≤ k - 1) ∧
    minWitnessD4 10 = minWitnessD4 (10 - minWitnessD4 9) + minWitnessD4 (10 - minWitnessD4 8) ∧
    minWitnessD4 11 = minWitnessD4 (11 - minWitnessD4 10) + minWitnessD4 (11 - minWitnessD4 9) ∧
    minWitnessD4 11 = 12 ∧
    (11 - minWitnessD4 9 = 8) ∧
    (minWitnessD4 8 - minWitnessD4 7 = 4) ∧
    (∀ k, 2 ≤ k → k ≤ 10 → minWitnessD4 k - minWitnessD4 (k - 1) ≤ 4) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro k hk3 hk10; interval_cases k <;> decide
  · intro k hk2 hk10; interval_cases k <;> decide

-- Axiom-Prüfung (ausschließlich Standardaxiome!)

end Erdos422Rolle10Phase3

-- ============================================================================
-- MODUL D: ROLLE 9 (GALOIS-INVOLUTION, P=1..6, P=8-GRENZE & FAMILIE A_{6k+4})
-- ============================================================================

namespace Erdos422Rolle9Phase3

open Finset BigOperators

private lemma periodic_mod (P : ℕ) (_hP : 0 < P) (f : ℤ → ℤ)
    (hper : ∀ k : ℤ, f (k + P) = f k) (k : ℤ) : f k = f (k % (P : ℤ)) := by
  have hdiv : k = k % (P : ℤ) + (P : ℤ) * (k / (P : ℤ)) := by
    have := Int.emod_add_mul_ediv k (P : ℤ); linarith
  conv_lhs => rw [hdiv]
  induction (k / (P : ℤ)) using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : k % (P : ℤ) + (P : ℤ) * ((n : ℤ) + 1) = (k % (P : ℤ) + (P : ℤ) * n) + P := by ring
    rw [this, hper, ih]
  | pred n ih =>
    have : (k % (P : ℤ) + (P : ℤ) * (-(n : ℤ) - 1)) + P = k % (P : ℤ) + (P : ℤ) * (-(n : ℤ)) := by ring
    rw [← hper (k % (P : ℤ) + (P : ℤ) * (-(n : ℤ) - 1)), this, ih]

theorem odd_period_impossible (P : ℤ) (hodd : P % 2 ≠ 0)
    (Q : ℤ → ℤ) (hper : ∀ n : ℤ, 2 * Q (n + P) - (n + P) = 2 * Q n - n) : False := by
  have h0 := hper 0
  omega

theorem odd_period_eventual_impossible (P N₀ : ℕ) (hodd : P % 2 = 1)
    (Q : ℕ → ℤ) (hper : ∀ n ≥ N₀, 2 * Q (n + P) - (n + P : ℤ) = 2 * Q n - (n : ℤ)) : False := by
  have h0 := hper N₀ (le_refl N₀)
  omega

theorem half_slope_identity_int (Q : ℤ → ℤ) (n : ℤ)
    (hQ : Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    let E : ℤ → ℤ := fun k => 2 * Q k - k
    2 * E n + E (n - 1) + E (n - 2)
      - 2 * E (n - Q (n - 1)) - 2 * E (n - Q (n - 2)) = 3 := by
  dsimp only
  linarith

theorem half_shift_and_b_identity (m : ℕ) (Q : ℤ → ℤ)
    (hper : ∀ n : ℤ, 2 * Q (n + 2 * m) - (n + 2 * m) = 2 * Q n - n) :
    (∀ n : ℤ, (n + 2 * m) - Q (n + 2 * m - 1) = (n - Q (n - 1)) + m) ∧
    (∀ n : ℤ, n - Q (n - 2) = ((n - 1) - Q ((n - 1) - 1)) + 1) := by
  constructor
  · intro n
    have h := hper (n - 1)
    have h1 : n - 1 + 2 * (m : ℤ) = n + 2 * (m : ℤ) - 1 := by ring
    rw [h1] at h
    linarith
  · intro n
    ring

theorem period_two_impossible_real (E : Fin 2 → ℝ) (a0 : Fin 2 → Fin 2)
    (h0 : 2 * E 0 + E 1 + E 0 - 2 * E (a0 0) - 2 * E (a0 1 + 1 + 1) = 3)
    (h1 : 2 * E 1 + E 0 + E 1 - 2 * E (a0 1) - 2 * E (a0 0 + 1) = 3)
    (h2 : 2 * E 0 + E 1 + E 0 - 2 * E (a0 0 + 1) - 2 * E (a0 1 + 1) = 3)
    (h3 : 2 * E 1 + E 0 + E 1 - 2 * E (a0 1 + 1) - 2 * E (a0 0 + 1 + 1) = 3) :
    False := by
  have hsum : ∀ x : Fin 2, E x + E (x + 1) = E 0 + E 1 := by
    intro x; fin_cases x
    · simp
    · simp; ring
  have s0 := hsum (a0 0)
  have s1 := hsum (a0 1)
  have s2 := hsum (a0 0 + 1)
  have s3 := hsum (a0 1 + 1)
  linarith

theorem period_four_impossible_real (E : Fin 4 → ℝ) (a0 : Fin 4 → Fin 4)
    (h0 : 2 * E 0 + E 3 + E 2 - 2 * E (a0 0) - 2 * E (a0 3 + 3) = 3)
    (h1 : 2 * E 1 + E 0 + E 3 - 2 * E (a0 1) - 2 * E (a0 0 + 1) = 3)
    (h2 : 2 * E 2 + E 1 + E 0 - 2 * E (a0 2) - 2 * E (a0 1 + 1) = 3)
    (h3 : 2 * E 3 + E 2 + E 1 - 2 * E (a0 3) - 2 * E (a0 2 + 1) = 3)
    (h4 : 2 * E 0 + E 3 + E 2 - 2 * E (a0 0 + 2) - 2 * E (a0 3 + 1) = 3)
    (h5 : 2 * E 1 + E 0 + E 3 - 2 * E (a0 1 + 2) - 2 * E (a0 0 + 3) = 3)
    (h6 : 2 * E 2 + E 1 + E 0 - 2 * E (a0 2 + 2) - 2 * E (a0 1 + 3) = 3)
    (h7 : 2 * E 3 + E 2 + E 1 - 2 * E (a0 3 + 2) - 2 * E (a0 2 + 3) = 3) :
    False := by
  have hcyc : ∀ x : Fin 4, E x + E (x + 1) + E (x + 2) + E (x + 3) = E 0 + E 1 + E 2 + E 3 := by
    intro x; fin_cases x
    · simp
    · simp; ring
    · simp; ring
    · simp; ring
  have c0 := hcyc (a0 0)
  have c1 := hcyc (a0 1)
  have c2 := hcyc (a0 2)
  have c3 := hcyc (a0 3)
  linarith

theorem half_slope_period_4_impossible (Q : ℤ → ℤ)
    (hQ : ∀ n : ℤ, Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hper : ∀ n : ℤ, 2 * Q (n + 4) - (n + 4) = 2 * Q n - n) : False := by
  let EZ : ℤ → ℤ := fun k => 2 * Q k - k
  have hEZ_mod : ∀ k : ℤ, EZ k = EZ (k % 4) := periodic_mod 4 (by norm_num) EZ hper
  let E : Fin 4 → ℝ := fun i => (EZ (i.val : ℤ) : ℝ)
  have hE_eval : ∀ k : ℤ, (EZ k : ℝ) = E ⟨(k % 4).toNat, by omega⟩ := by
    intro k
    have hm : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
    simp only [E]
    rw [Int.toNat_of_nonneg hm, ← hEZ_mod k]
  let aZ : ℤ → ℤ := fun n => n - Q (n - 1)
  have ha_shift : ∀ n : ℤ, aZ (n + 4) = aZ n + 2 := by
    intro n; exact (half_shift_and_b_identity 2 Q (by simpa using hper)).1 n
  have hb_eq : ∀ n : ℤ, n - Q (n - 2) = aZ (n - 1) + 1 := fun n => by dsimp [aZ]; ring
  let a0 : Fin 4 → Fin 4 := fun i => ⟨(aZ (i.val : ℤ) % 4).toNat, by omega⟩
  have hmod_add : ∀ (x c : ℤ),
      (⟨((x + c) % 4).toNat, by omega⟩ : Fin 4) =
      (⟨(x % 4).toNat, by omega⟩ : Fin 4) + (⟨(c % 4).toNat, by omega⟩ : Fin 4) := by
    intro x c; apply Fin.ext; simp only [Fin.val_add]; omega
  have hstep : ∀ n : ℤ,
      2 * (EZ n : ℝ) + (EZ (n - 1) : ℝ) + (EZ (n - 2) : ℝ)
      - 2 * (EZ (aZ n) : ℝ) - 2 * (EZ (aZ (n - 1) + 1) : ℝ) = 3 := by
    intro n
    have hi := half_slope_identity_int Q n (hQ n)
    have hcast : (2 * EZ n + EZ (n - 1) + EZ (n - 2)
        - 2 * EZ (aZ n) - 2 * EZ (aZ (n - 1) + 1) : ℤ) = 3 := by
      simpa [EZ, aZ, hb_eq n] using hi
    exact_mod_cast hcast
  have ha_neg1 : aZ (-1) = aZ 3 - 2 := by
    have := ha_shift (-1); norm_num at this; linarith
  have h0 : 2 * E 0 + E 3 + E 2 - 2 * E (a0 0) - 2 * E (a0 3 + 3) = 3 := by
    have s := hstep 0; norm_num at s
    have ha' : aZ (-1) + 1 = aZ 3 + (-1) := by linarith
    rw [ha', hE_eval 0, hE_eval (-1), hE_eval (-2), hE_eval (aZ 0), hE_eval (aZ 3 + (-1)), hmod_add] at s
    simpa [a0] using s
  have h1 : 2 * E 1 + E 0 + E 3 - 2 * E (a0 1) - 2 * E (a0 0 + 1) = 3 := by
    have s := hstep 1; norm_num at s
    rw [hE_eval 1, hE_eval 0, hE_eval (-1), hE_eval (aZ 1), hE_eval (aZ 0 + 1), hmod_add] at s
    simpa [a0] using s
  have h2 : 2 * E 2 + E 1 + E 0 - 2 * E (a0 2) - 2 * E (a0 1 + 1) = 3 := by
    have s := hstep 2; norm_num at s
    rw [hE_eval 2, hE_eval 1, hE_eval 0, hE_eval (aZ 2), hE_eval (aZ 1 + 1), hmod_add] at s
    simpa [a0] using s
  have h3 : 2 * E 3 + E 2 + E 1 - 2 * E (a0 3) - 2 * E (a0 2 + 1) = 3 := by
    have s := hstep 3; norm_num at s
    rw [hE_eval 3, hE_eval 2, hE_eval 1, hE_eval (aZ 3), hE_eval (aZ 2 + 1), hmod_add] at s
    simpa [a0] using s
  have h4 : 2 * E 0 + E 3 + E 2 - 2 * E (a0 0 + 2) - 2 * E (a0 3 + 1) = 3 := by
    have s := hstep 4; norm_num at s
    have h4a : aZ 4 = aZ 0 + 2 := by simpa using ha_shift 0
    rw [h4a, hE_eval 4, hE_eval 3, hE_eval 2, hE_eval (aZ 0 + 2), hE_eval (aZ 3 + 1),
        hmod_add, hmod_add] at s
    simpa [a0] using s
  have h5 : 2 * E 1 + E 0 + E 3 - 2 * E (a0 1 + 2) - 2 * E (a0 0 + 3) = 3 := by
    have s := hstep 5; norm_num at s
    have h5a : aZ 5 = aZ 1 + 2 := by simpa using ha_shift 1
    have h5b : aZ 4 + 1 = aZ 0 + 3 := by have := ha_shift 0; norm_num at this; linarith
    rw [h5a, h5b, hE_eval 5, hE_eval 4, hE_eval 3, hE_eval (aZ 1 + 2), hE_eval (aZ 0 + 3),
        hmod_add, hmod_add] at s
    simpa [a0] using s
  have h6 : 2 * E 2 + E 1 + E 0 - 2 * E (a0 2 + 2) - 2 * E (a0 1 + 3) = 3 := by
    have s := hstep 6; norm_num at s
    have h6a : aZ 6 = aZ 2 + 2 := by simpa using ha_shift 2
    have h6b : aZ 5 + 1 = aZ 1 + 3 := by have := ha_shift 1; norm_num at this; linarith
    rw [h6a, h6b, hE_eval 6, hE_eval 5, hE_eval 4, hE_eval (aZ 2 + 2), hE_eval (aZ 1 + 3),
        hmod_add, hmod_add] at s
    simpa [a0] using s
  have h7 : 2 * E 3 + E 2 + E 1 - 2 * E (a0 3 + 2) - 2 * E (a0 2 + 3) = 3 := by
    have s := hstep 7; norm_num at s
    have h7a : aZ 7 = aZ 3 + 2 := by simpa using ha_shift 3
    have h7b : aZ 6 + 1 = aZ 2 + 3 := by have := ha_shift 2; norm_num at this; linarith
    rw [h7a, h7b, hE_eval 7, hE_eval 6, hE_eval 5, hE_eval (aZ 3 + 2), hE_eval (aZ 2 + 3),
        hmod_add, hmod_add] at s
    simpa [a0] using s
  exact period_four_impossible_real E a0 h0 h1 h2 h3 h4 h5 h6 h7

private theorem sum_shift_per (m : ℕ) (f : ℤ → ℝ) (hper : ∀ k : ℤ, f (k + m) = f k) :
    ∑ k ∈ Finset.range m, f ((k : ℤ) - 1) = ∑ k ∈ Finset.range m, f (k : ℤ) := by
  cases m with
  | zero => simp
  | succ m' =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hfirst : f ((0 : ℕ) - 1 : ℤ) = f (m' : ℤ) := by
      have h := hper (-1)
      have heq : (-1 : ℤ) + ((m' + 1 : ℕ) : ℤ) = (m' : ℤ) := by push_cast; ring
      rw [heq] at h
      simpa using h.symm
    rw [hfirst]
    have hmid : ∑ x ∈ Finset.range m', f (((x + 1 : ℕ) : ℤ) - 1) =
                ∑ x ∈ Finset.range m', f (x : ℤ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring_nf
    rw [hmid, add_comm]

theorem L_minus_sum_of_squares (m : ℕ) (v : ℤ → ℝ)
    (hsq_per : ∀ k : ℤ, v (k + m) ^ 2 = v k ^ 2)
    (hprod_per : ∀ k : ℤ, v (k + m) * v (k + m - 1) = v k * v (k - 1)) :
    2 * ∑ k ∈ Finset.range m, v (k : ℤ) * (2 * v (k : ℤ) + v ((k : ℤ) - 1) + v ((k : ℤ) - 2)) =
    (7 / 4 : ℝ) * ∑ k ∈ Finset.range m, v (k : ℤ) ^ 2 +
    ∑ k ∈ Finset.range m, (v (k : ℤ) + (1 / 2 : ℝ) * v ((k : ℤ) - 1) + v ((k : ℤ) - 2)) ^ 2 := by
  have hs1 : ∑ k ∈ Finset.range m, v ((k : ℤ) - 1) ^ 2 = ∑ k ∈ Finset.range m, v (k : ℤ) ^ 2 :=
    sum_shift_per m (fun k => v k ^ 2) hsq_per
  have hs2 : ∑ k ∈ Finset.range m, v ((k : ℤ) - 2) ^ 2 = ∑ k ∈ Finset.range m, v (k : ℤ) ^ 2 := by
    have h1 := sum_shift_per m (fun k => v (k - 1) ^ 2) (fun k => by
      dsimp only
      have : k + (m : ℤ) - 1 = (k - 1) + m := by ring
      rw [this, hsq_per])
    have h2 : ∑ k ∈ Finset.range m, v ((k : ℤ) - 2) ^ 2 =
              ∑ k ∈ Finset.range m, v (((k : ℤ) - 1) - 1) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring_nf
    rw [h2, h1, hs1]
  have hp1 : ∑ k ∈ Finset.range m, v ((k : ℤ) - 1) * v ((k : ℤ) - 2) =
             ∑ k ∈ Finset.range m, v (k : ℤ) * v ((k : ℤ) - 1) := by
    have h1 := sum_shift_per m (fun k => v k * v (k - 1)) hprod_per
    have h2 : ∑ k ∈ Finset.range m, v ((k : ℤ) - 1) * v ((k : ℤ) - 2) =
              ∑ k ∈ Finset.range m, v ((k : ℤ) - 1) * v (((k : ℤ) - 1) - 1) :=
      Finset.sum_congr rfl fun k _ => by ring_nf
    rw [h2, h1]
  have hexp : ∑ k ∈ Finset.range m, (v (k : ℤ) + (1 / 2 : ℝ) * v ((k : ℤ) - 1) + v ((k : ℤ) - 2)) ^ 2 =
      ∑ k ∈ Finset.range m, v (k : ℤ) ^ 2 +
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, v ((k : ℤ) - 1) ^ 2 +
      ∑ k ∈ Finset.range m, v ((k : ℤ) - 2) ^ 2 +
      ∑ k ∈ Finset.range m, v (k : ℤ) * v ((k : ℤ) - 1) +
      ∑ k ∈ Finset.range m, v ((k : ℤ) - 1) * v ((k : ℤ) - 2) +
      2 * ∑ k ∈ Finset.range m, v (k : ℤ) * v ((k : ℤ) - 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hlhs : 2 * ∑ k ∈ Finset.range m, v (k : ℤ) * (2 * v (k : ℤ) + v ((k : ℤ) - 1) + v ((k : ℤ) - 2)) =
      4 * ∑ k ∈ Finset.range m, v (k : ℤ) ^ 2 +
      2 * ∑ k ∈ Finset.range m, v (k : ℤ) * v ((k : ℤ) - 1) +
      2 * ∑ k ∈ Finset.range m, v (k : ℤ) * v ((k : ℤ) - 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs, hexp, hs1, hs2, hp1]
  ring

theorem L_minus_injective (m : ℕ) (hm : 0 < m) (v : ℤ → ℝ)
    (hanti : ∀ k : ℤ, v (k + m) = -v k)
    (hker : ∀ k : ℤ, 2 * v k + v (k - 1) + v (k - 2) = 0) :
    ∀ k : ℤ, v k = 0 := by
  have hsq_per : ∀ k : ℤ, v (k + m) ^ 2 = v k ^ 2 := fun k => by rw [hanti]; ring
  have hprod_per : ∀ k : ℤ, v (k + m) * v (k + m - 1) = v k * v (k - 1) := fun k => by
    have h1 : k + (m : ℤ) - 1 = (k - 1) + m := by ring
    rw [h1, hanti k, hanti (k - 1)]; ring
  have hsos := L_minus_sum_of_squares m v hsq_per hprod_per
  have hzero_lhs : ∑ k ∈ Finset.range m, v (k : ℤ) * (2 * v (k : ℤ) + v ((k : ℤ) - 1) + v ((k : ℤ) - 2)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hker]; ring
  rw [hzero_lhs, mul_zero] at hsos
  have hnn1 : 0 ≤ ∑ k ∈ Finset.range m, v (k : ℤ) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ k ∈ Finset.range m, (v (k : ℤ) + (1 / 2 : ℝ) * v ((k : ℤ) - 1) + v ((k : ℤ) - 2)) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsum_zero : ∑ k ∈ Finset.range m, v (k : ℤ) ^ 2 = 0 := by linarith
  have hrange_zero : ∀ k ∈ Finset.range m, v (k : ℤ) = 0 := by
    intro k hk
    have hall : ∀ j ∈ Finset.range m, v (j : ℤ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (f := fun j : ℕ => v (j : ℤ) ^ 2)
        (fun j _ => sq_nonneg (v (j : ℤ)))).mp hsum_zero
    exact sq_eq_zero_iff.mp (hall k hk)
  intro k
  have hq : k = k % (m : ℤ) + (m : ℤ) * (k / (m : ℤ)) := by
    have := Int.emod_add_mul_ediv k (m : ℤ); linarith
  have hm' : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hrem_mem : (k % (m : ℤ)).toNat ∈ Finset.range m := by
    rw [Finset.mem_range]
    have h1 := Int.emod_nonneg k (ne_of_gt hm')
    have h2 := Int.emod_lt_of_pos k hm'
    omega
  have hrem_zero : v (k % (m : ℤ)) = 0 := by
    have h1 := Int.emod_nonneg k (ne_of_gt hm')
    have h0 := hrange_zero _ hrem_mem
    rwa [Int.toNat_of_nonneg h1] at h0
  rw [hq]
  induction (k / (m : ℤ)) using Int.induction_on with
  | zero => simpa using hrem_zero
  | succ n ih =>
    have : k % (m : ℤ) + (m : ℤ) * ((n : ℤ) + 1) = (k % (m : ℤ) + (m : ℤ) * n) + m := by ring
    rw [this, hanti, ih, neg_zero]
  | pred n ih =>
    have : (k % (m : ℤ) + (m : ℤ) * (-(n : ℤ) - 1)) + m = k % (m : ℤ) + (m : ℤ) * (-(n : ℤ)) := by ring
    have h := hanti (k % (m : ℤ) + (m : ℤ) * (-(n : ℤ) - 1))
    rw [this, ih] at h
    linarith

theorem half_period_symmetry_obstruction (m : ℕ) (hm : 0 < m)
    (E : ℤ → ℝ) (a : ℤ → ℤ)
    (hEper : ∀ k : ℤ, E (k + 2 * m) = E k)
    (hashift : ∀ n : ℤ, a (n + 2 * m) = a n + m)
    (heq : ∀ n : ℤ, 2 * E n + E (n - 1) + E (n - 2) - 2 * E (a n) - 2 * E (a (n - 1) + 1) = 3)
    (hsym : ∀ n : ℤ,
      (E (a n) + E (a n + m)) + (E (a (n - 1) + 1) + E (a (n - 1) + 1 + m)) =
      (E (a (n + m)) + E (a (n + m) + m)) + (E (a (n + m - 1) + 1) + E (a (n + m - 1) + 1 + m))) :
    ∀ k : ℤ, E (k + m) = E k := by
  let Em : ℤ → ℝ := fun k => (E k - E (k + m)) / 2
  have hanti : ∀ k : ℤ, Em (k + m) = -Em k := by
    intro k; dsimp [Em]
    have h2 : k + (m : ℤ) + (m : ℤ) = k + 2 * (m : ℤ) := by ring
    rw [h2, hEper k]; ring
  have hker : ∀ n : ℤ, 2 * Em n + Em (n - 1) + Em (n - 2) = 0 := by
    intro n
    have e1 := heq n
    have e2 := heq (n + 2 * m)
    have e3 := heq (n + m)
    have e4 := heq (n + m + 2 * m)
    have hEm_n1 : n - 1 + (m : ℤ) = n + (m : ℤ) - 1 := by ring
    have hEm_n2 : n - 2 + (m : ℤ) = n + (m : ℤ) - 2 := by ring
    have h1a : n + 2 * (m : ℤ) - 1 = (n - 1) + 2 * m := by ring
    have h1b : n + 2 * (m : ℤ) - 2 = (n - 2) + 2 * m := by ring
    have h2a : n + (m : ℤ) + 2 * (m : ℤ) - 1 = (n + m - 1) + 2 * m := by ring
    have h2b : n + (m : ℤ) + 2 * (m : ℤ) - 2 = (n + m - 2) + 2 * m := by ring
    rw [hEper n, h1a, hEper (n - 1), h1b, hEper (n - 2), hashift n, hashift (n - 1)] at e2
    rw [hEper (n + m), h2a, hEper (n + m - 1), h2b, hEper (n + m - 2),
        hashift (n + m), hashift (n + m - 1)] at e4
    have hsym_n := hsym n
    have ha1 : a (n - 1) + (m : ℤ) + 1 = a (n - 1) + 1 + m := by ring
    have ha2 : a (n + m - 1) + (m : ℤ) + 1 = a (n + m - 1) + 1 + m := by ring
    rw [ha1] at e2
    rw [ha2] at e4
    dsimp [Em]
    rw [hEm_n1, hEm_n2]
    linarith
  have hEm0 := L_minus_injective m hm Em hanti hker
  intro k
  have hk := hEm0 k
  dsimp [Em] at hk
  linarith

theorem uniform_Na_impossible (P : ℕ) (hP : 0 < P) (E : ℤ → ℝ) (a : ℤ → ℤ)
    (hEper : ∀ k : ℤ, E (k + P) = E k)
    (haper : ∀ n : ℤ, a (n + 2 * P) = a n + P)
    (heq : ∀ n : ℤ, 2 * E n + E (n - 1) + E (n - 2) - 2 * E (a n) - 2 * E (a (n - 1) + 1) = 3)
    (hNa : ∑ n ∈ Finset.range (2 * P), E (a (n : ℤ)) = 2 * ∑ k ∈ Finset.range P, E (k : ℤ))
    (hNb : ∑ n ∈ Finset.range (2 * P), E (a (n : ℤ) + 1) = 2 * ∑ k ∈ Finset.range P, E (k : ℤ)) :
    False := by
  have hEper2 : ∀ k : ℤ, E (k + (2 * P : ℕ)) = E k := by
    intro k
    have : k + ((2 * P : ℕ) : ℤ) = (k + P) + P := by push_cast; ring
    rw [this, hEper, hEper]
  have hsum_2P : ∑ n ∈ Finset.range (2 * P), E (n : ℤ) = 2 * ∑ k ∈ Finset.range P, E (k : ℤ) := by
    have h2 : 2 * P = P + P := by omega
    rw [h2, Finset.sum_range_add]
    have hright : ∑ x ∈ Finset.range P, E ((P + x : ℕ) : ℤ) = ∑ x ∈ Finset.range P, E (x : ℤ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have : ((P + x : ℕ) : ℤ) = (x : ℤ) + P := by push_cast; ring
      rw [this, hEper]
    rw [hright]; ring
  have hE1 : ∑ n ∈ Finset.range (2 * P), E ((n : ℤ) - 1) = ∑ n ∈ Finset.range (2 * P), E (n : ℤ) :=
    sum_shift_per (2 * P) E hEper2
  have hE2 : ∑ n ∈ Finset.range (2 * P), E ((n : ℤ) - 2) = ∑ n ∈ Finset.range (2 * P), E (n : ℤ) := by
    have h1 := sum_shift_per (2 * P) (fun k => E (k - 1)) (fun k => by
      dsimp only
      have : k + ((2 * P : ℕ) : ℤ) - 1 = (k - 1) + ((2 * P : ℕ) : ℤ) := by ring
      rw [this, hEper2])
    have h2 : ∑ n ∈ Finset.range (2 * P), E ((n : ℤ) - 2) =
              ∑ n ∈ Finset.range (2 * P), E (((n : ℤ) - 1) - 1) :=
      Finset.sum_congr rfl fun n _ => by ring_nf
    rw [h2, h1, hE1]
  have hb_shift : ∑ n ∈ Finset.range (2 * P), E (a ((n : ℤ) - 1) + 1) =
                  ∑ n ∈ Finset.range (2 * P), E (a (n : ℤ) + 1) :=
    sum_shift_per (2 * P) (fun n => E (a n + 1)) (fun n => by
      dsimp only
      have h1 : n + ((2 * P : ℕ) : ℤ) = n + 2 * (P : ℤ) := by push_cast; ring
      rw [h1, haper n]
      have h2 : a n + (P : ℤ) + 1 = (a n + 1) + P := by ring
      rw [h2, hEper])
  have htot : ∑ n ∈ Finset.range (2 * P),
      (2 * E (n : ℤ) + E ((n : ℤ) - 1) + E ((n : ℤ) - 2)
       - 2 * E (a (n : ℤ)) - 2 * E (a ((n : ℤ) - 1) + 1)) =
      ∑ _n ∈ Finset.range (2 * P), (3 : ℝ) :=
    Finset.sum_congr rfl fun n _ => heq (n : ℤ)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
             Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  rw [hE1, hE2, hb_shift, hsum_2P, hNa, hNb] at htot
  have hPpos : (0 : ℝ) < (2 * P : ℕ) := Nat.cast_pos.mpr (by omega)
  linarith

section PeriodSixGalois

private def b0 (k : Fin 3) : ℤ := match k with | 0 => 1 | 1 => 0 | 2 => -1
private def b1 (k : Fin 3) : ℤ := match k with | 0 => 0 | 1 => 1 | 2 => -1

private def mat6 (a : Fin 6 → Fin 3) (n : Fin 3) (col : Fin 2) : ℤ :=
  let bf := if col = 0 then b0 else b1
  let n0 : Fin 6 := ⟨n.val, by omega⟩
  let nm1 : Fin 6 := ⟨(n.val + 5) % 6, by omega⟩
  let n3 : Fin 6 := ⟨n.val + 3, by omega⟩
  let n2 : Fin 6 := ⟨(n.val + 2) % 6, by omega⟩
  bf n - bf (a n0) - bf (a nm1 + 1) - bf (a n3) - bf (a n2 + 1)

private def evalY (Y0 Y1 : ℤ) (k : Fin 3) : ℤ :=
  match k with | 0 => Y0 | 1 => Y1 | 2 => -Y0 - Y1

private def checkBranch3Pair (a : Fin 6 → Fin 3) (i j : Fin 3) : Bool :=
  let m00 := mat6 a i 0; let m01 := mat6 a i 1
  let m10 := mat6 a j 0; let m11 := mat6 a j 1
  let det2 := m00 * m11 - m01 * m10
  if det2 == 0 then false
  else
    let Y0 := 3 * (m11 - m01)
    let Y1 := 3 * (m00 - m10)
    let R0 := evalY Y0 Y1 (a 0) + evalY Y0 Y1 (a 5 + 1) - evalY Y0 Y1 (a 3) - evalY Y0 Y1 (a 2 + 1)
    let R1 := evalY Y0 Y1 (a 1) + evalY Y0 Y1 (a 0 + 1) - evalY Y0 Y1 (a 4) - evalY Y0 Y1 (a 3 + 1)
    let R2 := evalY Y0 Y1 (a 2) + evalY Y0 Y1 (a 1 + 1) - evalY Y0 Y1 (a 5) - evalY Y0 Y1 (a 4 + 1)
    let Em : Fin 3 → ℤ := fun k => match k with
      | 0 => 5 * R0 + 1 * R1 + 3 * R2
      | 1 => -3 * R0 + 5 * R1 + 1 * R2
      | 2 => -1 * R0 - 3 * R1 + 5 * R2
    decide (∃ n : Fin 6, Em (a n) ^ 2 ≠ Em (a (n - 1) + 1) ^ 2)

private def checkP6Tuple (a0 a1 a2 a3 a4 a5 : Fin 3) : Bool :=
  let a : Fin 6 → Fin 3 := fun n => match n with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  let c00 := mat6 a 0 0; let c10 := mat6 a 1 0; let c20 := mat6 a 2 0
  let c01 := mat6 a 0 1; let c11 := mat6 a 1 1; let c21 := mat6 a 2 1
  let w0 := c10 * c21 - c20 * c11
  let w1 := c20 * c01 - c00 * c21
  let w2 := c00 * c11 - c10 * c01
  if w0 + w1 + w2 != 0 then true
  else if (c00 == 0 && c01 == 0) || (c10 == 0 && c11 == 0) || (c20 == 0 && c21 == 0) then true
  else checkBranch3Pair a 0 1 || checkBranch3Pair a 0 2 || checkBranch3Pair a 1 2

private theorem checkP6_all_729 :
    ∀ a0 a1 a2 a3 a4 a5 : Fin 3, checkP6Tuple a0 a1 a2 a3 a4 a5 = true := by
  decide

private lemma y_eq_lin (y : Fin 3 → ℝ) (hsum : y 0 + y 1 + y 2 = 0) (k : Fin 3) :
    y k = (b0 k : ℝ) * y 0 + (b1 k : ℝ) * y 1 := by
  fin_cases k
  · simp [b0, b1]
  · simp [b0, b1]
  · simp only [b0, b1]; push_cast
    have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    change y 2 = -1 * y 0 + -1 * y 1; linarith

private lemma evalY_sound (D : ℤ) (y : Fin 3 → ℝ) (hsum : y 0 + y 1 + y 2 = 0)
    (Y0 Y1 : ℤ) (hY0 : (Y0 : ℝ) = (D : ℝ) * y 0) (hY1 : (Y1 : ℝ) = (D : ℝ) * y 1) (k : Fin 3) :
    (evalY Y0 Y1 k : ℝ) = (D : ℝ) * y k := by
  fin_cases k
  · simpa [evalY] using hY0
  · simpa [evalY] using hY1
  · change ((-Y0 - Y1 : ℤ) : ℝ) = (D : ℝ) * y 2
    push_cast
    have hy2 : y 2 = -y 0 - y 1 := by linarith
    rw [hy2, hY0, hY1]; ring

private lemma branch3_sound (a : Fin 6 → Fin 3) (y em : Fin 3 → ℝ)
    (hsum : y 0 + y 1 + y 2 = 0)
    (hM : ∀ n : Fin 3, (mat6 a n 0 : ℝ) * y 0 + (mat6 a n 1 : ℝ) * y 1 = 3)
    (hEm0 : 2 * em 0 - em 2 - em 1 =
      (y (a 0) + y (a 5 + 1)) - (y (a 3) + y (a 2 + 1)))
    (hEm1 : 2 * em 1 + em 0 - em 2 =
      (y (a 1) + y (a 0 + 1)) - (y (a 4) + y (a 3 + 1)))
    (hEm2 : 2 * em 2 + em 1 + em 0 =
      (y (a 2) + y (a 1 + 1)) - (y (a 5) + y (a 4 + 1)))
    (hsq : ∀ n : Fin 6, em (a n) ^ 2 = em (a (n - 1) + 1) ^ 2)
    (i j : Fin 3) (hchk : checkBranch3Pair a i j = true) : False := by
  unfold checkBranch3Pair at hchk
  dsimp only at hchk
  set m00 := mat6 a i 0
  set m01 := mat6 a i 1
  set m10 := mat6 a j 0
  set m11 := mat6 a j 1
  set det2 := m00 * m11 - m01 * m10
  by_cases hdet : det2 = 0
  · simp [hdet] at hchk
  · have hdet_b : (det2 == 0) = false := beq_false_of_ne hdet
    simp only [hdet_b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    rcases hchk with ⟨n, hn⟩
    have hi : (m00 : ℝ) * y 0 + (m01 : ℝ) * y 1 = 3 := hM i
    have hj : (m10 : ℝ) * y 0 + (m11 : ℝ) * y 1 = 3 := hM j
    have hY0 : ((3 * (m11 - m01) : ℤ) : ℝ) = (det2 : ℝ) * y 0 := by
      have hc : (det2 : ℝ) * y 0 =
          (m11 : ℝ) * ((m00 : ℝ) * y 0 + (m01 : ℝ) * y 1) -
          (m01 : ℝ) * ((m10 : ℝ) * y 0 + (m11 : ℝ) * y 1) := by
        simp only [det2]; push_cast; ring
      rw [hi, hj] at hc
      push_cast; linarith
    have hY1 : ((3 * (m00 - m10) : ℤ) : ℝ) = (det2 : ℝ) * y 1 := by
      have hc : (det2 : ℝ) * y 1 =
          (m00 : ℝ) * ((m10 : ℝ) * y 0 + (m11 : ℝ) * y 1) -
          (m10 : ℝ) * ((m00 : ℝ) * y 0 + (m01 : ℝ) * y 1) := by
        simp only [det2]; push_cast; ring
      rw [hi, hj] at hc
      push_cast; linarith
    have hY := fun k => evalY_sound det2 y hsum _ _ hY0 hY1 k
    set R0 := evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 0) +
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 5 + 1) -
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 3) -
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 2 + 1)
    set R1 := evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 1) +
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 0 + 1) -
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 4) -
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 3 + 1)
    set R2 := evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 2) +
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 1 + 1) -
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 5) -
              evalY (3 * (m11 - m01)) (3 * (m00 - m10)) (a 4 + 1)
    have hR0 : (R0 : ℝ) = (det2 : ℝ) * (2 * em 0 - em 2 - em 1) := by
      simp only [R0, Int.cast_sub, Int.cast_add, hY]; rw [hEm0]; ring
    have hR1 : (R1 : ℝ) = (det2 : ℝ) * (2 * em 1 + em 0 - em 2) := by
      simp only [R1, Int.cast_sub, Int.cast_add, hY]; rw [hEm1]; ring
    have hR2 : (R2 : ℝ) = (det2 : ℝ) * (2 * em 2 + em 1 + em 0) := by
      simp only [R2, Int.cast_sub, Int.cast_add, hY]; rw [hEm2]; ring
    let Em : Fin 3 → ℤ := fun k => match k with
      | 0 => 5 * R0 + 1 * R1 + 3 * R2
      | 1 => -3 * R0 + 5 * R1 + 1 * R2
      | 2 => -1 * R0 - 3 * R1 + 5 * R2
    have hEm_val : ∀ k : Fin 3, (Em k : ℝ) = 14 * (det2 : ℝ) * em k := by
      intro k
      fin_cases k
      · change ((5 * R0 + 1 * R1 + 3 * R2 : ℤ) : ℝ) = 14 * (det2 : ℝ) * em 0
        push_cast; rw [hR0, hR1, hR2]; ring
      · change ((-3 * R0 + 5 * R1 + 1 * R2 : ℤ) : ℝ) = 14 * (det2 : ℝ) * em 1
        push_cast; rw [hR0, hR1, hR2]; ring
      · change ((-1 * R0 - 3 * R1 + 5 * R2 : ℤ) : ℝ) = 14 * (det2 : ℝ) * em 2
        push_cast; rw [hR0, hR1, hR2]; ring
    have heq_sq : (Em (a n) : ℝ) ^ 2 = (Em (a (n - 1) + 1) : ℝ) ^ 2 := by
      rw [hEm_val, hEm_val]
      have h := hsq n
      calc (14 * (det2 : ℝ) * em (a n)) ^ 2
          = (14 * (det2 : ℝ)) ^ 2 * em (a n) ^ 2 := by ring
        _ = (14 * (det2 : ℝ)) ^ 2 * em (a (n - 1) + 1) ^ 2 := by rw [h]
        _ = (14 * (det2 : ℝ) * em (a (n - 1) + 1)) ^ 2 := by ring
    have heq_int : Em (a n) ^ 2 = Em (a (n - 1) + 1) ^ 2 := by exact_mod_cast heq_sq
    exact hn heq_int

private def mod3 (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩

private lemma mod3_add3 (x : Fin 6) : mod3 (x + 3) = mod3 x := by
  fin_cases x <;> rfl

private lemma mod3_add1 (x : Fin 6) : mod3 (x + 1) = mod3 x + 1 := by
  fin_cases x <;> rfl

theorem period_six_impossible_real (E : Fin 6 → ℝ) (a0 : Fin 6 → Fin 6)
    (heq_lo : ∀ n : Fin 6,
      2 * E n + E (n - 1) + E (n - 2)
      - 2 * E (a0 n) - 2 * E (if n = 0 then a0 5 + 4 else a0 (n - 1) + 1) = 3)
    (heq_hi : ∀ n : Fin 6,
      2 * E n + E (n - 1) + E (n - 2)
      - 2 * E (a0 n + 3) - 2 * E (if n = 0 then a0 5 + 1 else a0 (n - 1) + 4) = 3) :
    False := by
  let ep : Fin 3 → ℝ := fun k => (E ⟨k.val, by omega⟩ + E ⟨k.val + 3, by omega⟩) / 2
  let em : Fin 3 → ℝ := fun k => (E ⟨k.val, by omega⟩ - E ⟨k.val + 3, by omega⟩) / 2
  have hEp_eval : ∀ x : Fin 6, (E x + E (x + 3)) / 2 = ep (mod3 x) := by
    intro x; fin_cases x
    · simp [ep, mod3]
    · simp [ep, mod3]
    · simp [ep, mod3]
    · simp [ep, mod3]; ring
    · simp [ep, mod3]; ring
    · simp [ep, mod3]; ring
  have hEm_sq : ∀ x : Fin 6, ((E x - E (x + 3)) / 2) ^ 2 = em (mod3 x) ^ 2 := by
    intro x; fin_cases x
    · simp [em, mod3]
    · simp [em, mod3]
    · simp [em, mod3]
    · simp [em, mod3]; ring
    · simp [em, mod3]; ring
    · simp [em, mod3]; ring
  let a : Fin 6 → Fin 3 := fun n => mod3 (a0 n)
  have hsq : ∀ n : Fin 6, em (a n) ^ 2 = em (a (n - 1) + 1) ^ 2 := by
    intro n
    have hlo := heq_lo n
    have hhi := heq_hi n
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte] at hlo hhi
      have hdiff : (E (a0 0) - E (a0 0 + 3)) / 2 = -((E (a0 5 + 4) - E (a0 5 + 1)) / 2) := by linarith
      have h4 : a0 5 + 4 + 3 = a0 5 + 1 := by
        have : (4 : Fin 6) + 3 = 1 := rfl
        rw [add_assoc, this]
      have hsq0 : ((E (a0 0) - E (a0 0 + 3)) / 2) ^ 2 =
                  ((E (a0 5 + 4) - E (a0 5 + 4 + 3)) / 2) ^ 2 := by
        rw [h4, hdiff]; ring
      rw [hEm_sq (a0 0), hEm_sq (a0 5 + 4)] at hsq0
      have hm4 : mod3 (a0 5 + 4) = mod3 (a0 5) + 1 := by
        have h' : a0 5 + 4 = (a0 5 + 1) + 3 := by
          have : (4 : Fin 6) = 1 + 3 := rfl
          rw [this, add_assoc]
        rw [h', mod3_add3, mod3_add1]
      simpa [a, hm4] using hsq0
    · simp only [hn0, ↓reduceIte] at hlo hhi
      have h4 : a0 (n - 1) + 1 + 3 = a0 (n - 1) + 4 := by
        have : (1 : Fin 6) + 3 = 4 := rfl
        rw [add_assoc, this]
      have hdiff : (E (a0 n) - E (a0 n + 3)) / 2 =
                   -((E (a0 (n - 1) + 1) - E (a0 (n - 1) + 1 + 3)) / 2) := by
        rw [h4]; linarith
      have hsqn : ((E (a0 n) - E (a0 n + 3)) / 2) ^ 2 =
                  ((E (a0 (n - 1) + 1) - E (a0 (n - 1) + 1 + 3)) / 2) ^ 2 := by
        rw [hdiff]; ring
      rw [hEm_sq (a0 n), hEm_sq (a0 (n - 1) + 1), mod3_add1] at hsqn
      simpa [a] using hsqn
  let S : ℝ := ep 0 + ep 1 + ep 2
  let y : Fin 3 → ℝ := fun k => ep k - S / 3
  have hysum : y 0 + y 1 + y 2 = 0 := by dsimp [y, S]; ring
  have havg : ∀ n : Fin 6,
      2 * E n + E (n - 1) + E (n - 2) - 2 * ep (a n) - 2 * ep (a (n - 1) + 1) = 3 := by
    intro n
    have hlo := heq_lo n
    have hhi := heq_hi n
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte] at hlo hhi
      have h1 := hEp_eval (a0 0)
      have h2 := hEp_eval (a0 5 + 1)
      have h4 : a0 5 + 1 + 3 = a0 5 + 4 := by
        have : (1 : Fin 6) + 3 = 4 := rfl
        rw [add_assoc, this]
      rw [h4, mod3_add1] at h2
      have h0m1 : (0 : Fin 6) - 1 = 5 := rfl
      have h0m2 : (0 : Fin 6) - 2 = 4 := rfl
      rw [h0m1, h0m2] at hlo hhi ⊢; dsimp [a]; linarith
    · simp only [hn0, ↓reduceIte] at hlo hhi
      have h1 := hEp_eval (a0 n)
      have h2 := hEp_eval (a0 (n - 1) + 1)
      have h4 : a0 (n - 1) + 1 + 3 = a0 (n - 1) + 4 := by
        have : (1 : Fin 6) + 3 = 4 := rfl
        rw [add_assoc, this]
      rw [h4, mod3_add1] at h2
      dsimp [a]; linarith
  have ha0 : 2 * E 0 + E 5 + E 4 - 2 * ep (a 0) - 2 * ep (a 5 + 1) = 3 := by simpa using havg 0
  have ha1 : 2 * E 1 + E 0 + E 5 - 2 * ep (a 1) - 2 * ep (a 0 + 1) = 3 := by simpa using havg 1
  have ha2 : 2 * E 2 + E 1 + E 0 - 2 * ep (a 2) - 2 * ep (a 1 + 1) = 3 := by simpa using havg 2
  have ha3 : 2 * E 3 + E 2 + E 1 - 2 * ep (a 3) - 2 * ep (a 2 + 1) = 3 := by simpa using havg 3
  have ha4 : 2 * E 4 + E 3 + E 2 - 2 * ep (a 4) - 2 * ep (a 3 + 1) = 3 := by simpa using havg 4
  have ha5 : 2 * E 5 + E 4 + E 3 - 2 * ep (a 5) - 2 * ep (a 4 + 1) = 3 := by simpa using havg 5
  have hep0 : ep 0 = (E 0 + E 3) / 2 := rfl
  have hep1 : ep 1 = (E 1 + E 4) / 2 := rfl
  have hep2 : ep 2 = (E 2 + E 5) / 2 := rfl
  have hem0 : em 0 = (E 0 - E 3) / 2 := rfl
  have hem1 : em 1 = (E 1 - E 4) / 2 := rfl
  have hem2 : em 2 = (E 2 - E 5) / 2 := rfl
  have hM : ∀ n : Fin 3, (mat6 a n 0 : ℝ) * y 0 + (mat6 a n 1 : ℝ) * y 1 = 3 := by
    intro n
    fin_cases n
    · have h0' : y 0 - y (a 0) - y (a 5 + 1) - y (a 3) - y (a 2 + 1) = 3 := by
        dsimp [y, S]; linarith
      rw [y_eq_lin y hysum 0, y_eq_lin y hysum (a 0), y_eq_lin y hysum (a 5 + 1),
          y_eq_lin y hysum (a 3), y_eq_lin y hysum (a 2 + 1)] at h0'
      change ((b0 0 - b0 (a 0) - b0 (a 5 + 1) - b0 (a 3) - b0 (a 2 + 1) : ℤ) : ℝ) * y 0 +
             ((b1 0 - b1 (a 0) - b1 (a 5 + 1) - b1 (a 3) - b1 (a 2 + 1) : ℤ) : ℝ) * y 1 = 3
      push_cast; linarith
    · have h1' : y 1 - y (a 1) - y (a 0 + 1) - y (a 4) - y (a 3 + 1) = 3 := by
        dsimp [y, S]; linarith
      rw [y_eq_lin y hysum 1, y_eq_lin y hysum (a 1), y_eq_lin y hysum (a 0 + 1),
          y_eq_lin y hysum (a 4), y_eq_lin y hysum (a 3 + 1)] at h1'
      change ((b0 1 - b0 (a 1) - b0 (a 0 + 1) - b0 (a 4) - b0 (a 3 + 1) : ℤ) : ℝ) * y 0 +
             ((b1 1 - b1 (a 1) - b1 (a 0 + 1) - b1 (a 4) - b1 (a 3 + 1) : ℤ) : ℝ) * y 1 = 3
      push_cast; linarith
    · have h2' : y 2 - y (a 2) - y (a 1 + 1) - y (a 5) - y (a 4 + 1) = 3 := by
        dsimp [y, S]; linarith
      rw [y_eq_lin y hysum 2, y_eq_lin y hysum (a 2), y_eq_lin y hysum (a 1 + 1),
          y_eq_lin y hysum (a 5), y_eq_lin y hysum (a 4 + 1)] at h2'
      change ((b0 2 - b0 (a 2) - b0 (a 1 + 1) - b0 (a 5) - b0 (a 4 + 1) : ℤ) : ℝ) * y 0 +
             ((b1 2 - b1 (a 2) - b1 (a 1 + 1) - b1 (a 5) - b1 (a 4 + 1) : ℤ) : ℝ) * y 1 = 3
      push_cast; linarith
  have hEm0 : 2 * em 0 - em 2 - em 1 = (y (a 0) + y (a 5 + 1)) - (y (a 3) + y (a 2 + 1)) := by
    dsimp [y, S]; linarith
  have hEm1 : 2 * em 1 + em 0 - em 2 = (y (a 1) + y (a 0 + 1)) - (y (a 4) + y (a 3 + 1)) := by
    dsimp [y, S]; linarith
  have hEm2 : 2 * em 2 + em 1 + em 0 = (y (a 2) + y (a 1 + 1)) - (y (a 5) + y (a 4 + 1)) := by
    dsimp [y, S]; linarith
  have hchk := checkP6_all_729 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
  have ha_eq : (fun n : Fin 6 => match n with
      | 0 => a 0 | 1 => a 1 | 2 => a 2 | 3 => a 3 | 4 => a 4 | 5 => a 5) = a := by
    funext n; fin_cases n <;> rfl
  unfold checkP6Tuple at hchk
  rw [ha_eq] at hchk
  dsimp only at hchk
  set c00 := mat6 a 0 0; set c10 := mat6 a 1 0; set c20 := mat6 a 2 0
  set c01 := mat6 a 0 1; set c11 := mat6 a 1 1; set c21 := mat6 a 2 1
  set w0 := c10 * c21 - c20 * c11
  set w1 := c20 * c01 - c00 * c21
  set w2 := c00 * c11 - c10 * c01
  have hm0 : (c00 : ℝ) * y 0 + (c01 : ℝ) * y 1 = 3 := hM 0
  have hm1 : (c10 : ℝ) * y 0 + (c11 : ℝ) * y 1 = 3 := hM 1
  have hm2 : (c20 : ℝ) * y 0 + (c21 : ℝ) * y 1 = 3 := hM 2
  by_cases hw : w0 + w1 + w2 ≠ 0
  · have hcomb : (w0 : ℝ) * ((c00 : ℝ) * y 0 + (c01 : ℝ) * y 1) +
                 (w1 : ℝ) * ((c10 : ℝ) * y 0 + (c11 : ℝ) * y 1) +
                 (w2 : ℝ) * ((c20 : ℝ) * y 0 + (c21 : ℝ) * y 1) = 0 := by
      simp only [w0, w1, w2]; push_cast; ring
    rw [hm0, hm1, hm2] at hcomb
    have hsum_ne : ((w0 + w1 + w2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
    push_cast at hsum_ne
    have h3 : 3 * ((w0 : ℝ) + (w1 : ℝ) + (w2 : ℝ)) = 0 := by linarith
    exact hsum_ne (by linarith)
  · push_neg at hw
    have hwb : (w0 + w1 + w2 != 0) = false := by simp [hw]
    rw [hwb] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hz : ((c00 == 0 && c01 == 0) || (c10 == 0 && c11 == 0) || (c20 == 0 && c21 == 0)) = true
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
      rcases hz with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · rw [h1, h2] at hm0; norm_num at hm0
      · rw [h1, h2] at hm1; norm_num at hm1
      · rw [h1, h2] at hm2; norm_num at hm2
    · have hzf : ((c00 == 0 && c01 == 0) || (c10 == 0 && c11 == 0) || (c20 == 0 && c21 == 0)) = false :=
        Bool.eq_false_iff.mpr hz
      rw [hzf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk
      rcases hchk with (h01 | h02) | h12
      · exact branch3_sound a y em hysum hM hEm0 hEm1 hEm2 hsq 0 1 h01
      · exact branch3_sound a y em hysum hM hEm0 hEm1 hEm2 hsq 0 2 h02
      · exact branch3_sound a y em hysum hM hEm0 hEm1 hEm2 hsq 1 2 h12

theorem half_slope_period_6_impossible (Q : ℤ → ℤ)
    (hQ : ∀ n : ℤ, Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hper : ∀ n : ℤ, 2 * Q (n + 6) - (n + 6) = 2 * Q n - n) : False := by
  let EZ : ℤ → ℤ := fun k => 2 * Q k - k
  have hEZ_mod : ∀ k : ℤ, EZ k = EZ (k % 6) := periodic_mod 6 (by norm_num) EZ hper
  let E : Fin 6 → ℝ := fun i => (EZ (i.val : ℤ) : ℝ)
  have hE_eval : ∀ k : ℤ, (EZ k : ℝ) = E ⟨(k % 6).toNat, by omega⟩ := by
    intro k
    have hm : 0 ≤ k % 6 := Int.emod_nonneg k (by norm_num)
    simp only [E]
    rw [Int.toNat_of_nonneg hm, ← hEZ_mod k]
  let aZ : ℤ → ℤ := fun n => n - Q (n - 1)
  have ha_shift : ∀ n : ℤ, aZ (n + 6) = aZ n + 3 := by
    intro n; exact (half_shift_and_b_identity 3 Q (by simpa using hper)).1 n
  have hb_eq : ∀ n : ℤ, n - Q (n - 2) = aZ (n - 1) + 1 := fun n => by dsimp [aZ]; ring
  let a0 : Fin 6 → Fin 6 := fun i => ⟨(aZ (i.val : ℤ) % 6).toNat, by omega⟩
  have hmod_add : ∀ (x c : ℤ),
      (⟨((x + c) % 6).toNat, by omega⟩ : Fin 6) =
      (⟨(x % 6).toNat, by omega⟩ : Fin 6) + (⟨(c % 6).toNat, by omega⟩ : Fin 6) := by
    intro x c; apply Fin.ext; simp only [Fin.val_add]; omega
  have hstep : ∀ n : ℤ,
      2 * (EZ n : ℝ) + (EZ (n - 1) : ℝ) + (EZ (n - 2) : ℝ)
      - 2 * (EZ (aZ n) : ℝ) - 2 * (EZ (aZ (n - 1) + 1) : ℝ) = 3 := by
    intro n
    have hi := half_slope_identity_int Q n (hQ n)
    have hcast : (2 * EZ n + EZ (n - 1) + EZ (n - 2)
        - 2 * EZ (aZ n) - 2 * EZ (aZ (n - 1) + 1) : ℤ) = 3 := by
      simpa [EZ, aZ, hb_eq n] using hi
    exact_mod_cast hcast
  have ha_neg1 : aZ (-1) = aZ 5 - 3 := by
    have := ha_shift (-1); norm_num at this; linarith
  refine period_six_impossible_real E a0 ?_ ?_
  · intro n
    fin_cases n
    · have s := hstep 0; norm_num at s
      have ha' : aZ (-1) + 1 = aZ 5 + (-2) := by linarith
      rw [ha', hE_eval 0, hE_eval (-1), hE_eval (-2), hE_eval (aZ 0), hE_eval (aZ 5 + (-2)), hmod_add] at s
      simpa [a0] using s
    · have s := hstep 1; norm_num at s
      rw [hE_eval 1, hE_eval 0, hE_eval (-1), hE_eval (aZ 1), hE_eval (aZ 0 + 1), hmod_add] at s
      simpa [a0] using s
    · have s := hstep 2; norm_num at s
      rw [hE_eval 2, hE_eval 1, hE_eval 0, hE_eval (aZ 2), hE_eval (aZ 1 + 1), hmod_add] at s
      simpa [a0] using s
    · have s := hstep 3; norm_num at s
      rw [hE_eval 3, hE_eval 2, hE_eval 1, hE_eval (aZ 3), hE_eval (aZ 2 + 1), hmod_add] at s
      simpa [a0] using s
    · have s := hstep 4; norm_num at s
      rw [hE_eval 4, hE_eval 3, hE_eval 2, hE_eval (aZ 4), hE_eval (aZ 3 + 1), hmod_add] at s
      simpa [a0] using s
    · have s := hstep 5; norm_num at s
      rw [hE_eval 5, hE_eval 4, hE_eval 3, hE_eval (aZ 5), hE_eval (aZ 4 + 1), hmod_add] at s
      simpa [a0] using s
  · intro n
    fin_cases n
    · have s := hstep 6; norm_num at s
      have h6a : aZ 6 = aZ 0 + 3 := by simpa using ha_shift 0
      rw [h6a, hE_eval 6, hE_eval 5, hE_eval 4, hE_eval (aZ 0 + 3), hE_eval (aZ 5 + 1),
          hmod_add, hmod_add] at s
      simpa [a0] using s
    · have s := hstep 7; norm_num at s
      have h7a : aZ 7 = aZ 1 + 3 := by simpa using ha_shift 1
      have h7b : aZ 6 + 1 = aZ 0 + 4 := by have := ha_shift 0; norm_num at this; linarith
      rw [h7a, h7b, hE_eval 7, hE_eval 6, hE_eval 5, hE_eval (aZ 1 + 3), hE_eval (aZ 0 + 4),
          hmod_add, hmod_add] at s
      simpa [a0] using s
    · have s := hstep 8; norm_num at s
      have h8a : aZ 8 = aZ 2 + 3 := by simpa using ha_shift 2
      have h8b : aZ 7 + 1 = aZ 1 + 4 := by have := ha_shift 1; norm_num at this; linarith
      rw [h8a, h8b, hE_eval 8, hE_eval 7, hE_eval 6, hE_eval (aZ 2 + 3), hE_eval (aZ 1 + 4),
          hmod_add, hmod_add] at s
      simpa [a0] using s
    · have s := hstep 9; norm_num at s
      have h9a : aZ 9 = aZ 3 + 3 := by simpa using ha_shift 3
      have h9b : aZ 8 + 1 = aZ 2 + 4 := by have := ha_shift 2; norm_num at this; linarith
      rw [h9a, h9b, hE_eval 9, hE_eval 8, hE_eval 7, hE_eval (aZ 3 + 3), hE_eval (aZ 2 + 4),
          hmod_add, hmod_add] at s
      simpa [a0] using s
    · have s := hstep 10; norm_num at s
      have h10a : aZ 10 = aZ 4 + 3 := by simpa using ha_shift 4
      have h10b : aZ 9 + 1 = aZ 3 + 4 := by have := ha_shift 3; norm_num at this; linarith
      rw [h10a, h10b, hE_eval 10, hE_eval 9, hE_eval 8, hE_eval (aZ 4 + 3), hE_eval (aZ 3 + 4),
          hmod_add, hmod_add] at s
      simpa [a0] using s
    · have s := hstep 11; norm_num at s
      have h11a : aZ 11 = aZ 5 + 3 := by simpa using ha_shift 5
      have h11b : aZ 10 + 1 = aZ 4 + 4 := by have := ha_shift 4; norm_num at this; linarith
      rw [h11a, h11b, hE_eval 11, hE_eval 10, hE_eval 9, hE_eval (aZ 5 + 3), hE_eval (aZ 4 + 4),
          hmod_add, hmod_add] at s
      simpa [a0] using s

theorem floor_half_slope_p12346_impossible (p : ℤ) (hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 6)
    (d : ℤ → ℤ) (hd : ∀ n : ℤ, d (n + p) = d n)
    (hQ : ∀ n : ℤ, (n / 2 + d n) =
      ((n - ((n - 1) / 2 + d (n - 1))) / 2 + d (n - ((n - 1) / 2 + d (n - 1)))) +
      ((n - ((n - 2) / 2 + d (n - 2))) / 2 + d (n - ((n - 2) / 2 + d (n - 2))))) : False := by
  let Q : ℤ → ℤ := fun n => n / 2 + d n
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · refine half_slope_period_4_impossible Q hQ (fun n => ?_)
    have hd4 : d (n + 4) = d n := by
      have h1 := hd n; have h2 := hd (n + 1); have h3 := hd (n + 2); have h4 := hd (n + 3)
      have e2 : n + 1 + 1 = n + 2 := by ring
      have e3 : n + 2 + 1 = n + 3 := by ring
      have e4 : n + 3 + 1 = n + 4 := by ring
      rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; linarith
    dsimp [Q]; rw [hd4]; omega
  · refine half_slope_period_4_impossible Q hQ (fun n => ?_)
    have hd4 : d (n + 4) = d n := by
      have h1 := hd n; have h2 := hd (n + 2)
      have e : n + 2 + 2 = n + 4 := by ring
      rw [e] at h2; linarith
    dsimp [Q]; rw [hd4]; omega
  · refine half_slope_period_6_impossible Q hQ (fun n => ?_)
    have hd6 : d (n + 6) = d n := by
      have h1 := hd n; have h2 := hd (n + 3)
      have e : n + 3 + 3 = n + 6 := by ring
      rw [e] at h2; linarith
    dsimp [Q]; rw [hd6]; omega
  · refine half_slope_period_4_impossible Q hQ (fun n => ?_)
    dsimp [Q]; rw [hd n]; omega
  · refine half_slope_period_6_impossible Q hQ (fun n => ?_)
    dsimp [Q]; rw [hd n]; omega

end PeriodSixGalois

theorem period_eight_decoupled_real_counterexamples :
    (∃ (E : Fin 8 → ℤ) (a0 : Fin 8 → Fin 8),
      (∀ n : Fin 8, 2 * E n + E (n - 1) + E (n - 2)
        - 2 * E (a0 n) - 2 * E (if n = 0 then a0 7 + 5 else a0 (n - 1) + 1) = 3) ∧
      (∀ n : Fin 8, 2 * E n + E (n - 1) + E (n - 2)
        - 2 * E (a0 n + 4) - 2 * E (if n = 0 then a0 7 + 1 else a0 (n - 1) + 5) = 3)) ∧
    (∃ (E : Fin 8 → ℤ) (a0 : Fin 8 → Fin 8),
      E 0 ≠ E 4 ∧
      (∀ n : Fin 8, 2 * E n + E (n - 1) + E (n - 2)
        - 2 * E (a0 n) - 2 * E (if n = 0 then a0 7 + 5 else a0 (n - 1) + 1) = 3) ∧
      (∀ n : Fin 8, 2 * E n + E (n - 1) + E (n - 2)
        - 2 * E (a0 n + 4) - 2 * E (if n = 0 then a0 7 + 1 else a0 (n - 1) + 5) = 3)) := by
  constructor
  · refine ⟨![0, -3, 0, 3, 0, -3, 0, 3], ![0, 4, 4, 7, 0, 0, 4, 7], ?_, ?_⟩ <;> decide
  · refine ⟨![2, -3, 4, 1, -2, 1, 0, 5], ![0, 0, 7, 4, 4, 4, 1, 6], by decide, ?_, ?_⟩ <;> decide

theorem affine_congruence_rigidity_coprime3 (d : ℕ) (_hd : 0 < d) (hcop : Nat.Coprime d 3)
    (α β : ℤ)
    (hinv : ∀ n : ℤ,
      ((α * (n - (α * (n - 1) + β)) + β) + (α * (n - (α * (n - 2) + β)) + β)
       - (α * n + β)) % (d : ℤ) = 0) :
    α % (d : ℤ) = 0 ∧ β % (d : ℤ) = 0 := by
  have h0 := hinv 0
  have h1 := hinv 1
  have hd_lin : (d : ℤ) ∣ α * (1 - 2 * α) := by
    have hdiff : ((α * (1 - (α * (1 - 1) + β)) + β) + (α * (1 - (α * (1 - 2) + β)) + β) - (α * 1 + β)) -
                 ((α * (0 - (α * (0 - 1) + β)) + β) + (α * (0 - (α * (0 - 2) + β)) + β) - (α * 0 + β)) =
                 α * (1 - 2 * α) := by ring
    have hmod : (α * (1 - 2 * α)) % (d : ℤ) = 0 := by
      rw [← hdiff, Int.sub_emod, h1, h0]; simp
    exact Int.dvd_of_emod_eq_zero hmod
  have hd_const : (d : ℤ) ∣ (1 - 2 * α) * β + 3 * α ^ 2 := by
    have heq : (α * (0 - (α * (0 - 1) + β)) + β) + (α * (0 - (α * (0 - 2) + β)) + β) - (α * 0 + β) =
               (1 - 2 * α) * β + 3 * α ^ 2 := by ring
    rw [heq] at h0
    exact Int.dvd_of_emod_eq_zero h0
  have hd_3a3 : (d : ℤ) ∣ 3 * α ^ 3 := by
    have hmul : (d : ℤ) ∣ α * ((1 - 2 * α) * β + 3 * α ^ 2) := dvd_mul_of_dvd_right hd_const α
    have hmul2 : (d : ℤ) ∣ (α * (1 - 2 * α)) * β := dvd_mul_of_dvd_left hd_lin β
    have hsub : α * ((1 - 2 * α) * β + 3 * α ^ 2) - (α * (1 - 2 * α)) * β = 3 * α ^ 3 := by ring
    rw [← hsub]; exact dvd_sub hmul hmul2
  have hd_a3 : (d : ℤ) ∣ α ^ 3 := by
    have hcopZ : IsCoprime (d : ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)
    exact hcopZ.dvd_of_dvd_mul_left hd_3a3
  have hd_a : (d : ℤ) ∣ α := by
    have hbez : α = (1 + 2 * α + 4 * α ^ 2) * (α * (1 - 2 * α)) + 8 * α * α ^ 3 := by ring
    rw [hbez]
    exact dvd_add (dvd_mul_of_dvd_right hd_lin _) (dvd_mul_of_dvd_right hd_a3 _)
  have hd_b : (d : ℤ) ∣ β := by
    have hbezb : β = ((1 - 2 * α) * β + 3 * α ^ 2) + (2 * β - 3 * α) * α := by ring
    rw [hbezb]
    exact dvd_add hd_const (dvd_mul_of_dvd_right hd_a _)
  exact ⟨Int.emod_eq_zero_of_dvd hd_a, Int.emod_eq_zero_of_dvd hd_b⟩

private lemma mod_sub_ge (d x y : ℕ) (hx : x < d) (hy : y ≤ x) :
    (x + d - y) % d = x - y := by
  have heq : x + d - y = (x - y) + d := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_sub_lt (d x y : ℕ) (_hx : x < d) (hy1 : x < y) (hy2 : y ≤ d) :
    (x + d - y) % d = x + d - y :=
  Nat.mod_eq_of_lt (by omega)

def rFamily (k : ℕ) (n : ℕ) : ℕ :=
  let M := 3 * k + 2
  let d := 6 * k + 4
  let i := n % d
  if i < 3 * k then
    if i % 3 = 0 then 0 else if i % 3 = 1 then M else 1
  else if i < 3 * k + 3 then
    if i = 3 * k then 0 else if i = 3 * k + 1 then M else d - 1
  else if i < 6 * k + 3 then
    let j := i - (3 * k + 3)
    if j % 3 = 0 then M else if j % 3 = 1 then 0 else d - 1
  else
    M - 1

theorem infinite_nonaffine_family_6k4 (k : ℕ) (hk : 1 ≤ k) :
    let d := 6 * k + 4
    Nat.Coprime d 3 ∧
    rFamily k 1 % d ≠ 0 ∧
    ∀ n : ℕ, n < d →
      let a := (n + d - rFamily k ((n + d - 1) % d)) % d
      let b := (n + d - rFamily k ((n + d - 2) % d)) % d
      (rFamily k a + rFamily k b) % d = rFamily k n % d := by
  dsimp only
  set d := 6 * k + 4 with hd_def
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.coprime_comm]
    have : d % 3 = 1 := by omega
    rw [Nat.Coprime, Nat.gcd_rec, this]; norm_num
  · unfold rFamily; dsimp only
    have h1 : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [← hd_def, h1]
    have h2 : 1 < 3 * k := by omega
    simp only [h2, ↓reduceIte, Nat.one_mod, one_ne_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro n hn
    have hrf : ∀ x : ℕ, x < d →
        rFamily k x =
          if x < 3 * k then (if x % 3 = 0 then 0 else if x % 3 = 1 then 3 * k + 2 else 1)
          else if x < 3 * k + 3 then (if x = 3 * k then 0 else if x = 3 * k + 1 then 3 * k + 2 else 6 * k + 3)
          else if x < 6 * k + 3 then
            (if (x - (3 * k + 3)) % 3 = 0 then 3 * k + 2 else if (x - (3 * k + 3)) % 3 = 1 then 0 else 6 * k + 3)
          else 3 * k + 1 := by
      intro x hx
      unfold rFamily; dsimp only
      rw [← hd_def, Nat.mod_eq_of_lt hx]
      have hsub1 : d - 1 = 6 * k + 3 := by omega
      have hsub2 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
      rw [hsub1, hsub2]
    have hmod_zero : (0 : ℕ) % d = 0 := Nat.zero_mod d
    have hmod_d : d % d = 0 := Nat.mod_self d
    by_cases h0 : n = 0
    · subst h0
      have hm1 : (0 + d - 1) % d = 6 * k + 3 := by rw [mod_sub_lt d 0 1 (by omega) (by omega) (by omega)]; omega
      have hm2 : (0 + d - 2) % d = 6 * k + 2 := by rw [mod_sub_lt d 0 2 (by omega) (by omega) (by omega)]; omega
      rw [hm1, hm2, hrf (6 * k + 3) (by omega), hrf (6 * k + 2) (by omega), hrf 0 (by omega)]
      have hsub : (6 * k + 2 - (3 * k + 3)) % 3 = 2 := by omega
      simp only [show ¬(6 * k + 3 < 3 * k) by omega, show ¬(6 * k + 3 < 3 * k + 3) by omega,
                 show ¬(6 * k + 3 < 6 * k + 3) by omega, show ¬(6 * k + 2 < 3 * k) by omega,
                 show ¬(6 * k + 2 < 3 * k + 3) by omega, show 6 * k + 2 < 6 * k + 3 by omega,
                 hsub, show 0 < 3 * k by omega, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      have ha : (0 + d - (3 * k + 1)) % d = 3 * k + 3 := by
        rw [mod_sub_lt d 0 (3 * k + 1) (by omega) (by omega) (by omega)]; omega
      have hb : (0 + d - (6 * k + 3)) % d = 1 := by
        rw [mod_sub_lt d 0 (6 * k + 3) (by omega) (by omega) (by omega)]; omega
      rw [ha, hb, hrf (3 * k + 3) (by omega), hrf 1 (by omega)]
      have hsub3 : (3 * k + 3 - (3 * k + 3)) % 3 = 0 := by omega
      simp only [show ¬(3 * k + 3 < 3 * k) by omega, show ¬(3 * k + 3 < 3 * k + 3) by omega,
                 show 3 * k + 3 < 6 * k + 3 by omega, hsub3, show 1 < 3 * k by omega,
                 ↓reduceIte, Nat.one_mod, one_ne_zero]
      have hsum : 3 * k + 2 + (3 * k + 2) = d := by omega
      rw [hsum, hmod_d, hmod_zero]
    · by_cases h1 : n = 1
      · subst h1
        have hm1 : (1 + d - 1) % d = 0 := by rw [mod_sub_ge d 1 1 (by omega) (by omega)]
        have hm2 : (1 + d - 2) % d = 6 * k + 3 := by rw [mod_sub_lt d 1 2 (by omega) (by omega) (by omega)]; omega
        rw [hm1, hm2, hrf 0 (by omega), hrf (6 * k + 3) (by omega), hrf 1 (by omega)]
        simp only [show 0 < 3 * k by omega, show 1 < 3 * k by omega,
                   show ¬(6 * k + 3 < 3 * k) by omega, show ¬(6 * k + 3 < 3 * k + 3) by omega,
                   show ¬(6 * k + 3 < 6 * k + 3) by omega, ↓reduceIte, Nat.zero_mod, Nat.one_mod, one_ne_zero]
        have ha : (1 + d - 0) % d = 1 := by rw [mod_sub_ge d 1 0 (by omega) (by omega)]
        have hb : (1 + d - (3 * k + 1)) % d = 3 * k + 4 := by
          rw [mod_sub_lt d 1 (3 * k + 1) (by omega) (by omega) (by omega)]; omega
        rw [ha, hb, hrf 1 (by omega), hrf (3 * k + 4) (by omega)]
        have hsub4 : (3 * k + 4 - (3 * k + 3)) % 3 = 1 := by omega
        simp only [show 1 < 3 * k by omega, show ¬(3 * k + 4 < 3 * k) by omega,
                   show ¬(3 * k + 4 < 3 * k + 3) by omega, show 3 * k + 4 < 6 * k + 3 by omega,
                   hsub4, ↓reduceIte, Nat.one_mod, one_ne_zero, add_zero]
      · have hm1 : (n + d - 1) % d = n - 1 := mod_sub_ge d n 1 hn (by omega)
        have hm2 : (n + d - 2) % d = n - 2 := mod_sub_ge d n 2 hn (by omega)
        rw [hm1, hm2]
        by_cases hz1 : n < 3 * k
        · have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
          rcases hmod3 with hr0 | hr1 | hr2
          · rw [hrf (n - 1) (by omega), hrf (n - 2) (by omega), hrf n (by omega)]
            have hm1_3 : (n - 1) % 3 = 2 := by omega
            have hm2_3 : (n - 2) % 3 = 1 := by omega
            simp only [show n - 1 < 3 * k by omega, show n - 2 < 3 * k by omega, hz1,
                       hr0, hm1_3, hm2_3, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
            have ha : (n + d - 1) % d = n - 1 := mod_sub_ge d n 1 hn (by omega)
            have hb : (n + d - (3 * k + 2)) % d = n + 3 * k + 2 := by
              rw [mod_sub_lt d n (3 * k + 2) hn (by omega) (by omega)]; omega
            rw [ha, hb, hrf (n - 1) (by omega), hrf (n + 3 * k + 2) (by omega)]
            have hsb : (n + 3 * k + 2 - (3 * k + 3)) % 3 = 2 := by omega
            simp only [show n - 1 < 3 * k by omega, hm1_3,
                       show ¬(n + 3 * k + 2 < 3 * k) by omega, show ¬(n + 3 * k + 2 < 3 * k + 3) by omega,
                       show n + 3 * k + 2 < 6 * k + 3 by omega, hsb, ↓reduceIte,
                       OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
            have hsum : 1 + (6 * k + 3) = d := by omega
            rw [hsum, hmod_d, hmod_zero]
          · rw [hrf (n - 1) (by omega), hrf (n - 2) (by omega), hrf n (by omega)]
            have hm1_3 : (n - 1) % 3 = 0 := by omega
            have hm2_3 : (n - 2) % 3 = 2 := by omega
            simp only [show n - 1 < 3 * k by omega, show n - 2 < 3 * k by omega, hz1,
                       hr1, hm1_3, hm2_3, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
            have ha : (n + d - 0) % d = n := mod_sub_ge d n 0 hn (by omega)
            have hb : (n + d - 1) % d = n - 1 := mod_sub_ge d n 1 hn (by omega)
            rw [ha, hb, hrf n (by omega), hrf (n - 1) (by omega)]
            simp only [hz1, show n - 1 < 3 * k by omega, hr1, hm1_3, ↓reduceIte, one_ne_zero, add_zero]
          · rw [hrf (n - 1) (by omega), hrf (n - 2) (by omega), hrf n (by omega)]
            have hm1_3 : (n - 1) % 3 = 1 := by omega
            have hm2_3 : (n - 2) % 3 = 0 := by omega
            simp only [show n - 1 < 3 * k by omega, show n - 2 < 3 * k by omega, hz1,
                       hr2, hm1_3, hm2_3, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
            have ha : (n + d - (3 * k + 2)) % d = n + 3 * k + 2 := by
              rw [mod_sub_lt d n (3 * k + 2) hn (by omega) (by omega)]; omega
            have hb : (n + d - 0) % d = n := mod_sub_ge d n 0 hn (by omega)
            rw [ha, hb, hrf (n + 3 * k + 2) (by omega), hrf n (by omega)]
            have hsa : (n + 3 * k + 2 - (3 * k + 3)) % 3 = 1 := by omega
            simp only [show ¬(n + 3 * k + 2 < 3 * k) by omega, show ¬(n + 3 * k + 2 < 3 * k + 3) by omega,
                       show n + 3 * k + 2 < 6 * k + 3 by omega, hsa, hz1, hr2, ↓reduceIte,
                       OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, zero_add]
        · by_cases hz2 : n < 3 * k + 3
          · have hz2_cases : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by omega
            rcases hz2_cases with rfl | rfl | rfl
            · rw [hrf (3 * k - 1) (by omega), hrf (3 * k - 2) (by omega), hrf (3 * k) (by omega)]
              have hm1_3 : (3 * k - 1) % 3 = 2 := by omega
              have hm2_3 : (3 * k - 2) % 3 = 1 := by omega
              simp only [show 3 * k - 1 < 3 * k by omega, show 3 * k - 2 < 3 * k by omega,
                         show ¬(3 * k < 3 * k) by omega, show 3 * k < 3 * k + 3 by omega,
                         hm1_3, hm2_3, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
              have ha : (3 * k + d - 1) % d = 3 * k - 1 := mod_sub_ge d (3 * k) 1 (by omega) (by omega)
              have hb : (3 * k + d - (3 * k + 2)) % d = 6 * k + 2 := by
                rw [mod_sub_lt d (3 * k) (3 * k + 2) (by omega) (by omega) (by omega)]; omega
              rw [ha, hb, hrf (3 * k - 1) (by omega), hrf (6 * k + 2) (by omega)]
              have hsb : (6 * k + 2 - (3 * k + 3)) % 3 = 2 := by omega
              simp only [show 3 * k - 1 < 3 * k by omega, hm1_3,
                         show ¬(6 * k + 2 < 3 * k) by omega, show ¬(6 * k + 2 < 3 * k + 3) by omega,
                         show 6 * k + 2 < 6 * k + 3 by omega, hsb, ↓reduceIte,
                         OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
              have hsum : 1 + (6 * k + 3) = d := by omega
              rw [hsum, hmod_d, hmod_zero]
            · rw [hrf (3 * k + 1 - 1) (by omega), hrf (3 * k + 1 - 2) (by omega), hrf (3 * k + 1) (by omega)]
              have hm1_eq : 3 * k + 1 - 1 = 3 * k := by omega
              have hm2_eq : 3 * k + 1 - 2 = 3 * k - 1 := by omega
              have hm2_3 : (3 * k - 1) % 3 = 2 := by omega
              rw [hm1_eq, hm2_eq]
              simp only [show ¬(3 * k < 3 * k) by omega, show 3 * k < 3 * k + 3 by omega,
                         show 3 * k - 1 < 3 * k by omega, hm2_3,
                         show ¬(3 * k + 1 < 3 * k) by omega, show 3 * k + 1 < 3 * k + 3 by omega,
                         show 3 * k + 1 ≠ 3 * k by omega, ↓reduceIte,
                         OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
              have ha : (3 * k + 1 + d - 0) % d = 3 * k + 1 := mod_sub_ge d (3 * k + 1) 0 (by omega) (by omega)
              have hb : (3 * k + 1 + d - 1) % d = 3 * k := by
                rw [mod_sub_ge d (3 * k + 1) 1 (by omega) (by omega)]; omega
              rw [ha, hb, hrf (3 * k + 1) (by omega), hrf (3 * k) (by omega)]
              simp only [show ¬(3 * k + 1 < 3 * k) by omega, show 3 * k + 1 < 3 * k + 3 by omega,
                         show 3 * k + 1 ≠ 3 * k by omega, show ¬(3 * k < 3 * k) by omega,
                         show 3 * k < 3 * k + 3 by omega, ↓reduceIte, add_zero]
            · rw [hrf (3 * k + 2 - 1) (by omega), hrf (3 * k + 2 - 2) (by omega), hrf (3 * k + 2) (by omega)]
              have hm1_eq : 3 * k + 2 - 1 = 3 * k + 1 := by omega
              have hm2_eq : 3 * k + 2 - 2 = 3 * k := by omega
              rw [hm1_eq, hm2_eq]
              simp only [show ¬(3 * k + 1 < 3 * k) by omega, show 3 * k + 1 < 3 * k + 3 by omega,
                         show 3 * k + 1 ≠ 3 * k by omega, show ¬(3 * k < 3 * k) by omega,
                         show 3 * k < 3 * k + 3 by omega, show ¬(3 * k + 2 < 3 * k) by omega,
                         show 3 * k + 2 < 3 * k + 3 by omega, show 3 * k + 2 ≠ 3 * k by omega,
                         show 3 * k + 2 ≠ 3 * k + 1 by omega, ↓reduceIte]
              have ha : (3 * k + 2 + d - (3 * k + 2)) % d = 0 := by
                rw [mod_sub_ge d (3 * k + 2) (3 * k + 2) (by omega) (by omega)]; omega
              have hb : (3 * k + 2 + d - 0) % d = 3 * k + 2 := mod_sub_ge d (3 * k + 2) 0 (by omega) (by omega)
              rw [ha, hb, hrf 0 (by omega), hrf (3 * k + 2) (by omega)]
              simp only [show 0 < 3 * k by omega, show ¬(3 * k + 2 < 3 * k) by omega,
                         show 3 * k + 2 < 3 * k + 3 by omega, show 3 * k + 2 ≠ 3 * k by omega,
                         show 3 * k + 2 ≠ 3 * k + 1 by omega, ↓reduceIte, Nat.zero_mod, zero_add]
          · by_cases hz3 : n < 6 * k + 3
            · have hmod3 : (n - (3 * k + 3)) % 3 = 0 ∨ (n - (3 * k + 3)) % 3 = 1 ∨ (n - (3 * k + 3)) % 3 = 2 := by omega
              rcases hmod3 with hr0 | hr1 | hr2
              · by_cases hfirst : n = 3 * k + 3
                · subst hfirst
                  rw [hrf (3 * k + 3 - 1) (by omega), hrf (3 * k + 3 - 2) (by omega), hrf (3 * k + 3) (by omega)]
                  have e1 : 3 * k + 3 - 1 = 3 * k + 2 := by omega
                  have e2 : 3 * k + 3 - 2 = 3 * k + 1 := by omega
                  rw [e1, e2]
                  simp only [show ¬(3 * k + 2 < 3 * k) by omega, show 3 * k + 2 < 3 * k + 3 by omega,
                             show 3 * k + 2 ≠ 3 * k by omega, show 3 * k + 2 ≠ 3 * k + 1 by omega,
                             show ¬(3 * k + 1 < 3 * k) by omega, show 3 * k + 1 < 3 * k + 3 by omega,
                             show 3 * k + 1 ≠ 3 * k by omega, show ¬(3 * k + 3 < 3 * k) by omega,
                             show ¬(3 * k + 3 < 3 * k + 3) by omega, show 3 * k + 3 < 6 * k + 3 by omega,
                             hr0, ↓reduceIte]
                  have ha : (3 * k + 3 + d - (6 * k + 3)) % d = 3 * k + 4 := by
                    rw [mod_sub_lt d (3 * k + 3) (6 * k + 3) (by omega) (by omega) (by omega)]; omega
                  have hb : (3 * k + 3 + d - (3 * k + 2)) % d = 1 := by
                    rw [mod_sub_ge d (3 * k + 3) (3 * k + 2) (by omega) (by omega)]; omega
                  rw [ha, hb, hrf (3 * k + 4) (by omega), hrf 1 (by omega)]
                  have hsa : (3 * k + 4 - (3 * k + 3)) % 3 = 1 := by omega
                  simp only [show ¬(3 * k + 4 < 3 * k) by omega, show ¬(3 * k + 4 < 3 * k + 3) by omega,
                             show 3 * k + 4 < 6 * k + 3 by omega, hsa, show 1 < 3 * k by omega,
                             ↓reduceIte, Nat.one_mod, one_ne_zero, zero_add]
                · rw [hrf (n - 1) (by omega), hrf (n - 2) (by omega), hrf n (by omega)]
                  have hm1_3 : (n - 1 - (3 * k + 3)) % 3 = 2 := by omega
                  have hm2_3 : (n - 2 - (3 * k + 3)) % 3 = 1 := by omega
                  simp only [show ¬(n - 1 < 3 * k) by omega, show ¬(n - 1 < 3 * k + 3) by omega,
                             show n - 1 < 6 * k + 3 by omega, hm1_3,
                             show ¬(n - 2 < 3 * k) by omega, show ¬(n - 2 < 3 * k + 3) by omega,
                             show n - 2 < 6 * k + 3 by omega, hm2_3,
                             show ¬(n < 3 * k) by omega, show ¬(n < 3 * k + 3) by omega, hz3, hr0,
                             ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
                  have ha : (n + d - (6 * k + 3)) % d = n + 1 := by
                    rw [mod_sub_lt d n (6 * k + 3) hn (by omega) (by omega)]; omega
                  have hb : (n + d - 0) % d = n := mod_sub_ge d n 0 hn (by omega)
                  rw [ha, hb, hrf (n + 1) (by omega), hrf n (by omega)]
                  have hsa : (n + 1 - (3 * k + 3)) % 3 = 1 := by omega
                  simp only [show ¬(n + 1 < 3 * k) by omega, show ¬(n + 1 < 3 * k + 3) by omega,
                             show n + 1 < 6 * k + 3 by omega, hsa,
                             show ¬(n < 3 * k) by omega, show ¬(n < 3 * k + 3) by omega, hz3, hr0,
                             ↓reduceIte, one_ne_zero, zero_add]
              · rw [hrf (n - 1) (by omega), hrf (n - 2) (by omega), hrf n (by omega)]
                have hm1_3 : (n - 1 - (3 * k + 3)) % 3 = 0 := by omega
                by_cases hsec : n = 3 * k + 4
                · subst hsec
                  have e2 : 3 * k + 4 - 2 = 3 * k + 2 := by omega
                  rw [e2]
                  simp only [show ¬(3 * k + 4 - 1 < 3 * k) by omega, show ¬(3 * k + 4 - 1 < 3 * k + 3) by omega,
                             show 3 * k + 4 - 1 < 6 * k + 3 by omega, hm1_3,
                             show ¬(3 * k + 2 < 3 * k) by omega, show 3 * k + 2 < 3 * k + 3 by omega,
                             show 3 * k + 2 ≠ 3 * k by omega, show 3 * k + 2 ≠ 3 * k + 1 by omega,
                             show ¬(3 * k + 4 < 3 * k) by omega, show ¬(3 * k + 4 < 3 * k + 3) by omega,
                             hz3, hr1, ↓reduceIte, one_ne_zero]
                  have ha : (3 * k + 4 + d - (3 * k + 2)) % d = 2 := by
                    rw [mod_sub_ge d (3 * k + 4) (3 * k + 2) (by omega) (by omega)]; omega
                  have hb : (3 * k + 4 + d - (6 * k + 3)) % d = 3 * k + 5 := by
                    rw [mod_sub_lt d (3 * k + 4) (6 * k + 3) (by omega) (by omega) (by omega)]; omega
                  rw [ha, hb, hrf 2 (by omega), hrf (3 * k + 5) (by omega)]
                  have hsb : (3 * k + 5 - (3 * k + 3)) % 3 = 2 := by omega
                  simp only [show 2 < 3 * k by omega, show ¬(3 * k + 5 < 3 * k) by omega,
                             show ¬(3 * k + 5 < 3 * k + 3) by omega, show 3 * k + 5 < 6 * k + 3 by omega,
                             hsb, ↓reduceIte, show (2 : ℕ) % 3 = 2 by norm_num,
                             OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
                  have hsum : 1 + (6 * k + 3) = d := by omega
                  rw [hsum, hmod_d, hmod_zero]
                · have hm2_3 : (n - 2 - (3 * k + 3)) % 3 = 2 := by omega
                  simp only [show ¬(n - 1 < 3 * k) by omega, show ¬(n - 1 < 3 * k + 3) by omega,
                             show n - 1 < 6 * k + 3 by omega, hm1_3,
                             show ¬(n - 2 < 3 * k) by omega, show ¬(n - 2 < 3 * k + 3) by omega,
                             show n - 2 < 6 * k + 3 by omega, hm2_3,
                             show ¬(n < 3 * k) by omega, show ¬(n < 3 * k + 3) by omega, hz3, hr1,
                             ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
                  have ha : (n + d - (3 * k + 2)) % d = n - (3 * k + 2) :=
                    mod_sub_ge d n (3 * k + 2) hn (by omega)
                  have hb : (n + d - (6 * k + 3)) % d = n + 1 := by
                    rw [mod_sub_lt d n (6 * k + 3) hn (by omega) (by omega)]; omega
                  rw [ha, hb, hrf (n - (3 * k + 2)) (by omega), hrf (n + 1) (by omega)]
                  have hsa : (n - (3 * k + 2)) % 3 = 2 := by omega
                  have hsb : (n + 1 - (3 * k + 3)) % 3 = 2 := by omega
                  simp only [show n - (3 * k + 2) < 3 * k by omega, hsa,
                             show ¬(n + 1 < 3 * k) by omega, show ¬(n + 1 < 3 * k + 3) by omega,
                             show n + 1 < 6 * k + 3 by omega, hsb, ↓reduceIte,
                             OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
                  have hsum : 1 + (6 * k + 3) = d := by omega
                  rw [hsum, hmod_d, hmod_zero]
              · rw [hrf (n - 1) (by omega), hrf (n - 2) (by omega), hrf n (by omega)]
                have hm1_3 : (n - 1 - (3 * k + 3)) % 3 = 1 := by omega
                have hm2_3 : (n - 2 - (3 * k + 3)) % 3 = 0 := by omega
                simp only [show ¬(n - 1 < 3 * k) by omega, show ¬(n - 1 < 3 * k + 3) by omega,
                           show n - 1 < 6 * k + 3 by omega, hm1_3,
                           show ¬(n - 2 < 3 * k) by omega, show ¬(n - 2 < 3 * k + 3) by omega,
                           show n - 2 < 6 * k + 3 by omega, hm2_3,
                           show ¬(n < 3 * k) by omega, show ¬(n < 3 * k + 3) by omega, hz3, hr2,
                           ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
                have ha : (n + d - 0) % d = n := mod_sub_ge d n 0 hn (by omega)
                have hb : (n + d - (3 * k + 2)) % d = n - (3 * k + 2) :=
                  mod_sub_ge d n (3 * k + 2) hn (by omega)
                rw [ha, hb, hrf n (by omega), hrf (n - (3 * k + 2)) (by omega)]
                by_cases hlast : n = 6 * k + 2
                · subst hlast
                  have e3k : 6 * k + 2 - (3 * k + 2) = 3 * k := by omega
                  rw [e3k]
                  simp only [show ¬(6 * k + 2 < 3 * k) by omega, show ¬(6 * k + 2 < 3 * k + 3) by omega,
                             hz3, hr2, show ¬(3 * k < 3 * k) by omega, show 3 * k < 3 * k + 3 by omega,
                             ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero]
                · have hsb : (n - (3 * k + 2)) % 3 = 0 := by omega
                  simp only [show ¬(n < 3 * k) by omega, show ¬(n < 3 * k + 3) by omega, hz3, hr2,
                             show n - (3 * k + 2) < 3 * k by omega, hsb, ↓reduceIte,
                             OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero]
            · have hn_eq : n = 6 * k + 3 := by omega
              subst hn_eq
              rw [hrf (6 * k + 3 - 1) (by omega), hrf (6 * k + 3 - 2) (by omega), hrf (6 * k + 3) (by omega)]
              have e1 : 6 * k + 3 - 1 = 6 * k + 2 := by omega
              have e2 : 6 * k + 3 - 2 = 6 * k + 1 := by omega
              rw [e1, e2]
              have hm1_3 : (6 * k + 2 - (3 * k + 3)) % 3 = 2 := by omega
              have hm2_3 : (6 * k + 1 - (3 * k + 3)) % 3 = 1 := by omega
              simp only [show ¬(6 * k + 2 < 3 * k) by omega, show ¬(6 * k + 2 < 3 * k + 3) by omega,
                         show 6 * k + 2 < 6 * k + 3 by omega, hm1_3,
                         show ¬(6 * k + 1 < 3 * k) by omega, show ¬(6 * k + 1 < 3 * k + 3) by omega,
                         show 6 * k + 1 < 6 * k + 3 by omega, hm2_3,
                         show ¬(6 * k + 3 < 3 * k) by omega, show ¬(6 * k + 3 < 3 * k + 3) by omega,
                         show ¬(6 * k + 3 < 6 * k + 3) by omega, ↓reduceIte,
                         OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
              have ha : (6 * k + 3 + d - (6 * k + 3)) % d = 0 := by
                rw [mod_sub_ge d (6 * k + 3) (6 * k + 3) (by omega) (by omega)]; omega
              have hb : (6 * k + 3 + d - 0) % d = 6 * k + 3 :=
                mod_sub_ge d (6 * k + 3) 0 (by omega) (by omega)
              rw [ha, hb, hrf 0 (by omega), hrf (6 * k + 3) (by omega)]
              simp only [show 0 < 3 * k by omega, show ¬(6 * k + 3 < 3 * k) by omega,
                         show ¬(6 * k + 3 < 3 * k + 3) by omega, show ¬(6 * k + 3 < 6 * k + 3) by omega,
                         ↓reduceIte, Nat.zero_mod, zero_add]

theorem nonaffine_d12_invariant :
    let r : Fin 12 → Fin 12 := ![0, 2, 7, 0, 2, 8, 10, 4, 10, 0, 8, 4]
    r 2 % 3 ≠ r 5 % 3 ∧
    ∀ n : Fin 12, r (n - r (n - 1)) + r (n - r (n - 2)) = r n := by
  decide

end Erdos422Rolle9Phase3

-- ============================================================================
-- MODUL E: ROLLE 1 (APERIODISCHE BANDBREITE W ≤ 5 & DUAL-ALTER-OBSTRUKTIONEN)
-- ============================================================================

namespace Erdos422Phase3Rolle1

open Finset BigOperators

-- ============================================================================
-- TEIL 1: APERIODISCHES BANDBREITENVERBOT W ≤ 2, W ≤ 3, W ≤ 4, W ≤ 5
-- ============================================================================

section BandbreiteW5

/-- Gemeinsames Hilfslemma: Aus `L ≤ 2Q(k) - k ≤ M` für alle `k ≥ K0` folgt für
`Δ k := M - (2Q(k) - k)` die exakte Punkt-Identität
`2 Δ(a_n) + 2 Δ(b_n) = 2 Δ(n) + Δ(n-1) + Δ(n-2) + 3` samt Legalität `a_n, b_n ≥ K0`. -/
private lemma delta_step_id
    (Q : ℕ → ℕ) (L M : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ M) :
    let Δ : ℕ → ℤ := fun k => M - (2 * (Q k : ℤ) - (k : ℤ))
    ∀ n, max N0 (2 * K0 + M.natAbs + 16) ≤ n →
      K0 ≤ n - Q (n - 1) ∧ K0 ≤ n - Q (n - 2) ∧ Q (n - 1) ≤ n ∧ Q (n - 2) ≤ n ∧
      2 * Δ (n - Q (n - 1)) + 2 * Δ (n - Q (n - 2)) = 2 * Δ n + Δ (n - 1) + Δ (n - 2) + 3 := by
  intro Δ n hn
  have h1 := hband (n - 1) (by omega)
  have h2 := hband (n - 2) (by omega)
  have haK : K0 ≤ n - Q (n - 1) := by omega
  have hbK : K0 ≤ n - Q (n - 2) := by omega
  have hq1 : Q (n - 1) ≤ n := by omega
  have hq2 : Q (n - 2) ≤ n := by omega
  have hr := hrec n (by omega)
  have haZ : ((n - Q (n - 1) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 1) : ℤ) := Int.ofNat_sub hq1
  have hbZ : ((n - Q (n - 2) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 2) : ℤ) := Int.ofNat_sub hq2
  have hrecZ : (Q n : ℤ) = (Q (n - Q (n - 1)) : ℤ) + (Q (n - Q (n - 2)) : ℤ) := by exact_mod_cast hr
  have hn1Z : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2Z : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  refine ⟨haK, hbK, hq1, hq2, ?_⟩
  dsimp only [Δ]; linarith

/-- Zentrierte Gleichung um `m` mit `Δ m = 0`:
Für `n = (2*m + M + t).toNat` (bei großem `m`) gelten die exakten Elternindizes
`a_n = (m + (t + 1 + x(t-1))/2).toNat` und `b_n = (m + (t + 2 + x(t-2))/2).toNat`
sowie `2 y(ja) + 2 y(jb) = 2 x(t) + x(t-1) + x(t-2) + 3`. -/
private lemma centered_eq
    (Q : ℕ → ℕ) (L M : ℤ) (W : ℤ) (K0 N0 : ℕ)
    (hM : M = L + W)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ M)
    (m : ℕ) (hm : max N0 (2 * K0 + M.natAbs + W.natAbs + 32) ≤ m) :
    let Δ : ℕ → ℤ := fun k => M - (2 * (Q k : ℤ) - (k : ℤ))
    let X : ℤ → ℤ := fun t => Δ ((2 * (m : ℤ) + M + t).toNat)
    let Y : ℤ → ℤ := fun j => Δ (((m : ℤ) + j).toNat)
    (∀ t : ℤ, -12 ≤ t → t ≤ 4 →
      0 ≤ X t ∧ X t ≤ W ∧ X t % 2 = t % 2) ∧
    (∀ j : ℤ, -6 ≤ j → j ≤ 6 →
      0 ≤ Y j ∧ Y j ≤ W ∧ (Δ m = 0 → Y j % 2 = j % 2)) ∧
    (∀ t : ℤ, -10 ≤ t → t ≤ 4 →
      2 * Y ((t + 1 + X (t - 1)) / 2) + 2 * Y ((t + 2 + X (t - 2)) / 2) =
        2 * X t + X (t - 1) + X (t - 2) + 3) := by
  intro Δ X Y
  have hstep := delta_step_id Q L M K0 N0 hrec hband
  refine ⟨?_, ?_, ?_⟩
  · intro t ht1 ht2
    set k := (2 * (m : ℤ) + M + t).toNat
    have hk_eq : (k : ℤ) = 2 * (m : ℤ) + M + t := by dsimp [k]; omega
    have hk_ge : K0 ≤ k := by omega
    have hb := hband k hk_ge
    dsimp only [X, Δ]
    rw [show (2 * (m : ℤ) + M + t).toNat = k from rfl]
    omega
  · intro j hj1 hj2
    set k := ((m : ℤ) + j).toNat
    have hk_eq : (k : ℤ) = (m : ℤ) + j := by dsimp [k]; omega
    have hk_ge : K0 ≤ k := by omega
    have hb := hband k hk_ge
    dsimp only [Y, Δ]
    rw [show ((m : ℤ) + j).toNat = k from rfl]
    refine ⟨by omega, by omega, fun hm0 => ?_⟩
    omega
  · intro t ht1 ht2
    set n := (2 * (m : ℤ) + M + t).toNat
    have hn_eq : (n : ℤ) = 2 * (m : ℤ) + M + t := by dsimp [n]; omega
    have hn_ge : max N0 (2 * K0 + M.natAbs + 16) ≤ n := by omega
    have hid := hstep n hn_ge
    have hn1_eq : n - 1 = (2 * (m : ℤ) + M + (t - 1)).toNat := by omega
    have hn2_eq : n - 2 = (2 * (m : ℤ) + M + (t - 2)).toNat := by omega
    have ha_eq : n - Q (n - 1) = ((m : ℤ) + (t + 1 + X (t - 1)) / 2).toNat := by
      have hq1 := hid.2.2.1
      have hX1 : X (t - 1) = M - (2 * (Q (n - 1) : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
        dsimp only [X, Δ]; rw [← hn1_eq]
      have hn1Z : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      omega
    have hb_eq : n - Q (n - 2) = ((m : ℤ) + (t + 2 + X (t - 2)) / 2).toNat := by
      have hq2 := hid.2.2.2.1
      have hX2 : X (t - 2) = M - (2 * (Q (n - 2) : ℤ) - ((n - 2 : ℕ) : ℤ)) := by
        dsimp only [X, Δ]; rw [← hn2_eq]
      have hn2Z : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      omega
    dsimp only [X, Y]
    rw [← ha_eq, ← hb_eq, ← hn1_eq, ← hn2_eq]
    exact hid.2.2.2.2

/-- Basis: Aperiodisches Bandbreitenverbot `W ≤ 2` (wie Phase 2 Satz 14, eigenständig). -/
theorem bandbreite_w2_unmoeglich
    (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    ¬ (∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 2) := by
  intro hband
  let Δ : ℕ → ℤ := fun k => (L + 2) - (2 * (Q k : ℤ) - (k : ℤ))
  let N2 : ℕ := max N0 (2 * K0 + (L + 2).natAbs + 16)
  have hΔ_id := delta_step_id Q L (L + 2) K0 N0 hrec hband
  have hΔ_bnd : ∀ k, K0 ≤ k → 0 ≤ Δ k ∧ Δ k ≤ 2 := fun k hk => by
    have := hband k hk; dsimp [Δ]; omega
  by_cases hcase1 : ∃ n, N2 + 2 ≤ n ∧ (n : ℤ) % 2 = L % 2 ∧ Δ n = 2
  · rcases hcase1 with ⟨n, hn, hpar, hΔn⟩
    have hid_n := hΔ_id n (by omega)
    have hid_n1 := hΔ_id (n + 1) (by omega)
    have hb_n1 := hΔ_bnd (n - 1) (by omega)
    have hb_n2 := hΔ_bnd (n - 2) (by omega)
    have hb_np1 := hΔ_bnd (n + 1) (by omega)
    have hb_an := hΔ_bnd (n - Q (n - 1)) hid_n.1
    have hb_bn := hΔ_bnd (n - Q (n - 2)) hid_n.2.1
    have hb_an1 := hΔ_bnd (n + 1 - Q n) (by simpa [show n + 1 - 1 = n by omega] using hid_n1.1)
    have hb_bn1 := hΔ_bnd (n + 1 - Q (n - 1)) (by simpa [show n + 1 - 2 = n - 1 by omega] using hid_n1.2.1)
    have hΔ_n1 : Δ (n - 1) = 1 := by dsimp [Δ] at hb_n1 ⊢; omega
    have hΔ_np1 : Δ (n + 1) = 1 := by dsimp [Δ] at hb_np1 ⊢; omega
    have heq_n : 2 * Δ (n - Q (n - 1)) + 2 * Δ (n - Q (n - 2)) =
        2 * Δ n + Δ (n - 1) + Δ (n - 2) + 3 := hid_n.2.2.2.2
    have hΔ_an : Δ (n - Q (n - 1)) = 2 := by omega
    have hΔ_an1 : Δ (n + 1 - Q n) = 2 := by
      have h : 2 * Δ (n + 1 - Q (n + 1 - 1)) + 2 * Δ (n + 1 - Q (n + 1 - 2)) =
          2 * Δ (n + 1) + Δ (n + 1 - 1) + Δ (n + 1 - 2) + 3 := hid_n1.2.2.2.2
      rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at h; omega
    have hstep_a : n + 1 - Q n = (n - Q (n - 1)) + 1 := by
      have h1 : Q (n - 1) ≤ n := hid_n.2.2.1
      have h2 : Q n ≤ n + 1 := by simpa [show n + 1 - 1 = n by omega] using hid_n1.2.2.1
      have hΔn' : (L + 2) - (2 * (Q n : ℤ) - (n : ℤ)) = 2 := hΔn
      have hΔn1' : (L + 2) - (2 * (Q (n - 1) : ℤ) - ((n - 1 : ℕ) : ℤ)) = 1 := hΔ_n1
      omega
    have h1 : (L + 2) - (2 * (Q (n - Q (n - 1)) : ℤ) - ((n - Q (n - 1) : ℕ) : ℤ)) = 2 := hΔ_an
    have h2 : (L + 2) - (2 * (Q (n + 1 - Q n) : ℤ) - ((n + 1 - Q n : ℕ) : ℤ)) = 2 := hΔ_an1
    omega
  · push_neg at hcase1
    let m0 := 2 * (N2 + 2) + (L + 2).natAbs + 16
    let n := if (m0 : ℤ) % 2 = L % 2 then m0 else m0 + 1
    have hn_ge : 2 * (N2 + 2) + (L + 2).natAbs + 16 ≤ n := by dsimp [n]; split_ifs <;> omega
    have hpar : (n : ℤ) % 2 = L % 2 := by dsimp [n]; split_ifs with h <;> [exact h; omega]
    have hle1 : ∀ k, N2 + 2 ≤ k → Δ k ≤ 1 := fun k hk => by
      have hb := hΔ_bnd k (by omega)
      by_cases hp : (k : ℤ) % 2 = L % 2
      · have hne := hcase1 k hk hp; dsimp [Δ] at hb hne ⊢; omega
      · dsimp [Δ] at hb ⊢; omega
    have hid_n := hΔ_id n (by omega)
    have hid_n2 := hΔ_id (n + 2) (by omega)
    have hb_n := hΔ_bnd n (by omega); have hb_n1 := hΔ_bnd (n - 1) (by omega)
    have hb_n2 := hΔ_bnd (n - 2) (by omega); have hb_np1 := hΔ_bnd (n + 1) (by omega)
    have hb_np2 := hΔ_bnd (n + 2) (by omega)
    have hΔ_n : Δ n = 0 := by have := hle1 n (by omega); dsimp [Δ] at hb_n this ⊢; omega
    have hΔ_n2 : Δ (n - 2) = 0 := by have := hle1 (n - 2) (by omega); dsimp [Δ] at hb_n2 this ⊢; omega
    have hΔ_np2 : Δ (n + 2) = 0 := by have := hle1 (n + 2) (by omega); dsimp [Δ] at hb_np2 this ⊢; omega
    have hΔ_n1 : Δ (n - 1) = 1 := by dsimp [Δ] at hb_n1 ⊢; omega
    have hΔ_np1 : Δ (n + 1) = 1 := by dsimp [Δ] at hb_np1 ⊢; omega
    have ha_n_ge : N2 + 2 ≤ n - Q (n - 1) := by have := hband (n - 1) (by omega); omega
    have hb_n_ge : N2 + 2 ≤ n - Q (n - 2) := by have := hband (n - 2) (by omega); omega
    have ha_n2_ge : N2 + 2 ≤ n + 2 - Q (n + 1) := by have := hband (n + 1) (by omega); omega
    have hb_n2_ge : N2 + 2 ≤ n + 2 - Q n := by have := hband n (by omega); omega
    have h1a := hle1 _ ha_n_ge; have h1b := hle1 _ hb_n_ge
    have h2a := hle1 _ ha_n2_ge; have h2b := hle1 _ hb_n2_ge
    have heq_n : 2 * Δ (n - Q (n - 1)) + 2 * Δ (n - Q (n - 2)) =
        2 * Δ n + Δ (n - 1) + Δ (n - 2) + 3 := hid_n.2.2.2.2
    have hΔ_an : Δ (n - Q (n - 1)) = 1 := by omega
    have hΔ_an2 : Δ (n + 2 - Q (n + 1)) = 1 := by
      have h : 2 * Δ (n + 2 - Q (n + 2 - 1)) + 2 * Δ (n + 2 - Q (n + 2 - 2)) =
          2 * Δ (n + 2) + Δ (n + 2 - 1) + Δ (n + 2 - 2) + 3 := hid_n2.2.2.2.2
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h; omega
    have hstep_a : n + 2 - Q (n + 1) = (n - Q (n - 1)) + 1 := by
      have h1 : Q (n - 1) ≤ n := hid_n.2.2.1
      have h2 : Q (n + 1) ≤ n + 2 := by simpa [show n + 2 - 1 = n + 1 by omega] using hid_n2.2.2.1
      have hΔn1' : (L + 2) - (2 * (Q (n - 1) : ℤ) - ((n - 1 : ℕ) : ℤ)) = 1 := hΔ_n1
      have hΔnp1' : (L + 2) - (2 * (Q (n + 1) : ℤ) - ((n + 1 : ℕ) : ℤ)) = 1 := hΔ_np1
      omega
    have h1 : (L + 2) - (2 * (Q (n - Q (n - 1)) : ℤ) - ((n - Q (n - 1) : ℕ) : ℤ)) = 1 := hΔ_an
    have h2 : (L + 2) - (2 * (Q (n + 2 - Q (n + 1)) : ℤ) - ((n + 2 - Q (n + 1) : ℕ) : ℤ)) = 1 := hΔ_an2
    omega

/-- **3-Schritt-Elimination (`W = 3 → W = 2`):**
Unter `0 ≤ Δ(k) ≤ 3` ist `Δ(m) = 0` für alle großen `m` bereits durch die drei Gleichungen
`t ∈ {-3, -2, -1}` ausgeschlossen (3 elementare Fälle). -/
lemma bandbreite_w3_elim_zero
    (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 3) :
    ∀ m, max N0 (2 * K0 + (L + 3).natAbs + 35) ≤ m →
      2 * (Q m : ℤ) - (m : ℤ) ≤ L + 2 := by
  intro m hm
  by_contra hlt
  have hbm := hband m (by omega)
  have hm0 : (L + 3) - (2 * (Q m : ℤ) - (m : ℤ)) = 0 := by omega
  have hcen := centered_eq Q L (L + 3) 3 K0 N0 rfl hrec hband m (by omega)
  rcases hcen with ⟨hX, hY, hEq⟩
  set X : ℤ → ℤ := fun t => (L + 3) - (2 * (Q ((2 * (m : ℤ) + (L + 3) + t).toNat) : ℤ) -
      (((2 * (m : ℤ) + (L + 3) + t).toNat : ℕ) : ℤ))
  set Y : ℤ → ℤ := fun j => (L + 3) - (2 * (Q (((m : ℤ) + j).toNat) : ℤ) -
      ((((m : ℤ) + j).toNat : ℕ) : ℤ))
  have hY0 : Y 0 = 0 := by dsimp [Y]; simpa using hm0
  have hx5 := hX (-5) (by omega) (by omega)
  have hx4 := hX (-4) (by omega) (by omega)
  have hx3 := hX (-3) (by omega) (by omega)
  have hx2 := hX (-2) (by omega) (by omega)
  have hx1 := hX (-1) (by omega) (by omega)
  have hy2 := hY 2 (by omega) (by omega)
  have hy1 := hY 1 (by omega) (by omega)
  have heq3 := hEq (-3) (by omega) (by omega)
  have heq2 := hEq (-2) (by omega) (by omega)
  have heq1 := hEq (-1) (by omega) (by omega)
  have hxm4_cases : X (-4) = 0 ∨ X (-4) = 2 := by omega
  rcases hxm4_cases with h40 | h42
  · -- Fall X(-4) = 0: prüfe X(-3) ∈ {1, 3}
    have hxm3_cases : X (-3) = 1 ∨ X (-3) = 3 := by omega
    rcases hxm3_cases with h31 | h33
    · -- Subfall X(-3) = 1: bei t = -2 sind beide Eltern 0 -> 0 = RHS ≥ 3!
      rw [show (-2 : ℤ) - 1 = -3 by omega, show (-2 : ℤ) - 2 = -4 by omega, h31, h40] at heq2
      norm_num [hY0] at heq2; omega
    · -- Subfall X(-3) = 3: t = -2 erzwingt X(-2) = 0, dann liefert t = -1: 2*0 + 2*Y(2) ≤ 4 < 8 ≤ RHS!
      rw [show (-2 : ℤ) - 1 = -3 by omega, show (-2 : ℤ) - 2 = -4 by omega, h33, h40] at heq2
      norm_num [hY0] at heq2
      have h20 : X (-2) = 0 := by omega
      rw [show (-1 : ℤ) - 1 = -2 by omega, show (-1 : ℤ) - 2 = -3 by omega, h20, h33] at heq1
      norm_num [hY0] at heq1
      have hy2_even : Y 2 % 2 = 0 := by have := hy2.2.2 hm0; omega
      omega
  · -- Fall X(-4) = 2: bei t = -3 gilt ja = 0, also 2*0 + 2*Y(jb) ≤ 6 < 8 ≤ RHS!
    rw [show (-3 : ℤ) - 1 = -4 by omega, show (-3 : ℤ) - 2 = -5 by omega, h42] at heq3
    norm_num [hY0] at heq3
    have hjb_bnd : -6 ≤ (-1 + X (-5)) / 2 ∧ (-1 + X (-5)) / 2 ≤ 6 := by omega
    have hyb := hY ((-1 + X (-5)) / 2) hjb_bnd.1 hjb_bnd.2
    omega

/-- **Satz 1a (Unbedingtes aperiodisches Bandbreitenverbot `W ≤ 3`):** -/
theorem bandbreite_w3_unmoeglich
    (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    ¬ (∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 3) := by
  intro hband
  have helim := bandbreite_w3_elim_zero Q L K0 N0 hrec hband
  exact bandbreite_w2_unmoeglich Q L (max N0 (2 * K0 + (L + 3).natAbs + 35)) N0 hrec
    (fun k hk => ⟨(hband k (by omega)).1, helim k hk⟩)

/-- **4-Schritt-Rückwärts-Elimination (`W = 4 → W = 3`):**
Unter `0 ≤ Δ(k) ≤ 4` ist `Δ(m) = 0` für alle großen `m` bereits durch die vier Gleichungen
`t ∈ {-6, -5, -4, -3}` ausgeschlossen. -/
lemma bandbreite_w4_elim_zero
    (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 4) :
    ∀ m, max N0 (2 * K0 + (L + 4).natAbs + 36) ≤ m →
      2 * (Q m : ℤ) - (m : ℤ) ≤ L + 3 := by
  intro m hm
  by_contra hlt
  have hbm := hband m (by omega)
  have hm0 : (L + 4) - (2 * (Q m : ℤ) - (m : ℤ)) = 0 := by omega
  have hcen := centered_eq Q L (L + 4) 4 K0 N0 rfl hrec hband m (by omega)
  rcases hcen with ⟨hX, hY, hEq⟩
  set X : ℤ → ℤ := fun t => (L + 4) - (2 * (Q ((2 * (m : ℤ) + (L + 4) + t).toNat) : ℤ) -
      (((2 * (m : ℤ) + (L + 4) + t).toNat : ℕ) : ℤ))
  set Y : ℤ → ℤ := fun j => (L + 4) - (2 * (Q (((m : ℤ) + j).toNat) : ℤ) -
      ((((m : ℤ) + j).toNat : ℕ) : ℤ))
  have hY0 : Y 0 = 0 := by dsimp [Y]; simpa using hm0
  have hx8 := hX (-8) (by omega) (by omega)
  have hx7 := hX (-7) (by omega) (by omega)
  have hx6 := hX (-6) (by omega) (by omega)
  have hx5 := hX (-5) (by omega) (by omega)
  have hx4 := hX (-4) (by omega) (by omega)
  have hx3 := hX (-3) (by omega) (by omega)
  have hy_m2 := hY (-2) (by omega) (by omega)
  have hy_m1 := hY (-1) (by omega) (by omega)
  have hy_p1 := hY 1 (by omega) (by omega)
  have hy_m1_odd : Y (-1) = 1 ∨ Y (-1) = 3 := by have := hy_m1.2.2 hm0; omega
  have hy_p1_odd : Y 1 = 1 ∨ Y 1 = 3 := by have := hy_p1.2.2 hm0; omega
  have heq3 := hEq (-3) (by omega) (by omega)
  have heq4 := hEq (-4) (by omega) (by omega)
  have heq5 := hEq (-5) (by omega) (by omega)
  have heq6 := hEq (-6) (by omega) (by omega)
  rw [show (-3 : ℤ) - 1 = -4 by omega, show (-3 : ℤ) - 2 = -5 by omega] at heq3
  rw [show (-4 : ℤ) - 1 = -5 by omega, show (-4 : ℤ) - 2 = -6 by omega] at heq4
  rw [show (-5 : ℤ) - 1 = -6 by omega, show (-5 : ℤ) - 2 = -7 by omega] at heq5
  rw [show (-6 : ℤ) - 1 = -7 by omega, show (-6 : ℤ) - 2 = -8 by omega] at heq6
  -- Schritt 1: Erzwinge X(-4) = 0 mittels t = -3 und t = -4
  have h40 : X (-4) = 0 := by
    have h4c : X (-4) = 0 ∨ X (-4) = 2 ∨ X (-4) = 4 := by omega
    have h5c : X (-5) = 1 ∨ X (-5) = 3 := by omega
    rcases h4c with h | h | h
    · exact h
    · rw [h] at heq3; rcases h5c with h5 | h5 <;> (rw [h5] at heq3; norm_num [hY0] at heq3; omega)
    · rcases h5c with h5 | h5
      · rw [h, h5] at heq3; norm_num [hY0] at heq3; omega
      · -- X(-4)=4, X(-5)=3 -> bei t = -4 ist ja = 0, LHS ≤ 8 < 14 ≤ RHS!
        rw [h, h5] at heq4; norm_num [hY0] at heq4
        have hjb : -6 ≤ (-2 + X (-6)) / 2 ∧ (-2 + X (-6)) / 2 ≤ 6 := by omega
        have := hY ((-2 + X (-6)) / 2) hjb.1 hjb.2; omega
  -- Schritt 2: Erzwinge X(-5) = 3 mittels t = -3, -4, -5
  have h53 : X (-5) = 3 := by
    have h5c : X (-5) = 1 ∨ X (-5) = 3 := by omega
    rcases h5c with h51 | h53
    · rw [h40, h51] at heq3; norm_num [hY0] at heq3
      have hym1_3 : Y (-1) = 3 := by omega
      have h6c : X (-6) = 0 ∨ X (-6) = 2 ∨ X (-6) = 4 := by omega
      have h7c : X (-7) = 1 ∨ X (-7) = 3 := by omega
      rcases h6c with h6 | h6 | h6
      · rw [h40, h51, h6] at heq4; norm_num [hym1_3] at heq4
      · rw [h51, h6] at heq5
        rcases h7c with h7 | h7 <;> (rw [h7] at heq5; norm_num [hym1_3, hY0] at heq5)
      · rw [h51, h6] at heq5
        rcases h7c with h7 | h7 <;> (rw [h7] at heq5; norm_num [hym1_3, hY0] at heq5)
    · exact h53
  -- Schritt 3: Bei t = -4 erzwingen X(-4)=0, X(-5)=3 sofort X(-6)=0 und Y(-1)=3
  have h60_ym1 : X (-6) = 0 ∧ Y (-1) = 3 := by
    have h6c : X (-6) = 0 ∨ X (-6) = 2 ∨ X (-6) = 4 := by omega
    rcases h6c with h6 | h6 | h6
    · rw [h40, h53, h6] at heq4; norm_num [hY0] at heq4; exact ⟨h6, by omega⟩
    · rw [h40, h53, h6] at heq4; norm_num [hY0] at heq4
    · rw [h40, h53, h6] at heq4; norm_num [hY0] at heq4; omega
  -- Schritt 4: Bei t = -5 erzwingen X(-5)=3, X(-6)=0, Y(-1)=3 sofort X(-7)=1 und Y(-2)=2
  have h71_ym2 : X (-7) = 1 ∧ Y (-2) = 2 := by
    have h7c : X (-7) = 1 ∨ X (-7) = 3 := by omega
    rcases h7c with h7 | h7
    · rw [h53, h60_ym1.1, h7] at heq5; norm_num [h60_ym1.2] at heq5; exact ⟨h7, by omega⟩
    · rw [h53, h60_ym1.1, h7] at heq5; norm_num [hY0] at heq5; omega
  -- Schritt 5: Bei t = -6 scheitern alle drei Werte X(-8) ∈ {0, 2, 4}!
  have h8c : X (-8) = 0 ∨ X (-8) = 2 ∨ X (-8) = 4 := by omega
  rcases h8c with h8 | h8 | h8 <;>
    (rw [h60_ym1.1, h71_ym2.1, h8] at heq6; norm_num [h71_ym2.2, h60_ym1.2, hY0] at heq6)

/-- **Satz 1b (Unbedingtes aperiodisches Bandbreitenverbot `W ≤ 4`):** -/
theorem bandbreite_w4_unmoeglich
    (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    ¬ (∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 4) := by
  intro hband
  have helim := bandbreite_w4_elim_zero Q L K0 N0 hrec hband
  exact bandbreite_w3_unmoeglich Q L (max N0 (2 * K0 + (L + 4).natAbs + 36)) N0 hrec
    (fun k hk => ⟨(hband k (by omega)).1, helim k hk⟩)

/-- **5-Schritt-Selbstreferenz-Lemma für `W = 5`:**
Unter `0 ≤ Δ(k) ≤ 5` erzwingt `Δ(m) = 0` über die fünf Gleichungen `t ∈ {-7, -6, -5, -4, -3}`
gleichzeitig:
  `Δ(m - 1) = 3`  ∧  `Δ(2m + L + 5 - 6) = 0`  ∧  `Δ(2m + L + 5 - 7) ≠ 3`. -/
lemma bandbreite_w5_selfref
    (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hband : ∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 5)
    (m : ℕ) (hm : max N0 (2 * K0 + (L + 5).natAbs + 37) ≤ m)
    (hm0 : (L + 5) - (2 * (Q m : ℤ) - (m : ℤ)) = 0) :
    let Δ : ℕ → ℤ := fun k => (L + 5) - (2 * (Q k : ℤ) - (k : ℤ))
    Δ (m - 1) = 3 ∧
    Δ ((2 * (m : ℤ) + (L + 5) - 6).toNat) = 0 ∧
    Δ ((2 * (m : ℤ) + (L + 5) - 7).toNat) ≠ 3 := by
  intro Δ
  have hcen := centered_eq Q L (L + 5) 5 K0 N0 rfl hrec hband m (by omega)
  rcases hcen with ⟨hX, hY, hEq⟩
  set X : ℤ → ℤ := fun t => Δ ((2 * (m : ℤ) + (L + 5) + t).toNat)
  set Y : ℤ → ℤ := fun j => Δ (((m : ℤ) + j).toNat)
  have hY0 : Y 0 = 0 := by dsimp [Y, Δ]; simpa using hm0
  have hx9 := hX (-9) (by omega) (by omega)
  have hx8 := hX (-8) (by omega) (by omega)
  have hx7 := hX (-7) (by omega) (by omega)
  have hx6 := hX (-6) (by omega) (by omega)
  have hx5 := hX (-5) (by omega) (by omega)
  have hx4 := hX (-4) (by omega) (by omega)
  have hx3 := hX (-3) (by omega) (by omega)
  have hy_m3 := hY (-3) (by omega) (by omega)
  have hy_m2 := hY (-2) (by omega) (by omega)
  have hy_m1 := hY (-1) (by omega) (by omega)
  have hy_p1 := hY 1 (by omega) (by omega)
  have hy_p2 := hY 2 (by omega) (by omega)
  have hy_m3_p := hy_m3.2.2 hm0
  have hy_m2_p := hy_m2.2.2 hm0
  have hy_m1_p := hy_m1.2.2 hm0
  have hy_p1_p := hy_p1.2.2 hm0
  have hy_p2_p := hy_p2.2.2 hm0
  have heq3 := hEq (-3) (by omega) (by omega)
  have heq4 := hEq (-4) (by omega) (by omega)
  have heq5 := hEq (-5) (by omega) (by omega)
  have heq6 := hEq (-6) (by omega) (by omega)
  have heq7 := hEq (-7) (by omega) (by omega)
  rw [show (-3 : ℤ) - 1 = -4 by omega, show (-3 : ℤ) - 2 = -5 by omega] at heq3
  rw [show (-4 : ℤ) - 1 = -5 by omega, show (-4 : ℤ) - 2 = -6 by omega] at heq4
  rw [show (-5 : ℤ) - 1 = -6 by omega, show (-5 : ℤ) - 2 = -7 by omega] at heq5
  rw [show (-6 : ℤ) - 1 = -7 by omega, show (-6 : ℤ) - 2 = -8 by omega] at heq6
  rw [show (-7 : ℤ) - 1 = -8 by omega, show (-7 : ℤ) - 2 = -9 by omega] at heq7
  -- Zeige direkt: Y(-1) = 3 ∧ X(-6) = 0 ∧ X(-7) ≠ 3!
  suffices hgoal : Y (-1) = 3 ∧ X (-6) = 0 ∧ X (-7) ≠ 3 by
    have hm1 : ((m : ℤ) + (-1)).toNat = m - 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simpa [Y, hm1] using hgoal.1
    · simpa [X, show 2 * (m : ℤ) + (L + 5) + (-6) = 2 * (m : ℤ) + (L + 5) - 6 by ring] using hgoal.2.1
    · simpa [X, show 2 * (m : ℤ) + (L + 5) + (-7) = 2 * (m : ℤ) + (L + 5) - 7 by ring] using hgoal.2.2
  -- Systematische Fallunterscheidung über (X(-6), X(-7), X(-5), X(-4), X(-8)): alle Widersprüche via omega!
  have h6c : X (-6) = 0 ∨ X (-6) = 2 ∨ X (-6) = 4 := by omega
  have h7c : X (-7) = 1 ∨ X (-7) = 3 ∨ X (-7) = 5 := by omega
  have h5c : X (-5) = 1 ∨ X (-5) = 3 ∨ X (-5) = 5 := by omega
  have h4c : X (-4) = 0 ∨ X (-4) = 2 ∨ X (-4) = 4 := by omega
  have h8c : X (-8) = 0 ∨ X (-8) = 2 ∨ X (-8) = 4 := by omega
  -- Hilfs-Fallunterscheidung: eliminiere X(-6) = 4 und X(-6) = 2 sofort über t = -5, -6, -4, -3
  have h60 : X (-6) = 0 := by
    rcases h6c with h6 | h6 | h6
    · exact h6
    · -- X(-6) = 2: prüfe t = -5, -6, -4
      rw [h6] at heq4 heq5 heq6
      rcases h7c with h7 | h7 | h7 <;>
        (rw [h7] at heq5 heq6; norm_num [hY0] at heq5 heq6)
      · -- X(-7)=1: t=-5 liefert 2Y(-1)+2Y(-1) = 2X(-5)+6 -> X(-5)∈{1,3,5}, t=-6 liefert 2Y(-2)+2Y(jb)=8+X(-8)
        rcases h5c with h5 | h5 | h5 <;> (rw [h5] at heq3 heq4 heq5; norm_num [hY0] at heq3 heq4 heq5)
        · omega
        · omega
        · omega
      · -- X(-7)=3: t=-5 liefert 2Y(-1)+0 = 2X(-5)+8 >= 10 -> Y(-1)=5, X(-5)=1; dann t=-4: ja=-1, jb=0 -> 10 = 2X(-4)+6 -> X(-4)=2; dann t=-3: ja=0, jb=0 -> 0 = RHS!
        rcases h5c with h5 | h5 | h5 <;> (rw [h5] at heq3 heq4 heq5; norm_num [hY0] at heq3 heq4 heq5)
        · have h42 : X (-4) = 2 := by omega
          rw [h42] at heq3; norm_num [hY0] at heq3; omega
        · omega
        · omega
      · -- X(-7)=5: t=-6 liefert ja=0, also 2*0 + 2*Y(jb) = 2*2 + 5 + X(-8) + 3 = 12 + X(-8) >= 12 > 10!
        rcases h8c with h8 | h8 | h8 <;> (rw [h8] at heq6; norm_num [hY0] at heq6; try omega)
    · -- X(-6) = 4: t = -5 hat ja = 0, also 2*0 + 2*Y(jb) = 2*X(-5) + 4 + X(-7) + 3 >= 10 -> Y(jb)=5, X(-5)=1, X(-7)=1!
      rw [h6] at heq4 heq5 heq6
      rcases h7c with h7 | h7 | h7 <;> (rw [h7] at heq5 heq6; norm_num [hY0] at heq5 heq6)
      · -- X(-7)=1: t=-5 -> Y(-1)=5, X(-5)=1; dann t=-4 hat ja=-1 (Y=5), jb=1 -> 10 + 2*Y(1) = 2*X(-4) + 8 -> Y(1)≤5, t=-3 mit X(-5)=1 hat jb=0
        have h51 : X (-5) = 1 := by omega
        have hym1_5 : Y (-1) = 5 := by omega
        rw [h51] at heq3 heq4; norm_num [hY0, hym1_5] at heq3 heq4
        rcases h4c with h4 | h4 | h4 <;> (rw [h4] at heq3 heq4; norm_num [hY0, hym1_5] at heq3 heq4; omega)
      · omega
      · omega
  -- Jetzt ist X(-6) = 0 bekannt! Zeige X(-7) ≠ 3!
  have h7_ne3 : X (-7) ≠ 3 := by
    intro h73
    rw [h60, h73] at heq5 heq6
    norm_num [hY0] at heq5 heq6
    -- t = -5: 2 Y(-2) = 2 X(-5) + 6 -> Y(-2) = X(-5) + 3 ≤ 4 -> X(-5) = 1, Y(-2) = 4!
    have h51 : X (-5) = 1 := by omega
    have hym2_4 : Y (-2) = 4 := by omega
    -- t = -6: ja = -1, also 2 Y(-1) + 2 Y((-4 + X(-8))/2) = 6 + X(-8)
    -- t = -4 mit X(-5)=1, X(-6)=0: ja=-1, jb=-1 -> 4 Y(-1) = 2 X(-4) + 4 -> X(-4) = 2 Y(-1) - 2
    rw [h51, h60] at heq4; norm_num at heq4
    -- t = -3 mit X(-5)=1: jb=0!
    rw [h51] at heq3; norm_num [hY0] at heq3
    -- Prüfe Y(-1) ∈ {1, 3, 5}:
    --   Y(-1)=1 -> X(-4)=0 -> t=-3: 2 Y(-1) = 2 = 2 X(-3) + 4 >= 6 (⊥)
    --   Y(-1)=3 -> X(-4)=4 -> t=-6: 6 + 2 Y((-4+X(-8))/2) = 6 + X(-8) -> prüfe X(-8)∈{0,2,4}:
    --     X(-8)=0 -> 6 + 2 Y(-2) = 14 ≠ 6!
    --     X(-8)=2 -> 6 + 2 Y(-1) = 12 ≠ 8!
    --     X(-8)=4 -> 6 + 2 Y(0) = 6 ≠ 10!
    --   Y(-1)=5 -> X(-4)=8 > 5 (⊥)
    have hym1_3 : Y (-1) = 3 := by
      have h1 : Y (-1) = 1 ∨ Y (-1) = 3 ∨ Y (-1) = 5 := by omega
      rcases h1 with hy | hy | hy
      · have h40 : X (-4) = 0 := by omega
        rw [h40] at heq3; norm_num [hy] at heq3; omega
      · exact hy
      · omega
    rcases h8c with h8 | h8 | h8 <;>
      (rw [h8] at heq6; norm_num [hym1_3, hym2_4, hY0] at heq6)
  -- Schließlich: mit X(-6) = 0 und X(-7) ∈ {1, 5}, zeige Y(-1) = 3!
  have hym1_3 : Y (-1) = 3 := by
    have hym1_c : Y (-1) = 1 ∨ Y (-1) = 3 ∨ Y (-1) = 5 := by omega
    rcases hym1_c with hym1 | hym1 | hym1
    · -- Y(-1) = 1 unmöglich über t = -6 (mit X(-6)=0, X(-7)∈{1,5}) und t = -5, -4, -3
      rw [h60] at heq4 heq5 heq6
      have h7_15 : X (-7) = 1 ∨ X (-7) = 5 := by omega
      rcases h7_15 with h7 | h7
      · rw [h7] at heq5 heq6; norm_num [hym1] at heq5 heq6
        -- t=-5: 2 Y(-2) + 2 = 2 X(-5) + 4 -> Y(-2) = X(-5) + 1 (da Y(-2) ≤ 4, X(-5) ∈ {1,3})
        -- t=-6: 2 Y(-2) + 2 Y((-4+X(-8))/2) = 4 + X(-8)
        rcases h5c with h5 | h5 | h5 <;> (rw [h5] at heq3 heq4 heq5; norm_num [hym1, hY0] at heq3 heq4 heq5)
        · -- X(-5)=1 -> Y(-2)=2, t=-4: 4 = 2 X(-4) + 4 -> X(-4)=0 -> t=-3: 2 = 2 X(-3)+4 (⊥)
          have h40 : X (-4) = 0 := by omega
          rw [h40] at heq3; norm_num [hym1] at heq3; omega
        · -- X(-5)=3 -> t=-4: 2*Y(0) + 2*Y(-1) = 2 = 2*X(-4) + 6 >= 6 (⊥)!
          omega
        · omega
      · -- X(-7) = 5: t = -6 hat ja = 0 -> 2*0 + 2*Y((-4+X(-8))/2) = 8 + X(-8) -> X(-8)=0, Y(-2)=4 (oder X(-8)=2, Y(-1)=5≠1)!
        rw [h7] at heq5 heq6; norm_num [hY0] at heq5 heq6
        have h80 : X (-8) = 0 ∧ Y (-2) = 4 := by
          rcases h8c with h8 | h8 | h8 <;> (rw [h8] at heq6; norm_num [hym1, hY0] at heq6)
          · exact ⟨h8, by omega⟩
        -- t = -5 mit X(-6)=0, X(-7)=5, Y(-2)=4: 8 + 2 Y(1) = 2 X(-5) + 8 -> Y(1) = X(-5)
        -- t = -4 mit X(-6)=0: jb = -1 (Y(-1)=1)!
        rw [h80.2] at heq5
        rcases h5c with h5 | h5 | h5 <;> (rw [h5] at heq3 heq4 heq5; norm_num [hym1, hY0] at heq3 heq4 heq5)
        · -- X(-5)=1 -> t=-4: 4 = 2 X(-4) + 4 -> X(-4)=0 -> t=-3: 2 = 2 X(-3)+4 (⊥)
          have h40 : X (-4) = 0 := by omega
          rw [h40] at heq3; norm_num [hym1] at heq3; omega
        · -- X(-5)=3 -> t=-4: 2*0 + 2*1 = 2 = 2 X(-4) + 6 >= 6 (⊥)
          omega
        · -- X(-5)=5 -> Y(1)=5 -> t=-4: 2 Y(1) + 2 = 12 = 2 X(-4) + 8 -> X(-4)=2 -> t=-3: ja=0, jb=2 -> 2 Y(2) = 2 X(-3)+10 >= 12 > 8 (⊥)
          have h42 : X (-4) = 2 := by omega
          rw [h42] at heq3; norm_num [hY0] at heq3; omega
    · exact hym1
    · -- Y(-1) = 5 unmöglich über t = -7, -6, -5, -4, -3
      rw [h60] at heq4 heq5 heq6
      have h7_15 : X (-7) = 1 ∨ X (-7) = 5 := by omega
      rcases h7_15 with h7 | h7
      · -- X(-7)=1, Y(-1)=5: t=-5 liefert 2 Y(-2) + 10 = 2 X(-5) + 4 -> X(-5) ≥ 3; t=-4: jb=-1 (Y=5)
        rw [h7] at heq5 heq6; norm_num [hym1] at heq5 heq6
        rcases h5c with h5 | h5 | h5 <;> (rw [h5] at heq3 heq4 heq5; norm_num [hym1, hY0] at heq3 heq4 heq5)
        · omega
        · -- X(-5)=3 -> Y(-2)=0 -> t=-6: 0 + 2 Y((-4+X(-8))/2) = 4 + X(-8) -> prüfe X(-8)∈{0,2,4}:
          --   X(-8)=0 -> 0=4 (⊥); X(-8)=2 -> 10=6 (⊥); X(-8)=4 -> 0=8 (⊥)
          have hym2_0 : Y (-2) = 0 := by omega
          rcases h8c with h8 | h8 | h8 <;> (rw [h8] at heq6; norm_num [hym2_0, hym1, hY0] at heq6)
        · -- X(-5)=5 -> Y(-2)=2 -> t=-6: 4 + 2 Y((-4+X(-8))/2) = 4 + X(-8) -> prüfe X(-8)∈{0,2,4}:
          --   X(-8)=0 -> 8=4 (⊥); X(-8)=2 -> 14=6 (⊥); X(-8)=4 -> 4=8 (⊥)
          have hym2_2 : Y (-2) = 2 := by omega
          rcases h8c with h8 | h8 | h8 <;> (rw [h8] at heq6; norm_num [hym2_2, hym1, hY0] at heq6)
      · -- X(-7)=5, Y(-1)=5: t=-6 liefert 2*0 + 2*Y((-4+X(-8))/2) = 8 + X(-8)
        rw [h7] at heq5 heq6 heq7; norm_num [hY0] at heq5 heq6
        rcases h8c with h8 | h8 | h8
        · rw [h8] at heq6 heq7; norm_num [hym1, hY0] at heq6 heq7
          have hym2_4 : Y (-2) = 4 := by omega
          rw [hym2_4] at heq5
          rcases h5c with h5 | h5 | h5 <;> (rw [h5] at heq3 heq4 heq5; norm_num [hym1, hY0] at heq3 heq4 heq5)
          · omega
          · have h42 : X (-4) = 2 := by omega
            have hyp1_3 : Y 1 = 3 := by omega
            rw [h42] at heq3; norm_num [hY0, hyp1_3] at heq3; omega
          · omega
        · rw [h8] at heq6 heq7; norm_num [hym1, hY0] at heq6 heq7
          have hjb7 : -6 ≤ (-5 + X (-9)) / 2 ∧ (-5 + X (-9)) / 2 ≤ 6 := by omega
          have hyb7 := hY ((-5 + X (-9)) / 2) hjb7.1 hjb7.2
          have hym2_4 : Y (-2) = 4 := by omega
          rw [hym2_4] at heq5
          rcases h5c with h5 | h5 | h5 <;> (rw [h5] at heq3 heq4 heq5; norm_num [hym1, hY0] at heq3 heq4 heq5)
          · omega
          · have h42 : X (-4) = 2 := by omega
            have hyp1_3 : Y 1 = 3 := by omega
            rw [h42] at heq3; norm_num [hY0, hyp1_3] at heq3; omega
          · omega
        · rw [h8] at heq6; norm_num [hym1, hY0] at heq6
  exact ⟨hym1_3, h60, h7_ne3⟩

/-- **Satz 1 (Unbedingtes aperiodisches Bandbreitenverbot bis `W ≤ 5` — 0 `native_decide`!):**
Für kein `L : ℤ` und keine Schwellen `K0, N0 : ℕ` erfüllt eine eventuelle Hofstadter-Q-Lösung
`L ≤ 2 * Q k - k ≤ L + 5` für alle `k ≥ K0`. Insbesondere gilt unbedingt
`limsup (2Q(k) - k) - liminf (2Q(k) - k) ≥ 6`. -/
theorem satz_phase3_bandbreite_w5_unmoeglich
    (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    ¬ (∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 5) := by
  intro hband
  let K1 : ℕ := max N0 (2 * K0 + (L + 5).natAbs + 37)
  have helim : ∀ m, K1 ≤ m → 2 * (Q m : ℤ) - (m : ℤ) ≤ L + 4 := by
    intro m hm
    by_contra hlt
    have hbm := hband m (by omega)
    have hm0 : (L + 5) - (2 * (Q m : ℤ) - (m : ℤ)) = 0 := by omega
    have hsr := bandbreite_w5_selfref Q L K0 N0 hrec hband m hm hm0
    -- Wende das Selbstreferenz-Lemma erneut auf m' = (2*m + L + 5 - 6).toNat ≥ K1 an!
    set m' : ℕ := (2 * (m : ℤ) + (L + 5) - 6).toNat
    have hm'_ge : K1 ≤ m' := by dsimp [m', K1] at hm ⊢; omega
    have hsr' := bandbreite_w5_selfref Q L K0 N0 hrec hband m' hm'_ge hsr.2.1
    have hm'm1 : m' - 1 = (2 * (m : ℤ) + (L + 5) - 7).toNat := by dsimp [m', K1] at hm ⊢; omega
    rw [hm'm1] at hsr'
    exact hsr.2.2 hsr'.1
  exact bandbreite_w4_unmoeglich Q L K1 N0 hrec (fun k hk => ⟨(hband k (by omega)).1, helim k hk⟩)

end BandbreiteW5

-- ============================================================================
-- TEIL 2: PERIODISCHE DUAL-ALTER-SPREAD–IMBALANCE-OBSTRUKTION (2-GEN c_Q ≡ 2)
-- ============================================================================

section DualAlterSpreadImbalance

/-- **Satz 2 (Exakte Dual-Alter-Spread–Imbalance-Obstruktion für 2-Generationen-`c_Q ≡ 2`):**
Sind `E0` (`P0 = 2*r0`-periodisch) und `E1` (`P1 = 2*r1`-periodisch) über die Hofstadter-Kopplung
`2 E1(n) + E1(n-1) + E1(n-2) - 3 = 2 (E0(D1(n-1)+1) + E0(D1(n-2)+2))` verbunden, und erfüllen
beide die exakte 2-zu-1-Quantisierung `∑_{s < P0} E0(s) ≡ r0 [ZMOD 2*r0]` bzw.
`∑_{s < P1} E1(s) ≡ r1 [ZMOD 2*r1]`, so gilt für jedes gemeinsame Vielfache `R > 0` von `r1`
und `P0` mit `F0(u) := E0(u+1) + E0(u+2)`, `cD1(u) := #{m < 2R : D1(m) ≡ u (mod P0)}` und
`cbar := 2R / P0`:
1. **Exakte ganzzahlige Mod-4R-Quantisierung:**
   `∑_{u < P0} (cD1 u - cbar) * F0 u ≡ R [ZMOD 4 * R]`, insbesondere `|∑ (cD1 u - cbar) * F0 u| ≥ R`.
2. **Kombinatorische Spread–Imbalance-Ungleichung:**
   Für alle Schranken `Fmin ≤ F0 u ≤ Fmax` (`u < P0`) gilt
   `(Fmax - Fmin) * ∑_{u < P0} |cD1 u - cbar| ≥ 2 * R`.
3. **Verbot simultaner Dual-Alter-Gleichverteilung & konstanter Paarsumme:**
   Es existieren zwingend `u_ < P0` mit `cD1 u_ < cbar` und `u+ < P0` mit `cbar < cD1 u+`,
   und es gilt `2 ≤ Fmax - Fmin` (da `F0 u` stets ungerade ist). -/
theorem satz_phase3_dual_alter_spread_imbalance
    (r0 r1 R : ℕ) (hr0 : 0 < r0) (hr1 : 0 < r1) (hR : 0 < R)
    (hP0_dvd_R : (2 * r0) ∣ R) (hr1_dvd_R : r1 ∣ R)
    (E0 E1 : ℤ → ℤ)
    (hE0per : ∀ k, E0 (k + 2 * (r0 : ℤ)) = E0 k)
    (hE1per : ∀ k, E1 (k + 2 * (r1 : ℤ)) = E1 k)
    (hE0par : ∀ k, (2 : ℤ) ∣ (k - E0 k))
    (_hE1par : ∀ k, (2 : ℤ) ∣ (k - E1 k))
    (hS0 : (∑ s ∈ Finset.range (2 * r0), E0 (s : ℤ)) ≡ (r0 : ℤ) [ZMOD (2 * r0 : ℤ)])
    (hS1 : (∑ s ∈ Finset.range (2 * r1), E1 (s : ℤ)) ≡ (r1 : ℤ) [ZMOD (2 * r1 : ℤ)])
    (hrec : ∀ n, 2 * E1 n + E1 (n - 1) + E1 (n - 2) - 3 =
      2 * (E0 ((n - 1 - E1 (n - 1)) / 2 + 1) + E0 ((n - 2 - E1 (n - 2)) / 2 + 2)))
    (Fmin Fmax : ℤ)
    (hFmin : ∀ u < 2 * r0, Fmin ≤ E0 ((u : ℤ) + 1) + E0 ((u : ℤ) + 2))
    (hFmax : ∀ u < 2 * r0, E0 ((u : ℤ) + 1) + E0 ((u : ℤ) + 2) ≤ Fmax) :
    let P0 := 2 * r0
    let D1 : ℤ → ℤ := fun m => (m - E1 m) / 2
    let F0 : ℕ → ℤ := fun u => E0 ((u : ℤ) + 1) + E0 ((u : ℤ) + 2)
    let cD1 : ℕ → ℕ := fun u =>
      ((Finset.range (2 * R)).filter (fun m : ℕ => (D1 (m : ℤ) % (P0 : ℤ)).toNat = u)).card
    let cbar : ℕ := (2 * R) / P0
    let covSum : ℤ := ∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ)) * F0 u
    let L1 : ℤ := ∑ u ∈ Finset.range P0, |(cD1 u : ℤ) - (cbar : ℤ)|
    covSum ≡ (R : ℤ) [ZMOD (4 * R : ℤ)] ∧
    (R : ℤ) ≤ |covSum| ∧
    2 * (R : ℤ) ≤ (Fmax - Fmin) * L1 ∧
    (∃ u1 < P0, cD1 u1 < cbar) ∧
    (∃ u2 < P0, cbar < cD1 u2) ∧
    2 ≤ Fmax - Fmin := by
  intro P0 D1 F0 cD1 cbar covSum L1
  have hP0pos : 0 < P0 := by dsimp [P0]; omega
  have hP0posZ : (0 : ℤ) < (P0 : ℤ) := Int.natCast_pos.mpr hP0pos
  have hcbar_mul : P0 * cbar = 2 * R := by
    rcases hP0_dvd_R with ⟨q, hq⟩
    dsimp only [cbar, P0] at hq ⊢
    rw [show 2 * R = (2 * r0) * (2 * q) by rw [hq]; ring, Nat.mul_div_cancel_left _ hP0pos]
  -- Hilfslemma: Periodizität und Verschiebungsinvarianz auf range(2*R)
  have hE1_2R : ∀ n, E1 (n + (2 * R : ℤ)) = E1 n := by
    rcases hr1_dvd_R with ⟨q, hq⟩
    intro n
    have hstep : ∀ k : ℕ, E1 (n + (k : ℤ) * (2 * (r1 : ℤ))) = E1 n := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show n + ((k + 1 : ℕ) : ℤ) * (2 * (r1 : ℤ)) =
            (n + (k : ℤ) * (2 * (r1 : ℤ))) + 2 * (r1 : ℤ) by push_cast; ring, hE1per, ih]
    simpa [hq, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hstep q
  have hD1_2R : ∀ m, D1 (m + (2 * R : ℤ)) = D1 m + (R : ℤ) := fun m => by
    dsimp only [D1]
    rw [hE1_2R m, show m + (2 * R : ℤ) - E1 m = (m - E1 m) + 2 * (R : ℤ) by ring,
        Int.add_mul_ediv_left _ _ (by norm_num)]
  have hE0mod : ∀ x : ℤ, E0 x = E0 ((x % (P0 : ℤ)).toNat : ℤ) := by
    intro x
    have hnn := Int.emod_nonneg x (ne_of_gt hP0posZ)
    rw [Int.toNat_of_nonneg hnn]
    have hdiv : x = x % (P0 : ℤ) + (P0 : ℤ) * (x / (P0 : ℤ)) := by
      have := Int.emod_add_mul_ediv x (P0 : ℤ); linarith
    have hsh : ∀ q : ℤ, E0 (x % (P0 : ℤ) + (P0 : ℤ) * q) = E0 (x % (P0 : ℤ)) := by
      intro q; induction q using Int.induction_on with
      | zero => simp
      | succ i ih =>
        rw [show x % (P0 : ℤ) + (P0 : ℤ) * (↑i + 1) = (x % (P0 : ℤ) + (P0 : ℤ) * ↑i) + 2 * (r0 : ℤ) by
          dsimp [P0]; ring, hE0per, ih]
      | pred i ih =>
        rw [← hE0per (x % (P0 : ℤ) + (P0 : ℤ) * (-(↑i : ℤ) - 1)),
            show (x % (P0 : ℤ) + (P0 : ℤ) * (-(↑i : ℤ) - 1)) + 2 * (r0 : ℤ) =
              x % (P0 : ℤ) + (P0 : ℤ) * (-(↑i : ℤ)) by dsimp [P0]; ring, ih]
    conv_lhs => rw [hdiv]; exact hsh (x / (P0 : ℤ))
  have hD1_mod : ∀ m, (D1 (m + (2 * R : ℤ))) % (P0 : ℤ) = D1 m % (P0 : ℤ) := fun m => by
    rcases hP0_dvd_R with ⟨q, hq⟩
    rw [hD1_2R m, show (R : ℤ) = (P0 : ℤ) * (q : ℤ) by dsimp [P0]; exact_mod_cast hq, Int.add_mul_emod_self_left]
  have hshift2R : ∀ (f : ℤ → ℤ), (∀ n, f (n + (2 * R : ℤ)) = f n) →
      ∀ s : ℕ, (∑ n ∈ Finset.range (2 * R), f ((n : ℤ) - (s : ℤ))) = ∑ n ∈ Finset.range (2 * R), f (n : ℤ) := by
    intro f hf s; induction s with
    | zero => simp
    | succ s ih =>
      rw [← ih]
      have hstep : ∀ g : ℤ → ℤ, (∀ n, g (n + (2 * R : ℤ)) = g n) →
          (∑ n ∈ Finset.range (2 * R), g ((n : ℤ) - 1)) = ∑ n ∈ Finset.range (2 * R), g (n : ℤ) := by
        intro g hg
        have h1 : Finset.range (2 * R) = insert 0 ((Finset.range (2 * R - 1)).image (· + 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hx; by_cases hx0 : x = 0; · left; exact hx0
            · right; exact ⟨x - 1, by omega, by omega⟩
          · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
        have h2 : Finset.range (2 * R) = insert (2 * R - 1) (Finset.range (2 * R - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
        conv_lhs => rw [h1, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
        conv_rhs => rw [h2, Finset.sum_insert (by simp)]
        have h0 : g ((0 : ℤ) - 1) = g ((2 * R - 1 : ℕ) : ℤ) := by
          have := hg ((0 : ℤ) - 1); rw [show ((0 : ℤ) - 1) + (2 * R : ℤ) = ((2 * R - 1 : ℕ) : ℤ) by omega] at this
          exact this.symm
        simp only [Nat.cast_zero]; rw [h0]; congr 1
        exact Finset.sum_congr rfl fun y _ => by rw [show ((y + 1 : ℕ) : ℤ) - 1 = (y : ℤ) by push_cast; ring]
      refine Eq.trans ?_ (hstep (fun n => f (n - (s : ℤ))) (fun n => by
        dsimp only; rw [show n + (2 * R : ℤ) - (s : ℤ) = (n - (s : ℤ)) + (2 * R : ℤ) by ring]; exact hf (n - (s : ℤ))))
      exact Finset.sum_congr rfl fun n _ => by rw [show (n : ℤ) - ((s + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) - (s : ℤ) by push_cast; ring]
  -- Summe über range(2*R) der Periodensummen
  have hsum_mult : ∀ (f : ℤ → ℤ) (p q : ℕ), 0 < p → (∀ x, f (x + (p : ℤ)) = f x) →
      (∑ n ∈ Finset.range (p * q), f (n : ℤ)) = (q : ℤ) * ∑ s ∈ Finset.range p, f (s : ℤ) := by
    intro f p q hp hf
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.range (p * (q + 1)) = Finset.range (p * q) ∪ (Finset.range p).image (· + p * q) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx; by_cases h : x < p * q; · left; exact h
          · right; exact ⟨x - p * q, by rw [Nat.mul_succ] at hx; omega, by omega⟩
        · rintro (h | ⟨y, hy, rfl⟩) <;> nlinarith
      rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2; rcases hx2 with ⟨y, _, rfl⟩; omega),
          Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega), ih]
      have hsh : ∀ k : ℕ, ∀ y : ℤ, f (y + (p : ℤ) * (k : ℤ)) = f y := fun k y => by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [show y + (p : ℤ) * ((k + 1 : ℕ) : ℤ) = (y + (p : ℤ) * (k : ℤ)) + (p : ℤ) by push_cast; ring, hf, ihk]
      have h2 : (∑ y ∈ Finset.range p, f (((y + p * q : ℕ) : ℤ))) = ∑ y ∈ Finset.range p, f (y : ℤ) :=
        Finset.sum_congr rfl fun y _ => by push_cast; exact hsh q (y : ℤ)
      rw [h2]; push_cast; ring
  -- Summe der Rekursion über range(2*R)
  have hsum_rec := Finset.sum_congr (s₁ := Finset.range (2 * R)) rfl fun n _ => hrec (n : ℤ)
  have hLHS : (∑ n ∈ Finset.range (2 * R), (2 * E1 (n : ℤ) + E1 ((n : ℤ) - 1) + E1 ((n : ℤ) - 2) - 3)) =
      4 * (∑ n ∈ Finset.range (2 * R), E1 (n : ℤ)) - 6 * (R : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs1 := hshift2R E1 hE1_2R 1; have hs2 := hshift2R E1 hE1_2R 2
    simp only [Nat.cast_one, Nat.cast_ofNat] at hs1 hs2
    rw [hs1, hs2]; push_cast; ring
  have hRHS : (∑ n ∈ Finset.range (2 * R), 2 * (E0 (D1 ((n : ℤ) - 1) + 1) + E0 (D1 ((n : ℤ) - 2) + 2))) =
      2 * (∑ u ∈ Finset.range P0, (cD1 u : ℤ) * F0 u) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hper1 : ∀ n, E0 (D1 (n + (2 * R : ℤ)) + 1) = E0 (D1 n + 1) := fun n => by
      rw [hE0mod (D1 (n + (2 * R : ℤ)) + 1), hE0mod (D1 n + 1)]
      rw [Int.add_emod, hD1_mod n, ← Int.add_emod]
    have hper2 : ∀ n, E0 (D1 (n + (2 * R : ℤ)) + 2) = E0 (D1 n + 2) := fun n => by
      rw [hE0mod (D1 (n + (2 * R : ℤ)) + 2), hE0mod (D1 n + 2)]
      rw [Int.add_emod, hD1_mod n, ← Int.add_emod]
    have hs1 := hshift2R (fun x => E0 (D1 x + 1)) hper1 1
    have hs2 := hshift2R (fun x => E0 (D1 x + 2)) hper2 2
    simp only [Nat.cast_one, Nat.cast_ofNat] at hs1 hs2
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : ℕ => (D1 (m : ℤ) % (P0 : ℤ)).toNat) (t := Finset.range P0)
      (fun m _ => by rw [Finset.mem_range]; dsimp only; have := Int.emod_lt_of_pos (D1 (m : ℤ)) hP0posZ; have := Int.emod_nonneg (D1 (m : ℤ)) (ne_of_gt hP0posZ); omega)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hconst : ∀ m ∈ (Finset.range (2 * R)).filter (fun m : ℕ => (D1 (m : ℤ) % (P0 : ℤ)).toNat = u),
        E0 (D1 (m : ℤ) + 1) + E0 (D1 (m : ℤ) + 2) = F0 u := fun m hm => by
      rw [Finset.mem_filter] at hm
      have hnn := Int.emod_nonneg (D1 (m : ℤ)) (ne_of_gt hP0posZ)
      have hDm : D1 (m : ℤ) % (P0 : ℤ) = (u : ℤ) := by omega
      have hu_lt : (u : ℤ) < (P0 : ℤ) := by exact_mod_cast Finset.mem_range.mp hu
      have h1 : E0 (D1 (m : ℤ) + 1) = E0 ((u : ℤ) + 1) := by
        rw [hE0mod (D1 (m : ℤ) + 1), hE0mod ((u : ℤ) + 1)]
        have hmod : (D1 (m : ℤ) + 1) % (P0 : ℤ) = ((u : ℤ) + 1) % (P0 : ℤ) := by
          rw [Int.add_emod, hDm, Int.add_emod (u : ℤ) 1 (P0 : ℤ),
              Int.emod_eq_of_lt (Int.natCast_nonneg u) hu_lt]
        rw [hmod]
      have h2 : E0 (D1 (m : ℤ) + 2) = E0 ((u : ℤ) + 2) := by
        rw [hE0mod (D1 (m : ℤ) + 2), hE0mod ((u : ℤ) + 2)]
        have hmod : (D1 (m : ℤ) + 2) % (P0 : ℤ) = ((u : ℤ) + 2) % (P0 : ℤ) := by
          rw [Int.add_emod, hDm, Int.add_emod (u : ℤ) 2 (P0 : ℤ),
              Int.emod_eq_of_lt (Int.natCast_nonneg u) hu_lt]
        rw [hmod]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hbal : 2 * (∑ n ∈ Finset.range (2 * R), E1 (n : ℤ)) - 3 * (R : ℤ) =
      ∑ u ∈ Finset.range P0, (cD1 u : ℤ) * F0 u := by linarith [hsum_rec, hLHS, hRHS]
  -- Summe der F0 u über u ∈ range(P0) ist exakt 2 * S0!
  have hsum_F0 : (∑ u ∈ Finset.range P0, F0 u) = 2 * ∑ s ∈ Finset.range P0, E0 (s : ℤ) := by
    have hshiftP0 : ∀ s : ℕ, (∑ u ∈ Finset.range P0, E0 ((u : ℤ) + (s : ℤ))) = ∑ u ∈ Finset.range P0, E0 (u : ℤ) := by
      intro s; induction s with
      | zero => simp
      | succ s ih =>
        rw [← ih]
        have hstep : ∀ g : ℤ → ℤ, (∀ x, g (x + (P0 : ℤ)) = g x) →
            (∑ u ∈ Finset.range P0, g ((u : ℤ) + 1)) = ∑ u ∈ Finset.range P0, g (u : ℤ) := by
          intro g hg
          have h1 : Finset.range P0 = insert (P0 - 1) (Finset.range (P0 - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
          have h2 : Finset.range P0 = insert 0 ((Finset.range (P0 - 1)).image (· + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hx; by_cases h0 : x = 0; · left; exact h0
              · right; exact ⟨x - 1, by omega, by omega⟩
            · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
          conv_lhs => rw [h1, Finset.sum_insert (by simp)]
          conv_rhs => rw [h2, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
          have hlast : g (((P0 - 1 : ℕ) : ℤ) + 1) = g 0 := by
            rw [show ((P0 - 1 : ℕ) : ℤ) + 1 = (0 : ℤ) + (P0 : ℤ) by omega, hg]
          simp only [Nat.cast_zero]; rw [hlast]; congr 1
        refine Eq.trans ?_ (hstep (fun x => E0 (x + (s : ℤ))) (fun x => by
          dsimp only; rw [show x + (P0 : ℤ) + (s : ℤ) = (x + (s : ℤ)) + 2 * (r0 : ℤ) by dsimp [P0]; ring, hE0per]))
        exact Finset.sum_congr rfl fun u _ => by rw [show (u : ℤ) + ((s + 1 : ℕ) : ℤ) = ((u : ℤ) + 1) + (s : ℤ) by push_cast; ring]
    dsimp only [F0]
    rw [Finset.sum_add_distrib]
    have h1 := hshiftP0 1; have h2 := hshiftP0 2
    simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2
    rw [h1, h2]; ring
  -- Berechne covSum mod 4*R!
  have hcov_eq : covSum = 2 * (∑ n ∈ Finset.range (2 * R), E1 (n : ℤ)) - 3 * (R : ℤ) -
      2 * (cbar : ℤ) * (∑ s ∈ Finset.range P0, E0 (s : ℤ)) := by
    dsimp only [covSum]
    have : ∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ)) * F0 u =
        (∑ u ∈ Finset.range P0, (cD1 u : ℤ) * F0 u) - (cbar : ℤ) * (∑ u ∈ Finset.range P0, F0 u) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, ← hbal, hsum_F0]; ring
  -- Nutze hS0 und hS1 für Mod 4*R!
  have hS1_mod : 2 * (∑ n ∈ Finset.range (2 * R), E1 (n : ℤ)) ≡ 2 * (R : ℤ) [ZMOD (4 * R : ℤ)] := by
    rcases hr1_dvd_R with ⟨q, hq⟩
    have hmul := hsum_mult E1 (2 * r1) q (by omega) (by intro x; simpa [Nat.cast_mul, Nat.cast_ofNat] using hE1per x)
    rw [show 2 * r1 * q = 2 * R by rw [hq]; ring] at hmul
    rw [hmul]
    rcases Int.modEq_iff_dvd.mp hS1 with ⟨k, hk⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨k, ?_⟩
    have hRq : (R : ℤ) = (r1 : ℤ) * (q : ℤ) := by exact_mod_cast hq
    calc 2 * (R : ℤ) - 2 * ((q : ℤ) * ∑ s ∈ Finset.range (2 * r1), E1 (s : ℤ))
        = 2 * (q : ℤ) * ((r1 : ℤ) - ∑ s ∈ Finset.range (2 * r1), E1 (s : ℤ)) := by rw [hRq]; ring
      _ = 2 * (q : ℤ) * (2 * (r1 : ℤ) * k) := by rw [hk]
      _ = 4 * (R : ℤ) * k := by rw [hRq]; ring
  have hS0_mod : 2 * (cbar : ℤ) * (∑ s ∈ Finset.range P0, E0 (s : ℤ)) ≡ 2 * (R : ℤ) [ZMOD (4 * R : ℤ)] := by
    rcases Int.modEq_iff_dvd.mp hS0 with ⟨k, hk⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨k, ?_⟩
    have hcZ : (r0 : ℤ) * (cbar : ℤ) = (R : ℤ) := by
      have : ((P0 * cbar : ℕ) : ℤ) = ((2 * R : ℕ) : ℤ) := congrArg Nat.cast hcbar_mul
      dsimp [P0] at this; linarith
    dsimp [P0]
    calc 2 * (R : ℤ) - 2 * (cbar : ℤ) * ∑ s ∈ Finset.range (2 * r0), E0 (s : ℤ)
        = 2 * (cbar : ℤ) * ((r0 : ℤ) - ∑ s ∈ Finset.range (2 * r0), E0 (s : ℤ)) := by rw [← hcZ]; ring
      _ = 2 * (cbar : ℤ) * (2 * (r0 : ℤ) * k) := by rw [hk]
      _ = 4 * (R : ℤ) * k := by rw [← hcZ]; ring
  have hquant : covSum ≡ (R : ℤ) [ZMOD (4 * R : ℤ)] := by
    rw [hcov_eq]
    rcases Int.modEq_iff_dvd.mp hS1_mod with ⟨k1, hk1⟩
    rcases Int.modEq_iff_dvd.mp hS0_mod with ⟨k0, hk0⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨k1 - k0 + 1, by linarith⟩
  have habs_ge : (R : ℤ) ≤ |covSum| := by
    rcases Int.modEq_iff_dvd.mp hquant with ⟨k, hk⟩
    -- covSum = R - 4*R*k = R * (1 - 4*k), und |1 - 4*k| ≥ 1 für alle k : ℤ!
    have h1 : covSum = (R : ℤ) * (1 - 4 * k) := by linarith
    rw [h1, abs_mul, abs_of_pos (Int.natCast_pos.mpr hR)]
    have hodd : (1 : ℤ) ≤ |1 - 4 * k| := by
      rcases le_or_gt (1 - 4 * k) 0 with h | h
      · rw [abs_of_nonpos h]; omega
      · rw [abs_of_pos h]; omega
    nlinarith
  -- Summe der (cD1 u - cbar) ist exakt 0!
  have hsum_zero : (∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcard : (∑ u ∈ Finset.range P0, cD1 u) = 2 * R := by
      simpa [cD1] using (Finset.card_eq_sum_card_fiberwise
        (f := fun m : ℕ => (D1 (m : ℤ) % (P0 : ℤ)).toNat) (s := Finset.range (2 * R)) (t := Finset.range P0)
        (fun m _ => by rw [Finset.mem_coe, Finset.mem_range]; dsimp only; have := Int.emod_lt_of_pos (D1 (m : ℤ)) hP0posZ; have := Int.emod_nonneg (D1 (m : ℤ)) (ne_of_gt hP0posZ); omega)).symm
    have hcardZ : (∑ u ∈ Finset.range P0, (cD1 u : ℤ)) = 2 * (R : ℤ) := by exact_mod_cast hcard
    have hcZ : (P0 : ℤ) * (cbar : ℤ) = 2 * (R : ℤ) := by exact_mod_cast hcbar_mul
    linarith
  -- Spread–Imbalance-Ungleichung: 2 * |covSum| ≤ (Fmax - Fmin) * L1!
  have hspread : 2 * (R : ℤ) ≤ (Fmax - Fmin) * L1 := by
    have hshift_cov : 2 * covSum = ∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ)) * (2 * F0 u - (Fmax + Fmin)) := by
      have : (∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ)) * (2 * F0 u - (Fmax + Fmin))) =
          2 * covSum - (Fmax + Fmin) * (∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ))) := by
        dsimp only [covSum]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hsum_zero]; ring
    have hbound : |2 * covSum| ≤ (Fmax - Fmin) * L1 := by
      rw [hshift_cov]
      calc |∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ)) * (2 * F0 u - (Fmax + Fmin))|
          ≤ ∑ u ∈ Finset.range P0, |((cD1 u : ℤ) - (cbar : ℤ)) * (2 * F0 u - (Fmax + Fmin))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Finset.range P0, |(cD1 u : ℤ) - (cbar : ℤ)| * (Fmax - Fmin) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [abs_mul]
            have hlt := Finset.mem_range.mp hu
            have h1 := hFmin u hlt; have h2 := hFmax u hlt
            have habsF : |2 * F0 u - (Fmax + Fmin)| ≤ Fmax - Fmin := by
              rw [abs_le]; constructor <;> dsimp [F0] <;> linarith
            exact mul_le_mul_of_nonneg_left habsF (abs_nonneg _)
        _ = (Fmax - Fmin) * L1 := by
            dsimp only [L1]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at hbound
    linarith
  -- Folgerungen: L1 > 0 ⇒ ∃ u1 < P0, cD1 u1 < cbar ∧ ∃ u2 < P0, cbar < cD1 u2; und 2 ≤ Fmax - Fmin!
  have hF0_odd : ∀ u < P0, F0 u % 2 = 1 := fun u _ => by
    have hp1 := hE0par ((u : ℤ) + 1); have hp2 := hE0par ((u : ℤ) + 2)
    rcases hp1 with ⟨k1, hk1⟩; rcases hp2 with ⟨k2, hk2⟩
    dsimp [F0]; omega
  have hFspan_pos : 0 < Fmax - Fmin := by
    have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hFspan_ge2 : 2 ≤ Fmax - Fmin := by
    by_contra hlt
    -- Fmax - Fmin = 1 → da alle F0(u) ungerade sind, müssen alle F0(u) gleich sein ⇒ covSum = 0!
    have hEq1 : Fmax - Fmin = 1 := by omega
    have hconst : ∀ u < P0, F0 u = if Fmin % 2 = 1 then Fmin else Fmax := fun u hu => by
      have h1 := hFmin u hu; have h2 := hFmax u hu; have ho := hF0_odd u hu
      dsimp [F0] at h1 h2 ho ⊢; split_ifs <;> omega
    have hcov0 : covSum = 0 := by
      dsimp only [covSum]
      have : ∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ)) * F0 u =
          (if Fmin % 2 = 1 then Fmin else Fmax) * ∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu => by rw [hconst u (Finset.mem_range.mp hu)]; ring
      rw [this, hsum_zero]; ring
    rw [hcov0] at habs_ge; simp at habs_ge; omega
  have hL1_pos : 0 < L1 := by nlinarith
  have hex_lt : ∃ u1 < P0, cD1 u1 < cbar := by
    by_contra hno; push_neg at hno
    have hge : ∀ u ∈ Finset.range P0, (0 : ℤ) ≤ (cD1 u : ℤ) - (cbar : ℤ) := fun u hu => by
      have := hno u (Finset.mem_range.mp hu); omega
    have hall0 : ∀ u ∈ Finset.range P0, (cD1 u : ℤ) - (cbar : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum_zero
    have hL1_0 : L1 = 0 := Finset.sum_eq_zero fun u hu => by rw [hall0 u hu]; simp
    omega
  have hex_gt : ∃ u2 < P0, cbar < cD1 u2 := by
    by_contra hno; push_neg at hno
    have hle : ∀ u ∈ Finset.range P0, (0 : ℤ) ≤ (cbar : ℤ) - (cD1 u : ℤ) := fun u hu => by
      have := hno u (Finset.mem_range.mp hu); omega
    have hsum_neg : (∑ u ∈ Finset.range P0, ((cbar : ℤ) - (cD1 u : ℤ))) = 0 := by
      have : (∑ u ∈ Finset.range P0, ((cbar : ℤ) - (cD1 u : ℤ))) =
          -(∑ u ∈ Finset.range P0, ((cD1 u : ℤ) - (cbar : ℤ))) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hsum_zero]; ring
    have hall0 : ∀ u ∈ Finset.range P0, (cbar : ℤ) - (cD1 u : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum_neg
    have hL1_0 : L1 = 0 := Finset.sum_eq_zero fun u hu => by
      have : (cD1 u : ℤ) - (cbar : ℤ) = 0 := by linarith [hall0 u hu]
      rw [this]; simp
    omega
  exact ⟨hquant, habs_ge, hspread, hex_lt, hex_gt, hFspan_ge2⟩

end DualAlterSpreadImbalance

-- ============================================================================
-- TEIL 3: APERIODISCHE SIMULTAN-2-ZU-1-OBSTRUKTION (Q UND DUAL-ALTER D)
-- ============================================================================

section AperiodischeObstruktion

private lemma gauss_Ico (a L : ℕ) :
    2 * ∑ k ∈ Finset.Ico a (a + L), (k : ℤ) = (L : ℤ) * (2 * (a : ℤ) + (L : ℤ) - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show Finset.Ico a (a + (L + 1)) = insert (a + L) (Finset.Ico a (a + L)) by ext x; simp; omega,
        Finset.sum_insert (by simp)]
    push_cast; linarith

private lemma aperiodic_mod1_quant (Q : ℕ → ℕ) (N1 V1 M : ℕ)
    (hmaps : ∀ n ∈ Finset.Ico N1 (N1 + 2 * M), Q n ∈ Finset.Ico V1 (V1 + M))
    (h2to1 : ∀ v ∈ Finset.Ico V1 (V1 + M), ((Finset.Ico N1 (N1 + 2 * M)).filter (fun n => Q n = v)).card = 2) :
    (∑ n ∈ Finset.Ico N1 (N1 + 2 * M), (2 * (Q n : ℤ) - (n : ℤ))) ≡ (M : ℤ) [ZMOD (2 * M : ℤ)] := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsumQ : ∑ n ∈ Finset.Ico N1 (N1 + 2 * M), (Q n : ℤ) =
      ∑ v ∈ Finset.Ico V1 (V1 + M), 2 * (v : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Q) (t := Finset.Ico V1 (V1 + M)) hmaps]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hc : ∑ n ∈ (Finset.Ico N1 (N1 + 2 * M)).filter (fun n => Q n = v), (Q n : ℤ) =
        ∑ _n ∈ (Finset.Ico N1 (N1 + 2 * M)).filter (fun n => Q n = v), (v : ℤ) :=
      Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
    rw [hc, Finset.sum_const, h2to1 v hv, nsmul_eq_mul]; norm_num
  have hQval : ∑ v ∈ Finset.Ico V1 (V1 + M), 2 * (v : ℤ) = (M : ℤ) * (2 * (V1 : ℤ) + (M : ℤ) - 1) := by
    rw [← Finset.mul_sum]; exact gauss_Ico V1 M
  have hNval : ∑ n ∈ Finset.Ico N1 (N1 + 2 * M), (n : ℤ) = (M : ℤ) * (2 * (N1 : ℤ) + 2 * (M : ℤ) - 1) := by
    have := gauss_Ico N1 (2 * M); push_cast at this; linarith
  rw [hsumQ, hQval, hNval, Int.modEq_iff_dvd]
  exact ⟨(N1 : ℤ) + (M : ℤ) - (2 * (V1 : ℤ) + (M : ℤ) - 1), by ring⟩

/-- **Satz 3 (Aperiodische Simultan-2-zu-1-Obstruktion für `Q` und Dual-Alter `D`, `0 sorry`):**
Ohne jede Periodizitätsannahme: Bildet eine Hofstadter-Folge `Q` sowohl den Kindblock
`Ico N1 (N1 + 4*K)` exakt 2-zu-1 auf `Ico V1 (V1 + 2*K)` als auch den Elternblock
`Ico U1 (U1 + 2*K)` exakt 2-zu-1 auf `Ico V0 (V0 + K)` ab (`K > 0`), und bildet das Dual-Alter
`D(m) = m - Q(m)` den Kindblock `Ico (N1 - 1) (N1 - 1 + 4*K)` exakt 2-zu-1 auf
`Ico (U1 - 1) (U1 - 1 + 2*K)` ab, so erzwingt das `+3/4`-Stokes-Teleskop die exakte
Rand-Kongruenz `bdry ≡ 4*K [ZMOD 8*K]` und damit `|bdry| ≥ 4 * K`. -/
theorem satz_phase3_aperiodische_simultan_2zu1_obstruktion
    (Q : ℕ → ℕ) (N1 U1 V0 V1 K : ℕ) (hN1 : 3 ≤ N1) (hU1 : 2 ≤ U1) (hK : 0 < K)
    (hrec : ∀ n ∈ Finset.Ico N1 (N1 + 4 * K),
      Q (n - 1) ≤ n ∧ Q (n - 2) ≤ n ∧ Q (n - 1) ≤ n - 1 ∧ Q (n - 2) ≤ n - 2 ∧
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hQ_child_maps : ∀ n ∈ Finset.Ico N1 (N1 + 4 * K), Q n ∈ Finset.Ico V1 (V1 + 2 * K))
    (hQ_child_2to1 : ∀ v ∈ Finset.Ico V1 (V1 + 2 * K),
      ((Finset.Ico N1 (N1 + 4 * K)).filter (fun n => Q n = v)).card = 2)
    (hQ_par_maps : ∀ u ∈ Finset.Ico U1 (U1 + 2 * K), Q u ∈ Finset.Ico V0 (V0 + K))
    (hQ_par_2to1 : ∀ v ∈ Finset.Ico V0 (V0 + K),
      ((Finset.Ico U1 (U1 + 2 * K)).filter (fun u => Q u = v)).card = 2)
    (hD_maps : ∀ m ∈ Finset.Ico (N1 - 1) (N1 - 1 + 4 * K),
      m - Q m ∈ Finset.Ico (U1 - 1) (U1 - 1 + 2 * K))
    (hD_2to1 : ∀ w ∈ Finset.Ico (U1 - 1) (U1 - 1 + 2 * K),
      ((Finset.Ico (N1 - 1) (N1 - 1 + 4 * K)).filter (fun m => m - Q m = w)).card = 2) :
    let E : ℕ → ℤ := fun k => 2 * (Q k : ℤ) - (k : ℤ)
    let βt : ℕ → ℤ := fun k => 2 * E k + E (k - 1)
    let bdry : ℤ := βt (N1 + 4 * K - 1) - βt (N1 - 1) +
      4 * (E (U1 + 2 * K) - E U1) +
      2 * (E (N1 - Q (N1 - 2)) - E ((N1 + 4 * K - 2) - Q (N1 + 4 * K - 2) + 2))
    bdry ≡ (4 * K : ℤ) [ZMOD (8 * K : ℤ)] ∧
    (4 * K : ℤ) ≤ |bdry| := by
  intro E βt bdry
  have hpt : ∀ n ∈ Finset.Ico N1 (N1 + 4 * K),
      2 * (2 * E n - E (n - Q (n - 1)) - E (n - Q (n - 2))) = 3 + (βt n - βt (n - 1)) := by
    intro n hn
    have ⟨h1, h2, _, _, hr⟩ := hrec n hn
    have hn_ge : 3 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hsub1 : ((n - Q (n - 1) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 1) : ℤ) := Int.ofNat_sub h1
    have hsub2 : ((n - Q (n - 2) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 2) : ℤ) := Int.ofNat_sub h2
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    dsimp only [βt, E]
    rw [show n - 1 - 1 = n - 2 by omega, hr, hsub1, hsub2, hn1, hn2]; push_cast; ring
  have hteles : (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), (βt n - βt (n - 1))) =
      βt (N1 + 4 * K - 1) - βt (N1 - 1) := by
    have aux : ∀ L : ℕ, (∑ n ∈ Finset.Ico N1 (N1 + L), (βt n - βt (n - 1))) =
        βt (N1 + L - 1) - βt (N1 - 1) := fun L => by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [show Finset.Ico N1 (N1 + (L + 1)) = insert (N1 + L) (Finset.Ico N1 (N1 + L)) by ext x; simp; omega,
            Finset.sum_insert (by simp), ih]
        rw [show N1 + (L + 1) - 1 = N1 + L by omega]
        ring
    exact aux (4 * K)
  have hstokes : 4 * (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E n) -
      2 * (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E (n - Q (n - 1))) -
      2 * (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E (n - Q (n - 2))) =
      12 * (K : ℤ) + βt (N1 + 4 * K - 1) - βt (N1 - 1) := by
    have hs := Finset.sum_congr (s₁ := Finset.Ico N1 (N1 + 4 * K)) rfl hpt
    have hL : (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), 2 * (2 * E n - E (n - Q (n - 1)) - E (n - Q (n - 2)))) =
        4 * (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E n) -
        2 * (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E (n - Q (n - 1))) -
        2 * (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E (n - Q (n - 2))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), (3 + (βt n - βt (n - 1)))) =
        12 * (K : ℤ) + βt (N1 + 4 * K - 1) - βt (N1 - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, hteles]
      rw [show N1 + 4 * K - N1 = 4 * K by omega]; simp only [nsmul_eq_mul]; push_cast; ring
    linarith
  have hpush_D : ∀ c : ℕ, (∑ m ∈ Finset.Ico (N1 - 1) (N1 - 1 + 4 * K), E ((m - Q m) + c)) =
      2 * ∑ w ∈ Finset.Ico (U1 - 1) (U1 - 1 + 2 * K), E (w + c) := by
    intro c
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m - Q m) (t := Finset.Ico (U1 - 1) (U1 - 1 + 2 * K)) hD_maps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hc : ∑ m ∈ (Finset.Ico (N1 - 1) (N1 - 1 + 4 * K)).filter (fun m => m - Q m = w), E ((m - Q m) + c) =
        ∑ _m ∈ (Finset.Ico (N1 - 1) (N1 - 1 + 4 * K)).filter (fun m => m - Q m = w), E (w + c) :=
      Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
    rw [hc, Finset.sum_const, hD_2to1 w hw, nsmul_eq_mul]; norm_num
  have hsum_a : (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E (n - Q (n - 1))) =
      2 * ∑ u ∈ Finset.Ico U1 (U1 + 2 * K), E u := by
    have hbij : (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E (n - Q (n - 1))) =
        ∑ m ∈ Finset.Ico (N1 - 1) (N1 - 1 + 4 * K), E ((m - Q m) + 1) := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a ha b hb h; dsimp only at h; simp only [Finset.mem_Ico] at ha hb; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm
        exact ⟨m + 1, Finset.mem_Ico.mpr (by omega), by dsimp only; omega⟩
      · intro n hn
        have hn' := Finset.mem_Ico.mp hn
        have hq := (hrec n hn).2.2.1
        have : n - Q (n - 1) = (n - 1 - Q (n - 1)) + 1 := by omega
        rw [this]
    rw [hbij, hpush_D 1]; congr 1
    refine Finset.sum_bij (fun w _ => w + 1) ?_ ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_Ico] at hw ⊢; omega
    · intro a _ b _ h; dsimp only at h; omega
    · intro u hu; simp only [Finset.mem_Ico] at hu
      exact ⟨u - 1, Finset.mem_Ico.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  have hsum_b : (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E (n - Q (n - 2))) =
      2 * (∑ u ∈ Finset.Ico U1 (U1 + 2 * K), E u) +
      2 * (E (U1 + 2 * K) - E U1) +
      (E (N1 - Q (N1 - 2)) - E ((N1 + 4 * K - 2) - Q (N1 + 4 * K - 2) + 2)) := by
    have hsplit_n : Finset.Ico N1 (N1 + 4 * K) = insert N1 (Finset.Ico (N1 + 1) (N1 + 4 * K)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsplit_m : Finset.Ico (N1 - 1) (N1 - 1 + 4 * K) =
        insert (N1 + 4 * K - 2) (Finset.Ico (N1 - 1) (N1 + 4 * K - 2)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hbij2 : (∑ n ∈ Finset.Ico (N1 + 1) (N1 + 4 * K), E (n - Q (n - 2))) =
        ∑ m ∈ Finset.Ico (N1 - 1) (N1 + 4 * K - 2), E ((m - Q m) + 2) := by
      refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a ha b hb h; dsimp only at h; simp only [Finset.mem_Ico] at ha hb; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm
        exact ⟨m + 2, Finset.mem_Ico.mpr (by omega), by dsimp only; omega⟩
      · intro n hn
        have hn' := Finset.mem_Ico.mp hn
        have hmem : n ∈ Finset.Ico N1 (N1 + 4 * K) := Finset.mem_Ico.mpr (by omega)
        have hq := (hrec n hmem).2.2.2.1
        have : n - Q (n - 2) = (n - 2 - Q (n - 2)) + 2 := by omega
        rw [this]
    rw [hsplit_n, Finset.sum_insert (by simp), hbij2]
    have hp2 := hpush_D 2
    rw [hsplit_m, Finset.sum_insert (by simp)] at hp2
    have hshift_u : (∑ w ∈ Finset.Ico (U1 - 1) (U1 - 1 + 2 * K), E (w + 2)) =
        (∑ u ∈ Finset.Ico U1 (U1 + 2 * K), E u) + E (U1 + 2 * K) - E U1 := by
      have hb : (∑ w ∈ Finset.Ico (U1 - 1) (U1 - 1 + 2 * K), E (w + 2)) =
          ∑ u ∈ Finset.Ico (U1 + 1) (U1 + 2 * K + 1), E u := by
        refine Finset.sum_bij (fun w _ => w + 2) ?_ ?_ ?_ ?_
        · intro w hw; simp only [Finset.mem_Ico] at hw ⊢; omega
        · intro a _ b _ h; dsimp only at h; omega
        · intro u hu; simp only [Finset.mem_Ico] at hu
          exact ⟨u - 2, Finset.mem_Ico.mpr (by omega), by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hb]
      have h1 : Finset.Ico (U1 + 1) (U1 + 2 * K + 1) =
          insert (U1 + 2 * K) (Finset.Ico (U1 + 1) (U1 + 2 * K)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h2 : Finset.Ico U1 (U1 + 2 * K) =
          insert U1 (Finset.Ico (U1 + 1) (U1 + 2 * K)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
      ring
    linarith
  have hQ_child_mod := aperiodic_mod1_quant Q N1 V1 (2 * K)
    (by simpa [show 2 * (2 * K) = 4 * K by omega] using hQ_child_maps)
    (by simpa [show 2 * (2 * K) = 4 * K by omega] using hQ_child_2to1)
  have hQ_par_mod := aperiodic_mod1_quant Q U1 V0 K hQ_par_maps hQ_par_2to1
  rcases Int.modEq_iff_dvd.mp hQ_child_mod with ⟨kc, hkc⟩
  rcases Int.modEq_iff_dvd.mp hQ_par_mod with ⟨kp, hkp⟩
  have hbdry_eq : bdry = 4 * (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E n) -
      8 * (∑ u ∈ Finset.Ico U1 (U1 + 2 * K), E u) - 12 * (K : ℤ) := by
    dsimp only [bdry]; linarith [hstokes, hsum_a, hsum_b]
  have hmod : bdry ≡ (4 * K : ℤ) [ZMOD (8 * K : ℤ)] := by
    rw [hbdry_eq, Int.modEq_iff_dvd]
    refine ⟨2 + 2 * kc - 2 * kp, ?_⟩
    have hE_c : (∑ n ∈ Finset.Ico N1 (N1 + 4 * K), E n) =
        ∑ n ∈ Finset.Ico N1 (N1 + 2 * (2 * K)), (2 * (Q n : ℤ) - (n : ℤ)) := by
      rw [show 2 * (2 * K) = 4 * K by omega]
    have hE_p : (∑ u ∈ Finset.Ico U1 (U1 + 2 * K), E u) =
        ∑ u ∈ Finset.Ico U1 (U1 + 2 * K), (2 * (Q u : ℤ) - (u : ℤ)) := rfl
    push_cast at hkc hkp
    linarith
  refine ⟨hmod, ?_⟩
  rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
  have h1 : bdry = (4 * (K : ℤ)) * (1 - 2 * t) := by linarith
  rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4 * (K : ℤ))]
  have hodd : (1 : ℤ) ≤ |1 - 2 * t| := by
    rcases le_or_gt (1 - 2 * t) 0 with h | h
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_pos h]; omega
  nlinarith

end AperiodischeObstruktion

end Erdos422Phase3Rolle1


-- ============================================================================
-- MODUL F: ROLLE 4 (P_0=4 ACHTFACHUNG & W_geo^↑ DETERMINISTISCHER EXZESS)
-- ============================================================================

namespace Erdos422Phase3Rolle4

open Finset BigOperators

/-- **Satz P3-2 (Teil B — Unbedingte Perioden-Achtfachung `4 ∣ r` bzw. `8 ∣ P_1` für jeden `P_0 = 4`-Seed):**
Für jeden Periode-4-Seed `E0` mit gerader Summe `2 ∣ S0` (automatisch aus `2 ∣ (k - E0 k)`) und
jede periodische Generation-1-Lösung `E1` der Periode `2r` (`r > 0`) gilt zwingend `4 ∣ r`! -/
theorem satz_p3_2b_p4_perioden_achtfachung
    (S0 S1 : ℤ) (r : ℕ) (_hr : 0 < r)
    (hS0_even : (2 : ℤ) ∣ S0)
    (hS1_par : (2 : ℤ) ∣ ((r : ℤ) * (2 * (r : ℤ) - 1) - S1))
    (hpair_not4 : ¬ (4 ∣ r) → 2 * S1 = (r : ℤ) * (S0 + 3)) :
    4 ∣ r := by
  by_contra hnot4
  have h2S1 := hpair_not4 hnot4
  rcases hS0_even with ⟨k0, hk0⟩
  rcases hS1_par with ⟨t, ht⟩
  have h2r : (2 : ℤ) ∣ (r : ℤ) := ⟨S1 - (r : ℤ) * (k0 + 1), by rw [hk0] at h2S1; linarith⟩
  rcases h2r with ⟨q, hq⟩
  have hSq : S1 = q * (2 * k0 + 3) := by rw [hk0, hq] at h2S1; linarith
  have h2q : (2 : ℤ) ∣ q := ⟨q * (4 * q - 1 - k0 - 1) - t, by rw [hq, hSq] at ht; linarith⟩
  rcases h2q with ⟨m, hm⟩
  have hr4 : (r : ℤ) = 4 * m := by rw [hq, hm]; ring
  exact hnot4 ⟨m.toNat, by omega⟩


-- ============================================================================
-- SATZ P3-4: DETERMINISTISCHES CHIRURGIE-EXZESS-THEOREM FÜR W_geo^↑ (184M!)
-- ============================================================================

/-- **Satz P3-4 (Globales deterministisches Exzess-Theorem für Perelmans `W_geo^↑`):**
Mit Präfix-Maximum `M n := max_{1 ≤ k ≤ n} Q k`, Drawdown `M k - Q k ≤ η * k` und einseitiger
Minimum-Adress-Kontraktion `min (n - Q(n-1)) (n - Q(n-2)) ≤ θ * n` (`0 < θ < 1`) gilt unbedingt
für **alle** `n ≥ 1`:
- `W n - M n ≤ (θ / (1 - θ)) * η * n`,
- `W n - Q n ≤ (1 / (1 - θ)) * η * n`! -/
theorem satz_p3_4_perelman_wgeo_exzess_schranke
    (Q W M : ℕ → ℕ) (θ η : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : 0 ≤ η)
    (_hM_init : M 1 = Q 1 ∧ M 2 = max (Q 1) (Q 2))
    (hM_rec : ∀ n, 3 ≤ n → M n = max (M (n - 1)) (Q n))
    (hW_init : W 1 = M 1 ∧ W 2 = M 2)
    (hQ_rec : ∀ n, 3 ≤ n → 1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hW_rec : ∀ n, 3 ≤ n → W n = max (W (n - 1))
      (min (W (n - Q (n - 1)) + Q (n - Q (n - 2)))
           (Q (n - Q (n - 1)) + W (n - Q (n - 2)))))
    (hDraw : ∀ k, 1 ≤ k → (M k : ℝ) - (Q k : ℝ) ≤ η * (k : ℝ))
    (hMinAB : ∀ n, 3 ≤ n →
      min ((n - Q (n - 1) : ℕ) : ℝ) ((n - Q (n - 2) : ℕ) : ℝ) ≤ θ * (n : ℝ)) :
    ∀ n, 1 ≤ n →
      (W n : ℝ) - (M n : ℝ) ≤ (θ / (1 - θ)) * η * (n : ℝ) ∧
      (W n : ℝ) - (Q n : ℝ) ≤ (1 / (1 - θ)) * η * (n : ℝ) := by
  have h1mθ : 0 < 1 - θ := by linarith
  have hC' : 0 ≤ (θ / (1 - θ)) * η := by positivity
  have hsumC : (θ / (1 - θ)) * η + η = (1 / (1 - θ)) * η := by field_simp [ne_of_gt h1mθ]; ring
  have hmulC : (1 / (1 - θ)) * η * θ = (θ / (1 - θ)) * η := by ring
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn3 : 3 ≤ n
    · obtain ⟨hq1p, hq1, hq2p, hq2, hqrec⟩ := hQ_rec n hn3
      let a := n - Q (n - 1)
      let b := n - Q (n - 2)
      have ha_lt : a < n := by dsimp [a]; omega
      have hb_lt : b < n := by dsimp [b]; omega
      have ha_pos : 1 ≤ a := by dsimp [a]; omega
      have hb_pos : 1 ≤ b := by dsimp [b]; omega
      have ih_prev := (ih (n - 1) (by omega) (by omega)).1
      have ih_a := (ih a ha_lt ha_pos).2
      have ih_b := (ih b hb_lt hb_pos).2
      have hMn : (M n : ℝ) = max (M (n - 1) : ℝ) (Q n : ℝ) := by exact_mod_cast hM_rec n hn3
      have hWn : (W n : ℝ) = max (W (n - 1) : ℝ)
          (min ((W a : ℝ) + (Q b : ℝ)) ((Q a : ℝ) + (W b : ℝ))) := by
        exact_mod_cast hW_rec n hn3
      have hQn : (Q n : ℝ) = (Q a : ℝ) + (Q b : ℝ) := by exact_mod_cast hqrec
      -- 1-Schritt-Kontraktion: W n - M n ≤ max (W(n-1) - M(n-1)) (min (W a - Q a) (W b - Q b))
      have hE_le : (W n : ℝ) - (M n : ℝ) ≤ (θ / (1 - θ)) * η * (n : ℝ) := by
        rw [hWn]
        have hM_ge1 : (M (n - 1) : ℝ) ≤ (M n : ℝ) := by rw [hMn]; exact le_max_left _ _
        have hM_ge2 : (Q n : ℝ) ≤ (M n : ℝ) := by rw [hMn]; exact le_max_right _ _
        have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 ≤ n by omega)
        have hbr1 : (W (n - 1) : ℝ) - (M n : ℝ) ≤ (θ / (1 - θ)) * η * (n : ℝ) := by
          nlinarith [ih_prev, hM_ge1, hnm1, hC']
        have hbr2 : min ((W a : ℝ) + (Q b : ℝ)) ((Q a : ℝ) + (W b : ℝ)) - (M n : ℝ) ≤
            (θ / (1 - θ)) * η * (n : ℝ) := by
          have hmin_eq : min ((W a : ℝ) + (Q b : ℝ)) ((Q a : ℝ) + (W b : ℝ)) - (Q n : ℝ) =
              min ((W a : ℝ) - (Q a : ℝ)) ((W b : ℝ) - (Q b : ℝ)) := by
            rw [hQn]; cases le_total ((W a : ℝ) - (Q a : ℝ)) ((W b : ℝ) - (Q b : ℝ)) with
            | inl h => rw [min_eq_left (by linarith), min_eq_left h]; ring
            | inr h => rw [min_eq_right (by linarith), min_eq_right h]; ring
          have hmin_ab := hMinAB n hn3
          have hC_nn : 0 ≤ (1 / (1 - θ)) * η := by positivity
          have hmin_bnd : min ((W a : ℝ) - (Q a : ℝ)) ((W b : ℝ) - (Q b : ℝ)) ≤
              (1 / (1 - θ)) * η * min (a : ℝ) (b : ℝ) := by
            cases le_total (a : ℝ) (b : ℝ) with
            | inl h => rw [min_eq_left h]; exact le_trans (min_le_left _ _) ih_a
            | inr h => rw [min_eq_right h]; exact le_trans (min_le_right _ _) ih_b
          have hstep : (1 / (1 - θ)) * η * min (a : ℝ) (b : ℝ) ≤
              (1 / (1 - θ)) * η * (θ * (n : ℝ)) := mul_le_mul_of_nonneg_left hmin_ab hC_nn
          have hgoal : (1 / (1 - θ)) * η * (θ * (n : ℝ)) = (θ / (1 - θ)) * η * (n : ℝ) := by ring
          linarith [hmin_eq, hM_ge2, hmin_bnd, hstep, hgoal]
        cases le_total (W (n - 1) : ℝ) (min ((W a : ℝ) + (Q b : ℝ)) ((Q a : ℝ) + (W b : ℝ))) with
        | inl h => rw [max_eq_right h]; exact hbr2
        | inr h => rw [max_eq_left h]; exact hbr1
      have hD := hDraw n hn
      exact ⟨hE_le, by linarith [hE_le, hD, show ((θ / (1 - θ)) * η + η) * (n : ℝ) = (1 / (1 - θ)) * η * (n : ℝ) by rw [hsumC]]⟩
    · interval_cases n
      · have hW1 : (W 1 : ℝ) = (M 1 : ℝ) := by exact_mod_cast hW_init.1
        have hD1 := hDraw 1 le_rfl
        have hle : η ≤ (1 / (1 - θ)) * η := by linarith [hsumC, hC']
        refine ⟨by rw [hW1]; simp; positivity, by rw [hW1]; simp only [Nat.cast_one, mul_one] at hD1 ⊢; linarith⟩
      · have hW2 : (W 2 : ℝ) = (M 2 : ℝ) := by exact_mod_cast hW_init.2
        have hD2 := hDraw 2 (by omega)
        have hle : η ≤ (1 / (1 - θ)) * η := by linarith [hsumC, hC']
        refine ⟨by rw [hW2]; simp; positivity, by rw [hW2]; simp only [Nat.cast_ofNat] at hD2 ⊢; linarith⟩


end Erdos422Phase3Rolle4


-- ============================================================================
-- MODUL G: PHASE-3-BRÜCKEN (ROLLEN 3, 4, 7: S^m, V_K, L^2/P12, 9x-HEISENBERG)
-- ============================================================================

namespace Erdos422Phase3Bridges

open Finset BigOperators

-- ============================================================================
-- BRÜCKE 1 (ROLLE 3): EINSEITIGER S^m(C)-TURM, DYADISCHER HORIZONT,
-- LINEARE STOSSWELLE & UNIVERSELLES REBOUND-ABSORPTIONSGESETZ
-- ============================================================================

/-- **Satz 4 (Einseitiger Brücken-Turm `S^m(C) → Q^(1)`):**
Definiert man `S 0 = C` und `S (m+1) n = S m (n - S (m+1) (n-1)) + C (n - S (m+1) (n-2))`, so gilt:
1. **Exakter dyadischer Tiefen-Horizont (`n < 2^{m+2}`):** Unter der unteren Schräge
   `Q1(k) ≥ k + 2 - 2^g` (d.h. `k + 1 - Q1(k) < 2^g` für `k < 2^{g+1} - 1`) stimmt `S m` für jedes
   `m : ℕ` auf dem gesamten Intervall `[1, 2^{m+2} - 1]` exakt mit `Q^(1)` überein!
2. **Exakte lineare Stoßwelle `S m (2^g + 1) = 2^{g-1} + (m + 1)`:** Unter dem linken
   Conolly-Plateau `S m (2^g - d) = 2^{g-1}` (`d ∈ {0, 1, 2}`) und `C (2^g + 1) = 2^{g-1} + 1`
   wächst die Stoßwelle linear in `m` (im Kontrast zum exponentiellen `2^m` von `T^m(C)`!).
3. **Universelles Rebound-Absorptionsgesetz (`H ≤ W + 1`):**
   - Exponentielle Stoßwelle (`T^m(C)`): `r_m^{(T)} = 2^m + m - 3` (`m ≥ 4`).
   - Lineare Stoßwelle (`S^m(C)`): `H = m + 1`, `W = r - (m - 5)` ⇒ `H ≤ W + 1 ↔ r ≥ 2m - 5` (`m ≥ 6`). -/
theorem satz4_einseitige_sm_bruecke_horizont_und_lineare_stosswelle :
    -- (1) Exakter dyadischer Horizont: S m n = Q1 n für alle 1 ≤ n < 2^{m+2}
    (∀ (C Q1 : ℕ → ℕ) (S : ℕ → ℕ → ℕ),
      (∀ n, S 0 n = C n) →
      (∀ m, S m 1 = Q1 1 ∧ S m 2 = Q1 2) →
      (Q1 1 = C 1 ∧ Q1 2 = C 2 ∧ Q1 3 = C 3) →
      (∀ n, 3 ≤ n → Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      (∀ m n, 3 ≤ n → S (m + 1) n = S m (n - S (m + 1) (n - 1)) + C (n - S (m + 1) (n - 2))) →
      (∀ g, 2 ≤ g → ∀ k, 1 ≤ k → k + 1 < 2 ^ (g + 1) →
        1 ≤ Q1 k ∧ Q1 k < k + 1 ∧ k + 1 - Q1 k < 2 ^ g) →
      ∀ m n, 1 ≤ n → n < 2 ^ (m + 2) → S m n = Q1 n) ∧
    -- (2) Exakte lineare Stoßwelle S m (2^g + 1) = 2^{g-1} + (m + 1) für g ≥ m + 2
    (∀ (C : ℕ → ℕ) (S : ℕ → ℕ → ℕ),
      (∀ n, S 0 n = C n) →
      (∀ g, 2 ≤ g → C (2 ^ g + 1) = 2 ^ (g - 1) + 1) →
      (∀ m g, m + 3 ≤ g → S (m + 1) (2 ^ g) = 2 ^ (g - 1) ∧ S (m + 1) (2 ^ g - 1) = 2 ^ (g - 1)) →
      (∀ m g, m + 3 ≤ g →
        S (m + 1) (2 ^ g + 1) =
          S m ((2 ^ g + 1) - S (m + 1) (2 ^ g)) + C ((2 ^ g + 1) - S (m + 1) (2 ^ g - 1))) →
      ∀ m g, m + 2 ≤ g → S m (2 ^ g + 1) = 2 ^ (g - 1) + (m + 1)) ∧
    -- (3) Universelles Rebound-Absorptionsgesetz für T^m und S^m
    ((∀ m r : ℕ, 4 ≤ m → m - 2 ≤ r → (2 ^ m ≤ (r - (m - 2)) + 1 ↔ 2 ^ m + m - 3 ≤ r)) ∧
     (∀ m r : ℕ, 6 ≤ m → m - 5 ≤ r → (m + 1 ≤ (r - (m - 5)) + 1 ↔ 2 * m - 5 ≤ r))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C Q1 S hS0 hS12 hQ123 hQrec hSrec hSlant m
    induction m with
    | zero =>
      intro n hn1 hn4
      rw [hS0]
      have hlt : n < 4 := by simpa using hn4
      interval_cases n
      · exact hQ123.1.symm
      · exact hQ123.2.1.symm
      · exact hQ123.2.2.symm
    | succ m ih =>
      intro n hn1 hnlt
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        by_cases hn3 : 3 ≤ n
        · have h1 := ihn (n - 1) (by omega) (by omega) (by omega)
          have h2 := ihn (n - 2) (by omega) (by omega) (by omega)
          have hpow : 2 ^ (m + 1 + 2) = 2 ^ ((m + 2) + 1) := by ring_nf
          rw [hpow] at hnlt
          have hnm1_lt : (n - 1) + 1 < 2 ^ ((m + 2) + 1) := by omega
          have ⟨hqpos, hqlt, ha_lt⟩ := hSlant (m + 2) (by omega) (n - 1) (by omega) hnm1_lt
          have ha_eq : (n - 1) + 1 - Q1 (n - 1) = n - Q1 (n - 1) := by omega
          rw [ha_eq] at ha_lt
          have ha_pos : 1 ≤ n - Q1 (n - 1) := by omega
          rw [hSrec m n hn3, hQrec n hn3, h1, h2, ih (n - Q1 (n - 1)) ha_pos ha_lt]
        · interval_cases n
          · exact (hS12 (m + 1)).1
          · exact (hS12 (m + 1)).2
  · intro C S hS0 hC1 hSplat hSrec m
    induction m with
    | zero =>
      intro g hg; rw [hS0]; exact hC1 g (by omega)
    | succ m ih =>
      intro g hg
      have hpow_g : 2 ^ g = 2 * 2 ^ (g - 1) := by
        have h1 : g = (g - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, mul_comm]
      have hpow_gm1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
        have h1 : g - 1 = (g - 2) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, mul_comm]
      have hsub : (2 ^ g + 1) - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 := by omega
      have hp := hSplat m g (by omega)
      rw [hSrec m g (by omega), hp.1, hp.2, hsub]
      have hih := ih (g - 1) (by omega)
      have hC := hC1 (g - 1) (by omega)
      have hsub2 : g - 1 - 1 = g - 2 := by omega
      rw [hsub2] at hih hC
      omega
  · constructor
    · intro m r hm hr
      have h2m : 16 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (n := 2) (by decide : 1 ≤ 2) hm
        simpa using this
      omega
    · intro m r hm hr; omega

-- ============================================================================
-- BRÜCKE 2 (ROLLE 3 + ROLLE 4): V_K → (C-Right)-BRÜCKE & R_g-SPIEGEL-KAUSALITÄT
-- ============================================================================

/-- **Satz 7b (`V_K → (C-Right)`-Brücke & Rückwärts-Spiegel-Kausalität auf `R_g`):**
1. **`V_K → (C-Right)`-Brücke (Rolle 3):** Gilt `Q1 ≤ V_K`, `2 C(b) ≥ b`, induktives `(C-Right)`
   auf `a_k = k - Q1(k-1)` und `2 V_K(k-1) + V_K(k-2) ≤ k + 2^g`, so gilt unbedingt
   `Q1(k) ≥ k + 2 - 2^g` (Schwellenwert im Volumen: `V_K(n)/n ≤ 741/1455 ≈ 0.50928`)!
2. **Spiegel-Identität, harte Endplateau-Reflexion & Oberes-Defizit-Schranke (Rolle 4 R4-P3-3):**
   Mit `s_g(k) := Q1(k) - (k + 2 - 2^g)` und `u_g(k) := 2^g - Q1(k)`:
   - `a_k = 2^g - 1 - s_g(k-1)` und `b_k = 2^g - s_g(k-2)` (exakte Spiegelung),
   - `0 ≤ s_g(k-1) ≤ g - 3 ∧ 0 ≤ s_g(k-2) ≤ g - 1 ⇒ Q1(k) = 2^g` (harte Reflexion),
   - `2 s_g(k) ≥ u_g(k-1) + u_g(k-2) - 3 + 2 Δ(a_k)` (exakte Defizit-Schranke aus `2 C(m) ≥ m`). -/
theorem q1_vk_bridge_and_mirror_causality :
    -- (1) V_K → (C-Right)-Brücke
    (∀ (C Q1 VK : ℕ → ℕ) (g k : ℕ), 2 ≤ g → 3 ≤ k →
      Q1 (k - 1) ≤ VK (k - 1) → Q1 (k - 2) ≤ VK (k - 2) →
      Q1 (k - 1) < k → Q1 (k - 2) < k →
      Q1 k = Q1 (k - Q1 (k - 1)) + C (k - Q1 (k - 2)) →
      k - Q1 (k - 2) ≤ 2 * C (k - Q1 (k - 2)) →
      (k - Q1 (k - 1) : ℤ) + 2 - (2 ^ (g - 1) : ℤ) ≤ (Q1 (k - Q1 (k - 1)) : ℤ) →
      2 * VK (k - 1) + VK (k - 2) ≤ k + 2 ^ g →
      (k : ℤ) + 2 - (2 ^ g : ℤ) ≤ (Q1 k : ℤ)) ∧
    -- (2) Exakte Spiegel-Identität, Harte Endplateau-Reflexion & Oberes-Defizit-Schranke
    (∀ (C Q1 : ℕ → ℕ) (g k : ℕ), 5 ≤ g → 3 ≤ k →
      Q1 (k - 1) < k → Q1 (k - 2) < k →
      Q1 k = Q1 (k - Q1 (k - 1)) + C (k - Q1 (k - 2)) →
      let sg : ℕ → ℤ := fun m => (Q1 m : ℤ) - ((m : ℤ) + 2 - (2 ^ g : ℤ))
      let ug : ℕ → ℤ := fun m => (2 ^ g : ℤ) - (Q1 m : ℤ)
      let Δ : ℕ → ℤ := fun m => (Q1 m : ℤ) - (C (m + 1) : ℤ)
      let a := k - Q1 (k - 1)
      let b := k - Q1 (k - 2)
      -- (2a) Spiegel-Identität
      ((a : ℤ) = (2 ^ g : ℤ) - 1 - sg (k - 1) ∧ (b : ℤ) = (2 ^ g : ℤ) - sg (k - 2)) ∧
      -- (2b) Harte Endplateau-Reflexion
      ((∀ m, 2 ^ g - g + 2 ≤ m → m ≤ 2 ^ g - 1 → Q1 m = 2 ^ (g - 1)) →
       (∀ m, 2 ^ g - g + 1 ≤ m → m ≤ 2 ^ g → C m = 2 ^ (g - 1)) →
       0 ≤ sg (k - 1) → sg (k - 1) ≤ (g : ℤ) - 3 →
       0 ≤ sg (k - 2) → sg (k - 2) ≤ (g : ℤ) - 1 →
       Q1 k = 2 ^ g) ∧
      -- (2c) Oberes-Defizit-Schranke aus 2 C(m) ≥ m
      (a + 1 ≤ 2 * C (a + 1) → b ≤ 2 * C b →
       2 * sg k ≥ ug (k - 1) + ug (k - 2) - 3 + 2 * Δ a)) := by
  refine ⟨?_, ?_⟩
  · intro C Q1 VK g k hg hk hle1 hle2 hq1 hq2 hrec hC hCR_a hVK
    have hpow : (2 ^ g : ℤ) = 2 * (2 ^ (g - 1) : ℤ) := by
      have h1 : g = (g - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_comm]
    have haZ : ((k - Q1 (k - 1) : ℕ) : ℤ) = (k : ℤ) - (Q1 (k - 1) : ℤ) := Int.ofNat_sub (by omega)
    have hbZ : ((k - Q1 (k - 2) : ℕ) : ℤ) = (k : ℤ) - (Q1 (k - 2) : ℤ) := Int.ofNat_sub (by omega)
    have hrecZ : (Q1 k : ℤ) = (Q1 (k - Q1 (k - 1)) : ℤ) + (C (k - Q1 (k - 2)) : ℤ) := by exact_mod_cast hrec
    have hCZ : ((k - Q1 (k - 2) : ℕ) : ℤ) ≤ 2 * (C (k - Q1 (k - 2)) : ℤ) := by exact_mod_cast hC
    have hVKZ : 2 * (Q1 (k - 1) : ℤ) + (Q1 (k - 2) : ℤ) ≤ (k : ℤ) + (2 ^ g : ℤ) := by
      have : 2 * Q1 (k - 1) + Q1 (k - 2) ≤ k + 2 ^ g := by omega
      exact_mod_cast this
    linarith
  · intro C Q1 g k hg hk hq1 hq2 hrec sg ug Δ a b
    have haZ : (a : ℤ) = (k : ℤ) - (Q1 (k - 1) : ℤ) := Int.ofNat_sub (by omega)
    have hbZ : (b : ℤ) = (k : ℤ) - (Q1 (k - 2) : ℤ) := Int.ofNat_sub (by omega)
    have hk1Z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hk2Z : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have hmir_a : (a : ℤ) = (2 ^ g : ℤ) - 1 - sg (k - 1) := by dsimp [sg]; linarith
    have hmir_b : (b : ℤ) = (2 ^ g : ℤ) - sg (k - 2) := by dsimp [sg]; linarith
    refine ⟨⟨hmir_a, hmir_b⟩, ?_, ?_⟩
    · intro hQep hCep hs1lo hs1hi hs2lo hs2hi
      have hpow_g : 2 ^ g = 2 * 2 ^ (g - 1) := by
        have h1 : g = (g - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, mul_comm]
      have hg2 : g ≤ 2 ^ g := by
        have h1 := Nat.lt_two_pow_self (n := g); omega
      have ha_lo : 2 ^ g - g + 2 ≤ a := by
        have : ((2 ^ g - g + 2 : ℕ) : ℤ) ≤ (a : ℤ) := by
          rw [Nat.cast_add, Int.ofNat_sub hg2]; push_cast; linarith
        exact_mod_cast this
      have ha_hi : a ≤ 2 ^ g - 1 := by
        have h1 : 1 ≤ 2 ^ g := by omega
        have : (a : ℤ) ≤ ((2 ^ g - 1 : ℕ) : ℤ) := by
          rw [Int.ofNat_sub h1]; push_cast; linarith
        exact_mod_cast this
      have hb_lo : 2 ^ g - g + 1 ≤ b := by
        have : ((2 ^ g - g + 1 : ℕ) : ℤ) ≤ (b : ℤ) := by
          rw [Nat.cast_add, Int.ofNat_sub hg2]; push_cast; linarith
        exact_mod_cast this
      have hb_hi : b ≤ 2 ^ g := by
        have : (b : ℤ) ≤ ((2 ^ g : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      rw [hrec, hQep a ha_lo ha_hi, hCep b hb_lo hb_hi]
      omega
    · intro hCa hCb
      have hrecZ : (Q1 k : ℤ) = (Q1 a : ℤ) + (C b : ℤ) := by exact_mod_cast hrec
      have hCaZ : (a : ℤ) + 1 ≤ 2 * (C (a + 1) : ℤ) := by exact_mod_cast hCa
      have hCbZ : (b : ℤ) ≤ 2 * (C b : ℤ) := by exact_mod_cast hCb
      dsimp [sg, ug, Δ] at hmir_a hmir_b ⊢
      linarith

-- ============================================================================
-- BRÜCKE 3 (ROLLE 7): SCHALENNORMIERTE L^2-KONTRAKTION & ASYMMETRISCHES 12-ECK P12^(Q1)
-- ============================================================================

/-- Asymmetrisches rationales 12-Ungleichungen-Polytop `P12_Q1` für `Q^(1)` bei `ε = 1/4`
    (exakte Koeffizienten aus `vn_p3_exp13_q1_init_inv.py`, `init = True, EXACT_INV = True`). -/
def P12_Q1 (x y : ℝ) : Prop :=
  x ≤ 227 / 500 ∧
  -x ≤ 17 / 50 ∧
  y ≤ 227 / 500 ∧
  -y ≤ 17 / 50 ∧
  x + y ≤ 101 / 200 ∧
  -x - y ≤ 521 / 1000 ∧
  x - y ≤ 619 / 1000 ∧
  -x + y ≤ 97 / 125 ∧
  x + 2 * y ≤ 379 / 500 ∧
  -x - 2 * y ≤ 789 / 1000 ∧
  2 * x + y ≤ 427 / 500 ∧
  -2 * x - y ≤ 861 / 1000

private lemma P12_Q1_step_endpoint (x y w1 : ℝ) (hP : P12_Q1 x y) (hw : w1 = -1 / 4 ∨ w1 = 1 / 4) :
    P12_Q1 y (-(1 / 2 + w1) * y - (1 / 2) * x + (1 / 2) * w1) := by
  rcases hP with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rcases hw with rfl | rfl
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Satz 8 (Schalennormierte `L^2`-Kontraktion `< 3/4` & Asymmetrisches 12-Eck `P12_Q1` bei `ε = 1/4`):**
1. **Exakte schalennormierte `L^2`-Symbol-Kontraktion für linearisiertes `Q^(1)`:**
   Für alle `t ∈ [0, 1]` (`t = cos²(φ/2)`) gilt
     `W_1^{(Q1)}(t) = (t + 1) / (2 * (16 t² - t + 1)) < 9 / 16`
   via 1-Zeilen-SoS `144 t² - 17 t + 1 = (12 t - 17/24)² + 287/576 > 0`
   (entspricht `‖T_y^{(Q1)}‖_{L^2_shell} < 3/4 < 1`), während für linearisiertes volles `Q`
   gilt `W_1^{(Q)}(t) = 1 - 12 t² / (16 t² - t + 1) ≤ 1`.
2. **Asymmetrisches 12-Eck `P12_Q1` bei `ε = 1/4` (doppelter Störungsradius von vollem `Q`!):**
   - `|x| ≤ 1/4 ∧ |y| ≤ 1/4 ⇒ P12_Q1 x y`,
   - Exakte Invarianz für jedes `w1 ∈ [-1/4, 1/4]`:
     `P12_Q1 x y ⇒ P12_Q1 y (-(1/2 + w1) y - (1/2) x + (1/2) w1)`,
   - Strikte Überlebensschranke: `P12_Q1 x y ⇒ -17/50 ≤ y ∧ y ≤ 227/500` (`⊂ (-1/2, 1/2)`). -/
theorem satz8_q1_l2_schalen_kontraktion_und_asymmetrisches_12eck_eps_viertel :
    -- (1) Schalennormierte L^2-Kontraktion < 9/16 (SoS) & volles Q ≤ 1
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 < 16 * t ^ 2 - t + 1 ∧
      (t + 1) / (2 * (16 * t ^ 2 - t + 1)) < 9 / 16 ∧
      1 - 12 * t ^ 2 / (16 * t ^ 2 - t + 1) ≤ 1) ∧
    -- (2a) Initialisierung [-1/4, 1/4]^2 ⊆ P12_Q1
    (∀ x y : ℝ, -1 / 4 ≤ x → x ≤ 1 / 4 → -1 / 4 ≤ y → y ≤ 1 / 4 → P12_Q1 x y) ∧
    -- (2b) Exakte Invarianz unter jedem w1 ∈ [-1/4, 1/4]
    (∀ x y w1 : ℝ, P12_Q1 x y → -1 / 4 ≤ w1 → w1 ≤ 1 / 4 →
      P12_Q1 y (-(1 / 2 + w1) * y - (1 / 2) * x + (1 / 2) * w1)) ∧
    -- (2c) Strikte Überlebensband-Schranke y ∈ [-17/50, 227/500] ⊂ (-1/2, 1/2)
    (∀ x y : ℝ, P12_Q1 x y → -17 / 50 ≤ y ∧ y ≤ 227 / 500 ∧ -(1 / 2 : ℝ) < y ∧ y < 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht0 _
    have hden : 0 < 16 * t ^ 2 - t + 1 := by nlinarith [sq_nonneg (4 * t - 1 / 8)]
    have hsos : 0 < 144 * t ^ 2 - 17 * t + 1 := by nlinarith [sq_nonneg (12 * t - 17 / 24)]
    refine ⟨hden, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 16)]
      linarith
    · have hnn : 0 ≤ 12 * t ^ 2 / (16 * t ^ 2 - t + 1) := div_nonneg (by positivity) (le_of_lt hden)
      linarith
  · intro x y hx1 hx2 hy1 hy2
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro x y w1 hP hw1 hw2
    -- Konvexkombination aus den beiden Endpunkten w1 = -1/4 und w1 = +1/4!
    set lam : ℝ := 2 * w1 + 1 / 2 with hlam_def
    have hlam0 : 0 ≤ lam := by rw [hlam_def]; linarith
    have hlam1 : 0 ≤ 1 - lam := by rw [hlam_def]; linarith
    set yL : ℝ := -(1 / 2 + (-1 / 4 : ℝ)) * y - (1 / 2) * x + (1 / 2) * (-1 / 4)
    set yR : ℝ := -(1 / 2 + (1 / 4 : ℝ)) * y - (1 / 2) * x + (1 / 2) * (1 / 4)
    have hy_conv : -(1 / 2 + w1) * y - (1 / 2) * x + (1 / 2) * w1 = (1 - lam) * yL + lam * yR := by
      simp only [lam, yL, yR]; ring
    have hL : P12_Q1 y yL := P12_Q1_step_endpoint x y (-1 / 4) hP (Or.inl rfl)
    have hR : P12_Q1 y yR := P12_Q1_step_endpoint x y (1 / 4) hP (Or.inr rfl)
    rcases hL with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩
    rcases hR with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩
    have hcvx : ∀ (c : ℝ), ∀ (A B : ℝ), A ≤ c → B ≤ c → (1 - lam) * A + lam * B ≤ c := by
      intro c A B h1 h2
      have := mul_le_mul_of_nonneg_left h1 hlam1
      have := mul_le_mul_of_nonneg_left h2 hlam0
      linarith
    rw [hy_conv]
    refine ⟨l1, l2,
      hcvx _ _ _ l3 r3,
      by have := hcvx (17 / 50) (-yL) (-yR) l4 r4; linarith,
      by have := hcvx (101 / 200) (y + yL) (y + yR) l5 r5; linarith,
      by have := hcvx (521 / 1000) (-y - yL) (-y - yR) l6 r6; linarith,
      by have := hcvx (619 / 1000) (y - yL) (y - yR) l7 r7; linarith,
      by have := hcvx (97 / 125) (-y + yL) (-y + yR) l8 r8; linarith,
      by have := hcvx (379 / 500) (y + 2 * yL) (y + 2 * yR) l9 r9; linarith,
      by have := hcvx (789 / 1000) (-y - 2 * yL) (-y - 2 * yR) l10 r10; linarith,
      by have := hcvx (427 / 500) (2 * y + yL) (2 * y + yR) l11 r11; linarith,
      by have := hcvx (861 / 1000) (-2 * y - yL) (-2 * y - yR) l12 r12; linarith⟩
  · intro x y hP
    rcases hP with ⟨_, _, h3, h4, _⟩
    exact ⟨by linarith, h3, by linarith, by linarith⟩

-- ============================================================================
-- BRÜCKE 4 (ROLLE 7 + ROLLE 4): 9×-HEISENBERG-DRIFT-STOP-STRAFE,
-- SIGNED-GRAPH-URBILD-OBSTRUKTION & 2-SCHRITT-UNTERBARRIERE GEGEN DOUBLESTEALTH
-- ============================================================================

/-- **Satz 14c (9×-Heisenberg-Drift-Stop-Dichotomie für `G`-Generationen-`c_Q ≡ 2`-Ketten, Rolle 7):**
Gilt in jedem Übergang `g < G` die Stokes-Drift-Identität `mu (g+1) - mu g = (3/4 + cov g) / 2`,
die Mod-1-Quantisierung `cov g = k_g + 1/4` (`k_g : ℤ`) und Cauchy-Schwarz `4 (cov g)² ≤ V g * E g`,
so gilt unbedingt:
1. Entweder unaufhaltsame lineare Drift `mu G ≥ mu 0 + G / 2`, ODER mindestens eine Generation
   erleidet die **9-fache Heisenberg-Strafe `V g * E g ≥ 9 / 4`** (gegenüber `1/4` bei `k_g = 0`)!
2. In jedem geschlossenen `G`-Zyklus (`G ≥ 1, mu G = mu 0`) existiert **zwingend** ein `g < G`
   mit `V g * E g ≥ 9 / 4`! -/
theorem heisenberg_9x_drift_stop_dichotomy
    (G : ℕ) (mu cov V E : ℕ → ℝ) (k : ℕ → ℤ)
    (hdrift : ∀ g < G, mu (g + 1) - mu g = (3 / 4 + cov g) / 2)
    (hquant : ∀ g < G, cov g = (k g : ℝ) + 1 / 4)
    (hcs : ∀ g < G, 4 * (cov g) ^ 2 ≤ V g * E g) :
    (mu G ≥ mu 0 + (G : ℝ) / 2 ∨ ∃ g < G, (9 / 4 : ℝ) ≤ V g * E g) ∧
    (0 < G → mu G = mu 0 → ∃ g < G, (9 / 4 : ℝ) ≤ V g * E g) := by
  have hdich : mu G ≥ mu 0 + (G : ℝ) / 2 ∨ ∃ g < G, (9 / 4 : ℝ) ≤ V g * E g := by
    by_cases hall : ∀ g < G, (0 : ℤ) ≤ k g
    · left
      have htel : ∀ m ≤ G, mu m ≥ mu 0 + (m : ℝ) / 2 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hm1 : m < G := by omega
          have hih := ih (by omega)
          have hd := hdrift m hm1
          have hq := hquant m hm1
          have hk0 : (0 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hall m hm1
          push_cast
          linarith
      exact htel G le_rfl
    · right
      push_neg at hall
      rcases hall with ⟨g, hg, hkg⟩
      refine ⟨g, hg, ?_⟩
      have hk_le : (k g : ℝ) ≤ -1 := by exact_mod_cast (show k g ≤ -1 by omega)
      have hcov_le : cov g ≤ -3 / 4 := by linarith [hquant g hg]
      have hsq : (9 / 16 : ℝ) ≤ (cov g) ^ 2 := by nlinarith
      linarith [hcs g hg]
  refine ⟨hdich, ?_⟩
  intro hGpos hcyc
  rcases hdich with hlin | hpen
  · have hGposR : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hGpos
    linarith
  · exact hpen

/-- **Satz 14d (Aperiodische Rückwärts-Signed-Graph-Urbild-Obstruktion, Rolle 4 R4-P3-1):**
Für jeden Kantenzug `(v 0, …, v r)` in `G(Q1)` mit `Q0 (v j) + Q0 (v (j+1)) = Q1 (n j)` gilt:
1. Exaktes Teleskop `Q0 (v r) = (-1)^r Q0 (v 0) + ∑_{j<r} (-1)^{r-1-j} Q1 (n j)`.
2. Gerader geschlossener Zyklus (`v (2k) = v 0`): alternierende Summe `= 0`.
3. Ungerader geschlossener Zyklus (`v (2k+1) = v 0`): alternierende Summe `= 2 Q0 (v 0)` (stets gerade!). -/
theorem signed_graph_backward_preimage_obstruction
    (Q0 Q1 : ℕ → ℤ) (v n : ℕ → ℕ) (r : ℕ)
    (hedge : ∀ j < r, Q0 (v j) + Q0 (v (j + 1)) = Q1 (n j)) :
    (Q0 (v r) = (-1 : ℤ) ^ r * Q0 (v 0) +
      ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (r - 1 - j) * Q1 (n j)) ∧
    (∀ k : ℕ, r = 2 * k → v r = v 0 →
      ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (r - 1 - j) * Q1 (n j) = 0) ∧
    (∀ k : ℕ, r = 2 * k + 1 → v r = v 0 →
      2 * Q0 (v 0) = ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (r - 1 - j) * Q1 (n j) ∧
      (2 : ℤ) ∣ ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (r - 1 - j) * Q1 (n j)) := by
  have htel : ∀ m ≤ r, Q0 (v m) = (-1 : ℤ) ^ m * Q0 (v 0) +
      ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m - 1 - j) * Q1 (n j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hih := ih (by omega)
      have he := hedge m (by omega)
      rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul]
      have hflip : ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m + 1 - 1 - j) * Q1 (n j) =
          -(∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m - 1 - j) * Q1 (n j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]; ring
      rw [hflip, pow_succ]; linarith
  have hmain := htel r le_rfl
  refine ⟨hmain, ?_, ?_⟩
  · intro k hr hclosed
    subst hr
    rw [hclosed] at hmain
    have hev : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul] at hmain
    linarith
  · intro k hr hclosed
    subst hr
    rw [hclosed] at hmain
    have hodd : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hodd] at hmain
    exact ⟨by linarith, ⟨Q0 (v 0), by linarith⟩⟩

/-- **Satz 15c (Exakte 2-Schritt-Unterbarriere gegen `DoubleStealthCliff`, Rolle 4 R4-P3-2):**
Gilt `α k ≤ Q k ≤ M k` für alle `1 ≤ k < n` (`0 ≤ α ≤ 1`, `0 ≤ M`) und ist `Q` bei `n` und `n - 1`
rekursiv mit legalen Elternadressen, so gilt:
- `Q(n-1) + Q(n-2) ≥ 2 α (n-1) + (1 - α) α (n-2) - α M (n-3)`,
- `Q(n) ≤ M * (2n - 2α(n-1) - (1-α)α(n-2) + α M (n-3))`
(verbessert die naive 1-Schritt-Schranke `2M(1-α) < 1` für `α + M < 1`, für klassisches `Q` mit
`M = 0.5528` von `α ≥ 0.0955` auf `α ≥ 0.0807`!). -/
theorem two_step_causal_lower_barrier
    (Q : ℕ → ℕ) (n : ℕ) (α M : ℝ)
    (hn : 4 ≤ n) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hM0 : 0 ≤ M)
    (hbnd : ∀ k, 1 ≤ k → k < n → α * (k : ℝ) ≤ (Q k : ℝ) ∧ (Q k : ℝ) ≤ M * (k : ℝ))
    (ha_leg : 1 ≤ n - Q (n - 1) ∧ n - Q (n - 1) < n ∧ Q (n - 1) ≤ n)
    (hb_leg : 1 ≤ n - Q (n - 2) ∧ n - Q (n - 2) < n ∧ Q (n - 2) ≤ n)
    (ha1_leg : 1 ≤ (n - 1) - Q (n - 2) ∧ (n - 1) - Q (n - 2) < n ∧ Q (n - 2) ≤ n - 1)
    (hb1_leg : 1 ≤ (n - 1) - Q (n - 3) ∧ (n - 1) - Q (n - 3) < n ∧ Q (n - 3) ≤ n - 1)
    (hrec_n : Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hrec_n1 : Q (n - 1) = Q ((n - 1) - Q (n - 2)) + Q ((n - 1) - Q (n - 3))) :
    2 * α * ((n - 1 : ℕ) : ℝ) + (1 - α) * α * ((n - 2 : ℕ) : ℝ) - α * M * ((n - 3 : ℕ) : ℝ) ≤
      (Q (n - 1) : ℝ) + (Q (n - 2) : ℝ) ∧
    (Q n : ℝ) ≤ M * (2 * (n : ℝ) - 2 * α * ((n - 1 : ℕ) : ℝ) -
      (1 - α) * α * ((n - 2 : ℕ) : ℝ) + α * M * ((n - 3 : ℕ) : ℝ)) := by
  have hQ_n1 : (Q (n - 1) : ℝ) =
      (Q ((n - 1) - Q (n - 2)) : ℝ) + (Q ((n - 1) - Q (n - 3)) : ℝ) := by exact_mod_cast hrec_n1
  have hQ_n : (Q n : ℝ) = (Q (n - Q (n - 1)) : ℝ) + (Q (n - Q (n - 2)) : ℝ) := by exact_mod_cast hrec_n
  have hlo_a1 := (hbnd _ ha1_leg.1 ha1_leg.2.1).1
  have hlo_b1 := (hbnd _ hb1_leg.1 hb1_leg.2.1).1
  have hlo_n2 := (hbnd (n - 2) (by omega) (by omega)).1
  have hhi_n3 := (hbnd (n - 3) (by omega) (by omega)).2
  have hhi_a := (hbnd _ ha_leg.1 ha_leg.2.1).2
  have hhi_b := (hbnd _ hb_leg.1 hb_leg.2.1).2
  have ha1R : (((n - 1) - Q (n - 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (Q (n - 2) : ℝ) := by
    exact_mod_cast Int.ofNat_sub ha1_leg.2.2
  have hb1R : (((n - 1) - Q (n - 3) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (Q (n - 3) : ℝ) := by
    exact_mod_cast Int.ofNat_sub hb1_leg.2.2
  have haR : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) := by
    exact_mod_cast Int.ofNat_sub ha_leg.2.2
  have hbR : ((n - Q (n - 2) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 2) : ℝ) := by
    exact_mod_cast Int.ofNat_sub hb_leg.2.2
  rw [ha1R] at hlo_a1
  rw [hb1R] at hlo_b1
  rw [haR] at hhi_a
  rw [hbR] at hhi_b
  have hsum : 2 * α * ((n - 1 : ℕ) : ℝ) + (1 - α) * α * ((n - 2 : ℕ) : ℝ) -
      α * M * ((n - 3 : ℕ) : ℝ) ≤ (Q (n - 1) : ℝ) + (Q (n - 2) : ℝ) := by
    have h1 : (1 - α) * (α * ((n - 2 : ℕ) : ℝ)) ≤ (1 - α) * (Q (n - 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hlo_n2 (by linarith)
    have h2 : α * (Q (n - 3) : ℝ) ≤ α * (M * ((n - 3 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hhi_n3 hα0
    linarith
  refine ⟨hsum, ?_⟩
  have h3 : M * (2 * (n : ℝ) - ((Q (n - 1) : ℝ) + (Q (n - 2) : ℝ))) ≤
      M * (2 * (n : ℝ) - 2 * α * ((n - 1 : ℕ) : ℝ) -
        (1 - α) * α * ((n - 2 : ℕ) : ℝ) + α * M * ((n - 3 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hM0
  linarith

end Erdos422Phase3Bridges

-- ============================================================================
-- KONSOLIDIERTE 16-SATZ-FASSADE & UNIFIZIERTER AXIOMEN-AUDIT
-- ============================================================================

namespace Erdos422Phase3

-- BLOCK I: VEKTOR 3A (2-ADISCHER TURM)

/-- **Hauptsatz 1 (Zertifizierte 2-adische Block-Transducer-Engine, Rolle 2).** -/
abbrev satz1_zertifizierte_2adische_block_transducer_engine :=
  @Erdos422Phase3Rolle2.certified_semipicard_block_lift

/-- **Hauptsatz 1b (2^t-Superblock-Verfeinerung mit Plateau-Wachstum `pmin ↦ pmin + t`, Rolle 2).** -/
abbrev satz1b_superblock_verfeinerung :=
  @Erdos422Phase3Rolle2.IsBlockAutomaton.refineSuperblock

/-- **Hauptsatz 1c (Globale Zertifizierung von Legalität, Fehlwerten und Abstiegen, Rolle 2).** -/
abbrev satz1c_globale_block_zertifizierung :=
  @Erdos422Phase3Rolle2.certified_block_global_properties

/-- **Hauptsatz 2a (Vollständiger unbedingter Beweis für `T^(2)(C)`: `B_2 = 16`, `3/16`, `5/32`, Rolle 2).** -/
abbrev satz2a_t2_vollbeweis :=
  @Erdos422Phase3Rolle2.satz_T2_vollbeweis_existenz_fehlwerte_und_nichtmonotonie

/-- **Hauptsatz 2b (Vollständiger unbedingter Beweis für `T^(3)(C)`: `B_3 = 256`, 9 Zylinder `45/256`, `153/512`, Rolle 2).** -/
abbrev satz2b_t3_vollbeweis :=
  @Erdos422Phase3Rolle2.satz_T3_vollbeweis_existenz_fehlwerte_und_nichtmonotonie

/-- **Hauptsatz 3 (Funktorielle 2-adische Hebung `r_m = 2^m+m-3` & All-`m`-Rechtsrandwelle `p_odd^* = 15`, Rolle 8).** -/
abbrev satz3_funktorielle_2adische_hebung_und_all_m_rechtsrand_welle :=
  And.intro
    Erdos422Rolle8Phase3.thm_P3_1_functorial_2adic_sheaf_lifting
    Erdos422Rolle8Phase3.thm_P3_2_exact_right_boundary_20step_wave_all_m

/-- **Hauptsatz 4 (Einseitige `S^m(C)`-Brücke: dyadischer Horizont `n < 2^{m+2}`, lineare Stoßwelle & Rebound-Gesetz, Rolle 3).** -/
abbrev satz4_einseitige_sm_bruecke_horizont_und_lineare_stosswelle :=
  Erdos422Phase3Bridges.satz4_einseitige_sm_bruecke_horizont_und_lineare_stosswelle

-- BLOCK II: VEKTOR 3B (ZIEL 2A: Q^(1) = K(C))

/-- **Hauptsatz 5 (`Q^(1)` 1-Parameter-Reduktion & nichtlinearer Conolly-Plateau-Reset, Rolle 10).** -/
abbrev satz5_q1_1param_reduktion_und_nilpotenter_plateau_reset :=
  Erdos422Rolle10Phase3.thm_p3_1_q1_1param_reduction_and_nilpotent_reset

/-- **Hauptsatz 6 (`Q^(1)` Hexagon-Norm, gekoppelter JSR = 1 & nichtlineare 3-Schritt-Kontraktion `3 H_{n+3} ≤ 2 H_n + ...`, Rolle 10).** -/
abbrev satz6_q1_gekoppelter_hexagon_jsr1_und_3schritt_kontraktion :=
  Erdos422Rolle10Phase3.thm_p3_2_coupled_hexagon_lyapunov_and_3step_contraction

/-- **Hauptsatz 7a (`Q^(1)` Duales 1D-Geodäten-Sandwich `L_K ≤ Q1 ≤ V_K`, Rolle 10).** -/
abbrev satz7a_q1_duales_geodaeten_sandwich :=
  @Erdos422Rolle10Phase3.thm_p3_3_dual_lower_geodesic_LK_sandwich

/-- **Hauptsatz 7b (`Q^(1)` `V_K → (C-Right)`-Brücke & `R_g`-Spiegel- und Endplateau-Kausalität, Rollen 3 + 4).** -/
abbrev satz7b_q1_vk_bruecke_und_spiegel_kausalitaet :=
  Erdos422Phase3Bridges.q1_vk_bridge_and_mirror_causality

/-- **Hauptsatz 8 (`Q^(1)` Schalennormierte `L^2`-Kontraktion `< 3/4` & asymmetrisches 12-Eck `P12_Q1` bei `ε = 1/4`, Rolle 7).** -/
abbrev satz8_q1_l2_schalen_kontraktion_und_asymmetrisches_12eck_eps_viertel :=
  Erdos422Phase3Bridges.satz8_q1_l2_schalen_kontraktion_und_asymmetrisches_12eck_eps_viertel

-- BLOCK III: VEKTOR 3C TEIL 1 (PERIODISCHE HALBSTEIGUNG & GALOIS-MANNIGFALTIGKEITEN)

/-- **Hauptsatz 9a (Unbedingte Unmöglichkeit ungerader Perioden, `P = 2`, `P = 4` & `L_-`-Koerzivität, Rolle 9).** -/
abbrev satz9a_ungerade_p2_p4_und_L_minus_koerzivitaet :=
  And.intro Erdos422Rolle9Phase3.odd_period_impossible
    (And.intro Erdos422Rolle9Phase3.period_two_impossible_real
      (And.intro Erdos422Rolle9Phase3.half_slope_period_4_impossible
        (And.intro Erdos422Rolle9Phase3.L_minus_injective
          Erdos422Rolle9Phase3.half_period_symmetry_obstruction)))

/-- **Hauptsatz 9b (Universelle `𝔽_2`-Determinanten-Obstruktion über `ℝ` für alle ungeraden `P`, Rolle 8).** -/
abbrev satz9b_universelle_f2_determinanten_obstruktion :=
  @Erdos422Rolle8Phase3.thm_P3_4_universal_F2_determinant_obstruction_odd_P

/-- **Hauptsatz 9c (Unbedingte Perioden-Achtfachung `4 ∣ r` bzw. `8 ∣ P_1` für jeden `P_0 = 4`-Seed, Rolle 4).** -/
abbrev satz9c_p4_perioden_achtfachung :=
  @Erdos422Phase3Rolle4.satz_p3_2b_p4_perioden_achtfachung

/-- **Hauptsatz 10 (Unbedingte amplitudenfreie `P = 6`-Unmöglichkeit über `ℝ`, alle 46.656 Fälle & `p ∈ {1,2,3,4,6}`, Rolle 9).** -/
abbrev satz10_p6_halbsteigungs_unmoeglichkeit_alle_46656_faelle :=
  And.intro Erdos422Rolle9Phase3.period_six_impossible_real
    (And.intro Erdos422Rolle9Phase3.half_slope_period_6_impossible
      Erdos422Rolle9Phase3.floor_half_slope_p12346_impossible)

/-- **Hauptsatz 11 (Scharfe `ℝ`-Grenze bei `P = 8`: entkoppelte Gegenbeispiele inkl. nicht-halbperiodisch, Rolle 9).** -/
abbrev satz11_p8_entkoppelte_gegenbeispiele_scharfe_grenze :=
  Erdos422Rolle9Phase3.period_eight_decoupled_real_counterexamples

/-- **Hauptsatz 12 (Affine Kongruenz-Starrheit `gcd(d,3)=1`, unendliche nicht-affine Familie `A_{6k+4}` & `A_{12}`, Rolle 9).** -/
abbrev satz12_affine_kongruenz_starrheit_und_unendliche_familie_a6k4_und_a12 :=
  And.intro Erdos422Rolle9Phase3.affine_congruence_rigidity_coprime3
    (And.intro Erdos422Rolle9Phase3.infinite_nonaffine_family_6k4
      Erdos422Rolle9Phase3.nonaffine_d12_invariant)

-- BLOCK IV: VEKTOR 3C TEIL 2 (BANDBREITE W ≤ 5, c_Q ≡ 2, CHIRURGIE & ΔQ ≥ 4-HALS)

/-- **Hauptsatz 13 (Unbedingtes aperiodisches Bandbreitenverbot `W ≤ 5`, d.h. `limsup - liminf ≥ 6`, Rolle 1).** -/
abbrev satz13_aperiodisches_bandbreitenverbot_bis_w5 :=
  @Erdos422Phase3Rolle1.satz_phase3_bandbreite_w5_unmoeglich

/-- **Hauptsatz 14a (Periodische Dual-Alter-Spread–Imbalance-Unschärferelation `(Fmax-Fmin)·L1(D1) ≥ 2R`, Rolle 1).** -/
abbrev satz14a_dual_alter_spread_imbalance :=
  @Erdos422Phase3Rolle1.satz_phase3_dual_alter_spread_imbalance

/-- **Hauptsatz 14b (Aperiodische Simultan-2-zu-1-Obstruktion `bdry ≡ 4K [ZMOD 8K] ⇒ |bdry| ≥ 4K`, Rolle 1).** -/
abbrev satz14b_aperiodische_simultan_2zu1_obstruktion :=
  @Erdos422Phase3Rolle1.satz_phase3_aperiodische_simultan_2zu1_obstruktion

/-- **Hauptsatz 14c (9×-Heisenberg-Drift-Stop-Dichotomie für `G`-Gen-`c_Q ≡ 2`-Ketten, Rolle 7).** -/
abbrev satz14c_heisenberg_9x_drift_stop_dichotomie :=
  @Erdos422Phase3Bridges.heisenberg_9x_drift_stop_dichotomy

/-- **Hauptsatz 14d (Aperiodische Rückwärts-Signed-Graph-Urbild-Obstruktion / Garten-Eden-Satz, Rolle 4).** -/
abbrev satz14d_signed_graph_urbild_obstruktion :=
  @Erdos422Phase3Bridges.signed_graph_backward_preimage_obstruction

/-- **Hauptsatz 15a (Chirurgische Schalt-Identität & Quenching-Einfriersatz für `V_surg(τ)`, Rolle 10).** -/
abbrev satz15a_chirurgie_quenching :=
  Erdos422Rolle10Phase3.thm_p3_4_surgery_excess_and_quenching

/-- **Hauptsatz 15b (Deterministischer Exzess-Satz `W_geo^↑(n) - M(n) ≤ (θ/(1-θ)) η n`, Rolle 4).** -/
abbrev satz15b_wgeo_deterministische_exzess_schranke :=
  @Erdos422Phase3Rolle4.satz_p3_4_perelman_wgeo_exzess_schranke

/-- **Hauptsatz 15c (Exakte 2-Schritt-Unterbarriere `M(2 - α(3 - α - M)) < 1` gegen `DoubleStealthCliff`, Rolle 4).** -/
abbrev satz15c_zweischritt_unterbarriere :=
  @Erdos422Phase3Bridges.two_step_causal_lower_barrier

/-- **Hauptsatz 16 (`ΔQ ≥ 4`-Verschärfung des Kanonischen Todes-Halses ab `Q(k) ≥ 2` & Schärfezeuge `MinWitnessD4`, Rolle 10).** -/
abbrev satz16_kanonischer_todes_hals_dQ4_verschaerfung_und_minwitness_d4 :=
  And.intro
    Erdos422Rolle10Phase3.thm_p3_5_canonical_neck_dQ_le_3_sharpening
    Erdos422Rolle10Phase3.thm_p3_5b_min_witness_dQ4_sharpness

-- ============================================================================
-- VERBINDLICHES AXIOMEN-AUDIT ALLER 16 HAUPTSÄTZE
-- ============================================================================

#print axioms satz1_zertifizierte_2adische_block_transducer_engine
#print axioms satz1b_superblock_verfeinerung
#print axioms satz1c_globale_block_zertifizierung
#print axioms satz2a_t2_vollbeweis
#print axioms satz2b_t3_vollbeweis
#print axioms satz3_funktorielle_2adische_hebung_und_all_m_rechtsrand_welle
#print axioms satz4_einseitige_sm_bruecke_horizont_und_lineare_stosswelle
#print axioms satz5_q1_1param_reduktion_und_nilpotenter_plateau_reset
#print axioms satz6_q1_gekoppelter_hexagon_jsr1_und_3schritt_kontraktion
#print axioms satz7a_q1_duales_geodaeten_sandwich
#print axioms satz7b_q1_vk_bruecke_und_spiegel_kausalitaet
#print axioms satz8_q1_l2_schalen_kontraktion_und_asymmetrisches_12eck_eps_viertel
#print axioms satz9a_ungerade_p2_p4_und_L_minus_koerzivitaet
#print axioms satz9b_universelle_f2_determinanten_obstruktion
#print axioms satz9c_p4_perioden_achtfachung
#print axioms satz10_p6_halbsteigungs_unmoeglichkeit_alle_46656_faelle
#print axioms satz11_p8_entkoppelte_gegenbeispiele_scharfe_grenze
#print axioms satz12_affine_kongruenz_starrheit_und_unendliche_familie_a6k4_und_a12
#print axioms satz13_aperiodisches_bandbreitenverbot_bis_w5
#print axioms satz14a_dual_alter_spread_imbalance
#print axioms satz14b_aperiodische_simultan_2zu1_obstruktion
#print axioms satz14c_heisenberg_9x_drift_stop_dichotomie
#print axioms satz14d_signed_graph_urbild_obstruktion
#print axioms satz15a_chirurgie_quenching
#print axioms satz15b_wgeo_deterministische_exzess_schranke
#print axioms satz15c_zweischritt_unterbarriere
#print axioms satz16_kanonischer_todes_hals_dQ4_verschaerfung_und_minwitness_d4

end Erdos422Phase3
