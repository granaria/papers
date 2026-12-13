import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Neue Methoden für Erdős #422 — Phase 2: 15 Maschinenverifizierte Hauptsätze (6. Dezember 2026)

Dieses eigenständige Lean-4-Modul formalisiert die **15 vom adversariellen Referee freigegebenen,
genuin neuen Hauptsätze** aus Phase 2 des auf 10 Rollen erweiterten Forschungsteams
(inkl. Methodenreferenzen von Neumann, Grothendieck, Galois und Perelman), sämtlich
disjunkt zu den vier Altpfeilern (Module 1–95).

## Verbindliche Notation (Phase 2)
- `IsKSelfL u v` ($\mathcal{K}_{\mathrm{self\text{-}L}}$): `v n = v (n - v (n - 1)) + u (n - v (n - 2))` (= Phase-1-$\mathcal{K}$ mit `Q^(1) = K_self-L(C)`)
- `IsKSelfR u v` ($\mathcal{K}_{\mathrm{self\text{-}R}}$): `v n = u (n - v (n - 1)) + v (n - v (n - 2))` (chiraler Partner)
- `IsSemiPicard u v` ($\mathcal{T}$): `v n = u (n - v (n - 1)) + u (n - v (n - 2))` (Semi-Picard-Operator)

## Übersicht der 15 Hauptsätze (5 Blöcke)
### Block I — Semi-Picard-Turm, 2-adische Conolly-Algebra & Chirale Asymmetrie
1. `satz1_conolly_dyadische_und_2adische_algebra`
2. `satz2_chirale_asymmetrie_und_t1_8block_vollbeweis`
3. `satz3_profinite_2adische_verklebung_und_2m_stosswelle`
### Block II — Ziel 2A: `Q^(1) = K_self-L(C)` Reduktion & JSR-No-Go
4. `satz4_q1_erste_haelfte_conolly_und_soliton_plateau`
5. `satz5_q1_rand_rg_reset_attraktor_und_oberer_diamant`
6. `satz6_q1_conolly_lipschitz_fluss_und_3schritt_jsr_nogo`
### Block III — Ziel 2B: Operator-Turm-Horizont, Profinite Universalität & Galois-Spektrum
7. `satz7_sequentieller_rechtshorizont_und_profinite_universalitaet`
8. `satz8_turm_mod3_dichotomie_nilpotenz_vs_pascal`
9. `satz9_galois_md_spektrum_m2_entkopplung_und_a10_mannigfaltigkeiten`
### Block IV — Geometrie der Singularitäten, Minimax-12-Eck & 184M-Chirurgie
10. `satz10_kanonischer_todes_hals_und_minimalzeuge`
11. `satz11_cutset_perelman_radius_binomiale_tiefe_und_184m_chirurgie`
12. `satz12_hilbert_lyapunov_isometrie_und_rationales_12eck_gen1_zertifikat`
### Block V — Kern 2: Direkte Rekursions-Obstruktionen gegen `{1,2}`-Unterdispersion
13. `satz13_dual_alter_multiplizitaets_obstruktion_und_zweiseitiges_liminf_limsup`
14. `satz14_bandbreite_w2_stokes_fluss_minus3P_und_periode2_fixpunkt`
15. `satz15_aperiodische_und_periodische_mod1_quantisierung_minimax_kovarianz_und_periode2_verbot`

Prüfkriterien: 0 Fehler, 0 Warnungen, 0 `sorry`, 0 `native_decide`,
ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.
-/

namespace Erdos422NeueMethodenPhase2

open Finset BigOperators

-- ============================================================================
-- GEMEINSAME GRUNDDEFINITIONEN (EINHEITLICHE PHASE-2-NOTATION)
-- ============================================================================

/-- Globale Legalität einer Folge mit klassischem Start `u 1 = 1, u 2 = 1`. -/
def IsLegal (u : ℕ → ℕ) : Prop :=
  u 1 = 1 ∧ u 2 = 1 ∧ ∀ n, 3 ≤ n → 1 ≤ u (n - 1) ∧ u (n - 1) < n ∧ 1 ≤ u (n - 2) ∧ u (n - 2) < n

/-- Klassische globale Hofstadter-Q-Lösung. -/
def IsHofstadterQ (q : ℕ → ℕ) : Prop :=
  IsLegal q ∧ ∀ n, 3 ≤ n → q n = q (n - q (n - 1)) + q (n - q (n - 2))

/-- Semi-Picard-Operator `T(u) = v`: beide Außenwerte aus `u`, innere Adressen aus `v`. -/
def IsSemiPicard (u v : ℕ → ℕ) : Prop :=
  IsLegal v ∧ ∀ n, 3 ≤ n → v n = u (n - v (n - 1)) + u (n - v (n - 2))

/-- Links-selbstimpliziter Operator `K_self-L(u) = v` (= Phase-1-`K`, `Q^(1) = K_self-L(C)`). -/
def IsKSelfL (u v : ℕ → ℕ) : Prop :=
  IsLegal v ∧ ∀ n, 3 ≤ n → v n = v (n - v (n - 1)) + u (n - v (n - 2))

/-- Rechts-selbstimpliziter Operator `K_self-R(u) = v` (chiraler Partner). -/
def IsKSelfR (u v : ℕ → ℕ) : Prop :=
  IsLegal v ∧ ∀ n, 3 ≤ n → v n = u (n - v (n - 1)) + v (n - v (n - 2))

/-- Binäre Quersumme `s_2(n)`. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      (n + 1) % 2 + popcount ((n + 1) / 2)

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

private lemma popcount_pow_two_add (g k : ℕ) (hk : k < 2 ^ g) :
    popcount (2 ^ g + k) = 1 + popcount k := by
  induction g generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [popcount_one, popcount]
  | succ g ih =>
    have hp : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h2q : q + q = 2 * q := by ring
      rw [h2q] at hk ⊢
      have hsum : 2 ^ (g + 1) + 2 * q = 2 * (2 ^ g + q) := by omega
      rw [hsum, popcount_two_mul, popcount_two_mul]
      exact ih q (by omega)
    · have hsum : 2 ^ (g + 1) + (2 * q + 1) = 2 * (2 ^ g + q) + 1 := by omega
      rw [hsum, popcount_two_mul_add_one, popcount_two_mul_add_one, ih q (by omega)]

private lemma popcount_pow_two_sub_one (g : ℕ) : popcount (2 ^ g - 1) = g := by
  induction g with
  | zero => simp [popcount]
  | succ g ih =>
    have hp : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by decide)
    have hsub : 2 ^ (g + 1) - 1 = 2 * (2 ^ g - 1) + 1 := by omega
    rw [hsub, popcount_two_mul_add_one, ih]; omega

private lemma popcount_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ popcount k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [popcount_eq k (by omega)]
    by_cases hmod : k % 2 = 0
    · have h1 : 1 ≤ k / 2 := by omega
      have h2 : k / 2 < k := by omega
      have := ih (k / 2) h2 h1
      omega
    · omega

private lemma L_C_0 : L_C 0 = 1 := by unfold L_C; simp [popcount]
private lemma L_C_1 : L_C 1 = 2 := by unfold L_C; rw [popcount_one]
private lemma L_C_8 : L_C 8 = 16 := by
  unfold L_C
  have h : popcount 8 = 1 := by
    rw [show (8 : ℕ) = 2 ^ 3 * 1 by norm_num, popcount_pow_two_mul, popcount_one]
  rw [h]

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

-- ============================================================================
-- BLOCK I — SATZ 1: DYADISCHE & 2-ADISCHE CONOLLY-ALGEBRA + EXAKTE INVERSION
-- ============================================================================

/-- **Satz 1 (Vollständige dyadische & 2-adische Conolly-Algebra + exakte Inversion):**
Für jede Conolly-Folge `C` (`C 1 = C 2 = 1`, `C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))`)
gelten unbedingt:
1. Dyadische Block-Shift-Algebra (`C (2^g) = 2^(g-1)`, `C (2^g + r) = 2^(g-1) + C (r + 1)`,
   Slowness `ΔC ∈ {0, 1}`, End- und Mittelplateaus & Abweichungsschranke `n ≤ 2 C n ≤ n + g`);
2. 2-adische Verdopplungs- & Lückenformel (`L_C (2 M) = 2 M + L_C M`,
   `L_C (M + 1) = L_C M + ν_2(M + 1) + 1`, Blocklänge `2B - 1 + ν_2(k + 1)`);
3. **Exakte Conolly-Inversion:** `∀ M ≥ 2, ∀ n, L_C (M - 1) < n → n ≤ L_C M → C n = M`;
4. Exakte Semi-Picard-Renormierungsgleichung in Conolly-Koordinaten `L_C (2 M) + j`. -/
theorem satz1_conolly_dyadische_und_2adische_algebra :
    -- Teil 1: Dyadische Block-Shift-Algebra von C
    (∀ (C : ℕ → ℕ), C 1 = 1 → C 2 = 1 →
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      (∀ g, 1 ≤ g → C (2 ^ g) = 2 ^ (g - 1)) ∧
      (∀ g r, 1 ≤ g → 1 ≤ r → r < 2 ^ g → C (2 ^ g + r) = 2 ^ (g - 1) + C (r + 1)) ∧
      (∀ n, 2 ≤ n → C (n - 1) ≤ C n ∧ C n ≤ C (n - 1) + 1) ∧
      (∀ g k, 1 ≤ g → k < g → C (2 ^ g - k) = 2 ^ (g - 1)) ∧
      (∀ g k, 2 ≤ g → 1 ≤ k → k < g → C (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2)) ∧
      (∀ g, 2 ≤ g → C (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) + 1) ∧
      (∀ g, 3 ≤ g → C (3 * 2 ^ (g - 1) + 1) = 3 * 2 ^ (g - 2) + 2) ∧
      (∀ g n, 1 ≤ g → 2 ^ g ≤ n → n < 2 ^ (g + 1) → n ≤ 2 * C n ∧ 2 * C n ≤ n + g) ∧
      (∀ M, 2 ≤ M → ∀ n, L_C (M - 1) < n → n ≤ L_C M → C n = M)) ∧
    -- Teil 2: 2-adische L_C-Algebra
    (∀ M : ℕ, L_C (2 * M) = 2 * M + L_C M) ∧
    (∀ M : ℕ, L_C (M + 1) = L_C M + val2 (M + 1) + 1) ∧
    (∀ r k : ℕ, L_C (2 ^ r * (k + 1)) + 1 = L_C (2 ^ r * k) + 2 * 2 ^ r + val2 (k + 1)) ∧
    -- Teil 3: Exakte Semi-Picard-Renormierungsgleichung
    (∀ (u v : ℕ → ℕ) (M j : ℕ), 2 ≤ j →
      v (L_C (2 * M) + j) =
        u ((L_C (2 * M) + j) - v (L_C (2 * M) + j - 1)) +
        u ((L_C (2 * M) + j) - v (L_C (2 * M) + j - 2)) →
      let a := (L_C (2 * M) + j) - v (L_C (2 * M) + j - 1)
      let b := (L_C (2 * M) + j) - v (L_C (2 * M) + j - 2)
      L_C M ≤ a → L_C M ≤ b →
      ((v (L_C (2 * M) + j) : ℤ) - (2 * M : ℤ)) =
        ((u a : ℤ) - (M : ℤ)) + ((u b : ℤ) - (M : ℤ)) ∧
      ((a : ℤ) - (L_C M : ℤ) = (j : ℤ) - ((v (L_C (2 * M) + j - 1) : ℤ) - (2 * M : ℤ))) ∧
      ((b : ℤ) - (L_C M : ℤ) = (j : ℤ) - ((v (L_C (2 * M) + j - 2) : ℤ) - (2 * M : ℤ)))) := by
  have hLC_doub : ∀ M : ℕ, L_C (2 * M) = 2 * M + L_C M := fun M => by
    unfold L_C; rw [popcount_two_mul]; have := popcount_le M; omega
  have hLC_succ : ∀ M : ℕ, L_C (M + 1) = L_C M + val2 (M + 1) + 1 := fun M => by
    unfold L_C
    have h1 := popcount_succ_add_val2 M
    have hle1 := popcount_le M; have hle2 := popcount_le (M + 1); omega
  have hLC_blk : ∀ r k : ℕ, L_C (2 ^ r * (k + 1)) + 1 = L_C (2 ^ r * k) + 2 * 2 ^ r + val2 (k + 1) := by
    intro r k; unfold L_C
    rw [popcount_pow_two_mul, popcount_pow_two_mul]
    have h1 := popcount_succ_add_val2 k
    have hle1 := popcount_le k; have hle2 := popcount_le (k + 1)
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hmul1 : popcount k ≤ 2 * (2 ^ r * k) := by nlinarith
    have hmul2 : popcount (k + 1) ≤ 2 * (2 ^ r * (k + 1)) := by nlinarith
    have hdist : 2 * (2 ^ r * (k + 1)) = 2 * (2 ^ r * k) + 2 * 2 ^ r := by ring
    omega
  refine ⟨?_, hLC_doub, hLC_succ, hLC_blk, ?_⟩
  · intro C h1 h2 hrec
    have h3 : C 3 = 2 := by have := hrec 3 (by omega); simp [h1, h2] at this; exact this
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
    have hstep : ∀ n, 2 ≤ n → C (n - 1) ≤ C n ∧ C n ≤ C (n - 1) + 1 := fun n hn => by
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      exact (hmain n (by omega)).2.2.1 n hn (by omega)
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
    have hmid_plat : ∀ g k, 2 ≤ g → 1 ≤ k → k < g → C (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2) := by
      intro g k hg hk1 hkg
      have hp : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
      have hp1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
        simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_eq_two_mul_pred (g - 1) (by omega)
      have hlt : g - 1 < 2 ^ (g - 1) := Nat.lt_two_pow_self
      rw [show 3 * 2 ^ (g - 1) - k = 2 ^ g + (2 ^ (g - 1) - k) by omega,
          hshift g (2 ^ (g - 1) - k) (by omega) (by omega) (by omega),
          show 2 ^ (g - 1) - k + 1 = 2 ^ (g - 1) - (k - 1) by omega,
          hplat (g - 1) (k - 1) (by omega) (by omega), show g - 1 - 1 = g - 2 by omega]; omega
    have hmid0 : ∀ g, 2 ≤ g → C (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) + 1 := by
      intro g hg
      have hp : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
      have hp1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
        simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_eq_two_mul_pred (g - 1) (by omega)
      have hpos : 2 ≤ 2 ^ (g - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show 3 * 2 ^ (g - 1) = 2 ^ g + 2 ^ (g - 1) by omega,
          hshift g (2 ^ (g - 1)) (by omega) (by omega) (by omega),
          hshift (g - 1) 1 (by omega) le_rfl (by omega),
          show 1 + 1 = 2 by omega, h2, show g - 1 - 1 = g - 2 by omega]; omega
    have hmid1 : ∀ g, 3 ≤ g → C (3 * 2 ^ (g - 1) + 1) = 3 * 2 ^ (g - 2) + 2 := by
      intro g hg
      have hp : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
      have hp1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
        simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_eq_two_mul_pred (g - 1) (by omega)
      have h4g : 4 ≤ 2 ^ (g - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show 3 * 2 ^ (g - 1) + 1 = 2 ^ g + (2 ^ (g - 1) + 1) by omega,
          hshift g (2 ^ (g - 1) + 1) (by omega) (by omega) (by omega),
          show 2 ^ (g - 1) + 1 + 1 = 2 ^ (g - 1) + 2 by omega,
          hshift (g - 1) 2 (by omega) (by omega) (by omega),
          show 2 + 1 = 3 by omega, h3, show g - 1 - 1 = g - 2 by omega]; omega
    have hdev : ∀ g n, 1 ≤ g → 2 ^ g ≤ n → n < 2 ^ (g + 1) → n ≤ 2 * C n ∧ 2 * C n ≤ n + g := by
      intro g
      induction g using Nat.strong_induction_on with
      | h g ih =>
        intro n hg hn1 hn2
        refine ⟨((hmain (g + 1) (by omega)).2.2.2 n (by omega) (by omega)).1, ?_⟩
        by_cases hg1 : g = 1
        · subst hg1; have : n = 2 ∨ n = 3 := by omega
          rcases this with rfl | rfl <;> simp [h2, h3]
        by_cases heq : n = 2 ^ g
        · subst heq; rw [hpow g hg]
          have hp : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g hg
          omega
        · let r := n - 2 ^ g
          have hrlt : r < 2 ^ g := by have := two_pow_succ_eq g; omega
          rw [show n = 2 ^ g + r by omega, hshift g r hg (by omega) hrlt]
          have hp : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g hg
          by_cases hrtop : r + 1 = 2 ^ g
          · rw [hrtop, hpow g hg]; omega
          · let j := Nat.log 2 (r + 1)
            have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
            have hjlt : j < g := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega)
            have hub := (ih j hjlt (r + 1) hj1 (Nat.pow_log_le_self 2 (by omega))
              (Nat.lt_pow_succ_log_self (by norm_num) (r + 1))).2
            omega
    -- Exakte Conolly-Inversion: ∀ M ≥ 2, L_C (M - 1) < n ≤ L_C M → C n = M
    have hinv : ∀ M, 2 ≤ M → ∀ n, L_C (M - 1) < n → n ≤ L_C M → C n = M := by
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
        · -- M = 2^j: L_C(2^j - 1) = 2^(j+1) - j - 1, L_C(2^j) = 2^(j+1)
          rw [hpowM] at hlo hhi ⊢
          have hLC_M : L_C (2 ^ j) = 2 ^ (j + 1) := by
            unfold L_C
            have hpc : popcount (2 ^ j) = 1 := by
              have := popcount_pow_two_mul j 1; simpa [popcount] using this
            rw [hpc]; omega
          have hLC_Mm1 : L_C (2 ^ j - 1) = 2 ^ (j + 1) - j - 1 := by
            unfold L_C; rw [popcount_pow_two_sub_one j]
            have hlt : j < 2 ^ j := Nat.lt_two_pow_self; omega
          rw [hLC_Mm1] at hlo; rw [hLC_M] at hhi
          have hlt : j < 2 ^ j := Nat.lt_two_pow_self
          have hsub : n = 2 ^ (j + 1) - (2 ^ (j + 1) - n) := by omega
          rw [hsub]
          simpa using hplat (j + 1) (2 ^ (j + 1) - n) (by omega) (by omega)
        · -- M = 2^j + k mit 1 ≤ k < 2^j
          let k := M - 2 ^ j
          have hk1 : 1 ≤ k := by omega
          have hklt : k < 2 ^ j := by omega
          have hM_eq : M = 2 ^ j + k := by omega
          have hLC_M : L_C M = 2 ^ (j + 1) + L_C k - 1 := by
            rw [hM_eq]; unfold L_C
            rw [popcount_pow_two_add j k hklt]
            have hpk := popcount_le k; omega
          have hLC_Mm1 : L_C (M - 1) = 2 ^ (j + 1) + L_C (k - 1) - 1 := by
            by_cases hk_eq1 : k = 1
            · have hMm1 : M - 1 = 2 ^ j := by omega
              rw [hMm1, hk_eq1]; unfold L_C
              have hpc : popcount (2 ^ j) = 1 := by
                have := popcount_pow_two_mul j 1; simpa [popcount] using this
              rw [hpc]; simp [popcount]; omega
            · have hMm1 : M - 1 = 2 ^ j + (k - 1) := by omega
              rw [hMm1]; unfold L_C
              rw [popcount_pow_two_add j (k - 1) (by omega)]
              have hpk := popcount_le (k - 1); omega
          rw [hLC_Mm1] at hlo; rw [hLC_M] at hhi
          have hLCk_le : L_C k ≤ 2 ^ (j + 1) := by
            unfold L_C; have := popcount_le k; have hpk1 := popcount_pos k hk1; omega
          let r := n - 2 ^ (j + 1)
          have hLCkm1_pos : 1 ≤ L_C (k - 1) := by unfold L_C; omega
          have hr1 : 1 ≤ r := by omega
          have hrlt : r < 2 ^ (j + 1) := by omega
          rw [show n = 2 ^ (j + 1) + r by omega,
              hshift (j + 1) r (by omega) hr1 hrlt, Nat.add_sub_cancel]
          by_cases hk_eq1 : k = 1
          · rw [hk_eq1] at hlo hhi hM_eq
            rw [L_C_1] at hhi; rw [show 1 - 1 = 0 by rfl, L_C_0] at hlo
            have hr_eq1 : r = 1 := by omega
            rw [hr_eq1, show 1 + 1 = 2 by omega, h2]; omega
          · have hCk : C (r + 1) = k := ih k (by omega) (by omega) (r + 1) (by omega) (by omega)
            rw [hCk]; omega
    exact ⟨hpow, hshift, hstep, hplat, hmid_plat, hmid0, hmid1, hdev, hinv⟩
  · intro u v M j hj hrec a b ha hb
    have hdoub := hLC_doub M
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec]; push_cast; ring
    · dsimp only [a]; have : 0 < L_C M := by unfold L_C; omega
      have : v (L_C (2 * M) + j - 1) ≤ L_C (2 * M) + j := by omega
      omega
    · dsimp only [b]; have : 0 < L_C M := by unfold L_C; omega
      have : v (L_C (2 * M) + j - 2) ≤ L_C (2 * M) + j := by omega
      omega

-- ============================================================================
-- BLOCK I — SATZ 3 (VORGEZOGEN FÜR SATZ 2): 2-ADISCHE VERKLEBUNG & 2^m-SPIKE
-- ============================================================================

/-- **Satz 3 (Profinite 2-adische Verklebung & exponentieller `2^m`-Stoßwellen-Satz):**
1. Automatische 2-adische Plateau-Absorption über die variable Lücke `[L_C(2Bk)+4B-2, L_C(2B(k+1))]`;
2. Superblock-2-adische Bewertung `min (val2 (2^{t*} K + s)) t* = if s = 0 then t* else val2 s`;
3. **Exaktes `2^m`-Stoßwellen-Gesetz:** Unter der Randplateau-Hypothese für `T 0..T m` gilt
   `T m (2^g + 1) = 2^{g-1} + 2^m` für alle `g ≥ g0 + m` (Nicht-Kommutativität der Limiten). -/
theorem satz3_profinite_2adische_verklebung_und_2m_stosswelle :
    (∀ (u v : ℕ → ℕ) (r k : ℕ),
      let B := 2 ^ r
      (∀ n, L_C (2 * B * k) + 4 * B ≤ n → n ≤ L_C (2 * B * (k + 1)) →
        v n = u (n - v (n - 1)) + u (n - v (n - 2))) →
      (∀ m, L_C (B * k) + 2 * B ≤ m → m ≤ L_C (B * (k + 1)) → u m = B * (k + 1)) →
      v (L_C (2 * B * k) + 4 * B - 2) = 2 * B * (k + 1) →
      v (L_C (2 * B * k) + 4 * B - 1) = 2 * B * (k + 1) →
      ∀ n, L_C (2 * B * k) + 4 * B - 2 ≤ n → n ≤ L_C (2 * B * (k + 1)) →
        v n = 2 * B * (k + 1)) ∧
    (∀ (t_star K s : ℕ), 0 < K → s < 2 ^ t_star →
      Nat.min (val2 (2 ^ t_star * K + s)) t_star =
        if s = 0 then t_star else val2 s) ∧
    (∀ (T : ℕ → ℕ → ℕ) (g0 m : ℕ), 2 ≤ g0 →
      (∀ g, g0 ≤ g → T 0 (2 ^ g + 1) = 2 ^ (g - 1) + 1) →
      (∀ j g, j < m → g0 ≤ g →
        T (j + 1) (2 ^ g + 1) =
          T j ((2 ^ g + 1) - T (j + 1) (2 ^ g)) +
          T j ((2 ^ g + 1) - T (j + 1) (2 ^ g - 1))) →
      (∀ j g, j ≤ m → g0 ≤ g →
        T j (2 ^ g) = 2 ^ (g - 1) ∧ T j (2 ^ g - 1) = 2 ^ (g - 1)) →
      ∀ g, g0 + m ≤ g → T m (2 ^ g + 1) = 2 ^ (g - 1) + 2 ^ m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v r k B hrec hu hv2 hv1 n hlo hhi
    have hdoub1 : L_C (2 * B * k) = 2 * B * k + L_C (B * k) := by
      have h := satz1_conolly_dyadische_und_2adische_algebra.2.1 (B * k)
      have : 2 * (B * k) = 2 * B * k := by ring
      rwa [this] at h
    have hdoub2 : L_C (2 * B * (k + 1)) = 2 * B * (k + 1) + L_C (B * (k + 1)) := by
      have h := satz1_conolly_dyadische_und_2adische_algebra.2.1 (B * (k + 1))
      have : 2 * (B * (k + 1)) = 2 * B * (k + 1) := by ring
      rwa [this] at h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hBpos : 1 ≤ B := Nat.one_le_pow r 2 (by decide)
      by_cases hbase : n < L_C (2 * B * k) + 4 * B
      · have hcase : n = L_C (2 * B * k) + 4 * B - 2 ∨ n = L_C (2 * B * k) + 4 * B - 1 := by omega
        rcases hcase with rfl | rfl
        · exact hv2
        · exact hv1
      · have hge : L_C (2 * B * k) + 4 * B ≤ n := by omega
        have hprev1 : v (n - 1) = 2 * B * (k + 1) := ih (n - 1) (by omega) (by omega) (by omega)
        have hprev2 : v (n - 2) = 2 * B * (k + 1) := ih (n - 2) (by omega) (by omega) (by omega)
        have h2Bk : 2 * B * (k + 1) = 2 * B * k + 2 * B := by ring
        rw [hrec n hge hhi, hprev1, hprev2]
        rw [hu _ (by omega) (by omega)]; ring
  · intro t_star K s hK hs
    by_cases hs0 : s = 0
    · subst hs0; simp only [add_zero, ↓reduceIte]; rw [val2_pow_two_mul t_star K hK]
      exact Nat.min_eq_right (by omega)
    · simp only [hs0, ↓reduceIte]
      suffices hmain : ∀ t s, 0 < s → s < 2 ^ t → val2 (2 ^ t * K + s) = val2 s ∧ val2 s < t by
        have ⟨heq, hlt⟩ := hmain t_star s (Nat.pos_of_ne_zero hs0) hs
        rw [heq]; exact Nat.min_eq_left (by omega)
      intro t
      induction t with
      | zero => intro s hs1 hs2; omega
      | succ t ih =>
        intro s hs1 hs2
        rcases Nat.even_or_odd s with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · have h2q : q + q = 2 * q := by ring
          rw [h2q] at hs1 hs2 ⊢
          have hpow : 2 ^ (t + 1) * K + 2 * q = 2 * (2 ^ t * K + q) := by ring
          have hqlt : q < 2 ^ t := by
            have := two_pow_succ_eq t; omega
          rw [hpow, val2_two_mul _ (by omega), val2_two_mul q (by omega)]
          have ⟨h1, h2⟩ := ih q (by omega) hqlt; omega
        · have hodd : 2 ^ (t + 1) * K + (2 * q + 1) = 2 * (2 ^ t * K + q) + 1 := by ring
          rw [hodd, val2_odd, val2_odd]; omega
  · intro T g0 m hg0 hbase hstep hplat
    induction m with
    | zero => intro g hg; simpa using hbase g hg
    | succ m ih =>
      intro g hg
      have hrec := hstep m g (Nat.lt_succ_self m) (by omega)
      have ⟨hp1, hp2⟩ := hplat (m + 1) g (le_refl _) (by omega)
      rw [hrec, hp1, hp2]
      have hpow_g : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
      rw [show 2 ^ g + 1 - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 by omega]
      have hprev := ih (fun j g' hj hg' => hstep j g' (Nat.lt_succ_of_lt hj) hg')
                       (fun j g' hj hg' => hplat j g' (Nat.le_succ_of_le hj) hg') (g - 1) (by omega)
      rw [hprev]
      have hpow_g1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 1 - 1) := two_pow_eq_two_mul_pred (g - 1) (by omega)
      have hpow_m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      omega

-- ============================================================================
-- BLOCK I — SATZ 2: CHIRALE ASYMMETRIE & T^(1)(C)-8-BLOCK-VOLLBEWEIS (#1!)
-- ============================================================================

/-- Universelles 16-Tupel des exakten 8-Block-Automaten `T^(1)(C)`. -/
def patT1 : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 3 | 6 => 4 | 7 => 5
  | 8 => 5 | 9 => 6 | 10 => 7 | 11 => 7 | 12 => 8 | 13 => 8 | 14 => 8 | _ => 8

/-- Basisblock `T^(1)(C)(1..16)` (einziger ausgelassener Wert in `[1..8]` ist `5`). -/
def initT1 : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 4
  | 9 => 6 | 10 => 6 | 11 => 6 | 12 => 8 | 13 => 7 | 14 => 8 | 15 => 8 | 16 => 8 | _ => 0

/-- **Satz 2 (Chirale Asymmetrie `K_self-R(C) = 1 + C(n-1)` & Vollständiger, lückenloser
    8-Block-Automaten-Beweis für `T^(1)(C)` — Existenz + Nicht-Monotonie + Fehlwertdichte `1/8`):**
1. **Chirale Asymmetrie:** Für `v = K_self-R(C)` (`v n = C (n - v (n - 1)) + v (n - v (n - 2))`,
   `v 1 = v 2 = 1`) gilt exakt `v n = 1 + C (n - 1)` für alle `n ≥ 3` (100 % monoton, 0 Fehlwerte!).
2. **Vollbeweis für `T1 = T(C)` (`T1 n = C (n - T1 (n - 1)) + C (n - T1 (n - 2))`, `T1 1 = T1 2 = 1`):**
   - (a) Basisblock `T1 n = initT1 n` (`1 ≤ n ≤ 16`) & exakte 8-Block-Formel für **alle** `k ≥ 1`:
     `T1 (L_C (8*k) + j) = 8*k + patT1 j` (`0 ≤ j ≤ 15`) und Plateau `8*(k+1)` auf
     `[L_C (8*k) + 12, L_C (8*(k+1))]`;
   - (b) **Globale Legalität (Frage A):** `1 ≤ T1 n < n` für alle `n ≥ 3`;
   - (c) **Unendliche Nicht-Monotonie (Dichte `1/16`):** `T1 (L_C (8*k) + 5) < T1 (L_C (8*k) + 4)`
     in jedem Block `k ≥ 1`;
   - (d) **Exakte Fehlwertmenge mit positiver Dichte `1/8` (Frage B):**
     `∀ v ≥ 1, (∀ n ≥ 1, T1 n ≠ v) ↔ (v = 5 ∨ ∃ k ≥ 1, v = 8 * k + 1)`. -/
theorem satz2_chirale_asymmetrie_und_t1_8block_vollbeweis
    (C : ℕ → ℕ) (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) :
    -- Teil A: Chirale Asymmetrie K_self-R(C)(n) = 1 + C(n - 1)
    (∀ v : ℕ → ℕ, v 1 = 1 → v 2 = 1 →
      (∀ n, 3 ≤ n → v n = C (n - v (n - 1)) + v (n - v (n - 2))) →
      (∀ n, 3 ≤ n → v n = 1 + C (n - 1)) ∧
      (∀ n, 2 ≤ n → v (n - 1) ≤ v n) ∧
      (∀ m, 1 ≤ m → ∃ n, 1 ≤ n ∧ v n = m)) ∧
    -- Teil B: Vollständiger 8-Block-Automaten-Beweis für T^(1)(C)
    (∀ T1 : ℕ → ℕ, T1 1 = 1 → T1 2 = 1 →
      (∀ n, 3 ≤ n → T1 n = C (n - T1 (n - 1)) + C (n - T1 (n - 2))) →
      (∀ n, 1 ≤ n → n ≤ 16 → T1 n = initT1 n) ∧
      (∀ k, 1 ≤ k →
        (∀ j, j ≤ 15 → T1 (L_C (8 * k) + j) = 8 * k + patT1 j) ∧
        (∀ n, L_C (8 * k) + 12 ≤ n → n ≤ L_C (8 * (k + 1)) → T1 n = 8 * (k + 1))) ∧
      (∀ n, 3 ≤ n → 1 ≤ T1 n ∧ T1 n < n) ∧
      (∀ k, 1 ≤ k → T1 (L_C (8 * k) + 5) < T1 (L_C (8 * k) + 4)) ∧
      (∀ v, 1 ≤ v → ((∀ n, 1 ≤ n → T1 n ≠ v) ↔ (v = 5 ∨ ∃ k, 1 ≤ k ∧ v = 8 * k + 1)))) := by
  obtain ⟨hCpow, _, hCstep, _, _, _, _, hCdev, hCinv⟩ :=
    satz1_conolly_dyadische_und_2adische_algebra.1 C hC1 hC2 hCrec
  have hLC_doub := satz1_conolly_dyadische_und_2adische_algebra.2.1
  have hLC_succ := satz1_conolly_dyadische_und_2adische_algebra.2.2.1
  have hLC_blk := satz1_conolly_dyadische_und_2adische_algebra.2.2.2.1
  have hC_le_m1 : ∀ k, 3 ≤ k → C k ≤ k - 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h3 : C 3 = 2 := by have := hCrec 3 le_rfl; simp [hC1, hC2] at this; exact this
      omega
    | succ k hk ih =>
      by_cases hk3 : k = 3
      · subst hk3
        have h3 : C 3 = 2 := by have := hCrec 3 le_rfl; simp [hC1, hC2] at this; exact this
        have h4 : C 4 = 2 := by have := hCrec 4 (by omega); simp [hC2, h3] at this; exact this
        rw [show (3 : ℕ) + 1 = 4 by rfl, h4]; omega
      · have hs := (hCstep (k + 1) (by omega)).2
        simp only [Nat.add_sub_cancel] at hs; omega
  have hC_ge1 : ∀ k, 1 ≤ k → 1 ≤ C k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have hs := (hCstep (k + 1) (by omega)).1
      simp only [Nat.add_sub_cancel] at hs; omega
  have hC3 : C 3 = 2 := by have := hCrec 3 le_rfl; simp [hC1, hC2] at this; exact this
  have hC4 : C 4 = 2 := by have := hCrec 4 (by omega); simp [hC2, hC3] at this; exact this
  have hC5 : C 5 = 3 := by have := hCrec 5 (by omega); simp [hC2, hC3, hC4] at this; exact this
  have hC6 : C 6 = 4 := by have := hCrec 6 (by omega); simp [hC3, hC4, hC5] at this; exact this
  have hC7 : C 7 = 4 := by have := hCrec 7 (by omega); simp [hC3, hC5, hC6] at this; exact this
  have hC8 : C 8 = 4 := by have := hCrec 8 (by omega); simp [hC3, hC4, hC6, hC7] at this; exact this
  have hC9 : C 9 = 5 := by have := hCrec 9 (by omega); simp [hC4, hC5, hC7, hC8] at this; exact this
  have hC10 : C 10 = 6 := by have := hCrec 10 (by omega); simp [hC5, hC8, hC9] at this; exact this
  have hC11 : C 11 = 6 := by have := hCrec 11 (by omega); simp [hC5, hC9, hC10] at this; exact this
  constructor
  · -- Teil A: Chirale Asymmetrie K_self-R(C)(n) = 1 + C(n - 1)
    intro v hv1 hv2 hvrec
    have hform : ∀ n, 3 ≤ n → v n = 1 + C (n - 1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn3
        by_cases h3 : n = 3
        · subst h3; rw [hvrec 3 le_rfl, hv1, hv2]; simp [hC2]
        · by_cases h4 : n = 4
          · subst h4
            have hv3 : v 3 = 2 := by rw [ih 3 (by omega) le_rfl, show 3 - 1 = 2 by omega, hC2]
            rw [hvrec 4 (by omega), hv3, hv2]; simp [hC2, hC3, hv3]
          · have hv1' : v (n - 1) = 1 + C (n - 2) := by
              have := ih (n - 1) (by omega) (by omega)
              rwa [show n - 1 - 1 = n - 2 by omega] at this
            have hv2' : v (n - 2) = 1 + C (n - 3) := by
              have := ih (n - 2) (by omega) (by omega)
              rwa [show n - 2 - 1 = n - 3 by omega] at this
            have hb_ge3 : 3 ≤ n - v (n - 2) := by
              rw [hv2']
              by_cases hn5 : n = 5
              · subst hn5; simp [hC2]
              · have := hC_le_m1 (n - 3) (by omega); omega
            have hb_lt : n - v (n - 2) < n := by rw [hv2']; omega
            have hvb := ih (n - v (n - 2)) hb_lt hb_ge3
            rw [hvrec n hn3, hvb, hv1', hv2']
            have hCnm1 := hCrec (n - 1) (by omega)
            rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hCnm1
            have ha_eq : n - (1 + C (n - 2)) = n - 1 - C (n - 2) := by omega
            have hb_eq : n - (1 + C (n - 3)) - 1 = n - 2 - C (n - 3) := by omega
            rw [ha_eq, hb_eq, hCnm1]; omega
    refine ⟨hform, ?_, ?_⟩
    · intro n hn
      by_cases h2 : n = 2
      · subst h2; rw [hv1, hv2]
      · by_cases h3 : n = 3
        · subst h3; rw [hform 3 le_rfl, hv2]; simp [hC2]
        · rw [hform n (by omega), hform (n - 1) (by omega)]
          have hs := (hCstep (n - 1) (by omega)).1
          rw [show n - 1 - 1 = n - 2 by omega] at hs ⊢; omega
    · intro m hm
      by_cases hm1 : m = 1
      · subst hm1; exact ⟨1, le_rfl, hv1⟩
      · by_cases hm2 : m = 2
        · subst hm2; exact ⟨3, by omega, by rw [hform 3 le_rfl]; simp [hC2]⟩
        · refine ⟨L_C (m - 1) + 1, by omega, ?_⟩
          have hLC_ge2 : 2 ≤ L_C (m - 1) := by
            have := hLC_succ 1; unfold L_C
            have hpc := popcount_le (m - 1); omega
          rw [hform (L_C (m - 1) + 1) (by omega), Nat.add_sub_cancel]
          have hCeq : C (L_C (m - 1)) = m - 1 := by
            have hlt : L_C (m - 2) < L_C (m - 1) := by
              have := hLC_succ (m - 2); rw [show m - 2 + 1 = m - 1 by omega] at this; omega
            have := hCinv (m - 1) (by omega) (L_C (m - 1)) (by rwa [show m - 1 - 1 = m - 2 by omega]) le_rfl
            exact this
          rw [hCeq]; omega
  · -- Teil B: Vollständiger 8-Block-Automaten-Beweis für T1 = T(C)
    intro T1 hT1 hT2 hTrec
    have hbase : ∀ n, 1 ≤ n → n ≤ 16 → T1 n = initT1 n := by
      have h3 : T1 3 = 2 := by rw [hTrec 3 le_rfl, hT1, hT2]; simp [hC2]
      have h4 : T1 4 = 3 := by rw [hTrec 4 (by omega), h3, hT2]; simp [hC2, hC3]
      have h5 : T1 5 = 3 := by rw [hTrec 5 (by omega), h4, h3]; simp [hC2, hC3]
      have h6 : T1 6 = 4 := by rw [hTrec 6 (by omega), h5, h4]; simp [hC3]
      have h7 : T1 7 = 4 := by rw [hTrec 7 (by omega), h6, h5]; simp [hC3, hC4]
      have h8 : T1 8 = 4 := by rw [hTrec 8 (by omega), h7, h6]; simp [hC4]
      have h9 : T1 9 = 6 := by rw [hTrec 9 (by omega), h8, h7]; simp [hC5]
      have h10 : T1 10 = 6 := by rw [hTrec 10 (by omega), h9, h8]; simp [hC4, hC6]
      have h11 : T1 11 = 6 := by rw [hTrec 11 (by omega), h10, h9]; simp [hC5]
      have h12 : T1 12 = 8 := by rw [hTrec 12 (by omega), h11, h10]; simp [hC6]
      have h13 : T1 13 = 7 := by rw [hTrec 13 (by omega), h12, h11]; simp [hC5, hC7]
      have h14 : T1 14 = 8 := by rw [hTrec 14 (by omega), h13, h12]; simp [hC6, hC7]
      have h15 : T1 15 = 8 := by rw [hTrec 15 (by omega), h14, h13]; simp [hC7, hC8]
      have h16 : T1 16 = 8 := by rw [hTrec 16 (by omega), h15, h14]; simp [hC8]
      intro n hn1 hn16
      interval_cases n <;> simp [initT1, hT1, hT2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
    -- Hilfslemma: Exakte Conolly-Werte auf [L_C(4k), L_C(4(k+1))] für alle k ≥ 1
    have hC_local : ∀ k, 1 ≤ k →
        C (L_C (4 * k)) = 4 * k ∧
        C (L_C (4 * k) + 1) = 4 * k + 1 ∧
        C (L_C (4 * k) + 2) = 4 * k + 2 ∧
        C (L_C (4 * k) + 3) = 4 * k + 2 ∧
        C (L_C (4 * k) + 4) = 4 * k + 3 ∧
        (∀ m, L_C (4 * k) + 5 ≤ m → m ≤ L_C (4 * (k + 1)) → C m = 4 * k + 4) := by
      intro k hk
      have hL1 : L_C (4 * k + 1) = L_C (4 * k) + 1 := by
        have h := hLC_succ (4 * k)
        have hv : val2 (4 * k + 1) = 0 := by
          have : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
          rw [this, val2_odd]
        omega
      have hL2 : L_C (4 * k + 2) = L_C (4 * k) + 3 := by
        have h := hLC_succ (4 * k + 1)
        have hv : val2 (4 * k + 2) = 1 := by
          have : 4 * k + 2 = 2 * (2 * k + 1) := by ring
          rw [this, val2_two_mul (2 * k + 1) (by omega), val2_odd]
        rw [show 4 * k + 1 + 1 = 4 * k + 2 by omega] at h; omega
      have hL3 : L_C (4 * k + 3) = L_C (4 * k) + 4 := by
        have h := hLC_succ (4 * k + 2)
        have hv : val2 (4 * k + 3) = 0 := by
          have : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by ring
          rw [this, val2_odd]
        rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega] at h; omega
      have hL4 : L_C (4 * (k + 1)) = L_C (4 * k) + 7 + val2 (k + 1) := by
        have h := hLC_blk 2 k; norm_num at h; omega
      have hL0lt : L_C (4 * k - 1) < L_C (4 * k) := by
        have := hLC_succ (4 * k - 1); rw [show 4 * k - 1 + 1 = 4 * k by omega] at this; omega
      refine ⟨hCinv (4 * k) (by omega) _ hL0lt le_rfl,
              hCinv (4 * k + 1) (by omega) _ (by rw [show 4 * k + 1 - 1 = 4 * k by omega]; omega) (by omega),
              hCinv (4 * k + 2) (by omega) _ (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega) (by omega),
              hCinv (4 * k + 2) (by omega) _ (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega) (by omega),
              hCinv (4 * k + 3) (by omega) _ (by rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega]; omega) (by omega),
              fun m hm1 hm2 => hCinv (4 * k + 4) (by omega) m
                (by rw [show 4 * k + 4 - 1 = 4 * k + 3 by omega]; omega)
                (by rw [show 4 * k + 4 = 4 * (k + 1) by omega]; exact hm2)⟩
    -- Induktion über k ≥ 1: Endanker T1(L_C(8k)-1) = T1(L_C(8k)) = 8k + voller Block k
    have hblock : ∀ k, 1 ≤ k →
        (T1 (L_C (8 * k) - 1) = 8 * k ∧ T1 (L_C (8 * k)) = 8 * k) ∧
        (∀ j, j ≤ 15 → T1 (L_C (8 * k) + j) = 8 * k + patT1 j) ∧
        (∀ n, L_C (8 * k) + 12 ≤ n → n ≤ L_C (8 * (k + 1)) → T1 n = 8 * (k + 1)) := by
      -- Zuerst die Endanker per Induktion über k
      have hstep_from_anchor : ∀ k, 1 ≤ k →
          T1 (L_C (8 * k) - 1) = 8 * k → T1 (L_C (8 * k)) = 8 * k →
          (∀ j, j ≤ 15 → T1 (L_C (8 * k) + j) = 8 * k + patT1 j) ∧
          (∀ n, L_C (8 * k) + 12 ≤ n → n ≤ L_C (8 * (k + 1)) → T1 n = 8 * (k + 1)) := by
        intro k hk hAm1 hA0
        have hdoub : L_C (8 * k) = 8 * k + L_C (4 * k) := by
          have := hLC_doub (4 * k); rwa [show 2 * (4 * k) = 8 * k by ring] at this
        have hLC_ge : 16 ≤ L_C (8 * k) := by
          unfold L_C; have := popcount_le (8 * k)
          have hpc : popcount (8 * k) = popcount k := by
            have := popcount_pow_two_mul 3 k; simpa using this
          rw [hpc]; have := popcount_le k; omega
        have hLC_next : L_C (8 * (k + 1)) = L_C (8 * k) + 15 + val2 (k + 1) := by
          have h := hLC_blk 3 k; norm_num at h; omega
        obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5p⟩ := hC_local k hk
        have hc5 : C (L_C (4 * k) + 5) = 4 * k + 4 := hc5p _ le_rfl (by have := hLC_blk 2 k; norm_num at this; omega)
        have hc6 : C (L_C (4 * k) + 6) = 4 * k + 4 := hc5p _ (by omega) (by have := hLC_blk 2 k; norm_num at this; omega)
        have hc7 : C (L_C (4 * k) + 7) = 4 * k + 4 := hc5p _ (by omega) (by have := hLC_blk 2 k; norm_num at this; omega)
        set L := L_C (8 * k)
        set M := L_C (4 * k)
        have h1 : T1 (L + 1) = 8 * k + 2 := by
          rw [hTrec (L + 1) (by omega), show L + 1 - 1 = L by omega, show L + 1 - 2 = L - 1 by omega, hA0, hAm1]
          rw [show L + 1 - 8 * k = M + 1 by omega, hc1]; omega
        have h2 : T1 (L + 2) = 8 * k + 2 := by
          rw [hTrec (L + 2) (by omega), show L + 2 - 1 = L + 1 by omega, show L + 2 - 2 = L by omega, h1, hA0]
          rw [show L + 2 - (8 * k + 2) = M by omega, show L + 2 - 8 * k = M + 2 by omega, hc0, hc2]; omega
        have h3 : T1 (L + 3) = 8 * k + 2 := by
          rw [hTrec (L + 3) (by omega), show L + 3 - 1 = L + 2 by omega, show L + 3 - 2 = L + 1 by omega, h2, h1]
          rw [show L + 3 - (8 * k + 2) = M + 1 by omega, hc1]; omega
        have h4 : T1 (L + 4) = 8 * k + 4 := by
          rw [hTrec (L + 4) (by omega), show L + 4 - 1 = L + 3 by omega, show L + 4 - 2 = L + 2 by omega, h3, h2]
          rw [show L + 4 - (8 * k + 2) = M + 2 by omega, hc2]; omega
        have h5 : T1 (L + 5) = 8 * k + 3 := by
          rw [hTrec (L + 5) (by omega), show L + 5 - 1 = L + 4 by omega, show L + 5 - 2 = L + 3 by omega, h4, h3]
          rw [show L + 5 - (8 * k + 4) = M + 1 by omega, show L + 5 - (8 * k + 2) = M + 3 by omega, hc1, hc3]; omega
        have h6 : T1 (L + 6) = 8 * k + 4 := by
          rw [hTrec (L + 6) (by omega), show L + 6 - 1 = L + 5 by omega, show L + 6 - 2 = L + 4 by omega, h5, h4]
          rw [show L + 6 - (8 * k + 3) = M + 3 by omega, show L + 6 - (8 * k + 4) = M + 2 by omega, hc3, hc2]; omega
        have h7 : T1 (L + 7) = 8 * k + 5 := by
          rw [hTrec (L + 7) (by omega), show L + 7 - 1 = L + 6 by omega, show L + 7 - 2 = L + 5 by omega, h6, h5]
          rw [show L + 7 - (8 * k + 4) = M + 3 by omega, show L + 7 - (8 * k + 3) = M + 4 by omega, hc3, hc4]; omega
        have h8 : T1 (L + 8) = 8 * k + 5 := by
          rw [hTrec (L + 8) (by omega), show L + 8 - 1 = L + 7 by omega, show L + 8 - 2 = L + 6 by omega, h7, h6]
          rw [show L + 8 - (8 * k + 5) = M + 3 by omega, show L + 8 - (8 * k + 4) = M + 4 by omega, hc3, hc4]; omega
        have h9 : T1 (L + 9) = 8 * k + 6 := by
          rw [hTrec (L + 9) (by omega), show L + 9 - 1 = L + 8 by omega, show L + 9 - 2 = L + 7 by omega, h8, h7]
          rw [show L + 9 - (8 * k + 5) = M + 4 by omega, hc4]; omega
        have h10 : T1 (L + 10) = 8 * k + 7 := by
          rw [hTrec (L + 10) (by omega), show L + 10 - 1 = L + 9 by omega, show L + 10 - 2 = L + 8 by omega, h9, h8]
          rw [show L + 10 - (8 * k + 6) = M + 4 by omega, show L + 10 - (8 * k + 5) = M + 5 by omega, hc4, hc5]; omega
        have h11 : T1 (L + 11) = 8 * k + 7 := by
          rw [hTrec (L + 11) (by omega), show L + 11 - 1 = L + 10 by omega, show L + 11 - 2 = L + 9 by omega, h10, h9]
          rw [show L + 11 - (8 * k + 7) = M + 4 by omega, show L + 11 - (8 * k + 6) = M + 5 by omega, hc4, hc5]; omega
        have h12 : T1 (L + 12) = 8 * k + 8 := by
          rw [hTrec (L + 12) (by omega), show L + 12 - 1 = L + 11 by omega, show L + 12 - 2 = L + 10 by omega, h11, h10]
          rw [show L + 12 - (8 * k + 7) = M + 5 by omega, hc5]; omega
        have h13 : T1 (L + 13) = 8 * k + 8 := by
          rw [hTrec (L + 13) (by omega), show L + 13 - 1 = L + 12 by omega, show L + 13 - 2 = L + 11 by omega, h12, h11]
          rw [show L + 13 - (8 * k + 8) = M + 5 by omega, show L + 13 - (8 * k + 7) = M + 6 by omega, hc5, hc6]; omega
        have h14 : T1 (L + 14) = 8 * k + 8 := by
          rw [hTrec (L + 14) (by omega), show L + 14 - 1 = L + 13 by omega, show L + 14 - 2 = L + 12 by omega, h13, h12]
          rw [show L + 14 - (8 * k + 8) = M + 6 by omega, hc6]; omega
        have h15 : T1 (L + 15) = 8 * k + 8 := by
          rw [hTrec (L + 15) (by omega), show L + 15 - 1 = L + 14 by omega, show L + 15 - 2 = L + 13 by omega, h14, h13]
          rw [show L + 15 - (8 * k + 8) = M + 7 by omega, hc7]; omega
        have hpat : ∀ j, j ≤ 15 → T1 (L + j) = 8 * k + patT1 j := by
          intro j hj
          interval_cases j <;> simp [patT1, hA0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
        have hplat_full : ∀ n, L + 12 ≤ n → n ≤ L_C (8 * (k + 1)) → T1 n = 8 * (k + 1) := by
          intro n hnlo hnhi
          by_cases hlt16 : n < L + 16
          · have : n = L + 12 ∨ n = L + 13 ∨ n = L + 14 ∨ n = L + 15 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> omega
          · have htail := satz3_profinite_2adische_verklebung_und_2m_stosswelle.1 C T1 2 k
              (fun m hm1 _ => hTrec m (by omega))
              (fun m hm1 hm2 => by
                have := hc5p m (by norm_num at hm1; omega) (by norm_num at hm2; exact hm2)
                norm_num; omega)
              (by norm_num; change T1 (L + 14) = 8 * (k + 1); omega)
              (by norm_num; change T1 (L + 15) = 8 * (k + 1); omega)
              n (by norm_num; omega) (by norm_num; exact hnhi)
            norm_num at htail; omega
        exact ⟨hpat, hplat_full⟩
      have hanchors : ∀ k, 1 ≤ k → T1 (L_C (8 * k) - 1) = 8 * k ∧ T1 (L_C (8 * k)) = 8 * k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          rw [show 8 * 1 = 8 by omega, L_C_8]
          exact ⟨by simpa [initT1] using hbase 15 (by omega) (by omega),
                 by simpa [initT1] using hbase 16 (by omega) (by omega)⟩
        | succ k hk ih =>
          have hst := hstep_from_anchor k hk ih.1 ih.2
          have hLC_next : L_C (8 * (k + 1)) = L_C (8 * k) + 15 + val2 (k + 1) := by
            have h := hLC_blk 3 k; norm_num at h; omega
          exact ⟨hst.2 (L_C (8 * (k + 1)) - 1) (by omega) (by omega),
                 hst.2 (L_C (8 * (k + 1))) (by omega) le_rfl⟩
      intro k hk
      exact ⟨hanchors k hk, hstep_from_anchor k hk (hanchors k hk).1 (hanchors k hk).2⟩
    -- Hilfslemma: Jedes n > 16 liegt in (L_C (8*k), L_C (8*(k+1))] für ein k ≥ 1
    have hex_blk : ∀ n, 16 < n → ∃ k, 1 ≤ k ∧ L_C (8 * k) < n ∧ n ≤ L_C (8 * (k + 1)) := by
      intro n hn
      have hgt : ∃ k, 1 ≤ k ∧ n ≤ L_C (8 * k) := by
        refine ⟨n, by omega, ?_⟩
        unfold L_C; have := popcount_le (8 * n); omega
      let m := Nat.find hgt
      have hm_spec : 1 ≤ m ∧ n ≤ L_C (8 * m) := Nat.find_spec hgt
      have hm_min : ∀ j, j < m → ¬ (1 ≤ j ∧ n ≤ L_C (8 * j)) := fun j hj => Nat.find_min hgt hj
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        rw [hm1, show 8 * 1 = 8 by omega, L_C_8] at hm_spec; omega
      have hprev := hm_min (m - 1) (by omega)
      push_neg at hprev
      refine ⟨m - 1, by omega, hprev (by omega), ?_⟩
      rw [show m - 1 + 1 = m by omega]; exact hm_spec.2
    refine ⟨hbase, fun k hk => (hblock k hk).2, ?_, ?_, ?_⟩
    · -- Globale Legalität 1 ≤ T1 n < n für n ≥ 3
      intro n hn3
      by_cases h16 : n ≤ 16
      · rw [hbase n (by omega) h16]
        interval_cases n <;> decide
      · obtain ⟨k, hk1, hlo, hhi⟩ := hex_blk n (by omega)
        have hbk := (hblock k hk1).2
        have hLC_ge : 8 * k + 8 ≤ L_C (8 * k) := by
          unfold L_C
          have hpc : popcount (8 * k) = popcount k := by
            have := popcount_pow_two_mul 3 k; simpa using this
          rw [hpc]; have := popcount_le k
          have hk_ge : k ≤ 8 * k - 7 := by omega
          -- L_C(8k) = 16k - popcount(k) + 1 ≥ 15k + 1 ≥ 8k + 8
          omega
        by_cases h15 : n ≤ L_C (8 * k) + 15
        · let j := n - L_C (8 * k)
          have hj1 : 1 ≤ j := by omega
          have hj15 : j ≤ 15 := by omega
          rw [show n = L_C (8 * k) + j by omega, hbk.1 j hj15]
          interval_cases j <;> simp [patT1] <;> omega
        · rw [hbk.2 n (by omega) hhi]; omega
    · -- Nicht-Monotonie in jedem Block k ≥ 1
      intro k hk
      have hbk := (hblock k hk).2.1
      rw [hbk 5 (by omega), hbk 4 (by omega)]; simp [patT1]
    · -- Exakte Fehlwertmenge {5} ∪ {8k + 1 | k ≥ 1}
      intro v hv
      constructor
      · intro hmiss
        by_cases hv8 : v ≤ 8
        · interval_cases v
          · exact absurd (hbase 1 (by omega) (by omega)) (hmiss 1 (by omega))
          · exact absurd (hbase 3 (by omega) (by omega)) (hmiss 3 (by omega))
          · exact absurd (hbase 4 (by omega) (by omega)) (hmiss 4 (by omega))
          · exact absurd (hbase 6 (by omega) (by omega)) (hmiss 6 (by omega))
          · left; rfl
          · exact absurd (hbase 9 (by omega) (by omega)) (hmiss 9 (by omega))
          · exact absurd (hbase 13 (by omega) (by omega)) (hmiss 13 (by omega))
          · exact absurd (hbase 12 (by omega) (by omega)) (hmiss 12 (by omega))
        · let k := (v - 1) / 8
          let r := v - 8 * k
          have hk1 : 1 ≤ k := by omega
          have hr_lo : 1 ≤ r := by omega
          have hr_hi : r ≤ 8 := by omega
          have hbk := (hblock k hk1).2.1
          have hLpos : 1 ≤ L_C (8 * k) := by unfold L_C; omega
          have hr1 : r = 1 := by
            by_contra hne
            have hhit : ∃ j ≤ 15, patT1 j = r := by
              interval_cases r
              · exact absurd rfl hne
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨5, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨9, by omega, rfl⟩
              · exact ⟨10, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
            rcases hhit with ⟨j, hj15, hpat⟩
            have heq : T1 (L_C (8 * k) + j) = v := by rw [hbk j hj15, hpat]; omega
            exact hmiss (L_C (8 * k) + j) (by omega) heq
          right; exact ⟨k, hk1, by omega⟩
      · rintro (rfl | ⟨k, hk1, rfl⟩)
        · intro n hn
          by_cases h16 : n ≤ 16
          · rw [hbase n hn h16]; interval_cases n <;> decide
          · obtain ⟨k, hk1, hlo, hhi⟩ := hex_blk n (by omega)
            have hbk := (hblock k hk1).2
            by_cases h15 : n ≤ L_C (8 * k) + 15
            · let j := n - L_C (8 * k)
              rw [show n = L_C (8 * k) + j by omega, hbk.1 j (by omega)]
              have hj1 : 1 ≤ j := by omega
              have hj15 : j ≤ 15 := by omega
              interval_cases j <;> simp [patT1] <;> omega
            · rw [hbk.2 n (by omega) hhi]; omega
        · intro n hn
          by_cases h16 : n ≤ 16
          · rw [hbase n hn h16]; interval_cases n <;> simp [initT1] <;> omega
          · obtain ⟨m, hm1, hlo, hhi⟩ := hex_blk n (by omega)
            have hbm := (hblock m hm1).2
            by_cases h15 : n ≤ L_C (8 * m) + 15
            · let j := n - L_C (8 * m)
              rw [show n = L_C (8 * m) + j by omega, hbm.1 j (by omega)]
              have hj1 : 1 ≤ j := by omega
              have hj15 : j ≤ 15 := by omega
              interval_cases j <;> simp [patT1] <;> omega
            · rw [hbm.2 n (by omega) hhi]; omega

-- ============================================================================
-- BLOCK II — SATZ 4: Q^(1) ERSTE HÄLFTE, FIXPUNKT, NULL-TRANSPORT & SOLITON-PLATEAU
-- ============================================================================

/-- **Satz 4 (`Q^(1) = K_self-L(C)`: Fixpunkt `C(n+1)`, Null-Transport, Erste-Hälfte-Induktion &
    volles Länge-`g`-Soliton-Plateau):**
1. `C̃(n) = C(n+1)` löst die `Q^(1)`-Rekursion exakt;
2. Bei `Δ(n-1) = Δ(n-2) = 0` gilt exakt `Δ(n) = Δ(n - C n)`;
3. Aus der Vorgänger-Hälfte `[2^{g-1}, 3·2^{g-2}-1]` und den 2 Endankern `Q1(2^g-2) = Q1(2^g-1) = 2^{g-1}`
   folgen unbedingt `Q1(2^g + r) = 2^{g-1} + C(r + 2)` (`0 ≤ r ≤ 2^{g-1} - 2`),
   `Q1(3·2^{g-1} - 1) = 3·2^{g-2}` sowie das volle Soliton-Plateau der Länge `g`. -/
theorem satz4_q1_erste_haelfte_conolly_und_soliton_plateau :
    (∀ (C : ℕ → ℕ),
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      (∀ n, 2 ≤ n → C n ≤ n) →
      ∀ n, 2 ≤ n → C (n + 1) = C ((n - C n) + 1) + C (n - C (n - 1))) ∧
    (∀ (C Q1 : ℕ → ℕ) (n : ℕ), 3 ≤ n →
      C (n + 1) = C ((n - C n) + 1) + C (n - C (n - 1)) →
      Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) →
      Q1 (n - 1) = C n → Q1 (n - 2) = C (n - 1) →
      (Q1 n : ℤ) - (C (n + 1) : ℤ) = (Q1 (n - C n) : ℤ) - (C ((n - C n) + 1) : ℤ)) ∧
    (∀ (Q1 C : ℕ → ℕ) (g : ℕ), 3 ≤ g →
      C 1 = 1 → C 2 = 1 →
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      (∀ n, 2 ^ g ≤ n → n < 3 * 2 ^ (g - 1) →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      (∀ r, r ≤ 2 ^ (g - 2) - 2 → Q1 (2 ^ (g - 1) + r) = 2 ^ (g - 2) + C (r + 2)) →
      Q1 (3 * 2 ^ (g - 2) - 1) = 3 * 2 ^ (g - 3) →
      Q1 (2 ^ g - 2) = 2 ^ (g - 1) → Q1 (2 ^ g - 1) = 2 ^ (g - 1) →
      (∀ r, r ≤ 2 ^ (g - 1) - 2 → Q1 (2 ^ g + r) = 2 ^ (g - 1) + C (r + 2)) ∧
      Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) ∧
      (∀ k, 1 ≤ k → k ≤ g → Q1 (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC hCle n hn
    have hrec := hC (n + 1) (by omega)
    rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at hrec
    have hle := hCle n hn
    rwa [show n + 1 - C n = (n - C n) + 1 by omega] at hrec
  · intro C Q1 n _ hC hQ h1 h2
    rw [hQ, h1, h2, hC]; push_cast; ring
  · intro Q1 C g hg hC1 hC2 hCrec hQrec hprev_fh hprev_end hanch1 hanch2
    obtain ⟨hCpow, hCshift, hCstep, hCplat, hCmid_plat, _, _, hCdev, _⟩ :=
      satz1_conolly_dyadische_und_2adische_algebra.1 C hC1 hC2 hCrec
    have hC3 : C 3 = 2 := by have := hCrec 3 le_rfl; simp [hC1, hC2] at this; exact this
    have hp_g : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
    have hp_gm1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
      simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_eq_two_mul_pred (g - 1) (by omega)
    have hp_gm2 : 2 ^ (g - 2) = 2 * 2 ^ (g - 3) := by
      simpa [show g - 2 - 1 = g - 3 by omega] using two_pow_eq_two_mul_pred (g - 2) (by omega)
    have h4gm1 : 4 ≤ 2 ^ (g - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2gm2 : 2 ≤ 2 ^ (g - 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (g - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hC_le : ∀ k, 1 ≤ k → C k ≤ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp [hC1]
      | succ k hk ihk =>
        have hs := hCstep (k + 1) (by omega); simp only [Nat.add_sub_cancel] at hs; omega
    have hC_ge_half : ∀ k, 1 ≤ k → k ≤ 2 * C k := by
      intro k hk
      by_cases hk1 : k = 1
      · subst hk1; simp [hC1]
      · let j := Nat.log 2 k
        exact (hCdev j k (Nat.le_log_of_pow_le (by norm_num) (by omega))
          (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) k)).1
    have hdiff_mono : ∀ a b, 2 ≤ a → a ≤ b → a - C a ≤ b - C b := by
      intro a b ha hab
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction t with
      | zero => simp
      | succ t iht =>
        have h1' := iht (by omega); have hs := hCstep (a + t + 1) (by omega)
        have := hC_le (a + t) (by omega); have := hC_le (a + t + 1) (by omega)
        rw [show a + t + 1 - 1 = a + t by omega] at hs
        rw [show a + (t + 1) = a + t + 1 by omega]; omega
    have hfh : ∀ r, r ≤ 2 ^ (g - 1) - 2 → Q1 (2 ^ g + r) = 2 ^ (g - 1) + C (r + 2) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ihr =>
        intro hr
        by_cases hr0 : r = 0
        · subst hr0
          have hn := hQrec (2 ^ g) le_rfl (by omega)
          rw [hanch2, hanch1, show 2 ^ g - 2 ^ (g - 1) = 2 ^ (g - 1) by omega] at hn
          have h0 := hprev_fh 0 (by omega); simp only [add_zero, zero_add] at h0
          rw [h0, hCpow (g - 1) (by omega), show g - 1 - 1 = g - 2 by omega] at hn
          simp only [add_zero, zero_add]; omega
        · by_cases hr1 : r = 1
          · subst hr1
            have hq0 : Q1 (2 ^ g) = 2 ^ (g - 1) + 1 := by
              have := ihr 0 (by omega) (by omega); simpa [hC2] using this
            have hn := hQrec (2 ^ g + 1) (by omega) (by omega)
            rw [show 2 ^ g + 1 - 1 = 2 ^ g by omega, show 2 ^ g + 1 - 2 = 2 ^ g - 1 by omega, hq0, hanch2] at hn
            have h0 := hprev_fh 0 (by omega); simp only [add_zero, zero_add] at h0
            rw [show 2 ^ g + 1 - (2 ^ (g - 1) + 1) = 2 ^ (g - 1) by omega,
                show 2 ^ g + 1 - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 by omega,
                h0, hCshift (g - 1) 1 (by omega) le_rfl (by omega),
                show 1 + 1 = 2 by omega, hC2, show g - 1 - 1 = g - 2 by omega] at hn
            rw [hn, show 1 + 2 = 3 by omega, hC3]; omega
          · have hq1 := ihr (r - 1) (by omega) (by omega)
            have hq2 := ihr (r - 2) (by omega) (by omega)
            rw [show r - 1 + 2 = r + 1 by omega] at hq1
            rw [show r - 2 + 2 = r by omega] at hq2
            have hn := hQrec (2 ^ g + r) (by omega) (by omega)
            rw [show 2 ^ g + r - 1 = 2 ^ g + (r - 1) by omega,
                show 2 ^ g + r - 2 = 2 ^ g + (r - 2) by omega, hq1, hq2] at hn
            have hCrp1_le : C (r + 1) ≤ r := by
              have := hdiff_mono 2 (r + 1) le_rfl (by omega); rw [hC2] at this
              have := hC_le (r + 1) (by omega); omega
            have hCr_le : C r ≤ r - 1 := by
              have := hdiff_mono 2 r le_rfl (by omega); rw [hC2] at this
              have := hC_le r (by omega); omega
            have hCr_ge : r ≤ 2 * C r := hC_ge_half r (by omega)
            have h_sa_hi : r - C (r + 1) ≤ 2 ^ (g - 2) - 2 := by
              have h1' := hdiff_mono (r + 1) (2 ^ (g - 1) - 1) (by omega) (by omega)
              have hCend : C (2 ^ (g - 1) - 1) = 2 ^ (g - 2) := by
                simpa [show g - 1 - 1 = g - 2 by omega] using hCplat (g - 1) 1 (by omega) (by omega)
              rw [hCend] at h1'; have := hC_le (r + 1) (by omega); omega
            rw [show 2 ^ g + r - (2 ^ (g - 1) + C (r + 1)) = 2 ^ (g - 1) + (r - C (r + 1)) by omega,
                show 2 ^ g + r - (2 ^ (g - 1) + C r) = 2 ^ (g - 1) + (r - C r) by omega,
                hprev_fh (r - C (r + 1)) h_sa_hi,
                hCshift (g - 1) (r - C r) (by omega) (by omega) (by omega),
                show g - 1 - 1 = g - 2 by omega] at hn
            have hCrp2 := hCrec (r + 2) (by omega)
            rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega] at hCrp2
            rw [show r - C (r + 1) + 2 = r + 2 - C (r + 1) by omega,
                show r - C r + 1 = r + 1 - C r by omega] at hn
            omega
    have hend : Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) := by
      have hn := hQrec (3 * 2 ^ (g - 1) - 1) (by omega) (by omega)
      have hq1 : Q1 (3 * 2 ^ (g - 1) - 1 - 1) = 3 * 2 ^ (g - 2) := by
        rw [show 3 * 2 ^ (g - 1) - 1 - 1 = 2 ^ g + (2 ^ (g - 1) - 2) by omega,
            hfh (2 ^ (g - 1) - 2) le_rfl, show 2 ^ (g - 1) - 2 + 2 = 2 ^ (g - 1) by omega,
            hCpow (g - 1) (by omega), show g - 1 - 1 = g - 2 by omega]; omega
      have hq2 : Q1 (3 * 2 ^ (g - 1) - 1 - 2) = 3 * 2 ^ (g - 2) := by
        rw [show 3 * 2 ^ (g - 1) - 1 - 2 = 2 ^ g + (2 ^ (g - 1) - 3) by omega,
            hfh (2 ^ (g - 1) - 3) (by omega), show 2 ^ (g - 1) - 3 + 2 = 2 ^ (g - 1) - 1 by omega,
            hCplat (g - 1) 1 (by omega) (by omega), show g - 1 - 1 = g - 2 by omega]; omega
      have hcm := hCmid_plat (g - 1) 1 (by omega) le_rfl (by omega)
      rw [show g - 1 - 1 = g - 2 by omega, show g - 1 - 2 = g - 3 by omega] at hcm
      rw [hq1, hq2, show 3 * 2 ^ (g - 1) - 1 - 3 * 2 ^ (g - 2) = 3 * 2 ^ (g - 2) - 1 by omega,
          hprev_end, hcm] at hn; omega
    have hsol_plat : ∀ k, 1 ≤ k → k ≤ g → Q1 (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2) := by
      intro k hk1 hkg
      by_cases hk_eq1 : k = 1
      · subst hk_eq1; exact hend
      · have hlt : g - 1 < 2 ^ (g - 1) := Nat.lt_two_pow_self
        rw [show 3 * 2 ^ (g - 1) - k = 2 ^ g + (2 ^ (g - 1) - k) by omega,
            hfh (2 ^ (g - 1) - k) (by omega),
            show 2 ^ (g - 1) - k + 2 = 2 ^ (g - 1) - (k - 2) by omega,
            hCplat (g - 1) (k - 2) (by omega) (by omega), show g - 1 - 1 = g - 2 by omega]; omega
    exact ⟨hfh, hend, hsol_plat⟩

-- ============================================================================
-- BLOCK II — SATZ 5: Q^(1) RAND-RG, RESET-ATTRAKTOR & DIAMANT-REDUKTION
-- ============================================================================

/-- **Satz 5 (`Q^(1)` autonome Rand-RG-Gleichung, selbstheilender Reset-Attraktor &
    unbedingte Reduktion der oberen Diamant-Schranke + Endanker auf die untere Schräge):** -/
theorem satz5_q1_rand_rg_reset_attraktor_und_oberer_diamant :
    -- Teil 1: Exakte Rand-Defizit-RG-Gleichung
    (∀ (C Q1 : ℕ → ℕ) (g k : ℕ), 2 ≤ g → 1 ≤ k → k + 2 < 2 ^ g →
      let n := 2 ^ (g + 1) - k
      let q1 := 2 ^ g - Q1 (n - 1)
      let q2 := 2 ^ g - Q1 (n - 2)
      Q1 (n - 1) ≤ 2 ^ g → Q1 (n - 2) ≤ 2 ^ g → q1 ≤ k → q2 ≤ k →
      Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) →
      ((2 ^ g : ℤ) - (Q1 n : ℤ)) =
        ((2 ^ (g - 1) : ℤ) - (Q1 (2 ^ g - (k - q1)) : ℤ)) +
        ((2 ^ (g - 1) : ℤ) - (C (2 ^ g - (k - q2)) : ℤ))) ∧
    -- Teil 2: Selbstheilender Reset-Attraktor (Länge L und automatisches Wachstum g-2 → g-1)
    (∀ (C Q1 : ℕ → ℕ) (g L : ℕ), 4 ≤ g → 2 ≤ L → L ≤ g - 1 →
      (∀ n, 3 ≤ n → Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      (∀ j, 2 ^ g - L ≤ j → j ≤ 2 ^ g - 1 → Q1 j = 2 ^ (g - 1)) →
      (∀ j, 2 ^ g - (g - 1) ≤ j → j ≤ 2 ^ g → C j = 2 ^ (g - 1)) →
      (∀ m, 2 ^ (g + 1) - L - 2 ≤ m → m ≤ 2 ^ (g + 1) - 2 →
        m + 2 - 2 ^ g ≤ Q1 m ∧ Q1 m ≤ 2 ^ g) →
      (∀ k, 1 ≤ k → k ≤ L → Q1 (2 ^ (g + 1) - k) = 2 ^ g) ∧
      (L = g - 2 → Q1 (2 ^ (g + 1) - g) ≤ 2 ^ g - 1 →
        (2 ^ (g + 1) - g) + 2 - 2 ^ g ≤ Q1 (2 ^ (g + 1) - g) →
        (2 ^ (g + 1) - g - 1) + 2 - 2 ^ g ≤ Q1 (2 ^ (g + 1) - g - 1) →
        Q1 (2 ^ (g + 1) - g - 1) ≤ 2 ^ g →
        ∀ k, 1 ≤ k → k ≤ g - 1 → Q1 (2 ^ (g + 1) - k) = 2 ^ g)) ∧
    -- Teil 3: Unbedingte Reduktion von oberer Diamant-Schranke & Endankern auf untere Schräge
    (∀ (Q1 C : ℕ → ℕ) (g : ℕ), 3 ≤ g →
      C 1 = 1 → C 2 = 1 →
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      (∀ m, m < 2 ^ g → Q1 m ≤ 2 ^ (g - 1)) →
      Q1 (2 ^ g - 2) = 2 ^ (g - 1) → Q1 (2 ^ g - 1) = 2 ^ (g - 1) →
      (Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) ∧ Q1 (3 * 2 ^ (g - 1) - 2) = 3 * 2 ^ (g - 2)) →
      (∀ k, 3 * 2 ^ (g - 1) ≤ k → k ≤ 2 ^ (g + 1) - 2 → k + 2 - 2 ^ g ≤ Q1 k) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → Q1 n ≤ 2 ^ g) ∧
      Q1 (2 ^ (g + 1) - 2) = 2 ^ g ∧ Q1 (2 ^ (g + 1) - 1) = 2 ^ g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C Q1 g k hg hk hlt n q1 q2 hle1 hle2 hqk1 hqk2 hrec
    have hpow_g1 : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
    have hpow_g : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
    dsimp only [n, q1, q2] at hle1 hle2 hqk1 hqk2 hrec ⊢
    rw [hrec, show 2 ^ (g + 1) - k - Q1 (2 ^ (g + 1) - k - 1) = 2 ^ g - (k - (2 ^ g - Q1 (2 ^ (g + 1) - k - 1))) by omega,
        show 2 ^ (g + 1) - k - Q1 (2 ^ (g + 1) - k - 2) = 2 ^ g - (k - (2 ^ g - Q1 (2 ^ (g + 1) - k - 2))) by omega]
    have hpowZ : (2 ^ g : ℤ) = (2 ^ (g - 1) : ℤ) + (2 ^ (g - 1) : ℤ) := by
      exact_mod_cast (show 2 ^ g = 2 ^ (g - 1) + 2 ^ (g - 1) by omega)
    push_cast; linarith
  · intro C Q1 g L hg hL2 hLg hrec hQprev hCprev hdiam
    have hpow_g1 : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
    have hpow_g : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
    have hg_lt_pow : g + 2 < 2 ^ g := by
      have : g < 2 ^ (g - 1) := by
        clear hpow_g hpow_g1 hrec hQprev hCprev hdiam hL2 hLg
        induction g with
        | zero => omega
        | succ m ih =>
          by_cases hm : 4 ≤ m
          · have hih := ih hm
            have hp : 2 ^ m = 2 * 2 ^ (m - 1) := two_pow_eq_two_mul_pred m (by omega)
            rw [show m + 1 - 1 = m by omega, hp]; omega
          · have : m = 3 := by omega
            subst this; norm_num
      omega
    have hfixed : ∀ k, 1 ≤ k → k ≤ L → Q1 (2 ^ (g + 1) - k) = 2 ^ g := by
      intro k hk1 hkL
      set n := 2 ^ (g + 1) - k
      have hd1 := hdiam (n - 1) (by omega) (by omega)
      have hd2 := hdiam (n - 2) (by omega) (by omega)
      rw [hrec n (by omega), hQprev _ (by omega) (by omega), hCprev _ (by omega) (by omega)]; omega
    refine ⟨hfixed, ?_⟩
    intro hLeq hQstep hlb1 hlb2 hub2 k hk1 hk_le
    by_cases hkL : k ≤ L
    · exact hfixed k hk1 hkL
    · have hkeq : k = g - 1 := by omega
      subst hkeq
      set n := 2 ^ (g + 1) - (g - 1)
      rw [hrec n (by omega), show n - 1 = 2 ^ (g + 1) - g by omega,
          show n - 2 = 2 ^ (g + 1) - g - 1 by omega,
          hQprev _ (by omega) (by omega), hCprev _ (by omega) (by omega)]; omega
  · intro Q1 C g hg hC1 hC2 hCrec hQrec hprev_ub hprev_end1 hprev_end2 hplat_pre hslant
    obtain ⟨hCpow, _, hCstep, hCplat, _, _, _, _, _⟩ :=
      satz1_conolly_dyadische_und_2adische_algebra.1 C hC1 hC2 hCrec
    have hp_g1 : 2 ^ (g + 1) = 2 * 2 ^ g := two_pow_succ_eq g
    have hp_g : 2 ^ g = 2 * 2 ^ (g - 1) := two_pow_eq_two_mul_pred g (by omega)
    have hp_gm1 : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
      simpa [show g - 1 - 1 = g - 2 by omega] using two_pow_eq_two_mul_pred (g - 1) (by omega)
    have h8g : 8 ≤ 2 ^ g := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    have hC_mono : ∀ a b, 1 ≤ a → a ≤ b → C a ≤ C b := by
      intro a b ha hab
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction t with
      | zero => simp
      | succ t iht =>
        have hs := (hCstep (a + t + 1) (by omega)).1
        rw [show a + t + 1 - 1 = a + t by omega] at hs
        rw [show a + (t + 1) = a + t + 1 by omega]; exact le_trans (iht (by omega)) hs
    have hC_ub : ∀ m, 1 ≤ m → m ≤ 2 ^ g → C m ≤ 2 ^ (g - 1) := fun m hm1 hm2 =>
      le_trans (hC_mono m (2 ^ g) hm1 hm2) (le_of_eq (hCpow g (by omega)))
    have hslant_ext : ∀ k, 3 * 2 ^ (g - 1) - 2 ≤ k → k ≤ 2 ^ (g + 1) - 2 → k + 2 - 2 ^ g ≤ Q1 k := by
      intro k hk1 hk2
      by_cases hk : 3 * 2 ^ (g - 1) ≤ k
      · exact hslant k hk hk2
      · have : k = 3 * 2 ^ (g - 1) - 1 ∨ k = 3 * 2 ^ (g - 1) - 2 := by omega
        rcases this with rfl | rfl <;> [rw [hplat_pre.1]; rw [hplat_pre.2]] <;> omega
    have hub' : ∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → Q1 n ≤ 2 ^ g := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro hn1 hn2
        rw [hQrec n hn1 hn2]
        have hq2_le : Q1 (n - 2) ≤ 2 ^ g := by
          by_cases h2 : 3 * 2 ^ (g - 1) ≤ n - 2
          · exact ihn (n - 2) (by omega) h2 (by omega)
          · have : n - 2 = 3 * 2 ^ (g - 1) - 1 ∨ n - 2 = 3 * 2 ^ (g - 1) - 2 := by omega
            rcases this with heq | heq <;> [rw [heq, hplat_pre.1]; rw [heq, hplat_pre.2]] <;> omega
        have := hslant_ext (n - 1) (by omega) (by omega)
        have := hslant_ext (n - 2) (by omega) (by omega)
        have hQa := hprev_ub (n - Q1 (n - 1)) (by omega)
        have hCb := hC_ub (n - Q1 (n - 2)) (by omega) (by omega)
        omega
    have hend2 : Q1 (2 ^ (g + 1) - 2) = 2 ^ g := by
      have hn := hQrec (2 ^ (g + 1) - 2) (by omega) (by omega)
      have hq3_ub := hub' (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hq3_lb := hslant (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hq4_ub : Q1 (2 ^ (g + 1) - 4) ≤ 2 ^ g := by
        by_cases h4 : 3 * 2 ^ (g - 1) ≤ 2 ^ (g + 1) - 4
        · exact hub' (2 ^ (g + 1) - 4) h4 (by omega)
        · have : 2 ^ (g + 1) - 4 = 3 * 2 ^ (g - 1) - 1 ∨ 2 ^ (g + 1) - 4 = 3 * 2 ^ (g - 1) - 2 := by omega
          rcases this with heq | heq <;> [rw [heq, hplat_pre.1]; rw [heq, hplat_pre.2]] <;> omega
      have hq4_lb := hslant_ext (2 ^ (g + 1) - 4) (by omega) (by omega)
      have ha_cases : 2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 1) = 2 ^ g - 2 ∨
                      2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 1) = 2 ^ g - 1 := by
        rw [show 2 ^ (g + 1) - 2 - 1 = 2 ^ (g + 1) - 3 by omega]; omega
      have hQa : Q1 (2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 1)) = 2 ^ (g - 1) := by
        rcases ha_cases with ha | ha <;> rw [ha] <;> [exact hprev_end1; exact hprev_end2]
      have hb_cases : 2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2) = 2 ^ g - 2 ∨
                      2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2) = 2 ^ g - 1 ∨
                      2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2) = 2 ^ g := by
        rw [show 2 ^ (g + 1) - 2 - 2 = 2 ^ (g + 1) - 4 by omega]; omega
      have hCb : C (2 ^ (g + 1) - 2 - Q1 (2 ^ (g + 1) - 2 - 2)) = 2 ^ (g - 1) := by
        rcases hb_cases with hb | hb | hb <;> rw [hb]
        · exact hCplat g 2 (by omega) (by omega)
        · exact hCplat g 1 (by omega) (by omega)
        · exact hCpow g (by omega)
      rw [hn, hQa, hCb]; omega
    have hend1 : Q1 (2 ^ (g + 1) - 1) = 2 ^ g := by
      have hn := hQrec (2 ^ (g + 1) - 1) (by omega) (by omega)
      rw [show 2 ^ (g + 1) - 1 - 1 = 2 ^ (g + 1) - 2 by omega,
          show 2 ^ (g + 1) - 1 - 2 = 2 ^ (g + 1) - 3 by omega, hend2] at hn
      have hq3_ub := hub' (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hq3_lb := hslant (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hb_cases : 2 ^ (g + 1) - 1 - Q1 (2 ^ (g + 1) - 3) = 2 ^ g - 1 ∨
                      2 ^ (g + 1) - 1 - Q1 (2 ^ (g + 1) - 3) = 2 ^ g := by omega
      have hCb : C (2 ^ (g + 1) - 1 - Q1 (2 ^ (g + 1) - 3)) = 2 ^ (g - 1) := by
        rcases hb_cases with hb | hb <;> rw [hb]
        · exact hCplat g 1 (by omega) (by omega)
        · exact hCpow g (by omega)
      rw [hn, show 2 ^ (g + 1) - 1 - 2 ^ g = 2 ^ g - 1 by omega, hprev_end2, hCb]; omega
    exact ⟨hub', hend2, hend1⟩

-- ============================================================================
-- BLOCK II — SATZ 6: Q^(1) CONOLLY-LIPSCHITZ-FLUSS & 3-SCHRITT-JSR-NO-GO
-- ============================================================================

private lemma slow_diff_bounds (C : ℕ → ℕ) (hslow : ∀ k, C k ≤ C (k + 1) ∧ C (k + 1) ≤ C k + 1) :
    ∀ x y : ℕ, x ≤ y → C x ≤ C y ∧ C y ≤ C x + (y - x) := by
  intro x y hxy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hslow (x + d)
    rw [show x + (d + 1) = (x + d) + 1 by omega]; omega

/-- **Satz 6 (Conolly-Lipschitz-Fluss für `Q^(1) = K_self-L(C)` & 3-Schritt-JSR-No-Go):**
1. Für `D(k) = Q1(k) - C(k + 1)` gilt unter Conollys Slowness stets die parameterfreie
   2-Schritt-Envelope `D(a_n) - D(n-1)_+ - D(n-2)_+ ≤ D(n) ≤ D(a_n) + D(n-1)_- + D(n-2)_-`.
2. **Exaktes 3-Schritt-JSR-No-Go (`JSR ≥ 2^{1/3} > 1`):** Die entkoppelte Slowness-Schaltfamilie
   `step t1 t2 (x, y) = (-t1*x - t2*y, x)` erfüllt `(block^[k]) (1, -1) = (2^k, -2^k)`. -/
theorem satz6_q1_conolly_lipschitz_fluss_und_3schritt_jsr_nogo :
    (∀ (C Q1 : ℕ → ℕ) (n : ℕ), 3 ≤ n →
      (∀ k, C k ≤ C (k + 1) ∧ C (k + 1) ≤ C k + 1) →
      C n ≤ n → C (n - 1) ≤ n → Q1 (n - 1) ≤ n → Q1 (n - 2) ≤ n →
      C (n + 1) = C ((n - C n) + 1) + C (n - C (n - 1)) →
      Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) →
      let x1 := n - C n + 1
      let x2 := n - C (n - 1)
      let D := fun k => (Q1 k : ℤ) - (C (k + 1) : ℤ)
      (x2 ≤ x1 ∧ x1 ≤ x2 + 1) ∧
      D (n - Q1 (n - 1)) - max (D (n - 1)) 0 - max (D (n - 2)) 0 ≤ D n ∧
      D n ≤ D (n - Q1 (n - 1)) + max (-D (n - 1)) 0 + max (-D (n - 2)) 0) ∧
    (∀ (k : ℕ),
      let step (t1 t2 : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (-t1 * v.1 - t2 * v.2, v.1)
      let block (v : ℤ × ℤ) : ℤ × ℤ := step 1 0 (step 1 1 (step 0 1 v))
      (block^[k]) (1, -1) = ((2 : ℤ) ^ k, -((2 : ℤ) ^ k))) := by
  refine ⟨?_, ?_⟩
  · intro C Q1 n hn hslow hCn hCn1 hQ1 hQ2 hCrec hQrec
    dsimp only
    have hstepC := hslow (n - 1)
    have hsub1 : n - 1 + 1 = n := by omega
    rw [hsub1] at hstepC
    have hx12 : n - C (n - 1) ≤ n - C n + 1 ∧ n - C n + 1 ≤ n - C (n - 1) + 1 := by omega
    have hdecomp :
        ((Q1 n : ℤ) - (C (n + 1) : ℤ)) =
        ((Q1 (n - Q1 (n - 1)) : ℤ) - (C (n - Q1 (n - 1) + 1) : ℤ)) +
        ((C (n - Q1 (n - 1) + 1) : ℤ) - (C (n - C n + 1) : ℤ)) +
        ((C (n - Q1 (n - 2)) : ℤ) - (C (n - C (n - 1)) : ℤ)) := by
      have hCrecZ : (C (n + 1) : ℤ) = (C (n - C n + 1) : ℤ) + (C (n - C (n - 1)) : ℤ) := by
        exact_mod_cast hCrec
      have hQrecZ : (Q1 n : ℤ) = (Q1 (n - Q1 (n - 1)) : ℤ) + (C (n - Q1 (n - 2)) : ℤ) := by
        exact_mod_cast hQrec
      linarith
    have hT1 : -max ((Q1 (n - 1) : ℤ) - (C n : ℤ)) 0 ≤
                  (C (n - Q1 (n - 1) + 1) : ℤ) - (C (n - C n + 1) : ℤ) ∧
               (C (n - Q1 (n - 1) + 1) : ℤ) - (C (n - C n + 1) : ℤ) ≤
                  max (-((Q1 (n - 1) : ℤ) - (C n : ℤ))) 0 := by
      by_cases hcmp : C n ≤ Q1 (n - 1)
      · have hb := slow_diff_bounds C hslow _ _ (by omega : n - Q1 (n - 1) + 1 ≤ n - C n + 1)
        constructor <;> omega
      · have hb := slow_diff_bounds C hslow _ _ (by omega : n - C n + 1 ≤ n - Q1 (n - 1) + 1)
        constructor <;> omega
    have hT2 : -max ((Q1 (n - 2) : ℤ) - (C (n - 1) : ℤ)) 0 ≤
                  (C (n - Q1 (n - 2)) : ℤ) - (C (n - C (n - 1)) : ℤ) ∧
               (C (n - Q1 (n - 2)) : ℤ) - (C (n - C (n - 1)) : ℤ) ≤
                  max (-((Q1 (n - 2) : ℤ) - (C (n - 1) : ℤ))) 0 := by
      by_cases hcmp : C (n - 1) ≤ Q1 (n - 2)
      · have hb := slow_diff_bounds C hslow _ _ (by omega : n - Q1 (n - 2) ≤ n - C (n - 1))
        constructor <;> omega
      · have hb := slow_diff_bounds C hslow _ _ (by omega : n - C (n - 1) ≤ n - Q1 (n - 2))
        constructor <;> omega
    have hsub2 : n - 2 + 1 = n - 1 := by omega
    refine ⟨hx12, ?_, ?_⟩ <;> [rw [hsub1, hsub2]; rw [hsub1, hsub2]] <;> linarith
  · intro k; dsimp only
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ext <;> dsimp <;> ring

-- ============================================================================
-- BLOCK III — SATZ 7: SEQUENTIELLER RECHTS-HORIZONT & PROFINITE UNIVERSALITÄT
-- ============================================================================

/-- Monotone sequentielle Rechts-Tiefe `seqRightDepth Q K0 n` (exakter Horizont `D_m = H_m + 1`). -/
def seqRightDepth (Q : ℕ → ℕ) (hpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (K0 n : ℕ) : ℕ :=
  if _h : n ≤ max K0 2 then 0
  else
    have _h1 : n - 1 < n := by omega
    have _h2 : n - Q (n - 2) < n := by have := hpos (n - 2) (by omega); omega
    max (seqRightDepth Q hpos K0 (n - 1)) (1 + seqRightDepth Q hpos K0 (n - Q (n - 2)))
termination_by n

private lemma seqRightDepth_mono (Q : ℕ → ℕ) (hpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (K0 : ℕ) :
    ∀ a b, a ≤ b → seqRightDepth Q hpos K0 a ≤ seqRightDepth Q hpos K0 b := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ih ?_
    have hstep : seqRightDepth Q hpos K0 (a + k) ≤ seqRightDepth Q hpos K0 (a + k + 1) := by
      conv_rhs => rw [seqRightDepth]
      split_ifs with h
      · rw [seqRightDepth]; simp [show a + k ≤ max K0 2 by omega]
      · simp only [Nat.add_sub_cancel]; exact le_max_left _ _
    simpa [Nat.add_assoc] using hstep

private lemma seqRightDepth_right_edge (Q : ℕ → ℕ) (hpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (K0 n : ℕ)
    (hK0 : 2 ≤ K0) (hn : K0 < n) :
    1 + seqRightDepth Q hpos K0 (n - Q (n - 2)) ≤ seqRightDepth Q hpos K0 n := by
  conv_rhs => rw [seqRightDepth]
  simp only [show ¬ n ≤ max K0 2 by omega, ↓reduceDIte]
  exact le_max_right _ _

/-- Abstrakter `K_self-L`-Schritt relativ zu einem Startpräfix `[1..p]` bis `N`. -/
def IsKSelfLUpTo (Q U V : ℕ → ℕ) (p N : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ p → V k = Q k) ∧
  (∀ n, p < n → n ≤ N →
    1 ≤ n - V (n - 1) ∧ n - V (n - 1) < n ∧
    1 ≤ n - V (n - 2) ∧ n - V (n - 2) < n →
    V n = V (n - V (n - 1)) + U (n - V (n - 2)))

/-- **Satz 7 (Sequentielles Rechts-Horizont-Theorem & Profinite Kontraktions-Universalität):**
1. Exakte Rechts-Tiefen-Schichtung `seqRightDepth Q K0 n ≤ m → T_seq m n = Q n`,
   Erstabweichungs-Kausalität `U(b_D) ≠ Q(b_D)` und universeller Endlich-Stufen-Tod
   bei `m ≥ 1 + seqRightDepth Q p (T - 1)`;
2. Strikte profinite 1-Schritt-Kontraktion für alle drei Operatoren `T`, `K_self-L`, `K_self-R`,
   kausale Schnitthorizont-Verstärkung, Eindeutigkeit von `IsHofstadterQ`, sowie exakte
   Existenz-Äquivalenz zu unendlichen legalen Orbits unter `T` und unter `K_self-L`. -/
theorem satz7_sequentieller_rechtshorizont_und_profinite_universalitaet :
    -- Teil 1: Sequentielle Rechts-Tiefe & Turm-Tod
    (∀ (Q : ℕ → ℕ) (hpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (T_seq : ℕ → ℕ → ℕ) (p K0 Nmax : ℕ),
      2 ≤ p → p ≤ K0 →
      (∀ n, p < n → n ≤ Nmax →
        1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ k, 1 ≤ k → k ≤ K0 → T_seq 0 k = Q k) →
      (∀ m, IsKSelfLUpTo Q (T_seq m) (T_seq (m + 1)) p Nmax) →
      ∀ m n, 1 ≤ n → n ≤ Nmax → seqRightDepth Q hpos K0 n ≤ m → T_seq m n = Q n) ∧
    (∀ (Q U V : ℕ → ℕ) (p D : ℕ), 2 ≤ p → p < D →
      (1 ≤ Q (D - 1) ∧ Q (D - 1) < D ∧ 1 ≤ Q (D - 2) ∧ Q (D - 2) < D ∧
        Q D = Q (D - Q (D - 1)) + Q (D - Q (D - 2))) →
      IsKSelfLUpTo Q U V p D →
      (∀ k, 1 ≤ k → k < D → V k = Q k) → V D ≠ Q D →
      U (D - Q (D - 2)) ≠ Q (D - Q (D - 2))) ∧
    (∀ (Q : ℕ → ℕ) (hpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (T_seq : ℕ → ℕ → ℕ) (p T : ℕ),
      2 ≤ p → p < T →
      (∀ n, p < n → n ≤ T - 1 →
        1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (T ≤ Q (T - 1) ∨ T ≤ Q (T - 2)) →
      (∀ k, 1 ≤ k → k ≤ p → T_seq 1 k = Q k) →
      (∀ m, 1 ≤ m → IsKSelfLUpTo Q (T_seq m) (T_seq (m + 1)) p (T - 1)) →
      ∀ m, 1 + seqRightDepth Q hpos p (T - 1) ≤ m →
        (∀ k, 1 ≤ k → k ≤ T - 1 → T_seq m k = Q k) ∧
        (T ≤ T_seq m (T - 1) ∨ T ≤ T_seq m (T - 2))) ∧
    -- Teil 2: Profinite Kontraktion, Eindeutigkeit & Existenzäquivalenz (T und K_self-L)
    (∀ (u w vu vw : ℕ → ℕ) (N : ℕ), 2 ≤ N →
      (∀ n, 1 ≤ n → n ≤ N → u n = w n) →
      ((IsSemiPicard u vu ∧ IsSemiPicard w vw) ∨
       (IsKSelfL u vu ∧ IsKSelfL w vw) ∨
       (IsKSelfR u vu ∧ IsKSelfR w vw)) →
      ∀ n, 1 ≤ n → n ≤ N + 1 → vu n = vw n) ∧
    (∀ q1 q2, IsHofstadterQ q1 → IsHofstadterQ q2 → ∀ n, 1 ≤ n → q1 n = q2 n) ∧
    ((∃ q, IsHofstadterQ q) ↔
      (∃ orb : ℕ → ℕ → ℕ, IsLegal (orb 0) ∧ ∀ m, IsSemiPicard (orb m) (orb (m + 1)))) ∧
    ((∃ q, IsHofstadterQ q) ↔
      (∃ orb : ℕ → ℕ → ℕ, IsLegal (orb 0) ∧ ∀ m, IsKSelfL (orb m) (orb (m + 1)))) := by
  have hpart1 :
      ∀ (Q : ℕ → ℕ) (hpos : ∀ k, 1 ≤ k → 1 ≤ Q k) (T_seq : ℕ → ℕ → ℕ) (p K0 Nmax : ℕ),
        2 ≤ p → p ≤ K0 →
        (∀ n, p < n → n ≤ Nmax →
          1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
          Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
        (∀ k, 1 ≤ k → k ≤ K0 → T_seq 0 k = Q k) →
        (∀ m, IsKSelfLUpTo Q (T_seq m) (T_seq (m + 1)) p Nmax) →
        ∀ m n, 1 ≤ n → n ≤ Nmax → seqRightDepth Q hpos K0 n ≤ m → T_seq m n = Q n := by
    intro Q hpos T_seq p K0 Nmax hp hpK hQ hbase hstep m
    induction m with
    | zero =>
      intro n hn1 _ hR
      by_cases hnK : n ≤ K0
      · exact hbase n hn1 hnK
      · have := seqRightDepth_right_edge Q hpos K0 n (by omega) (by omega); omega
    | succ m ih =>
      intro n hn1 hnN hR
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        by_cases hnp : n ≤ p
        · exact (hstep m).1 n hn1 hnp
        · rcases hQ n (by omega) hnN with ⟨hq1p, hq1lt, hq2p, hq2lt, hQrec⟩
          have hV1 := ihn (n - 1) (by omega) (by omega) (by omega)
            (le_trans (seqRightDepth_mono Q hpos K0 (n - 1) n (by omega)) hR)
          have hV2 := ihn (n - 2) (by omega) (by omega) (by omega)
            (le_trans (seqRightDepth_mono Q hpos K0 (n - 2) n (by omega)) hR)
          have hVa := ihn (n - Q (n - 1)) (by omega) (by omega) (by omega)
            (le_trans (seqRightDepth_mono Q hpos K0 (n - Q (n - 1)) n (by omega)) hR)
          have hRb : seqRightDepth Q hpos K0 (n - Q (n - 2)) ≤ m := by
            by_cases hnK : n ≤ K0
            · rw [seqRightDepth]; simp [show n - Q (n - 2) ≤ max K0 2 by omega]
            · have := seqRightDepth_right_edge Q hpos K0 n (by omega) (by omega); omega
          have hUb := ih (n - Q (n - 2)) (by omega) (by omega) hRb
          have hrecV := (hstep m).2 n (by omega) hnN (by rw [hV1, hV2]; omega)
          rw [hV1, hV2, hVa, hUb] at hrecV; rw [hrecV, hQrec]
  have hcontr : ∀ (u w vu vw : ℕ → ℕ) (N : ℕ), 2 ≤ N →
      (∀ n, 1 ≤ n → n ≤ N → u n = w n) →
      ((IsSemiPicard u vu ∧ IsSemiPicard w vw) ∨
       (IsKSelfL u vu ∧ IsKSelfL w vw) ∨
       (IsKSelfR u vu ∧ IsKSelfR w vw)) →
      ∀ n, 1 ≤ n → n ≤ N + 1 → vu n = vw n := by
    intro u w vu vw N hN huw hop n hn1 hn2
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n = 1
      · subst h1
        rcases hop with ⟨⟨⟨h1u, _, _⟩, _⟩, ⟨⟨h1w, _, _⟩, _⟩⟩ |
          ⟨⟨⟨h1u, _, _⟩, _⟩, ⟨⟨h1w, _, _⟩, _⟩⟩ |
          ⟨⟨⟨h1u, _, _⟩, _⟩, ⟨⟨h1w, _, _⟩, _⟩⟩ <;> rw [h1u, h1w]
      · by_cases h2 : n = 2
        · subst h2
          rcases hop with ⟨⟨⟨_, h2u, _⟩, _⟩, ⟨⟨_, h2w, _⟩, _⟩⟩ |
            ⟨⟨⟨_, h2u, _⟩, _⟩, ⟨⟨_, h2w, _⟩, _⟩⟩ |
            ⟨⟨⟨_, h2u, _⟩, _⟩, ⟨⟨_, h2w, _⟩, _⟩⟩ <;> rw [h2u, h2w]
        · have hn3 : 3 ≤ n := by omega
          have hp1 := ih (n - 1) (by omega) (by omega) (by omega)
          have hp2 := ih (n - 2) (by omega) (by omega) (by omega)
          rcases hop with ⟨⟨hlu, hru⟩, ⟨_, hrw⟩⟩ | ⟨⟨hlu, hru⟩, ⟨_, hrw⟩⟩ | ⟨⟨hlu, hru⟩, ⟨_, hrw⟩⟩
          · have ⟨_, _, _, _⟩ := hlu.2.2 n hn3
            rw [hru n hn3, hrw n hn3, ← hp1, ← hp2,
                huw (n - vu (n - 1)) (by omega) (by omega),
                huw (n - vu (n - 2)) (by omega) (by omega)]
          · have ⟨_, _, _, _⟩ := hlu.2.2 n hn3
            rw [hru n hn3, hrw n hn3, ← hp1, ← hp2,
                ih (n - vu (n - 1)) (by omega) (by omega) (by omega),
                huw (n - vu (n - 2)) (by omega) (by omega)]
          · have ⟨_, _, _, _⟩ := hlu.2.2 n hn3
            rw [hru n hn3, hrw n hn3, ← hp1, ← hp2,
                huw (n - vu (n - 1)) (by omega) (by omega),
                ih (n - vu (n - 2)) (by omega) (by omega) (by omega)]
  refine ⟨hpart1, ?_, ?_, hcontr, ?_, ?_, ?_⟩
  · intro Q U V p D hp hpD hQD hstep hprev hne heqU
    rcases hQD with ⟨hq1p, hq1lt, hq2p, hq2lt, hQrec⟩
    have hV1 := hprev (D - 1) (by omega) (by omega)
    have hV2 := hprev (D - 2) (by omega) (by omega)
    have hVa := hprev (D - Q (D - 1)) (by omega) (by omega)
    have hrecV := hstep.2 D hpD le_rfl (by rw [hV1, hV2]; omega)
    rw [hV1, hV2, hVa, heqU] at hrecV; exact hne (hrecV.trans hQrec.symm)
  · intro Q hpos T_seq p T hp hpT hQ hdeath hbase1 hstep1 m hm
    let S : ℕ → ℕ → ℕ := fun k => T_seq (k + 1)
    have hagree : ∀ k, 1 ≤ k → k ≤ T - 1 → T_seq m k = Q k := by
      intro k hk1 hkT
      have hRk : seqRightDepth Q hpos p k ≤ m - 1 := by
        have := seqRightDepth_mono Q hpos p k (T - 1) hkT; omega
      have heq := hpart1 Q hpos S p p (T - 1) hp le_rfl hQ hbase1
        (fun j => hstep1 (j + 1) (by omega)) (m - 1) k hk1 hkT hRk
      simpa [S, show m - 1 + 1 = m by omega] using heq
    refine ⟨hagree, ?_⟩
    rw [hagree (T - 1) (by omega) le_rfl, hagree (T - 2) (by omega) (by omega)]; exact hdeath
  · intro q1 q2 hq1 hq2 n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n = 1
      · subst h1; rw [hq1.1.1, hq2.1.1]
      · by_cases h2 : n = 2
        · subst h2; rw [hq1.1.2.1, hq2.1.2.1]
        · have hn3 : 3 ≤ n := by omega
          have hp1 := ih (n - 1) (by omega) (by omega)
          have hp2 := ih (n - 2) (by omega) (by omega)
          have ⟨_, _, _, _⟩ := hq1.1.2.2 n hn3
          rw [hq1.2 n hn3, hq2.2 n hn3, ← hp1, ← hp2,
              ih (n - q1 (n - 1)) (by omega) (by omega),
              ih (n - q1 (n - 2)) (by omega) (by omega)]
  · constructor
    · rintro ⟨q, hq⟩; exact ⟨fun _ => q, hq.1, fun _ => ⟨hq.1, hq.2⟩⟩
    · rintro ⟨orb, hleg0, horb⟩
      have hstab_step : ∀ m n, 1 ≤ n → n ≤ m + 2 → orb m n = orb (m + 1) n := by
        intro m
        induction m with
        | zero =>
          intro n hn1 hn2
          have : n = 1 ∨ n = 2 := by omega
          rcases this with rfl | rfl <;> [rw [hleg0.1, (horb 0).1.1]; rw [hleg0.2.1, (horb 0).1.2.1]]
        | succ m ih =>
          intro n hn1 hn2
          exact hcontr (orb m) (orb (m + 1)) (orb (m + 1)) (orb (m + 2)) (m + 2) (by omega)
            (fun k hk1 hk2 => ih k hk1 hk2) (Or.inl ⟨horb m, horb (m + 1)⟩) n hn1 (by omega)
      have hstab : ∀ m n, 1 ≤ n → n ≤ m + 2 → orb m n = orb n n := by
        intro m n hn hle
        by_cases hmn : n ≤ m
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
          induction d with
          | zero => simp
          | succ d ihd =>
            rw [show n + (d + 1) = n + d + 1 by omega, ← hstab_step (n + d) n hn (by omega), ihd (by omega) (by omega)]
        · have : n = m + 1 ∨ n = m + 2 := by omega
          rcases this with rfl | rfl
          · exact hstab_step m (m + 1) hn (by omega)
          · exact (hstab_step m (m + 2) hn (by omega)).trans (hstab_step (m + 1) (m + 2) hn (by omega))
      let q : ℕ → ℕ := fun n => orb n n
      have hq_eq : ∀ m k, 1 ≤ k → k ≤ m + 2 → q k = orb m k := fun m k hk hle => (hstab m k hk hle).symm
      refine ⟨q, ⟨by rw [hq_eq 0 1 (by omega) (by omega), hleg0.1],
                  by rw [hq_eq 0 2 (by omega) (by omega), hleg0.2.1], ?_⟩, ?_⟩
      · intro n hn
        rw [hq_eq (n + 1) (n - 1) (by omega) (by omega), hq_eq (n + 1) (n - 2) (by omega) (by omega)]
        exact (horb n).1.2.2 n hn
      · intro n hn
        have hleg_n1 := (horb n).1.2.2 n hn
        rw [hq_eq (n + 1) n (by omega) (by omega), (horb n).2 n hn,
            hq_eq (n + 1) (n - 1) (by omega) (by omega), hq_eq (n + 1) (n - 2) (by omega) (by omega),
            hq_eq n (n - orb (n + 1) (n - 1)) (by omega) (by omega),
            hq_eq n (n - orb (n + 1) (n - 2)) (by omega) (by omega)]
  · constructor
    · rintro ⟨q, hq⟩; exact ⟨fun _ => q, hq.1, fun _ => ⟨hq.1, hq.2⟩⟩
    · rintro ⟨orb, hleg0, horb⟩
      have hstab_step : ∀ m n, 1 ≤ n → n ≤ m + 2 → orb m n = orb (m + 1) n := by
        intro m
        induction m with
        | zero =>
          intro n hn1 hn2
          have : n = 1 ∨ n = 2 := by omega
          rcases this with rfl | rfl <;> [rw [hleg0.1, (horb 0).1.1]; rw [hleg0.2.1, (horb 0).1.2.1]]
        | succ m ih =>
          intro n hn1 hn2
          exact hcontr (orb m) (orb (m + 1)) (orb (m + 1)) (orb (m + 2)) (m + 2) (by omega)
            (fun k hk1 hk2 => ih k hk1 hk2) (Or.inr (Or.inl ⟨horb m, horb (m + 1)⟩)) n hn1 (by omega)
      have hstab : ∀ m n, 1 ≤ n → n ≤ m + 2 → orb m n = orb n n := by
        intro m n hn hle
        by_cases hmn : n ≤ m
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
          induction d with
          | zero => simp
          | succ d ihd =>
            rw [show n + (d + 1) = n + d + 1 by omega, ← hstab_step (n + d) n hn (by omega), ihd (by omega) (by omega)]
        · have : n = m + 1 ∨ n = m + 2 := by omega
          rcases this with rfl | rfl
          · exact hstab_step m (m + 1) hn (by omega)
          · exact (hstab_step m (m + 2) hn (by omega)).trans (hstab_step (m + 1) (m + 2) hn (by omega))
      let q : ℕ → ℕ := fun n => orb n n
      have hq_eq : ∀ m k, 1 ≤ k → k ≤ m + 2 → q k = orb m k := fun m k hk hle => (hstab m k hk hle).symm
      refine ⟨q, ⟨by rw [hq_eq 0 1 (by omega) (by omega), hleg0.1],
                  by rw [hq_eq 0 2 (by omega) (by omega), hleg0.2.1], ?_⟩, ?_⟩
      · intro n hn
        rw [hq_eq (n + 1) (n - 1) (by omega) (by omega), hq_eq (n + 1) (n - 2) (by omega) (by omega)]
        exact (horb n).1.2.2 n hn
      · intro n hn
        have hleg_n1 := (horb n).1.2.2 n hn
        rw [hq_eq (n + 1) n (by omega) (by omega), (horb n).2 n hn,
            hq_eq (n + 1) (n - 1) (by omega) (by omega), hq_eq (n + 1) (n - 2) (by omega) (by omega),
            hq_eq (n + 1) (n - orb (n + 1) (n - 1)) (by omega) (by omega),
            hq_eq n (n - orb (n + 1) (n - 2)) (by omega) (by omega)]

-- ============================================================================
-- BLOCK III — SATZ 8: MOD-3-TURM-DICHOTOMIE (T^m-NILPOTENZ VS. K^m-PASCAL)
-- ============================================================================

/-- Abgeschnittene Binomialsumme `∑_{j=0}^{min(m-1, g)} C(g, j)`. -/
def truncBinom (m g : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min m (g + 1)), Nat.choose g j

private lemma truncBinom_zero (g : ℕ) : truncBinom 0 g = 0 := by simp [truncBinom]

private lemma truncBinom_base (m : ℕ) (hm : 1 ≤ m) : truncBinom m 0 = 1 := by
  have : min m 1 = 1 := by omega
  simp [truncBinom, this]

private lemma truncBinom_step (m g : ℕ) (hm : 1 ≤ m) :
    truncBinom m (g + 1) = truncBinom m g + truncBinom (m - 1) g := by
  have hdrop : ∀ k n, truncBinom k n = ∑ j ∈ Finset.range k, Nat.choose n j := by
    intro k n; dsimp only [truncBinom]
    by_cases hk : k ≤ n + 1
    · rw [Nat.min_eq_left hk]
    · rw [Nat.min_eq_right (by omega)]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      simp only [Finset.mem_range] at hj hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hdrop m (g + 1), hdrop m g, hdrop (m - 1) g]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun j => (g + 1).choose j) (k + 1), ih,
        Finset.sum_range_succ (fun j => g.choose j) (k + 1),
        Finset.sum_range_succ (fun j => g.choose j) k,
        Nat.choose_succ_succ]; ring

private lemma truncBinom_saturate (m g : ℕ) (hmg : g + 1 ≤ m) : truncBinom m g = 2 ^ g := by
  dsimp only [truncBinom]; rw [Nat.min_eq_right hmg]; exact Nat.sum_range_choose g

/-- **Satz 8 (Mod-3-Turm-Dichotomie: `T^m`-Nilpotenz vs. `K_self-L^m`-Pascal-Dreieck):**
1. Scharfe Mod-3-Bruch-Charakterisierung für `K_self-L` & Sofort-Tod bei `n = 4` auf `M_3`;
2. **Exakte `T^m`-Nilpotenz:** Auf dem Mod-3-Eigenraum `E_0` erfüllt der Semi-Picard-Turm
   `e(m, g) = 2^g * d` für `g < m` und exakt **`e(m, g) = 0` für alle `g ≥ m`**;
3. **Exakter `K_self-L^m`-Pascal-Turm:** `e(m, g) = (truncBinom m g) * d` (`= d` für `m = 1`,
   `= 2^g * d` für `g < m`). -/
theorem satz8_turm_mod3_dichotomie_nilpotenz_vs_pascal :
    -- Teil 1: Mod-3-Bruch-Lemma & Sofort-Tod auf M_3
    (∀ (u v : ℕ → ℕ) (n : ℕ), 3 ≤ n → 1 ≤ v (n - 1) → v (n - 1) < n →
      (∀ k < n, 3 ∣ v k) → v n = v (n - v (n - 1)) + u (n - v (n - 2)) →
      (3 ∣ v n ↔ 3 ∣ u (n - v (n - 2))) ∧
      (¬ (3 ∣ u (n - v (n - 2))) → v n < n + 1 → (n + 1 - v n) % 3 ≠ (n + 1) % 3)) ∧
    (∀ (u v : ℕ → ℕ), (∀ k, 1 ≤ k → 1 ≤ u k ∧ 3 ∣ u k) →
      v 1 = 1 → v 2 = 1 → v 3 = v (3 - v 2) + u (3 - v 1) → 4 ≤ v 3) ∧
    -- Teil 2: Exakte T^m-Nilpotenz auf E_0 (g ≥ m ⇒ 0, g < m ⇒ 2^g * d)
    (∀ (d0 d1 d2 : ℝ) (e0 e1 e2 : ℕ → ℕ → ℝ),
      d0 + d1 + d2 = 0 →
      (∀ g, e0 0 g = 0 ∧ e1 0 g = 0 ∧ e2 0 g = 0) →
      (∀ m, 1 ≤ m → e0 m 0 = d0 ∧ e1 m 0 = d1 ∧ e2 m 0 = d2) →
      (∀ m g, 1 ≤ m →
        e0 m (g + 1) + (1 / 2 : ℝ) * (e2 m (g + 1) + e1 m (g + 1)) = e0 (m - 1) g ∧
        e1 m (g + 1) + (1 / 2 : ℝ) * (e0 m (g + 1) + e2 m (g + 1)) = e1 (m - 1) g ∧
        e2 m (g + 1) + (1 / 2 : ℝ) * (e1 m (g + 1) + e0 m (g + 1)) = e2 (m - 1) g) →
      (∀ m g, g < m →
        e0 m g = (2 : ℝ) ^ g * d0 ∧ e1 m g = (2 : ℝ) ^ g * d1 ∧ e2 m g = (2 : ℝ) ^ g * d2) ∧
      (∀ m g, m ≤ g → e0 m g = 0 ∧ e1 m g = 0 ∧ e2 m g = 0)) ∧
    -- Teil 3: Exakter K_self-L^m-Pascal-Turm auf E_0
    (∀ (d0 d1 d2 : ℝ) (e0 e1 e2 : ℕ → ℕ → ℝ),
      d0 + d1 + d2 = 0 →
      (∀ g, e0 0 g = 0 ∧ e1 0 g = 0 ∧ e2 0 g = 0) →
      (∀ m, 1 ≤ m → e0 m 0 = d0 ∧ e1 m 0 = d1 ∧ e2 m 0 = d2) →
      (∀ m g, 1 ≤ m →
        e0 m (g + 1) + (1 / 2 : ℝ) * (e2 m (g + 1) + e1 m (g + 1)) =
          (1 / 2 : ℝ) * e0 m g + (1 / 2 : ℝ) * e0 (m - 1) g ∧
        e1 m (g + 1) + (1 / 2 : ℝ) * (e0 m (g + 1) + e2 m (g + 1)) =
          (1 / 2 : ℝ) * e1 m g + (1 / 2 : ℝ) * e1 (m - 1) g ∧
        e2 m (g + 1) + (1 / 2 : ℝ) * (e1 m (g + 1) + e0 m (g + 1)) =
          (1 / 2 : ℝ) * e2 m g + (1 / 2 : ℝ) * e2 (m - 1) g) →
      (∀ m g,
        e0 m g = (truncBinom m g : ℝ) * d0 ∧
        e1 m g = (truncBinom m g : ℝ) * d1 ∧
        e2 m g = (truncBinom m g : ℝ) * d2) ∧
      (∀ g, truncBinom 1 g = 1) ∧
      (∀ m g, g + 1 ≤ m → truncBinom m g = 2 ^ g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v n hn hv1p hv1 hall hrec
    have hva : 3 ∣ v (n - v (n - 1)) := hall _ (by omega)
    constructor
    · rw [hrec]; exact Nat.dvd_add_right hva
    · intro hndvd hvn_lt
      have : ¬ (3 ∣ v n) := by rw [hrec, Nat.dvd_add_right hva]; exact hndvd
      omega
  · intro u v hu hv1 hv2 hv3
    have := hu 2 (by omega)
    rw [hv3, hv1, hv2, show 3 - 1 = 2 by omega, hv2]; omega
  · intro d0 d1 d2 e0 e1 e2 hdsum hzero hbase hshell
    have hboth : ∀ g m,
        (g < m → e0 m g = (2 : ℝ) ^ g * d0 ∧ e1 m g = (2 : ℝ) ^ g * d1 ∧ e2 m g = (2 : ℝ) ^ g * d2) ∧
        (m ≤ g → e0 m g = 0 ∧ e1 m g = 0 ∧ e2 m g = 0) := by
      intro g
      induction g with
      | zero =>
        intro m; constructor
        · intro hm; have hb := hbase m (by omega); simp [hb.1, hb.2.1, hb.2.2]
        · intro hm; have : m = 0 := by omega
          subst this; exact hzero 0
      | succ g ih =>
        intro m
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨by omega, fun _ => hzero (g + 1)⟩
        · have hm1 : 1 ≤ m := by omega
          have hs := hshell m g hm1
          have ih_prev := ih (m - 1)
          constructor
          · intro hlt
            have hp := ih_prev.1 (by omega)
            have hsum_e : e0 m (g + 1) + e1 m (g + 1) + e2 m (g + 1) = 0 := by
              have h1 := hs.1; have h2 := hs.2.1; have h3 := hs.2.2
              rw [hp.1] at h1; rw [hp.2.1] at h2; rw [hp.2.2] at h3
              have hds : (2 : ℝ) ^ g * d0 + (2 : ℝ) ^ g * d1 + (2 : ℝ) ^ g * d2 = 0 := by
                linear_combination (2 : ℝ) ^ g * hdsum
              linarith
            have hpow : (2 : ℝ) ^ (g + 1) = 2 * (2 : ℝ) ^ g := by rw [pow_succ]; ring
            rw [hpow]
            have h1 := hs.1; have h2 := hs.2.1; have h3 := hs.2.2
            rw [hp.1] at h1; rw [hp.2.1] at h2; rw [hp.2.2] at h3
            exact ⟨by linarith, by linarith, by linarith⟩
          · intro hle
            have hp := ih_prev.2 (by omega)
            have h1 := hs.1; have h2 := hs.2.1; have h3 := hs.2.2
            rw [hp.1] at h1; rw [hp.2.1] at h2; rw [hp.2.2] at h3
            exact ⟨by linarith, by linarith, by linarith⟩
    exact ⟨fun m g h => (hboth g m).1 h, fun m g h => (hboth g m).2 h⟩
  · intro d0 d1 d2 e0 e1 e2 hdsum hzero hbase hshell
    have hsol : ∀ g m,
        e0 m g = (truncBinom m g : ℝ) * d0 ∧
        e1 m g = (truncBinom m g : ℝ) * d1 ∧
        e2 m g = (truncBinom m g : ℝ) * d2 := by
      intro g
      induction g with
      | zero =>
        intro m
        by_cases hm0 : m = 0
        · subst hm0; simp [hzero 0, truncBinom_zero]
        · have hb := hbase m (by omega); simp [hb.1, hb.2.1, hb.2.2, truncBinom_base m (by omega)]
      | succ g ih =>
        intro m
        by_cases hm0 : m = 0
        · subst hm0; simp [hzero (g + 1), truncBinom_zero]
        · have hm1 : 1 ≤ m := by omega
          have hs := hshell m g hm1
          have ih_m := ih m; have ih_m1 := ih (m - 1)
          have hstep_tb : (truncBinom m (g + 1) : ℝ) =
              (truncBinom m g : ℝ) + (truncBinom (m - 1) g : ℝ) := by
            exact_mod_cast truncBinom_step m g hm1
          have h1 := hs.1; have h2 := hs.2.1; have h3 := hs.2.2
          rw [ih_m.1, ih_m1.1] at h1; rw [ih_m.2.1, ih_m1.2.1] at h2; rw [ih_m.2.2, ih_m1.2.2] at h3
          have hds1 : (truncBinom m g : ℝ) * d0 + (truncBinom m g : ℝ) * d1 + (truncBinom m g : ℝ) * d2 = 0 := by
            linear_combination (truncBinom m g : ℝ) * hdsum
          have hds2 : (truncBinom (m - 1) g : ℝ) * d0 + (truncBinom (m - 1) g : ℝ) * d1 + (truncBinom (m - 1) g : ℝ) * d2 = 0 := by
            linear_combination (truncBinom (m - 1) g : ℝ) * hdsum
          have hsum_e : e0 m (g + 1) + e1 m (g + 1) + e2 m (g + 1) = 0 := by linarith
          rw [hstep_tb]
          exact ⟨by linear_combination 2 * h1 - hsum_e,
                 by linear_combination 2 * h2 - hsum_e,
                 by linear_combination 2 * h3 - hsum_e⟩
    refine ⟨fun m g => hsol g m, ?_, fun m g hmg => truncBinom_saturate m g hmg⟩
    intro g; simp [truncBinom]

-- ============================================================================
-- BLOCK III — SATZ 9: GALOIS M_d-SPEKTRUM, M_2-ENTKOPPLUNG & A_10-MANNIGFALTIGKEITEN
-- ============================================================================

/-- Nicht-affine Mod-10-Mannigfaltigkeit `A_10^(1)` (`ρ(L_10) ≈ 0.764 < 1`). -/
def rA10_1 : Fin 10 → ℕ := ![0, 5, 1, 0, 5, 9, 5, 0, 9, 4]

/-- Nicht-affine Mod-10-Mannigfaltigkeit `A_10^(2)` (`ρ(L_10) ≈ 0.859 < 1`). -/
def rA10_2 : Fin 10 → ℕ := ![0, 5, 4, 0, 5, 9, 5, 0, 6, 4]

/-- **Satz 9 (Galois-Klassifikation: universelle `M_d`-Invarianz, exaktes Resonanzspektrum `32/7`,
    `M_16`-Einzel-`K`-Instabilität, `M_2`-Erhaltungsfamilie & nicht-affine `A_10`-Mannigfaltigkeiten):**
1. Für jedes `d ≥ 1` ist `M_d = {u | ∀ k, d ∣ u k}` exakt invariant unter der Hofstadter-Rekursion.
2. Exakte Dispersionsidentität `|1 + ½ e^{iθ} + ½ e^{2iθ}|² = (4 cos²θ + 3 cos θ + 1) / 2 ≥ 7/32`
   (scharf bei `cos θ = -3/8`, also `‖H‖_{H^∞}² = 32/7 > 4`); für jedes `d ≥ 3` existiert ein
   exponentiell instabiler Modus `k ∈ [1, d-1]` (`|λ(d, k)| > 1`); und für `(d = 16, k = 5)` gilt
   `4 cos²(5π/8) + 3 cos(5π/8) + 1 < 1/2` (also `|λ^{(1)}(16, 5)| > 1`: selbst einzelnes `K_self-L`
   ist auf `M_16` linear instabil!).
3. Exakte `M_2`-Paritätsentkopplung & kontinuierliche Fixpunktlinie `(c0, 1 - c0)` (nicht-`n/2`).
4. Exakte Mod-10-Invarianz der beiden nicht-affinen Kongruenz-Mannigfaltigkeiten `A_10^(1, 2)`. -/
theorem satz9_galois_md_spektrum_m2_entkopplung_und_a10_mannigfaltigkeiten :
    -- Teil 1: Universelle M_d-Invarianz
    (∀ (d n : ℕ) (Q : ℕ → ℕ), 3 ≤ n → 1 ≤ Q (n - 1) → Q (n - 1) < n →
      1 ≤ Q (n - 2) → Q (n - 2) < n →
      (∀ k < n, d ∣ Q k) →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      d ∣ Q n ∧ (n - Q (n - 1)) % d = n % d ∧ (n - Q (n - 2)) % d = n % d) ∧
    -- Teil 2: Exakte Dispersion, Peak 7/32 (32/7), M_16-Instabilität & All-d≥3-Instabilität
    (∀ θ : ℝ,
      (1 + Real.cos θ / 2 + Real.cos (2 * θ) / 2) ^ 2 +
      (Real.sin θ / 2 + Real.sin (2 * θ) / 2) ^ 2 =
        (4 * Real.cos θ ^ 2 + 3 * Real.cos θ + 1) / 2 ∧
      7 / 32 ≤ (4 * Real.cos θ ^ 2 + 3 * Real.cos θ + 1) / 2) ∧
    (4 * Real.cos (5 * Real.pi / 8) ^ 2 + 3 * Real.cos (5 * Real.pi / 8) + 1 < 1 / 2) ∧
    (∀ d : ℕ, 3 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ k < d ∧
      4 * Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ)) ^ 2 +
      3 * Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ)) + 1 < 2) ∧
    -- Teil 3: Exakte M_2-Fixpunktlinie (c0, 1 - c0)
    (∀ c0 c1 : ℝ, c0 + c1 = 1 →
      c0 * (2 - c1 - c0) = c0 ∧ c1 * (2 - c0 - c1) = c1) ∧
    -- Teil 4: Exakte Mod-10-Invarianz von A_10^(1) und A_10^(2)
    (∀ i : Fin 10,
      let im1 : Fin 10 := ⟨(i.1 + 9) % 10, Nat.mod_lt _ (by decide)⟩
      let im2 : Fin 10 := ⟨(i.1 + 8) % 10, Nat.mod_lt _ (by decide)⟩
      (rA10_1 ⟨(i.1 + 10 - rA10_1 im1) % 10, Nat.mod_lt _ (by decide)⟩ +
       rA10_1 ⟨(i.1 + 10 - rA10_1 im2) % 10, Nat.mod_lt _ (by decide)⟩) % 10 = rA10_1 i ∧
      (rA10_2 ⟨(i.1 + 10 - rA10_2 im1) % 10, Nat.mod_lt _ (by decide)⟩ +
       rA10_2 ⟨(i.1 + 10 - rA10_2 im2) % 10, Nat.mod_lt _ (by decide)⟩) % 10 = rA10_2 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d n Q hn h1p h1lt h2p h2lt hdvd hrec
    have hd1 : d ∣ Q (n - 1) := hdvd (n - 1) (by omega)
    have hd2 : d ∣ Q (n - 2) := hdvd (n - 2) (by omega)
    have hda : d ∣ Q (n - Q (n - 1)) := hdvd _ (by omega)
    have hdb : d ∣ Q (n - Q (n - 2)) := hdvd _ (by omega)
    rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩
    refine ⟨by rw [hrec]; exact dvd_add hda hdb, ?_, ?_⟩
    · have : n = (n - Q (n - 1)) + d * q1 := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mul_mod_self_left]
    · have : n = (n - Q (n - 2)) + d * q2 := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mul_mod_self_left]
  · intro θ
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ; linarith
    constructor
    · rw [hcos2, hsin2]
      have hexp : (Real.sin θ / 2 + 2 * Real.sin θ * Real.cos θ / 2) ^ 2 =
          Real.sin θ ^ 2 * (1 / 2 + Real.cos θ) ^ 2 := by ring
      rw [hexp, hpyth]; ring
    · have hsq : (4 * Real.cos θ ^ 2 + 3 * Real.cos θ + 1) / 2 - 7 / 32 =
          (4 * Real.cos θ + 3 / 2) ^ 2 / 8 := by ring
      nlinarith [sq_nonneg (4 * Real.cos θ + 3 / 2)]
  · -- Mode (d = 16, k = 5): 4 cos²(5π/8) + 3 cos(5π/8) + 1 < 1/2
    set x := Real.cos (5 * Real.pi / 8)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcos54 : Real.cos (5 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
      have hrew : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
      rw [hrew, Real.cos_add_pi, Real.cos_pi_div_four]; ring
    have hsq : 2 * x ^ 2 - 1 = -Real.sqrt 2 / 2 := by
      have h2 := Real.cos_two_mul (5 * Real.pi / 8)
      rw [show 2 * (5 * Real.pi / 8) = 5 * Real.pi / 4 by ring, hcos54] at h2
      linarith
    have hx_neg : x < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have h4x2 : 4 * x ^ 2 = 2 - Real.sqrt 2 := by linarith
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    -- Ziel: (2 - √2) + 3x + 1 < 1/2  ⟺  5 - 2√2 < -6x = 3√(2 - √2)
    have hlhs_pos : 0 < 5 - 2 * Real.sqrt 2 := by nlinarith
    have hsq_lt : (5 - 2 * Real.sqrt 2) ^ 2 < (-6 * x) ^ 2 := by
      have hrhs : (-6 * x) ^ 2 = 9 * (2 - Real.sqrt 2) := by
        calc (-6 * x) ^ 2 = 9 * (4 * x ^ 2) := by ring
          _ = 9 * (2 - Real.sqrt 2) := by rw [h4x2]
      rw [hrhs]
      -- (5 - 2√2)^2 = 33 - 20√2 < 18 - 9√2  ⟺  15 < 11√2  ⟺  225 < 242
      have h15 : 15 < 11 * Real.sqrt 2 := by nlinarith
      nlinarith
    have hlin : 5 - 2 * Real.sqrt 2 < -6 * x := by nlinarith
    linarith
  · -- Für jedes d ≥ 3 existiert k ∈ [1, d-1] mit 4 cos²(2πk/d) + 3 cos(2πk/d) + 1 < 2
    intro d hd
    have hpi : 0 < Real.pi := Real.pi_pos
    by_cases hd4 : d = 4
    · subst hd4
      refine ⟨1, le_rfl, by omega, ?_⟩
      rw [show 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
      norm_num
    · refine ⟨(d - 1) / 2, by omega, by omega, ?_⟩
      set k := (d - 1) / 2
      have h4k : d < 4 * k := by omega
      have h2k : 2 * k < d := by omega
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h4kR : (d : ℝ) < 4 * (k : ℝ) := by exact_mod_cast h4k
      have h2kR : 2 * (k : ℝ) < (d : ℝ) := by exact_mod_cast h2k
      set θ := 2 * Real.pi * (k : ℝ) / (d : ℝ)
      have hθ_lo : Real.pi / 2 < θ := by
        dsimp only [θ]; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdR]; nlinarith
      have hθ_hi : θ < Real.pi := by
        dsimp only [θ]; rw [div_lt_iff₀ hdR]; nlinarith
      have hcos_neg : Real.cos θ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hθ_lo (by linarith)
      have hcos_gt : -1 < Real.cos θ := by
        have hlt := Real.strictAntiOn_cos ⟨by linarith, le_of_lt hθ_hi⟩
          ⟨le_of_lt hpi, le_rfl⟩ hθ_hi
        rw [Real.cos_pi] at hlt; exact hlt
      nlinarith
  · intro c0 c1 hsum
    exact ⟨by linear_combination -c0 * hsum, by linear_combination -c1 * hsum⟩
  · intro i; fin_cases i <;> decide

-- ============================================================================
-- BLOCK IV — SATZ 10: KANONISCHER TODES-HALS & ALL-10-TIGHT MINIMALZEUGE
-- ============================================================================

/-- Minimaler All-10-Bounds-Tight-Todeszeuge (`n0 = 7`, `Q(8) = 3`, `Q(9) = 10`, Tod `T = 10`). -/
def minWitnessQ : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 5 | 7 => 3 | 8 => 3 | 9 => 10
  | _ => 0

/-- **Satz 10 (Kanonischer Todes-Hals & All-10-Bounds-Tight-Minimalzeuge `T = 10`):**
1. Auf jedem legalen Präfix (`Q 1 ≤ 1`, `Q 2 ≤ 1`, `1 ≤ Q k ≤ k - 1` für `3 ≤ k ≤ n - 1`)
   erzwingt ein erster Tod bei `T = n + 1` (`Q n ≥ n + 1`):
   - `2 ≤ (n + 1) - Q (n - 1)`, `6 ≤ a_n, b_n ≤ n - 3`, `5 ≤ Q a_n, Q b_n`, `3 ≤ Q(n-1), Q(n-2)`, `9 ≤ n`;
   - Krümmungs-Pinch `a_n + b_n ≥ n + 3` (`Q(n-1) + Q(n-2) ≤ n - 3`);
   - Precursor-Sprung `ΔQ(b_n) = Q b_{n-1} + (a_n - Q a_n) + (Q n - n) ≥ 3` (keine Folge mit `ΔQ ≤ 2` stirbt!).
2. `minWitnessQ` (`[1,1,1,2,2,5,3]`) erreicht alle 10 Schranken simultan mit exakter Gleichheit. -/
theorem satz10_kanonischer_todes_hals_und_minimalzeuge :
    (∀ (Q : ℕ → ℕ) (n : ℕ), 4 ≤ n → Q 1 ≤ 1 → Q 2 ≤ 1 →
      (∀ k, 1 ≤ k → k ≤ n - 1 → 1 ≤ Q k) →
      (∀ k, 3 ≤ k → k ≤ n - 1 → Q k ≤ k - 1) →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      n + 1 ≤ Q n →
      let a := n - Q (n - 1)
      let b := n - Q (n - 2)
      2 ≤ (n + 1) - Q (n - 1) ∧
      (6 ≤ a ∧ a ≤ n - 3 ∧ 6 ≤ b ∧ b ≤ n - 3 ∧
       5 ≤ Q a ∧ 5 ≤ Q b ∧ 3 ≤ Q (n - 1) ∧ 3 ≤ Q (n - 2) ∧ 9 ≤ n) ∧
      (n + 3 ≤ a + b ∧ Q (n - 1) + Q (n - 2) ≤ n - 3 ∧
       Q (n - 1) + 2 ≤ Q b ∧ Q (n - 2) + 2 ≤ Q a) ∧
      (Q (n - 1) = Q ((n - 1) - Q (n - 2)) + Q ((n - 1) - Q (n - 3)) →
        1 ≤ (n - 1) - Q (n - 3) → (n - 1) - Q (n - 3) ≤ n - 1 →
        ((Q b : ℤ) - (Q (b - 1) : ℤ) =
          (Q ((n - 1) - Q (n - 3)) : ℤ) + ((a : ℤ) - (Q a : ℤ)) + ((Q n : ℤ) - (n : ℤ))) ∧
        Q ((n - 1) - Q (n - 3)) + 2 ≤ Q b - Q (b - 1) ∧
        3 ≤ Q b - Q (b - 1))) ∧
    (minWitnessQ 1 ≤ 1 ∧ minWitnessQ 2 ≤ 1 ∧
      (∀ k, 1 ≤ k → k ≤ 8 → 1 ≤ minWitnessQ k) ∧
      (∀ k, 3 ≤ k → k ≤ 8 → minWitnessQ k ≤ k - 1) ∧
      minWitnessQ 8 = minWitnessQ (8 - minWitnessQ 7) + minWitnessQ (8 - minWitnessQ 6) ∧
      minWitnessQ 9 = minWitnessQ (9 - minWitnessQ 8) + minWitnessQ (9 - minWitnessQ 7) ∧
      minWitnessQ 9 = 10 ∧ (9 - minWitnessQ 8 = 6) ∧ (9 - minWitnessQ 7 = 6) ∧
      minWitnessQ 6 = 5 ∧ minWitnessQ 8 = 3 ∧ minWitnessQ 7 = 3 ∧
      (6 + 6 - 9 = 3) ∧ (minWitnessQ 6 - minWitnessQ 5 = 3)) := by
  constructor
  · intro Q n hn hQ1 hQ2 hpos hleg hrec_n hdead a b
    have hrec_ab : Q n = Q a + Q b := hrec_n
    have hQ_n1_pos := hpos (n - 1) (by omega) (by omega)
    have hQ_n1_le := hleg (n - 1) (by omega) (by omega)
    have hQ_n2_pos := hpos (n - 2) (by omega) (by omega)
    have hQ_n2_le : Q (n - 2) ≤ n - 2 := by
      by_cases h2 : n - 2 ≤ 2
      · have : n - 2 = 2 := by omega
        rw [this]; omega
      · have := hleg (n - 2) (by omega) (by omega); omega
    have hQ_le_self : ∀ k, 1 ≤ k → k ≤ n - 1 → Q k ≤ k := by
      intro k hk1 hkn
      by_cases hk3 : 3 ≤ k
      · have := hleg k hk3 hkn; omega
      · interval_cases k <;> omega
    have ha_ge3 : 3 ≤ a := by
      by_contra hlt
      have hQa1 : Q a ≤ 1 := by
        have : a = 1 ∨ a = 2 := by omega
        rcases this with h1 | h2 <;> [rw [h1]; rw [h2]] <;> assumption
      have := hQ_le_self b (by omega) (by omega); omega
    have hb_ge3 : 3 ≤ b := by
      by_contra hlt
      have hQb1 : Q b ≤ 1 := by
        have : b = 1 ∨ b = 2 := by omega
        rcases this with h1 | h2 <;> [rw [h1]; rw [h2]] <;> assumption
      have := hQ_le_self a (by omega) (by omega); omega
    have hQa_le := hleg a ha_ge3 (by omega)
    have hQb_le := hleg b hb_ge3 (by omega)
    have hQb_dom : Q (n - 1) + 2 ≤ Q b := by omega
    have hQa_dom : Q (n - 2) + 2 ≤ Q a := by omega
    have hb_le_n3 : b ≤ n - 3 := by
      by_contra hgt
      have : b = n - 1 ∨ b = n - 2 := by omega
      rcases this with h1 | h2
      · rw [h1] at hQb_dom; omega
      · have : Q (n - 2) = 2 := by omega
        have : Q b = 2 := by rw [h2]; exact this
        omega
    have ha_le_n3 : a ≤ n - 3 := by
      by_contra hgt
      have : a = n - 1 ∨ a = n - 2 := by omega
      rcases this with h1 | h2
      · have : Q (n - 1) = 1 := by omega
        have : Q a = 1 := by rw [h1]; exact this
        omega
      · rw [h2] at hQa_dom; omega
    refine ⟨by omega, ⟨by omega, ha_le_n3, by omega, hb_le_n3, by omega, by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, hQb_dom, hQa_dom⟩, ?_⟩
    intro hrec_n1 hbn1_ge1 hbn1_le
    rw [show (n - 1) - Q (n - 2) = b - 1 by omega] at hrec_n1
    have hQbn1_pos := hpos _ hbn1_ge1 hbn1_le
    have hid : (Q b : ℤ) - (Q (b - 1) : ℤ) =
        (Q ((n - 1) - Q (n - 3)) : ℤ) + ((a : ℤ) - (Q a : ℤ)) + ((Q n : ℤ) - (n : ℤ)) := by
      have ha_int : (a : ℤ) = (n : ℤ) - (Q (n - 1) : ℤ) := by omega
      have hrec_n_int : (Q n : ℤ) = (Q a : ℤ) + (Q b : ℤ) := by exact_mod_cast hrec_ab
      have hrec_n1_int : (Q (n - 1) : ℤ) = (Q (b - 1) : ℤ) + (Q ((n - 1) - Q (n - 3)) : ℤ) := by
        exact_mod_cast hrec_n1
      linarith
    exact ⟨hid, by omega, by omega⟩
  · refine ⟨by decide, by decide, ?_, ?_, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · intro k hk1 hk8; interval_cases k <;> decide
    · intro k hk3 hk8; interval_cases k <;> decide

-- ============================================================================
-- BLOCK IV — SATZ 11: CUTSET-PERELMAN-RADIUS, BINOMIALE L/R-TIEFE & 184M-CHIRURGIE
-- ============================================================================

/-- Diskrete Skalarkrümmung `κ(u) := u - Q(u-1) - Q(u-2) = a_u + b_u - u`. -/
def dagKappa (Q : ℕ → ℕ) (u : ℕ) : ℤ := (u : ℤ) - (Q (u - 1) : ℤ) - (Q (u - 2) : ℤ)

/-- Diskreter Slack `δ(u) := u - Q(u)`. -/
def dagSlack (Q : ℕ → ℕ) (u : ℕ) : ℤ := (u : ℤ) - (Q u : ℤ)

/-- Induktiver Rückwärts-Kegel-Schnitt (Stoppzeit-Baum im Hofstadter-DAG). -/
inductive DagCut (Q : ℕ → ℕ) : ℕ → Type
  | leaf (m : ℕ) : DagCut Q m
  | split (u : ℕ) (hu : 3 ≤ u) (ha : Q (u - 1) < u) (hb : Q (u - 2) < u)
      (left : DagCut Q (u - Q (u - 1)))
      (right : DagCut Q (u - Q (u - 2))) : DagCut Q u

def cutFrontSum {Q : ℕ → ℕ} {u : ℕ} (f : ℕ → ℤ) : DagCut Q u → ℤ
  | .leaf m => f m
  | .split _ _ _ _ l r => cutFrontSum f l + cutFrontSum f r

def cutIntSum {Q : ℕ → ℕ} {u : ℕ} (g : ℕ → ℤ) : DagCut Q u → ℤ
  | .leaf _ => 0
  | .split u _ _ _ l r => g u + cutIntSum g l + cutIntSum g r

def cutFrontSumR {Q : ℕ → ℕ} {u : ℕ} (f : ℕ → ℝ) : DagCut Q u → ℝ
  | .leaf m => f m
  | .split _ _ _ _ l r => cutFrontSumR f l + cutFrontSumR f r

def cutIntSumR {Q : ℕ → ℕ} {u : ℕ} (g : ℕ → ℝ) : DagCut Q u → ℝ
  | .leaf _ => 0
  | .split u _ _ _ l r => g u + cutIntSumR g l + cutIntSumR g r

def CutValidQ {Q : ℕ → ℕ} : {u : ℕ} → DagCut Q u → Prop
  | _, .leaf _ => True
  | _, .split u _ _ _ l r => Q u = Q (u - Q (u - 1)) + Q (u - Q (u - 2)) ∧ CutValidQ l ∧ CutValidQ r

def CutLeafProp {Q : ℕ → ℕ} (P : ℕ → Prop) : {u : ℕ} → DagCut Q u → Prop
  | _, .leaf m => P m
  | _, .split _ _ _ _ l r => CutLeafProp P l ∧ CutLeafProp P r

/-- Maximale Links-Tiefe im 2-Eltern-DAG. -/
def leftDepth (a b : ℕ → ℕ) (hleg : ∀ n, 3 ≤ n → a n < n ∧ b n < n) : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0
  | n + 3 =>
    have _ha : a (n + 3) < n + 3 := (hleg (n + 3) (by omega)).1
    have _hb : b (n + 3) < n + 3 := (hleg (n + 3) (by omega)).2
    max (1 + leftDepth a b hleg (a (n + 3))) (leftDepth a b hleg (b (n + 3)))
termination_by n => n

/-- Maximale Rechts-Tiefe im 2-Eltern-DAG. -/
def rightDepth (a b : ℕ → ℕ) (hleg : ∀ n, 3 ≤ n → a n < n ∧ b n < n) : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0
  | n + 3 =>
    have _ha : a (n + 3) < n + 3 := (hleg (n + 3) (by omega)).1
    have _hb : b (n + 3) < n + 3 := (hleg (n + 3) (by omega)).2
    max (rightDepth a b hleg (a (n + 3))) (1 + rightDepth a b hleg (b (n + 3)))
termination_by n => n

private lemma choose_add_mono_left {l1 l2 r : ℕ} (h : l1 ≤ l2) :
    Nat.choose (l1 + r) l1 ≤ Nat.choose (l2 + r) l2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ih ?_
    rw [show l1 + (k + 1) = (l1 + k) + 1 by omega,
        show (l1 + k) + 1 + r = (l1 + k + r) + 1 by omega, Nat.choose_succ_succ]; omega

private lemma choose_add_mono_right {l r1 r2 : ℕ} (h : r1 ≤ r2) :
    Nat.choose (l + r1) l ≤ Nat.choose (l + r2) l := by
  have h1 : Nat.choose (l + r1) l = Nat.choose (l + r1) r1 := by
    rw [← Nat.choose_symm (by omega : r1 ≤ l + r1), show l + r1 - r1 = l by omega]
  have h2 : Nat.choose (l + r2) l = Nat.choose (l + r2) r2 := by
    rw [← Nat.choose_symm (by omega : r2 ≤ l + r2), show l + r2 - r2 = l by omega]
  rw [h1, h2, Nat.add_comm l r1, Nat.add_comm l r2]; exact choose_add_mono_left h

/-- Minimales monotones superharmonisches Potential `V^up` (Phase-1-No-Go bei `n* = 184.074.837`). -/
def Vup (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1
  | n + 3 =>
    let a := (n + 3) - Q (n + 2)
    let b := (n + 3) - Q (n + 1)
    if _ha : a < n + 3 then
      if _hb : b < n + 3 then max (Vup Q (n + 2)) (Vup Q a + Vup Q b)
      else Vup Q (n + 2)
    else Vup Q (n + 2)

private lemma Vup_step (Q : ℕ → ℕ) (n : ℕ) (hn : 3 ≤ n)
    (ha : n - Q (n - 1) < n) (hb : n - Q (n - 2) < n) :
    Vup Q n = max (Vup Q (n - 1)) (Vup Q (n - Q (n - 1)) + Vup Q (n - Q (n - 2))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 1 = k + 2 by omega] at ha
  rw [show k + 3 - 2 = k + 1 by omega] at hb
  have hq1 : 0 < Q (k + 2) := by omega
  have hq2 : 0 < Q (k + 1) := by omega
  simp only [Vup, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
  simp [hq1, hq2]

private lemma Vup_mono (Q : ℕ → ℕ) : ∀ a b, a ≤ b → Vup Q a ≤ Vup Q b := by
  intro a b hab
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : Vup Q (a + t) ≤ Vup Q (a + t + 1) := by
      cases h : a + t with
      | zero => simp [Vup]
      | succ m =>
        cases m with
        | zero => simp [Vup]
        | succ k =>
          rw [show k + 1 + 1 + 1 = k + 3 by omega]
          conv_rhs => unfold Vup; dsimp only
          split_ifs
          · exact le_max_left _ _
          · exact le_refl _
          · exact le_refl _
    exact le_trans ih (by simpa [Nat.add_assoc] using hstep)

/-- **Satz 11 (Cutset-Perelman-Radius, scharfe `1/√2`-Barriere, Binomiale `L/R`-Tiefe &
    184M-Ketten-Schnitt-Dualität / Perelman-Min-Geodäten-Chirurgie `W_geo^↑`):**
1. Stoppzeit-Green-Identität, Perelman-Rückwärts-Radius `(1 + 1/n)/ρmax ≤ R_F` & scharfe
   `1/√2`-Überlebensbarriere (`2 M^2 ≤ 1`);
2. Exakte binomiale Links- und Rechts-Tiefenschranke `Q n ≤ C(L n + R n, L n)`;
3. Kausale Ketten-vs.-Schnitt-Dualität für `Vup` (`Vup (M g) ≤ 2^g Vup (M 0)` vs.
   `2^k Vup (m 0) ≤ Vup (m k)`);
4. Geodäten-Chirurgie-Exzess-Nichtverdopplung `W_geo^↑` (strikt monoton, majorisiert `Q`,
   Exzess `H n = max (W (n-1) - Q n) (min (H a_n) (H b_n))`) & 1D-Geodäte `V_K` für `Q^(1)`. -/
theorem satz11_cutset_perelman_radius_binomiale_tiefe_und_184m_chirurgie :
    -- Teil 1: Stoppzeit-Green, Perelman-Radius & 1/√2-Barriere
    (∀ (Q : ℕ → ℕ) (n : ℕ) (t : DagCut Q n), CutValidQ t →
      cutFrontSum (fun m => (Q m : ℤ)) t = (Q n : ℤ) ∧
      cutFrontSum (fun m => (m : ℤ)) t - (n : ℤ) = cutIntSum (dagKappa Q) t ∧
      cutFrontSum (dagSlack Q) t - dagSlack Q n = cutIntSum (dagKappa Q) t) ∧
    (∀ (Q : ℕ → ℕ) (n : ℕ) (t : DagCut Q n) (ρmax : ℝ),
      1 ≤ n → 0 < ρmax → CutValidQ t →
      CutLeafProp (fun m => (Q m : ℝ) ≤ ρmax * (m : ℝ)) t →
      (n : ℝ) + 1 ≤ (Q n : ℝ) →
      (1 + 1 / (n : ℝ)) / ρmax ≤ cutFrontSumR (fun m => (m : ℝ)) t / (n : ℝ) ∧
      (1 + 1 / (n : ℝ)) / ρmax - 1 ≤ cutIntSumR (fun u => (dagKappa Q u : ℝ)) t / (n : ℝ)) ∧
    (∀ (Q : ℕ → ℕ) (n : ℕ) (M : ℝ), Q (n - 1) < n → Q (n - 2) < n →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) → 0 ≤ M → 2 * M ^ 2 ≤ 1 →
      (Q (n - Q (n - 1)) : ℝ) ≤ M * ((n - Q (n - 1) : ℕ) : ℝ) →
      (Q (n - Q (n - 2)) : ℝ) ≤ M * ((n - Q (n - 2) : ℕ) : ℝ) →
      2 * (1 - M) * (n : ℝ) ≤ (Q (n - 1) : ℝ) + (Q (n - 2) : ℝ) → (Q n : ℝ) ≤ (n : ℝ)) ∧
    -- Teil 2: Binomiale L/R-Tiefenschranke
    (∀ (a b Q : ℕ → ℕ) (hleg : ∀ n, 3 ≤ n → a n < n ∧ b n < n),
      Q 0 = 0 → Q 1 ≤ 1 → Q 2 ≤ 1 → (∀ n, 3 ≤ n → Q n = Q (a n) + Q (b n)) →
      ∀ n, Q n ≤ Nat.choose (leftDepth a b hleg n + rightDepth a b hleg n) (leftDepth a b hleg n)) ∧
    -- Teil 3: Vup Ketten-vs.-Schnitt-Dualität
    (∀ (Q : ℕ → ℕ),
      (∀ n, 3 ≤ n → 1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n) →
      (∀ (M : ℕ → ℕ) (g : ℕ), 2 ≤ M 0 → (∀ j, j < g → M j ≤ M (j + 1)) →
        (∀ j n, j < g → M j < n → n ≤ M (j + 1) → n - Q (n - 1) ≤ M j ∧ n - Q (n - 2) ≤ M j) →
        Vup Q (M g) ≤ 2 ^ g * Vup Q (M 0)) ∧
      (∀ (m : ℕ → ℕ) (k : ℕ),
        (∀ j, j < k → 3 ≤ m (j + 1) ∧ m j ≤ m (j + 1) - Q (m (j + 1) - 1) ∧
          m j ≤ m (j + 1) - Q (m (j + 1) - 2)) →
        2 ^ k * Vup Q (m 0) ≤ Vup Q (m k))) ∧
    -- Teil 4: Perelman-Min-Geodäten-Chirurgie W_geo^↑ (Exzess-Nichtverdopplung) & 1D-Geodäte V_K
    (∀ (Q W : ℕ → ℕ),
      (∀ n, 3 ≤ n → 1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      Q 1 ≤ W 1 → Q 2 ≤ W 2 →
      (∀ n, 3 ≤ n → W n = max (W (n - 1)) (min (W (n - Q (n - 1)) + Q (n - Q (n - 2)))
                                               (Q (n - Q (n - 1)) + W (n - Q (n - 2))))) →
      (∀ n, 1 ≤ n → Q n ≤ W n) ∧ (∀ n, 3 ≤ n → W (n - 1) ≤ W n) ∧
      (∀ n, 3 ≤ n → ((W n : ℤ) - (Q n : ℤ)) =
        max ((W (n - 1) : ℤ) - (Q n : ℤ))
            (min ((W (n - Q (n - 1)) : ℤ) - (Q (n - Q (n - 1)) : ℤ))
                 ((W (n - Q (n - 2)) : ℤ) - (Q (n - Q (n - 2)) : ℤ))))) ∧
    (∀ (C Q1 VK : ℕ → ℕ),
      (∀ n, 3 ≤ n → 1 ≤ Q1 (n - 1) ∧ Q1 (n - 1) < n ∧ 1 ≤ Q1 (n - 2) ∧ Q1 (n - 2) < n ∧
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      Q1 1 ≤ VK 1 → Q1 2 ≤ VK 2 →
      (∀ n, 3 ≤ n → VK n = max (VK (n - 1)) (VK (n - Q1 (n - 1)) + C (n - Q1 (n - 2)))) →
      (∀ n, 1 ≤ n → Q1 n ≤ VK n) ∧
      (∀ n, 3 ≤ n → ((VK n : ℤ) - (Q1 n : ℤ)) =
        ((VK (n - Q1 (n - 1)) : ℤ) - (Q1 (n - Q1 (n - 1)) : ℤ)) +
        ((VK n : ℤ) - ((VK (n - Q1 (n - 1)) : ℤ) + (C (n - Q1 (n - 2)) : ℤ))))) := by
  have hgreen : ∀ (Q : ℕ → ℕ) (n : ℕ) (t : DagCut Q n), CutValidQ t →
      cutFrontSum (fun m => (Q m : ℤ)) t = (Q n : ℤ) ∧
      cutFrontSum (fun m => (m : ℤ)) t - (n : ℤ) = cutIntSum (dagKappa Q) t ∧
      cutFrontSum (dagSlack Q) t - dagSlack Q n = cutIntSum (dagKappa Q) t := by
    intro Q n t ht
    induction t with
    | leaf m => simp [cutFrontSum, cutIntSum]
    | split u hu ha hb l r ihl ihr =>
      rcases ht with ⟨hrec, hvl, hvr⟩
      obtain ⟨hlQ, hlM, hlD⟩ := ihl hvl; obtain ⟨hrQ, hrM, hrD⟩ := ihr hvr
      have hrecZ : (Q u : ℤ) = (Q (u - Q (u - 1)) : ℤ) + (Q (u - Q (u - 2)) : ℤ) := by exact_mod_cast hrec
      have haZ : ((u - Q (u - 1) : ℕ) : ℤ) = (u : ℤ) - (Q (u - 1) : ℤ) := by omega
      have hbZ : ((u - Q (u - 2) : ℕ) : ℤ) = (u : ℤ) - (Q (u - 2) : ℤ) := by omega
      refine ⟨by simp only [cutFrontSum, hlQ, hrQ, hrecZ],
              by simp only [cutFrontSum, cutIntSum, dagKappa]; linarith,
              by simp only [cutFrontSum, cutIntSum, dagSlack, dagKappa] at hlD hrD ⊢; linarith⟩
  have hcastF : ∀ (Q : ℕ → ℕ) (f : ℕ → ℤ) (n : ℕ) (t : DagCut Q n),
      (cutFrontSum f t : ℝ) = cutFrontSumR (fun m => (f m : ℝ)) t := by
    intro Q f n t; induction t with
    | leaf m => simp [cutFrontSum, cutFrontSumR]
    | split _ _ _ _ l r ihl ihr => simp [cutFrontSum, cutFrontSumR, ihl, ihr]
  have hcastI : ∀ (Q : ℕ → ℕ) (g : ℕ → ℤ) (n : ℕ) (t : DagCut Q n),
      (cutIntSum g t : ℝ) = cutIntSumR (fun u => (g u : ℝ)) t := by
    intro Q g n t; induction t with
    | leaf m => simp [cutIntSum, cutIntSumR]
    | split _ _ _ _ l r ihl ihr => simp [cutIntSum, cutIntSumR, ihl, ihr]
  have hmonoF : ∀ (Q : ℕ → ℕ) (f1 f2 : ℕ → ℝ) (n : ℕ) (t : DagCut Q n),
      CutLeafProp (fun m => f1 m ≤ f2 m) t → cutFrontSumR f1 t ≤ cutFrontSumR f2 t := by
    intro Q f1 f2 n t hP; induction t with
    | leaf m => exact hP
    | split _ _ _ _ l r ihl ihr => rcases hP with ⟨hl, hr⟩; simp only [cutFrontSumR]; linarith [ihl hl, ihr hr]
  have hscaleF : ∀ (Q : ℕ → ℕ) (c : ℝ) (f : ℕ → ℝ) (n : ℕ) (t : DagCut Q n),
      cutFrontSumR (fun m => c * f m) t = c * cutFrontSumR f t := by
    intro Q c f n t; induction t with
    | leaf m => simp [cutFrontSumR]
    | split _ _ _ _ l r ihl ihr => simp [cutFrontSumR, ihl, ihr]; ring
  refine ⟨hgreen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q n t ρmax hn hρ hv hleaf hdead
    obtain ⟨hQ, hM, _⟩ := hgreen Q n t hv
    have hQr : cutFrontSumR (fun m => (Q m : ℝ)) t = (Q n : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hQ; simpa [hcastF] using this
    have hMr : cutFrontSumR (fun m => (m : ℝ)) t - (n : ℝ) =
        cutIntSumR (fun u => (dagKappa Q u : ℝ)) t := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hM; simpa [hcastF, hcastI] using this
    have hle : (Q n : ℝ) ≤ ρmax * cutFrontSumR (fun m => (m : ℝ)) t := by
      rw [← hQr, ← hscaleF]; exact hmonoF Q _ _ n t hleaf
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hstep1 : ((n : ℝ) + 1) / ρmax ≤ cutFrontSumR (fun m => (m : ℝ)) t := by
      rw [div_le_iff₀ hρ]; linarith
    have hR : (1 + 1 / (n : ℝ)) / ρmax ≤ cutFrontSumR (fun m => (m : ℝ)) t / (n : ℝ) := by
      rw [show (1 + 1 / (n : ℝ)) / ρmax = (((n : ℝ) + 1) / ρmax) / (n : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right hstep1 (le_of_lt hnR)
    have hK : cutIntSumR (fun u => (dagKappa Q u : ℝ)) t / (n : ℝ) =
        cutFrontSumR (fun m => (m : ℝ)) t / (n : ℝ) - 1 := by rw [← hMr]; field_simp
    exact ⟨hR, by linarith⟩
  · intro Q n M ha hb hrec hM0 hM2 hQa hQb hsum
    have hrecR : (Q n : ℝ) = (Q (n - Q (n - 1)) : ℝ) + (Q (n - Q (n - 2)) : ℝ) := by exact_mod_cast hrec
    have haR : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) := Nat.cast_sub (by omega)
    have hbR : ((n - Q (n - 2) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 2) : ℝ) := Nat.cast_sub (by omega)
    rw [haR] at hQa; rw [hbR] at hQb
    have h3 : M * (2 * (n : ℝ) - ((Q (n - 1) : ℝ) + (Q (n - 2) : ℝ))) ≤ (2 * M ^ 2) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left (show 2 * (n : ℝ) - ((Q (n - 1) : ℝ) + (Q (n - 2) : ℝ)) ≤ 2 * M * (n : ℝ) by linarith) hM0
      linarith
    have h5 : (2 * M ^ 2) * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg n)
    linarith
  · intro a b Q hleg hQ0 hQ1 hQ2 hrec n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [hQ0]
      | 1 => simpa [leftDepth, rightDepth] using hQ1
      | 2 => simpa [leftDepth, rightDepth] using hQ2
      | m + 3 =>
        have ha_lt := (hleg (m + 3) (by omega)).1; have hb_lt := (hleg (m + 3) (by omega)).2
        have ihA := ih (a (m + 3)) ha_lt; have ihB := ih (b (m + 3)) hb_lt
        let L := leftDepth a b hleg (m + 3); let R := rightDepth a b hleg (m + 3)
        have hL_ge : 1 + leftDepth a b hleg (a (m + 3)) ≤ L := by dsimp [L]; rw [leftDepth]; exact le_max_left _ _
        have hR_a : rightDepth a b hleg (a (m + 3)) ≤ R := by dsimp [R]; rw [rightDepth]; exact le_max_left _ _
        have hL_b : leftDepth a b hleg (b (m + 3)) ≤ L := by dsimp [L]; rw [leftDepth]; exact le_max_right _ _
        have hR_ge : 1 + rightDepth a b hleg (b (m + 3)) ≤ R := by dsimp [R]; rw [rightDepth]; exact le_max_right _ _
        have hboundA := le_trans ihA (le_trans (choose_add_mono_left (by omega : leftDepth a b hleg (a (m + 3)) ≤ L - 1)) (choose_add_mono_right hR_a))
        have hboundB := le_trans ihB (le_trans (choose_add_mono_left hL_b) (choose_add_mono_right (by omega : rightDepth a b hleg (b (m + 3)) ≤ R - 1)))
        have hcomb : Nat.choose ((L - 1) + R) (L - 1) + Nat.choose (L + (R - 1)) L = Nat.choose (L + R) L := by
          obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ L)
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ R)
          rw [hl, hr, show l + 1 - 1 + (r + 1) = l + r + 1 by omega,
              show l + 1 + (r + 1 - 1) = l + r + 1 by omega,
              show l + 1 + (r + 1) = (l + r + 1) + 1 by omega,
              show l + 1 - 1 = l by omega]
          exact (Nat.choose_succ_succ (l + r + 1) l).symm
        rw [hrec (m + 3) (by omega)]; dsimp only [L, R] at hboundA hboundB hcomb; omega
  · intro Q hleg
    constructor
    · intro M g hM0 hmono hcut
      induction g with
      | zero => simp
      | succ g ih =>
        have hih := ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
                       (fun j n hj => hcut j n (Nat.lt_succ_of_lt hj))
        have hMge2 : 2 ≤ M g := by
          have haux : ∀ t, t ≤ g → 2 ≤ M t := by
            intro t
            induction t with
            | zero => intro _; exact hM0
            | succ t iht => intro ht; exact le_trans (iht (by omega)) (hmono t (by omega))
          exact haux g le_rfl
        have hstep : ∀ n, n ≤ M (g + 1) → Vup Q n ≤ 2 * Vup Q (M g) := by
          intro n hn
          induction n using Nat.strong_induction_on with
          | h n ihn =>
            by_cases hle : n ≤ M g
            · have := Vup_mono Q n (M g) hle; omega
            · have ⟨_, _, _, _⟩ := hleg n (by omega)
              have hrec := Vup_step Q n (by omega) (by omega) (by omega)
              have ⟨ha, hb⟩ := hcut g n (Nat.lt_succ_self g) (by omega) hn
              have := Vup_mono Q (n - Q (n - 1)) (M g) ha
              have := Vup_mono Q (n - Q (n - 2)) (M g) hb
              have := ihn (n - 1) (by omega) (by omega)
              rw [hrec]; exact max_le (by omega) (by omega)
        calc Vup Q (M (g + 1)) ≤ 2 * Vup Q (M g) := hstep (M (g + 1)) le_rfl
          _ ≤ 2 * (2 ^ g * Vup Q (M 0)) := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (g + 1) * Vup Q (M 0) := by ring
    · intro m k hchain
      induction k with
      | zero => simp
      | succ k ih =>
        have hih := ih (fun j hj => hchain j (Nat.lt_succ_of_lt hj))
        have ⟨h3, ha, hb⟩ := hchain k (Nat.lt_succ_self k)
        have ⟨_, _, _, _⟩ := hleg (m (k + 1)) h3
        have hrec := Vup_step Q (m (k + 1)) h3 (by omega) (by omega)
        have := Vup_mono Q (m k) (m (k + 1) - Q (m (k + 1) - 1)) ha
        have := Vup_mono Q (m k) (m (k + 1) - Q (m (k + 1) - 2)) hb
        have hge : 2 * Vup Q (m k) ≤ Vup Q (m (k + 1)) := by
          rw [hrec]; exact le_trans (by omega) (le_max_right _ _)
        calc 2 ^ (k + 1) * Vup Q (m 0) = 2 * (2 ^ k * Vup Q (m 0)) := by ring
          _ ≤ 2 * Vup Q (m k) := Nat.mul_le_mul_left 2 hih
          _ ≤ Vup Q (m (k + 1)) := hge
  · intro Q W hQ h1 h2 hW
    have hmaj : ∀ n, 1 ≤ n → Q n ≤ W n := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn3 : 3 ≤ n
        · obtain ⟨_, _, _, _, hrec⟩ := hQ n hn3
          have := ih (n - Q (n - 1)) (by omega) (by omega)
          have := ih (n - Q (n - 2)) (by omega) (by omega)
          rw [hW n hn3]; exact le_trans (le_min (by omega) (by omega)) (le_max_right _ _)
        · interval_cases n <;> assumption
    refine ⟨hmaj, fun n hn => by rw [hW n hn]; exact le_max_left _ _, ?_⟩
    intro n hn
    obtain ⟨_, _, _, _, hrec⟩ := hQ n hn
    have hrecZ : (Q n : ℤ) = (Q (n - Q (n - 1)) : ℤ) + (Q (n - Q (n - 2)) : ℤ) := by exact_mod_cast hrec
    have hWnZ : (W n : ℤ) =
        max (W (n - 1) : ℤ) (min ((W (n - Q (n - 1)) : ℤ) + (Q (n - Q (n - 2)) : ℤ))
                                 ((Q (n - Q (n - 1)) : ℤ) + (W (n - Q (n - 2)) : ℤ))) := by
      exact_mod_cast hW n hn
    rw [hWnZ]; omega
  · intro C Q1 VK hQ1 h1 h2 hVK
    have hmaj : ∀ n, 1 ≤ n → Q1 n ≤ VK n := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn3 : 3 ≤ n
        · obtain ⟨_, _, _, _, hrec⟩ := hQ1 n hn3
          have := ih (n - Q1 (n - 1)) (by omega) (by omega)
          rw [hVK n hn3, hrec]; exact le_trans (by omega) (le_max_right _ _)
        · interval_cases n <;> assumption
    refine ⟨hmaj, fun n hn => ?_⟩
    obtain ⟨_, _, _, _, hrec⟩ := hQ1 n hn
    have hrecZ : (Q1 n : ℤ) = (Q1 (n - Q1 (n - 1)) : ℤ) + (C (n - Q1 (n - 2)) : ℤ) := by exact_mod_cast hrec
    linarith

-- ============================================================================
-- BLOCK IV — SATZ 12: HILBERT-LYAPUNOV-ISOMETRIE & RATIONALES 12-ECK (ε = 3/25)
-- ============================================================================

/-- Exakte rationale 12-Eck-Invariante `P12` bei `ε = 3/25` (`|y| ≤ 19/40 < 1/2`). -/
def InP12 (x y : ℝ) : Prop :=
  |x| ≤ 19 / 40 ∧ |y| ≤ 19 / 40 ∧ |x + y| ≤ 14 / 25 ∧
  |x - y| ≤ 21 / 25 ∧ |x + 2 * y| ≤ 43 / 50 ∧ |2 * x + y| ≤ 103 / 100

private lemma bilin_box_bound (w1 w2 A B C M : ℝ)
    (hw1 : -(3 / 25 : ℝ) ≤ w1 ∧ w1 ≤ 3 / 25)
    (hw2 : -(3 / 25 : ℝ) ≤ w2 ∧ w2 ≤ 3 / 25)
    (h00 : |A * (-(3 / 25)) + B * (-(3 / 25)) + C| ≤ M)
    (h01 : |A * (-(3 / 25)) + B * (3 / 25) + C| ≤ M)
    (h10 : |A * (3 / 25) + B * (-(3 / 25)) + C| ≤ M)
    (h11 : |A * (3 / 25) + B * (3 / 25) + C| ≤ M) :
    |A * w1 + B * w2 + C| ≤ M := by
  rw [abs_le] at h00 h01 h10 h11 ⊢
  set t1 := (w1 + 3 / 25) / (6 / 25)
  set t2 := (w2 + 3 / 25) / (6 / 25)
  have ht1 : 0 ≤ t1 ∧ t1 ≤ 1 := ⟨by dsimp [t1]; linarith, by dsimp [t1]; linarith⟩
  have ht2 : 0 ≤ t2 ∧ t2 ≤ 1 := ⟨by dsimp [t2]; linarith, by dsimp [t2]; linarith⟩
  have hrep : A * w1 + B * w2 + C =
      (1 - t1) * (1 - t2) * (A * (-(3 / 25)) + B * (-(3 / 25)) + C) +
      (1 - t1) * t2 * (A * (-(3 / 25)) + B * (3 / 25) + C) +
      t1 * (1 - t2) * (A * (3 / 25) + B * (-(3 / 25)) + C) +
      t1 * t2 * (A * (3 / 25) + B * (3 / 25) + C) := by
    dsimp [t1, t2]; ring
  rw [hrep]
  have hp00 : 0 ≤ (1 - t1) * (1 - t2) := mul_nonneg (by linarith) (by linarith)
  have hp01 : 0 ≤ (1 - t1) * t2 := mul_nonneg (by linarith) ht2.1
  have hp10 : 0 ≤ t1 * (1 - t2) := mul_nonneg ht1.1 (by linarith)
  have hp11 : 0 ≤ t1 * t2 := mul_nonneg ht1.1 ht2.1
  have hsum : (1 - t1) * (1 - t2) + (1 - t1) * t2 + t1 * (1 - t2) + t1 * t2 = 1 := by ring
  constructor <;> nlinarith

private lemma InP12_step_yp (x y w1 w2 r : ℝ)
    (hP : InP12 x y) (hw1 : |w1| ≤ 3 / 25) (hw2 : |w2| ≤ 3 / 25) (hr : |r| ≤ 9 / 5000) :
    |-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r| ≤ 19 / 40 := by
  rcases hP with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h1 h2 h3 h4 h5 h6 hw1 hw2 hr
  rcases h1 with ⟨h1l, h1u⟩; rcases h2 with ⟨h2l, h2u⟩; rcases h3 with ⟨h3l, h3u⟩
  rcases h4 with ⟨h4l, h4u⟩; rcases h5 with ⟨h5l, h5u⟩; rcases h6 with ⟨h6l, h6u⟩
  rcases hr with ⟨hrl, hru⟩
  rw [show -(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r =
      (1 / 2 - y) * w1 + (1 / 2 - x) * w2 + (-(1 / 2) * y - (1 / 2) * x + r) by ring]
  refine bilin_box_bound w1 w2 _ _ _ _ hw1 hw2 ?_ ?_ ?_ ?_ <;>
    exact abs_le.mpr ⟨by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru],
                      by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru]⟩

private lemma InP12_step_add (x y w1 w2 r : ℝ)
    (hP : InP12 x y) (hw1 : |w1| ≤ 3 / 25) (hw2 : |w2| ≤ 3 / 25) (hr : |r| ≤ 9 / 5000) :
    |y + (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r)| ≤ 14 / 25 := by
  rcases hP with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h1 h2 h3 h4 h5 h6 hw1 hw2 hr
  rcases h1 with ⟨h1l, h1u⟩; rcases h2 with ⟨h2l, h2u⟩; rcases h3 with ⟨h3l, h3u⟩
  rcases h4 with ⟨h4l, h4u⟩; rcases h5 with ⟨h5l, h5u⟩; rcases h6 with ⟨h6l, h6u⟩
  rcases hr with ⟨hrl, hru⟩
  rw [show y + (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r) =
      (1 / 2 - y) * w1 + (1 / 2 - x) * w2 + ((1 / 2) * y - (1 / 2) * x + r) by ring]
  refine bilin_box_bound w1 w2 _ _ _ _ hw1 hw2 ?_ ?_ ?_ ?_ <;>
    exact abs_le.mpr ⟨by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru],
                      by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru]⟩

private lemma InP12_step_sub (x y w1 w2 r : ℝ)
    (hP : InP12 x y) (hw1 : |w1| ≤ 3 / 25) (hw2 : |w2| ≤ 3 / 25) (hr : |r| ≤ 9 / 5000) :
    |y - (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r)| ≤ 21 / 25 := by
  rcases hP with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h1 h2 h3 h4 h5 h6 hw1 hw2 hr
  rcases h1 with ⟨h1l, h1u⟩; rcases h2 with ⟨h2l, h2u⟩; rcases h3 with ⟨h3l, h3u⟩
  rcases h4 with ⟨h4l, h4u⟩; rcases h5 with ⟨h5l, h5u⟩; rcases h6 with ⟨h6l, h6u⟩
  rcases hr with ⟨hrl, hru⟩
  rw [show y - (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r) =
      (y - 1 / 2) * w1 + (x - 1 / 2) * w2 + ((3 / 2) * y + (1 / 2) * x - r) by ring]
  refine bilin_box_bound w1 w2 _ _ _ _ hw1 hw2 ?_ ?_ ?_ ?_ <;>
    exact abs_le.mpr ⟨by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru],
                      by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru]⟩

private lemma InP12_step_12 (x y w1 w2 r : ℝ)
    (hP : InP12 x y) (hw1 : |w1| ≤ 3 / 25) (hw2 : |w2| ≤ 3 / 25) (hr : |r| ≤ 9 / 5000) :
    |y + 2 * (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r)| ≤ 43 / 50 := by
  rcases hP with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h1 h2 h3 h4 h5 h6 hw1 hw2 hr
  rcases h1 with ⟨h1l, h1u⟩; rcases h2 with ⟨h2l, h2u⟩; rcases h3 with ⟨h3l, h3u⟩
  rcases h4 with ⟨h4l, h4u⟩; rcases h5 with ⟨h5l, h5u⟩; rcases h6 with ⟨h6l, h6u⟩
  rcases hr with ⟨hrl, hru⟩
  rw [show y + 2 * (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r) =
      (1 - 2 * y) * w1 + (1 - 2 * x) * w2 + (-x + 2 * r) by ring]
  refine bilin_box_bound w1 w2 _ _ _ _ hw1 hw2 ?_ ?_ ?_ ?_ <;>
    exact abs_le.mpr ⟨by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru],
                      by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru]⟩

private lemma InP12_step_21 (x y w1 w2 r : ℝ)
    (hP : InP12 x y) (hw1 : |w1| ≤ 3 / 25) (hw2 : |w2| ≤ 3 / 25) (hr : |r| ≤ 9 / 5000) :
    |2 * y + (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r)| ≤ 103 / 100 := by
  rcases hP with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h1 h2 h3 h4 h5 h6 hw1 hw2 hr
  rcases h1 with ⟨h1l, h1u⟩; rcases h2 with ⟨h2l, h2u⟩; rcases h3 with ⟨h3l, h3u⟩
  rcases h4 with ⟨h4l, h4u⟩; rcases h5 with ⟨h5l, h5u⟩; rcases h6 with ⟨h6l, h6u⟩
  rcases hr with ⟨hrl, hru⟩
  rw [show 2 * y + (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r) =
      (1 / 2 - y) * w1 + (1 / 2 - x) * w2 + ((3 / 2) * y - (1 / 2) * x + r) by ring]
  refine bilin_box_bound w1 w2 _ _ _ _ hw1 hw2 ?_ ?_ ?_ ?_ <;>
    exact abs_le.mpr ⟨by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru],
                      by ring_nf; linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u, h6l, h6u, hrl, hru]⟩

private lemma InP12_step (x y w1 w2 r : ℝ)
    (hP : InP12 x y) (hw1 : |w1| ≤ 3 / 25) (hw2 : |w2| ≤ 3 / 25) (hr : |r| ≤ 9 / 5000) :
    InP12 y (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r) :=
  ⟨hP.2.1, InP12_step_yp x y w1 w2 r hP hw1 hw2 hr,
   InP12_step_add x y w1 w2 r hP hw1 hw2 hr, InP12_step_sub x y w1 w2 r hP hw1 hw2 hr,
   InP12_step_12 x y w1 w2 r hP hw1 hw2 hr, InP12_step_21 x y w1 w2 r hP hw1 hw2 hr⟩

/-- **Satz 12 (Exakte Hilbert-Lyapunov-Isometrie `Φ` & Rationales 12-Eck-Gen-1-Zertifikat bei `ε = 3/25`):**
1. Für `Φ(x, y) := x² + x y + 2 y²` gilt exakt `Φ(y, -½ y - ½ x) = ½ Φ(x, y)`,
   `7 x² ≤ 8 Φ(x, y)` und `3 (x² + y²) ≤ 4 Φ(x, y)`.
2. Das rationale 12-Eck `P12` enthält `[-3/25, 3/25]²`, liegt strikt in `|y| ≤ 19/40 < 1/2`,
   und ist **exakt vorwärts-invariant** unter allen `w1, w2 ∈ [-3/25, 3/25]` und jedem
   endlichen Restterm `|r| ≤ 9/5000`.
3. **Endliches Generation-1-Überlebenstheorem (`L ≥ 1008`, `SparseMixed`-Regime):**
   Kein legaler Seed auf `[1..L]` (`L ≥ 1008`) mit `|Q(k)/k - 1/2| ≤ 3/25` kann in Generation 1
   (solange `a_n, b_n ∈ [1..L]`) sterben — es gilt durchweg `|Q(n)/n - 1/2| ≤ 19/40 < 1/2`! -/
theorem satz12_hilbert_lyapunov_isometrie_und_rationales_12eck_gen1_zertifikat :
    (∀ x y : ℝ,
      let Φ : ℝ → ℝ → ℝ := fun u v => u ^ 2 + u * v + 2 * v ^ 2
      Φ y (-(1 / 2 : ℝ) * y - (1 / 2 : ℝ) * x) = (1 / 2 : ℝ) * Φ x y ∧
      7 * x ^ 2 ≤ 8 * Φ x y ∧
      3 * (x ^ 2 + y ^ 2) ≤ 4 * Φ x y) ∧
    (∀ x y : ℝ, |x| ≤ 3 / 25 → |y| ≤ 3 / 25 → InP12 x y) ∧
    (∀ x y w1 w2 r : ℝ, InP12 x y → |w1| ≤ 3 / 25 → |w2| ≤ 3 / 25 → |r| ≤ 9 / 5000 →
      InP12 y (-(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r)) ∧
    (∀ (Q : ℕ → ℕ) (L N : ℕ), 1008 ≤ L → L ≤ N →
      (∀ k, 1 ≤ k → k ≤ L → |(Q k : ℝ) / (k : ℝ) - 1 / 2| ≤ 3 / 25) →
      (∀ n, L < n → n ≤ N →
        Q (n - 1) < n ∧ Q (n - 2) < n ∧
        1 ≤ n - Q (n - 1) ∧ n - Q (n - 1) ≤ L ∧
        1 ≤ n - Q (n - 2) ∧ n - Q (n - 2) ≤ L ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      ∀ n, L ≤ n → n ≤ N →
        InP12 ((Q (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2)
              ((Q n : ℝ) / (n : ℝ) - 1 / 2) ∧
        |(Q n : ℝ) / (n : ℝ) - 1 / 2| ≤ 19 / 40) := by
  have hbox : ∀ x y : ℝ, |x| ≤ 3 / 25 → |y| ≤ 3 / 25 → InP12 x y := by
    intro x y hx hy
    rw [abs_le] at hx hy
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨?_, hbox, InP12_step, ?_⟩
  · intro x y Φ
    refine ⟨by dsimp [Φ]; ring,
            by dsimp [Φ]; nlinarith [sq_nonneg (x + 4 * y)],
            by dsimp [Φ]; nlinarith [sq_nonneg (x + 2 * y), sq_nonneg y]⟩
  · intro Q L N hL hLN hseed hrec n hnL hnN
    have hinv : ∀ m, L ≤ m → m ≤ N →
        InP12 ((Q (m - 1) : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / 2)
              ((Q m : ℝ) / (m : ℝ) - 1 / 2) := by
      intro m hmL hmN
      induction m, hmL using Nat.le_induction with
      | base => exact hbox _ _ (hseed (L - 1) (by omega) (by omega)) (hseed L (by omega) le_rfl)
      | succ m hmL ih =>
        have hprev := ih (by omega)
        set k := m + 1
        rcases hrec k (by omega) hmN with ⟨hq1lt, hq2lt, ha1, haL, hb1, hbL, hQrec⟩
        have hsub1 : k - 1 = m := by omega
        have hsub2 : k - 2 = m - 1 := by omega
        set x := (Q (m - 1) : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / 2
        set y := (Q m : ℝ) / (m : ℝ) - 1 / 2
        set a := k - Q m
        set b := k - Q (m - 1)
        set w1 := (Q a : ℝ) / (a : ℝ) - 1 / 2
        set w2 := (Q b : ℝ) / (b : ℝ) - 1 / 2
        have hw1 : |w1| ≤ 3 / 25 := by
          dsimp [w1, a]; rw [← hsub1]; exact hseed (k - Q (k - 1)) ha1 haL
        have hw2 : |w2| ≤ 3 / 25 := by
          dsimp [w2, b]; rw [← hsub2]; exact hseed (k - Q (k - 2)) hb1 hbL
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hapos : (0 : ℝ) < (a : ℝ) := by
          have : 1 ≤ a := by dsimp [a]; rw [← hsub1]; exact ha1
          exact_mod_cast (by omega : 0 < a)
        have hbpos : (0 : ℝ) < (b : ℝ) := by
          have : 1 ≤ b := by dsimp [b]; rw [← hsub2]; exact hb1
          exact_mod_cast (by omega : 0 < b)
        have hQa_eq : (Q a : ℝ) = (1 / 2 + w1) * (a : ℝ) := by
          dsimp [w1]; field_simp [ne_of_gt hapos]; ring
        have hQb_eq : (Q b : ℝ) = (1 / 2 + w2) * (b : ℝ) := by
          dsimp [w2]; field_simp [ne_of_gt hbpos]; ring
        have hQm_eq : (Q m : ℝ) = (1 / 2 + y) * (m : ℝ) := by
          dsimp [y]; field_simp [ne_of_gt hmpos]; ring
        have hQm1_eq : (Q (m - 1) : ℝ) = (1 / 2 + x) * ((m - 1 : ℕ) : ℝ) := by
          dsimp [x]; field_simp [ne_of_gt hm1pos]; ring
        have ha_eq : (a : ℝ) = (k : ℝ) - (Q m : ℝ) := by
          have : Q m ≤ k := by rw [← hsub1]; omega
          exact Nat.cast_sub this
        have hb_eq : (b : ℝ) = (k : ℝ) - (Q (m - 1) : ℝ) := by
          have : Q (m - 1) ≤ k := by rw [← hsub2]; omega
          exact Nat.cast_sub this
        have hm_eq : (m : ℝ) = (k : ℝ) - 1 := by
          have h1 : m + 1 = k := rfl
          have h2 : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h1
          linarith
        have hm1_eq : ((m - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          have h1 : (m - 1) + 2 = k := by omega
          have h2 : ((m - 1 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast h1
          linarith
        set r := ((1 / 2 + w1) * (1 / 2 + y) + 2 * (1 / 2 + w2) * (1 / 2 + x)) / (k : ℝ)
        have hQk_eq : (Q k : ℝ) / (k : ℝ) - 1 / 2 =
            -(1 / 2 + w1) * y - (1 / 2 + w2) * x + (w1 + w2) / 2 + r := by
          have hrecR : (Q k : ℝ) = (Q a : ℝ) + (Q b : ℝ) := by
            dsimp [a, b]; rw [← hsub2, ← hsub1]; exact_mod_cast hQrec
          dsimp [r]
          rw [hrecR, hQa_eq, hQb_eq, ha_eq, hb_eq, hQm_eq, hQm1_eq, hm_eq, hm1_eq]
          field_simp [ne_of_gt hkpos]; ring
        have hr_bnd : |r| ≤ 9 / 5000 := by
          have hx_b := abs_le.mp hprev.1
          have hy_b := abs_le.mp hprev.2.1
          have hw1_b := abs_le.mp hw1
          have hw2_b := abs_le.mp hw2
          have h1n : 0 ≤ 1 / 2 + w1 := by linarith only [hw1_b.1]
          have h2n : 0 ≤ 1 / 2 + y := by linarith only [hy_b.1]
          have h3n : 0 ≤ 1 / 2 + w2 := by linarith only [hw2_b.1]
          have h4n : 0 ≤ 1 / 2 + x := by linarith only [hx_b.1]
          have hnum_nonneg : 0 ≤ (1 / 2 + w1) * (1 / 2 + y) + 2 * (1 / 2 + w2) * (1 / 2 + x) := by
            nlinarith only [h1n, h2n, h3n, h4n]
          have h1u : 1 / 2 + w1 ≤ 31 / 50 := by linarith only [hw1_b.2]
          have h2u : 1 / 2 + y ≤ 39 / 40 := by linarith only [hy_b.2]
          have h3u : 1 / 2 + w2 ≤ 31 / 50 := by linarith only [hw2_b.2]
          have h4u : 1 / 2 + x ≤ 39 / 40 := by linarith only [hx_b.2]
          have hnum_ub : (1 / 2 + w1) * (1 / 2 + y) + 2 * (1 / 2 + w2) * (1 / 2 + x) ≤ 3627 / 2000 := by
            nlinarith only [h1u, h2u, h3u, h4u, h2n, h4n]
          have hk1008 : (1008 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1008 ≤ k)
          rw [abs_le]; constructor
          · have h0 : 0 ≤ r := div_nonneg hnum_nonneg (le_of_lt hkpos)
            linarith only [h0]
          · dsimp [r]; rw [div_le_iff₀ hkpos]; nlinarith only [hnum_ub, hk1008]
        rw [hsub1, hQk_eq]
        exact InP12_step x y w1 w2 r hprev hw1 hw2 hr_bnd
    exact ⟨hinv n hnL hnN, (hinv n hnL hnN).2.1⟩

-- ============================================================================
-- BLOCK V — SATZ 13: DUAL-ALTER-MULTIPLIZITÄT, VOLUMEN-RIGIDITÄT & LIMINF/LIMSUP
-- ============================================================================

private lemma satz13_liminf_lt_half (Q : ℕ → ℕ) (N0 N1 : ℕ) (γ β : ℝ)
    (hrec : ∀ n, N0 ≤ n → Q (n - 1) < n ∧ Q (n - 2) < n ∧
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hbd : ∀ k, N1 ≤ k → γ * (k : ℝ) ≤ (Q k : ℝ) ∧ (Q k : ℝ) ≤ β * (k : ℝ))
    (hγ : 0 < γ) (hβ : β < 1 / 2) : False := by
  set q : ℝ := 3 / 2 - β
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hβ0 : 0 ≤ β := by
    have := hbd (max N1 1) (le_max_left _ _)
    have hpos : (0 : ℝ) < ((max N1 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max N1 1)
    nlinarith
  have hiter : ∀ r : ℕ, ∃ M : ℕ, ∀ k, M ≤ k → q ^ r * γ * (k : ℝ) ≤ (Q k : ℝ) := by
    intro r
    induction r with
    | zero => exact ⟨N1, fun k hk => by simpa using (hbd k hk).1⟩
    | succ r ih =>
      rcases ih with ⟨M, hM⟩
      set c := q ^ r * γ
      have hc_pos : 0 < c := mul_pos (pow_pos (by linarith) r) hγ
      have h1mβ : 0 < 1 - β := by linarith
      obtain ⟨K, hK⟩ := exists_nat_gt ((max (M : ℝ) (N1 : ℝ) + 2) / (1 - β) + 4 / (1 - 2 * β))
      refine ⟨max (max N0 (max M (N1 + 3))) K, fun n hn => ?_⟩
      have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
      have hnN1 : N1 + 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hn)
      have hnK : K ≤ n := le_trans (le_max_right _ _) hn
      rcases hrec n hnN0 with ⟨hq1, hq2, hqn⟩
      have h1 := (hbd (n - 1) (by omega)).2
      have h2 := (hbd (n - 2) (by omega)).2
      have hnR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
      have hn_gt1 : ((max (M : ℝ) (N1 : ℝ) + 2) / (1 - β)) < (n : ℝ) := by
        have : 0 < 4 / (1 - 2 * β) := div_pos (by norm_num) (by linarith)
        linarith
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 ≤ n by omega)
      have hnm2 : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 2 ≤ n by omega)
      have haR : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) := Nat.cast_sub (by omega)
      have hbR : ((n - Q (n - 2) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 2) : ℝ) := Nat.cast_sub (by omega)
      have hlow : (M : ℝ) ≤ (1 - β) * (n : ℝ) := by
        have hlt := (div_lt_iff₀ h1mβ).mp hn_gt1
        have hle : (M : ℝ) ≤ max (M : ℝ) (N1 : ℝ) := le_max_left _ _
        linarith
      have haM : M ≤ n - Q (n - 1) := by
        have : (M : ℝ) ≤ ((n - Q (n - 1) : ℕ) : ℝ) := by rw [haR]; nlinarith only [h1, hnm1, hlow, hβ0]
        exact_mod_cast this
      have hbM : M ≤ n - Q (n - 2) := by
        have : (M : ℝ) ≤ ((n - Q (n - 2) : ℕ) : ℝ) := by rw [hbR]; nlinarith only [h2, hnm2, hlow, hβ0]
        exact_mod_cast this
      have ha_lb := hM _ haM; have hb_lb := hM _ hbM
      have hqnR : (Q n : ℝ) = (Q (n - Q (n - 1)) : ℝ) + (Q (n - Q (n - 2)) : ℝ) := by exact_mod_cast hqn
      have hqpow : q ^ (r + 1) * γ = q * c := by dsimp [c]; rw [pow_succ]; ring
      rw [hqpow]
      have h21β : q * (n : ℝ) ≤ 2 * (1 - β) * (n : ℝ) := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp [q]; nlinarith only [hβ, hnn]
      rw [haR] at ha_lb; rw [hbR] at hb_lb
      have hsum_ab : 2 * (1 - β) * (n : ℝ) ≤ ((n : ℝ) - (Q (n - 1) : ℝ)) + ((n : ℝ) - (Q (n - 2) : ℝ)) := by
        nlinarith only [h1, h2, hnm1, hnm2, hβ0]
      nlinarith only [hqnR, ha_lb, hb_lb, hsum_ab, h21β, hc_pos]
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < γ / (β + 1) by positivity)
    (show q⁻¹ < 1 by rw [inv_lt_one₀ (by linarith)]; exact hq1)
  obtain ⟨M, hM⟩ := hiter r
  set n := max (max M N1) 1
  have hlb := hM n (le_trans (le_max_left _ _) (le_max_left _ _))
  have hub := (hbd n (le_trans (le_max_right _ _) (le_max_left _ _))).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hqinv : (q⁻¹) ^ r = (q ^ r)⁻¹ := inv_pow q r
  rw [hqinv, inv_lt_iff_one_lt_mul₀ (pow_pos (by linarith) r)] at hr
  have hβ_lt : β < q ^ r * γ := by
    have h1 : (β + 1) * 1 < (β + 1) * (γ / (β + 1) * q ^ r) :=
      mul_lt_mul_of_pos_left hr (by linarith)
    have h2 : (β + 1) * (γ / (β + 1) * q ^ r) = q ^ r * γ := by
      have hne : β + 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith
  nlinarith only [hlb, hub, hβ_lt, hn_pos]

private lemma satz13_limsup_gt_half (Q : ℕ → ℕ) (N0 N1 : ℕ) (γ β : ℝ)
    (hrec : ∀ n, N0 ≤ n → Q (n - 1) < n ∧ Q (n - 2) < n ∧
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hbd : ∀ k, N1 ≤ k → γ * (k : ℝ) ≤ (Q k : ℝ) ∧ (Q k : ℝ) ≤ β * (k : ℝ))
    (hγ : 1 / 2 < γ) (hβ : β < 1) : False := by
  set s : ℝ := 3 / 2 - γ
  have hγ_le_β : γ ≤ β := by
    have := hbd (max N1 1) (le_max_left _ _)
    have hpos : (0 : ℝ) < ((max N1 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max N1 1)
    nlinarith
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hβ0 : 0 ≤ β := by linarith
  have hiter : ∀ r : ℕ, ∃ M : ℕ, ∀ k, M ≤ k → (Q k : ℝ) ≤ s ^ r * β * (k : ℝ) := by
    intro r
    induction r with
    | zero => exact ⟨N1, fun k hk => by simpa using (hbd k hk).2⟩
    | succ r ih =>
      rcases ih with ⟨M, hM⟩
      set c := s ^ r * β
      have hc_pos : 0 < c := mul_pos (pow_pos hs0 r) (by linarith)
      have h1mβ : 0 < 1 - β := by linarith
      obtain ⟨K, hK⟩ := exists_nat_gt ((max (M : ℝ) (N1 : ℝ) + 2) / (1 - β) + 6 / (2 * γ - 1))
      refine ⟨max (max N0 (max M (N1 + 3))) K, fun n hn => ?_⟩
      have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
      have hnN1 : N1 + 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hn)
      have hnK : K ≤ n := le_trans (le_max_right _ _) hn
      rcases hrec n hnN0 with ⟨hq1, hq2, hqn⟩
      have h1lo := (hbd (n - 1) (by omega)).1; have h1hi := (hbd (n - 1) (by omega)).2
      have h2lo := (hbd (n - 2) (by omega)).1; have h2hi := (hbd (n - 2) (by omega)).2
      have hnR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
      have hn_gt1 : ((max (M : ℝ) (N1 : ℝ) + 2) / (1 - β)) < (n : ℝ) := by
        have : 0 < 6 / (2 * γ - 1) := div_pos (by norm_num) (by linarith)
        linarith
      have hn_gt2 : 6 / (2 * γ - 1) < (n : ℝ) := by
        have : 0 ≤ (max (M : ℝ) (N1 : ℝ) + 2) / (1 - β) := div_nonneg (by positivity) (by linarith)
        linarith
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hnm2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      have haR : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) := Nat.cast_sub (by omega)
      have hbR : ((n - Q (n - 2) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 2) : ℝ) := Nat.cast_sub (by omega)
      have hlow : (M : ℝ) ≤ (1 - β) * (n : ℝ) := by
        have hlt := (div_lt_iff₀ h1mβ).mp hn_gt1
        have hle : (M : ℝ) ≤ max (M : ℝ) (N1 : ℝ) := le_max_left _ _
        linarith
      have haM : M ≤ n - Q (n - 1) := by
        have : (M : ℝ) ≤ ((n - Q (n - 1) : ℕ) : ℝ) := by rw [haR]; rw [hnm1] at h1hi; nlinarith only [h1hi, hlow, hβ0]
        exact_mod_cast this
      have hbM : M ≤ n - Q (n - 2) := by
        have : (M : ℝ) ≤ ((n - Q (n - 2) : ℕ) : ℝ) := by rw [hbR]; rw [hnm2] at h2hi; nlinarith only [h2hi, hlow, hβ0]
        exact_mod_cast this
      have ha_ub := hM _ haM; have hb_ub := hM _ hbM
      have hqnR : (Q n : ℝ) = (Q (n - Q (n - 1)) : ℝ) + (Q (n - Q (n - 2)) : ℝ) := by exact_mod_cast hqn
      have hspow : s ^ (r + 1) * β = s * c := by dsimp [c]; rw [pow_succ]; ring
      rw [hspow]
      have hsum_ab : ((n - Q (n - 1) : ℕ) : ℝ) + ((n - Q (n - 2) : ℕ) : ℝ) ≤ 2 * (1 - γ) * (n : ℝ) + 3 * γ := by
        rw [haR, hbR]; rw [hnm1] at h1lo; rw [hnm2] at h2lo; linarith
      have hgap : 2 * (1 - γ) * (n : ℝ) + 3 * γ ≤ s * (n : ℝ) := by
        have h6 : 6 < (2 * γ - 1) * (n : ℝ) := by
          have h' := (div_lt_iff₀ (show 0 < 2 * γ - 1 by linarith)).mp hn_gt2
          linarith
        dsimp [s]; nlinarith only [h6, hγ, hγ_le_β, hβ]
      nlinarith only [hqnR, ha_ub, hb_ub, hsum_ab, hgap, hc_pos]
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < γ / β from div_pos (by linarith) (by linarith)) hs1
  obtain ⟨M, hM⟩ := hiter r
  set n := max (max M N1) 1
  have hub := hM n (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlb := (hbd n (le_trans (le_max_right _ _) (le_max_left _ _))).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_lt : s ^ r * β < γ := (lt_div_iff₀ (by linarith : 0 < β)).mp hr
  nlinarith only [hlb, hub, hs_lt, hn_pos]

/-- Vielfachheit `multQ Q N v = #{k ∈ [1..N] | Q k = v}`. -/
def multQ (Q : ℕ → ℕ) (N v : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun k => Q k = v)).card

/-- **Satz 13 (Dual-Alter-Rückkopplung, Multiplizitäts-Obstruktionen, Volumen-Rigidität &
    Zweiseitiges `liminf`/`limsup`-Theorem):**
1. Exakte Dual-Alter-Rückkopplung & verschärfte Energie `(3 - 2α) ∑ A ≥ ∑ k - O(N)` unter `Q k ≤ (1-α)k`
   (eliminiert für jedes `β = 1 - α < 1` die globale Modul-95-Barriere `μ = 3/2`!);
2. 2-Schritt-Refraktär-Ungleichungen unter `Q k ≥ α k`;
3. **Unbedingte Nicht-Injektivität** (`multQ Q N v ≤ 1` für alle `v` unmöglich für große `N`,
   ohne `Q(n) → ∞`!), **gleichmäßige Multiplizitäts-Untergrenze** (`∀ v, F_N v ≤ μ v ⇒ 2μ(1-α) ≥ 3-2α`,
   also `μ ≥ 1 + 1/(2β)`), **Volumen-Rigidität** (`f1 + 2 f0 = 2M - N`, `N² ≤ 4 ∑ Q`, No-Coalescence
   & 3-Constant-`a`-No-Go);
4. **Repariertes zweiseitiges `liminf`/`limsup`-Theorem (`0 sorry`!):** Unter `γ k ≤ Q k ≤ β k`
   für `k ≥ N1` sind sowohl `0 < γ ∧ β < 1/2` als auch `1/2 < γ ∧ β < 1` unmöglich! -/
theorem satz13_dual_alter_multiplizitaets_obstruktion_und_zweiseitiges_liminf_limsup :
    -- Teil 1: Dual-Alter-Rückkopplung & verschärfte Energie (3 - 2α)
    (∀ (Q : ℕ → ℕ) (n : ℕ), 3 ≤ n → Q (n - 1) < n → Q (n - 2) < n →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      let A : ℕ → ℤ := fun k => (k : ℤ) - (Q k : ℤ)
      A n + A (n - 1) + A (n - 2) = (n : ℤ) - 3 + A (n - Q (n - 1)) + A (n - Q (n - 2))) ∧
    (∀ (Q : ℕ → ℕ) (N0 : ℕ) (α : ℝ), 3 ≤ N0 → 0 ≤ α → α < 1 →
      (∀ k : ℕ, 1 ≤ k → Q k ≤ k) →
      (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (k : ℝ) - (Q k : ℝ)) →
      (∀ n, N0 ≤ n → 1 ≤ n - Q (n - 1) ∧ 1 ≤ n - Q (n - 2) ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      ∀ N, N0 ≤ N →
        (∑ k ∈ Finset.Icc 1 N, (k : ℝ)) ≤
          (3 - 2 * α) * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) - (Q k : ℝ))) +
          ((∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℝ)) + 3 * (N : ℝ))) ∧
    -- Teil 2: 2-Schritt-Refraktär-Ungleichungen
    (∀ (Q : ℕ → ℕ) (n : ℕ) (α : ℝ), 3 ≤ n → 0 ≤ α →
      (∀ k, 1 ≤ k → Q k ≤ k) →
      α * ((n - 1 : ℕ) : ℝ) ≤ (Q (n - 1) : ℝ) → α * ((n + 1 : ℕ) : ℝ) ≤ (Q (n + 1) : ℝ) →
      (1 ≤ (n + 1) - Q n ∧ 1 ≤ (n + 1) - Q (n - 1) ∧
        Q (n + 1) = Q ((n + 1) - Q n) + Q ((n + 1) - Q (n - 1))) →
      (1 ≤ (n + 2) - Q (n + 1) ∧ 1 ≤ (n + 2) - Q n ∧
        Q (n + 2) = Q ((n + 2) - Q (n + 1)) + Q ((n + 2) - Q n)) →
      (((n : ℝ) - (Q n : ℝ)) + (((n + 1 : ℕ) : ℝ) - (Q (n + 1) : ℝ)) ≥ α * (n : ℝ) - 2) ∧
      (((n : ℝ) - (Q n : ℝ)) + (((n + 2 : ℕ) : ℝ) - (Q (n + 2) : ℝ)) ≥ α * (n : ℝ) - 2)) ∧
    -- Teil 3: Unbedingte Nicht-Injektivität, Volumen-Rigidität & No-Coalescence
    (∀ (Q : ℕ → ℕ) (N0 : ℕ), 3 ≤ N0 →
      (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ n, N0 ≤ n → 1 ≤ n - Q (n - 1) ∧ 1 ≤ n - Q (n - 2) ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      ¬ (∀ N, ∀ v, multQ Q N v ≤ 1)) ∧
    (∀ (Q : ℕ → ℕ) (N M : ℕ),
      (∀ k, 1 ≤ k → k ≤ N → 1 ≤ Q k ∧ Q k ≤ M) →
      (∀ v, 1 ≤ v → v ≤ M → multQ Q N v ≤ 2) →
      ((((Finset.Icc 1 M).filter (fun v => multQ Q N v = 1)).card +
        2 * ((Finset.Icc 1 M).filter (fun v => multQ Q N v = 0)).card : ℤ) =
        2 * (M : ℤ) - (N : ℤ)) ∧
      N ^ 2 ≤ 4 * ∑ k ∈ Finset.Icc 1 N, Q k) ∧
    (∀ (Q : ℕ → ℕ) (N n : ℕ), 3 ≤ n → n ≤ N → (∀ v, multQ Q N v ≤ 2) →
      Q (n - 1) = Q (n - 2) → Q n ≠ Q (n - 1)) ∧
    (∀ (Q : ℕ → ℕ) (n m : ℕ), 3 ≤ n → Q (n - 1) < n → Q n < n + 1 → Q (n + 1) < n + 2 →
      n - Q (n - 1) = m → (n + 1) - Q n = m → (n + 2) - Q (n + 1) = m →
      Q (n + 1) = Q ((n + 1) - Q n) + Q ((n + 1) - Q (n - 1)) →
      Q (n + 2) = Q ((n + 2) - Q (n + 1)) + Q ((n + 2) - Q n) →
      (n + 3) - Q (n + 2) = m + 1) ∧
    -- Teil 4: Zweiseitiges liminf/limsup-Theorem (repariert per r-Schritt-Iteration!)
    (∀ (Q : ℕ → ℕ) (N0 N1 : ℕ) (γ β : ℝ),
      (∀ n, N0 ≤ n → Q (n - 1) < n ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ k, N1 ≤ k → γ * (k : ℝ) ≤ (Q k : ℝ) ∧ (Q k : ℝ) ≤ β * (k : ℝ)) →
      ¬ (0 < γ ∧ β < 1 / 2) ∧ ¬ (1 / 2 < γ ∧ β < 1)) := by
  have henergy : ∀ (Q : ℕ → ℕ) (N0 : ℕ) (α : ℝ), 3 ≤ N0 → 0 ≤ α → α < 1 →
      (∀ k : ℕ, 1 ≤ k → Q k ≤ k) →
      (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (k : ℝ) - (Q k : ℝ)) →
      (∀ n, N0 ≤ n → 1 ≤ n - Q (n - 1) ∧ 1 ≤ n - Q (n - 2) ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      ∀ N, N0 ≤ N →
        (∑ k ∈ Finset.Icc 1 N, (k : ℝ)) ≤
          (3 - 2 * α) * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) - (Q k : ℝ))) +
          ((∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℝ)) + 3 * (N : ℝ)) := by
    intro Q N0 α hN0 hα0 hα1 hleg hA_lb hrec N hN
    have hpt : ∀ n, N0 ≤ n →
        (Q n : ℝ) ≤ (1 - α) * ((((n - 1 : ℕ) : ℝ) - (Q (n - 1) : ℝ)) +
                                (((n - 2 : ℕ) : ℝ) - (Q (n - 2) : ℝ))) + 3 := by
      intro n hn
      rcases hrec n hn with ⟨ha1, hb1, hqn⟩
      have haA := hA_lb (n - Q (n - 1)) ha1; have hbA := hA_lb (n - Q (n - 2)) hb1
      have hq1 := hleg (n - 1) (by omega); have hq2 := hleg (n - 2) (by omega)
      have hqnR : (Q n : ℝ) = (Q (n - Q (n - 1)) : ℝ) + (Q (n - Q (n - 2)) : ℝ) := by exact_mod_cast hqn
      have haR : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) := Nat.cast_sub (by omega)
      have hbR : ((n - Q (n - 2) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 2) : ℝ) := Nat.cast_sub (by omega)
      have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hn2R : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      nlinarith
    have hA_nonneg : ∀ m ∈ Finset.Icc 1 N, (0 : ℝ) ≤ (m : ℝ) - (Q m : ℝ) := fun m hm => by
      have : (Q m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hleg m (Finset.mem_Icc.mp hm).1
      linarith
    have hsplit : ∑ k ∈ Finset.Icc 1 N, (Q k : ℝ) =
        (∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℝ)) + (∑ n ∈ Finset.Icc N0 N, (Q n : ℝ)) := by
      rw [← Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hS1 : ∑ n ∈ Finset.Icc N0 N, (((n - 1 : ℕ) : ℝ) - (Q (n - 1) : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) - (Q k : ℝ)) := by
      have hbij : ∑ n ∈ Finset.Icc N0 N, (((n - 1 : ℕ) : ℝ) - (Q (n - 1) : ℝ)) =
          ∑ k ∈ Finset.Icc (N0 - 1) (N - 1), ((k : ℝ) - (Q k : ℝ)) :=
        Finset.sum_bij (fun n _ => n - 1) (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
          (fun _ h1 _ h2 h => by dsimp only at h; simp only [Finset.mem_Icc] at h1 h2; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega), by dsimp only; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]; exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk _ => hA_nonneg k hk)
    have hS2 : ∑ n ∈ Finset.Icc N0 N, (((n - 2 : ℕ) : ℝ) - (Q (n - 2) : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) - (Q k : ℝ)) := by
      have hbij : ∑ n ∈ Finset.Icc N0 N, (((n - 2 : ℕ) : ℝ) - (Q (n - 2) : ℝ)) =
          ∑ k ∈ Finset.Icc (N0 - 2) (N - 2), ((k : ℝ) - (Q k : ℝ)) :=
        Finset.sum_bij (fun n _ => n - 2) (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
          (fun _ h1 _ h2 h => by dsimp only at h; simp only [Finset.mem_Icc] at h1 h2; omega)
          (fun k hk => ⟨k + 2, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega), by dsimp only; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]; exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk _ => hA_nonneg k hk)
    have htail : ∑ n ∈ Finset.Icc N0 N, (Q n : ℝ) ≤
        2 * (1 - α) * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) - (Q k : ℝ))) + 3 * (N : ℝ) := by
      have hsum_le := Finset.sum_le_sum (s := Finset.Icc N0 N) (fun n hn => hpt n (Finset.mem_Icc.mp hn).1)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
      have h3 : ∑ _n ∈ Finset.Icc N0 N, (3 : ℝ) ≤ 3 * (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : ((N + 1 - N0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N + 1 - N0 ≤ N by omega)
        linarith
      nlinarith
    have hsum_id : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) - (Q k : ℝ))) + (∑ k ∈ Finset.Icc 1 N, (Q k : ℝ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  refine ⟨?_, henergy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q n hn h1 h2 hrec
    have hrecZ : (Q n : ℤ) = (Q (n - Q (n - 1)) : ℤ) + (Q (n - Q (n - 2)) : ℤ) := by exact_mod_cast hrec
    have : ((n - Q (n - 1) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 1) : ℤ) := by omega
    have : ((n - Q (n - 2) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 2) : ℤ) := by omega
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    linarith
  · intro Q n α hn hα0 hleg hlb1 hlb2 hr1 hr2
    have hq_n := hleg n (by omega); have hq_nm1 := hleg (n - 1) (by omega); have hq_np1 := hleg (n + 1) (by omega)
    have hQ1 : Q (n + 1) ≤ ((n + 1) - Q n) + ((n + 1) - Q (n - 1)) := by
      rw [hr1.2.2]; exact Nat.add_le_add (hleg _ hr1.1) (hleg _ hr1.2.1)
    have hQ2 : Q (n + 2) ≤ ((n + 2) - Q (n + 1)) + ((n + 2) - Q n) := by
      rw [hr2.2.2]; exact Nat.add_le_add (hleg _ hr2.1) (hleg _ hr2.2.1)
    have hQ1R : (Q (n + 1) : ℝ) + (Q n : ℝ) + (Q (n - 1) : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
      have : ((Q (n + 1) + Q n + Q (n - 1) : ℕ) : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : Q (n + 1) + Q n + Q (n - 1) ≤ 2 * (n + 1))
      push_cast at this; linarith
    have hQ2R : (Q (n + 2) : ℝ) + (Q (n + 1) : ℝ) + (Q n : ℝ) ≤ 2 * ((n : ℝ) + 2) := by
      have : ((Q (n + 2) + Q (n + 1) + Q n : ℕ) : ℝ) ≤ ((2 * (n + 2) : ℕ) : ℝ) := by exact_mod_cast (by omega : Q (n + 2) + Q (n + 1) + Q n ≤ 2 * (n + 2))
      push_cast at this; linarith
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have hnp1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hnp2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hα_le1 : α ≤ 1 := by
      have : (Q (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hq_np1
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    constructor <;> [rw [hnm1] at hlb1; rw [hnp1] at hlb2] <;> [rw [hnp1]; rw [hnp2]] <;> nlinarith
  · -- Unbedingte Nicht-Injektivität (aus α = 0 Energie: ∑ Q ≤ (2/3) ∑ k + C, aber Injektivität ⇒ ∑ Q ≥ ∑ k!)
    intro Q N0 hN0 hleg hrec hinj
    set C0 : ℝ := ∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℝ)
    have hC0_nn : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    obtain ⟨N, hN⟩ := exists_nat_gt (max (N0 : ℝ) (6 * C0 + 40))
    have hNN0 : N0 ≤ N := by
      have : (N0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast le_of_lt this
    have hNbig : 6 * C0 + 40 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    -- Energie bei α = 0: ∑_{1..N} k ≤ 3 ∑ (k - Q k) + C0 + 3 N  ⇒  3 ∑ Q ≤ 2 ∑ k + C0 + 3 N
    have hE := henergy Q N0 0 hN0 le_rfl (by norm_num) (fun k hk => (hleg k hk).2)
      (fun k hk => by
        have hle : (Q k : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hleg k hk).2
        linarith) hrec N hNN0
    -- Injektivität auf Icc 1 N: Q bildet Icc 1 N injektiv in Icc 1 N ab ⇒ Bild = Icc 1 N ⇒ ∑ Q = ∑ k!
    have hQ_inj : Set.InjOn Q (Finset.Icc 1 N : Set ℕ) := by
      intro x hx y hy hxy
      by_contra hne
      have hsub : ({x, y} : Finset ℕ) ⊆ (Finset.Icc 1 N).filter (fun k => Q k = Q x) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]
        rcases hz with rfl | rfl
        · exact ⟨Finset.mem_coe.mp hx, rfl⟩
        · exact ⟨Finset.mem_coe.mp hy, hxy.symm⟩
      have hcard : ({x, y} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      have hle := hinj N (Q x); unfold multQ at hle
      have := Finset.card_le_card hsub; omega
    have himg_eq : (Finset.Icc 1 N).image Q = Finset.Icc 1 N := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk ⊢; exact ⟨(hleg k hk.1).1, le_trans (hleg k hk.1).2 hk.2⟩
      · rw [Finset.card_image_of_injOn hQ_inj]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 N, (Q k : ℝ) = ∑ k ∈ Finset.Icc 1 N, (k : ℝ) := by
      have := Finset.sum_image (f := fun v : ℕ => (v : ℝ)) (s := Finset.Icc 1 N) (g := Q)
        (fun x hx y hy hxy => hQ_inj hx hy hxy)
      rw [himg_eq] at this; exact this.symm
    have hsum_A : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) - (Q k : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hsum_k : (N : ℝ) * ((N : ℝ) + 1) / 2 = ∑ k ∈ Finset.Icc 1 N, (k : ℝ) := by
      have hnat : ∀ m : ℕ, 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext x; simp; omega,
              Finset.sum_insert (by simp)]; linarith
      have hR : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
        have hcast := congrArg (fun m : ℕ => (m : ℝ)) (hnat N)
        push_cast at hcast; exact hcast
      linarith
    rw [hsum_A] at hE; dsimp only [C0] at hNbig
    nlinarith
  · -- Volumen-Rigidität & N² ≤ 4 ∑ Q
    intro Q N M hrange hle2
    have hsum_c : ∑ v ∈ Finset.Icc 1 M, multQ Q N v = N := by
      simp only [multQ]
      have hpart := Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 1 N) (t := Finset.Icc 1 M)
        (f := Q) (fun k hk => by rw [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; exact hrange k hk.1 hk.2)
      rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at hpart; exact hpart.symm
    constructor
    · have hpoint : ∀ v ∈ Finset.Icc 1 M,
          (2 : ℤ) - (multQ Q N v : ℤ) =
            (if multQ Q N v = 1 then 1 else 0) + 2 * (if multQ Q N v = 0 then 1 else 0) := by
        intro v hv; rw [Finset.mem_Icc] at hv; have := hle2 v hv.1 hv.2; interval_cases (multQ Q N v) <;> norm_num
      have hlhs : ∑ v ∈ Finset.Icc 1 M, ((2 : ℤ) - (multQ Q N v : ℤ)) = 2 * (M : ℤ) - (N : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
        have : ∑ v ∈ Finset.Icc 1 M, (multQ Q N v : ℤ) = (N : ℤ) := by exact_mod_cast hsum_c
        linarith
      have hrhs : ∑ v ∈ Finset.Icc 1 M,
            ((if multQ Q N v = 1 then (1 : ℤ) else 0) + 2 * (if multQ Q N v = 0 then (1 : ℤ) else 0)) =
          (((Finset.Icc 1 M).filter (fun v => multQ Q N v = 1)).card : ℤ) +
          2 * (((Finset.Icc 1 M).filter (fun v => multQ Q N v = 0)).card : ℤ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Finset.sum_boole]
      have := Finset.sum_congr rfl hpoint; linarith
    · have hsum_Q : ∑ k ∈ Finset.Icc 1 N, Q k = ∑ v ∈ Finset.Icc 1 M, multQ Q N v * v := by
        have hfb := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := Finset.Icc 1 M)
          (g := Q) (f := Q) (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; exact hrange k hk.1 hk.2)
        rw [← hfb]; refine Finset.sum_congr rfl fun v _ => ?_
        have : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Q k = v), Q k =
               ∑ _k ∈ (Finset.Icc 1 N).filter (fun k => Q k = v), v :=
          Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
        rw [this, Finset.sum_const, smul_eq_mul, multQ]
      by_cases hN0 : N = 0; · subst hN0; simp
      by_cases hN1 : N = 1; · subst hN1; have := (hrange 1 le_rfl le_rfl).1; simp; omega
      set K : ℕ := N / 2
      have hsumCZ : ∑ v ∈ Finset.Icc 1 M, (multQ Q N v : ℤ) = (N : ℤ) := by exact_mod_cast hsum_c
      have h1 := Finset.sum_le_sum (s := Finset.Icc 1 M) fun v hv => by
        rw [Finset.mem_Icc] at hv
        have hc2 : (multQ Q N v : ℤ) ≤ 2 := by exact_mod_cast hle2 v hv.1 hv.2
        show (if v ≤ K then (2 : ℤ) * ((v : ℤ) - (K : ℤ)) else 0) ≤ (multQ Q N v : ℤ) * ((v : ℤ) - (K : ℤ))
        split_ifs with hvk
        · nlinarith
        · have : (0 : ℤ) ≤ (v : ℤ) - (K : ℤ) := by omega
          nlinarith
      have h2 : ∑ v ∈ Finset.Icc 1 K, (2 : ℤ) * ((v : ℤ) - (K : ℤ)) ≤
                ∑ v ∈ Finset.Icc 1 M, (if v ≤ K then (2 : ℤ) * ((v : ℤ) - (K : ℤ)) else 0) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonpos
          (fun v hv => by simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢; omega)
          (fun v hv _ => by rw [Finset.mem_Icc] at hv; omega)
      have h3 : ∑ v ∈ Finset.Icc 1 K, (2 : ℤ) * ((v : ℤ) - (K : ℤ)) = (K : ℤ) - (K : ℤ) ^ 2 := by
        have hgauss : ∀ m : ℕ, ∑ v ∈ Finset.Icc 1 m, (2 * (v : ℤ)) = (m : ℤ) * ((m : ℤ) + 1) := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext x; simp; omega,
                Finset.sum_insert (by simp), ihm]; push_cast; ring
        have : ∑ v ∈ Finset.Icc 1 K, (2 : ℤ) * ((v : ℤ) - (K : ℤ)) =
            (∑ v ∈ Finset.Icc 1 K, (2 * (v : ℤ))) - ∑ _v ∈ Finset.Icc 1 K, (2 * (K : ℤ)) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hgauss K, Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]; ring
      have h4 : ∑ v ∈ Finset.Icc 1 M, (multQ Q N v : ℤ) * ((v : ℤ) - (K : ℤ)) =
          (∑ v ∈ Finset.Icc 1 M, (multQ Q N v : ℤ) * (v : ℤ)) - (K : ℤ) * (N : ℤ) := by
        rw [← hsumCZ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hsumQZ : (∑ k ∈ Finset.Icc 1 N, Q k : ℤ) = ∑ v ∈ Finset.Icc 1 M, ((multQ Q N v : ℤ) * (v : ℤ)) := by
        exact_mod_cast hsum_Q
      have hquad : (N : ℤ) ^ 2 ≤ 4 * ((K : ℤ) * (N : ℤ) + (K : ℤ) - (K : ℤ) ^ 2) := by
        have hK1 : (1 : ℤ) ≤ (K : ℤ) := by omega
        have hpar : N = 2 * K ∨ N = 2 * K + 1 := by omega
        rcases hpar with hev | hodd
        · have : (N : ℤ) = 2 * (K : ℤ) := by exact_mod_cast hev
          rw [this]; nlinarith
        · have : (N : ℤ) = 2 * (K : ℤ) + 1 := by exact_mod_cast hodd
          rw [this]; nlinarith
      exact_mod_cast (by linarith : (N : ℤ) ^ 2 ≤ 4 * (∑ k ∈ Finset.Icc 1 N, Q k : ℤ))
  · intro Q N n hn3 hnN hle2 heq1 heq2
    set v := Q (n - 2)
    have hsub : ({n - 2, n - 1, n} : Finset ℕ) ⊆ (Finset.Icc 1 N).filter (fun k => Q k = v) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      rcases hk with rfl | rfl | rfl <;> [exact ⟨by omega, rfl⟩; exact ⟨by omega, heq1⟩; exact ⟨by omega, heq2.trans heq1⟩]
    have hcard3 : ({n - 2, n - 1, n} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    have := Finset.card_le_card hsub; have := hle2 v; unfold multQ at this; omega
  · intro Q n m hn3 h1 h2 h3 ha1 ha2 ha3 hrec1 hrec2
    rw [ha2, show (n + 1) - Q (n - 1) = m + 1 by omega] at hrec1
    rw [ha3, show (n + 2) - Q n = m + 1 by omega] at hrec2; omega
  · -- Teil 4: Zweiseitiges liminf/limsup-Theorem (per r-Schritt-Iteration!)
    intro Q N0 N1 γ β hrec hbd
    exact ⟨fun ⟨hγ, hβ⟩ => satz13_liminf_lt_half Q N0 N1 γ β hrec hbd hγ hβ,
           fun ⟨hγ, hβ⟩ => satz13_limsup_gt_half Q N0 N1 γ β hrec hbd hγ hβ⟩

-- ============================================================================
-- BLOCK V — SATZ 14: BANDBREITE W ≤ 2, +3/4-STOKES, -3P & PERIODE-2-FIXPUNKT
-- ============================================================================

/-- **Satz 14 (Unbedingte aperiodische Bandbreiten-Obstruktion `W ≤ 2`, Kohomologischer
    `+3/4`-Stokes-Flusssatz, Globale periodische `-3P`-Obstruktion & `P = 2`-Fixpunktverbot):**
1. **Aperiodische Bandbreite `W ≤ 2` unmöglich:** Für kein `L : ℤ` und `K0 : ℕ` erfüllt eine
   eventuelle Hofstadter-Lösung `L ≤ 2Q(k) - k ≤ L + 2` für alle `k ≥ K0`;
2. Exakte punktweise Korand-Identität & `+3/4`-Stokes-Teleskop auf beliebigen Intervallen `(n1, n2]`;
3. Globale periodische `-3P`-Obstruktion (`¬ ∀ k < P, cD k ≤ 2`);
4. **Unbedingtes `P = 2`-Halbsteigungs-Fixpunktverbot** (ohne jede Amplitudenschranke!). -/
theorem satz14_bandbreite_w2_stokes_fluss_minus3P_und_periode2_fixpunkt :
    -- Teil 1: Aperiodische Bandbreiten-Obstruktion W ≤ 2
    (∀ (Q : ℕ → ℕ) (L : ℤ) (K0 N0 : ℕ),
      (∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      ¬ (∀ k, K0 ≤ k → L ≤ 2 * (Q k : ℤ) - (k : ℤ) ∧ 2 * (Q k : ℤ) - (k : ℤ) ≤ L + 2)) ∧
    -- Teil 2: Punktweise Korand-Identität & +3/4-Stokes-Teleskop
    (∀ (Q : ℕ → ℕ) (n : ℕ), 3 ≤ n → Q (n - 1) ≤ n → Q (n - 2) ≤ n →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      let E : ℕ → ℤ := fun k => 2 * (Q k : ℤ) - (k : ℤ)
      let βt : ℕ → ℤ := fun k => 2 * E k + E (k - 1)
      2 * (2 * E n - E (n - Q (n - 1)) - E (n - Q (n - 2))) = 3 + (βt n - βt (n - 1))) ∧
    (∀ (Q : ℕ → ℕ) (n1 n2 : ℕ), 2 ≤ n1 → n1 ≤ n2 →
      (∀ n, n1 < n → n ≤ n2 → Q (n - 1) ≤ n ∧ Q (n - 2) ≤ n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      let E : ℕ → ℤ := fun k => 2 * (Q k : ℤ) - (k : ℤ)
      let βt : ℕ → ℤ := fun k => 2 * E k + E (k - 1)
      (∑ n ∈ Finset.Ioc n1 n2, 2 * (2 * E n - E (n - Q (n - 1)) - E (n - Q (n - 2)))) =
        3 * ((n2 : ℤ) - (n1 : ℤ)) + βt n2 - βt n1) ∧
    -- Teil 3: Globale periodische -3P-Obstruktion
    (∀ (P : ℕ) (_hP : 0 < P) (E D : ℤ → ℤ),
      (∀ n, E (n + P) = E n) → (∀ n, D (n + 2 * P) ≡ D n [ZMOD P]) →
      (∀ n, 2 * E n + E (n - 1) + E (n - 2) - 3 = 2 * (E (D (n - 1) + 1) + E (D (n - 2) + 2))) →
      let cD : ℕ → ℕ := fun k =>
        ((Finset.range (2 * P)).filter (fun m : ℕ => (D (m : ℤ) % (P : ℤ)).toNat = k)).card
      (∑ k ∈ Finset.range P,
        ((cD ((k + P - 1) % P) : ℤ) + (cD ((k + P - 2) % P) : ℤ) - 4) * E (k : ℤ)) = -3 * (P : ℤ) ∧
      ¬ (∀ k ∈ Finset.range P, cD k ≤ 2)) ∧
    -- Teil 4: Unbedingtes P = 2-Halbsteigungs-Fixpunktverbot (ohne Amplitudenschranke!)
    (∀ (E : ℤ → ℤ), (∀ n, E (n + 2) = E n) → (∀ n, (2 : ℤ) ∣ (n - E n)) →
      ¬ (∀ n, 2 * E n + E (n - 1) + E (n - 2) - 3 =
        2 * (E ((n - 1 - E (n - 1)) / 2 + 1) + E ((n - 2 - E (n - 2)) / 2 + 2)))) := by
  have hpt : ∀ (Q : ℕ → ℕ) (n : ℕ), 3 ≤ n → Q (n - 1) ≤ n → Q (n - 2) ≤ n →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      let E : ℕ → ℤ := fun k => 2 * (Q k : ℤ) - (k : ℤ)
      let βt : ℕ → ℤ := fun k => 2 * E k + E (k - 1)
      2 * (2 * E n - E (n - Q (n - 1)) - E (n - Q (n - 2))) = 3 + (βt n - βt (n - 1)) := by
    intro Q n hn h1 h2 hrec; dsimp only
    have hsub1 : ((n - Q (n - 1) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 1) : ℤ) := Int.ofNat_sub h1
    have hsub2 : ((n - Q (n - 2) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 2) : ℤ) := Int.ofNat_sub h2
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [show n - 1 - 1 = n - 2 by omega, hrec, hsub1, hsub2, hn1, hn2]; push_cast; ring
  refine ⟨?_, hpt, ?_, ?_, ?_⟩
  · -- Teil 1: Aperiodische Bandbreite W ≤ 2 unmöglich (reine Paritäts-Omega-Widerlegung!)
    intro Q L K0 N0 hrec hband
    let Δ : ℕ → ℤ := fun k => (L + 2) - (2 * (Q k : ℤ) - (k : ℤ))
    let N2 : ℕ := max N0 (2 * K0 + L.natAbs + 16)
    have hΔ_bnd : ∀ k, K0 ≤ k → 0 ≤ Δ k ∧ Δ k ≤ 2 := fun k hk => by
      have := hband k hk; dsimp [Δ]; omega
    have hΔ_id : ∀ n, N2 ≤ n →
        K0 ≤ n - Q (n - 1) ∧ K0 ≤ n - Q (n - 2) ∧ Q (n - 1) ≤ n ∧ Q (n - 2) ≤ n ∧
        2 * Δ (n - Q (n - 1)) + 2 * Δ (n - Q (n - 2)) = 2 * Δ n + Δ (n - 1) + Δ (n - 2) + 3 := by
      intro n hn
      have h1 := hband (n - 1) (by omega); have h2 := hband (n - 2) (by omega)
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
      -- Paritäten: Δ(n-1)=1, Δ(n+1)=1 ⇒ Δ(a_n)=2 ∧ Δ(a_{n+1})=2, aber a_{n+1} = a_n + 1!
      have hΔ_n1 : Δ (n - 1) = 1 := by dsimp [Δ] at hb_n1 ⊢; omega
      have hΔ_np1 : Δ (n + 1) = 1 := by dsimp [Δ] at hb_np1 ⊢; omega
      have hΔ_an : Δ (n - Q (n - 1)) = 2 := by omega
      have hΔ_an1 : Δ (n + 1 - Q n) = 2 := by
        have h := hid_n1.2.2.2.2
        rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at h; omega
      have hstep_a : n + 1 - Q n = (n - Q (n - 1)) + 1 := by
        have h1 : Q (n - 1) ≤ n := hid_n.2.2.1
        have h2 : Q n ≤ n + 1 := by simpa [show n + 1 - 1 = n by omega] using hid_n1.2.2.1
        dsimp [Δ] at hΔn hΔ_n1; omega
      dsimp [Δ] at hΔ_an hΔ_an1; omega
    · push_neg at hcase1
      let m0 := 2 * (N2 + 2) + L.natAbs + 16
      let n := if (m0 : ℤ) % 2 = L % 2 then m0 else m0 + 1
      have hn_ge : 2 * (N2 + 2) + L.natAbs + 16 ≤ n := by dsimp [n]; split_ifs <;> omega
      have hpar : (n : ℤ) % 2 = L % 2 := by dsimp [n]; split_ifs with h <;> [exact h; omega]
      have hle1 : ∀ k, N2 + 2 ≤ k → Δ k ≤ 1 := by
        intro k hk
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
      have hΔ_an : Δ (n - Q (n - 1)) = 1 := by omega
      have hΔ_an2 : Δ (n + 2 - Q (n + 1)) = 1 := by
        have h := hid_n2.2.2.2.2
        rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h; omega
      have hstep_a : n + 2 - Q (n + 1) = (n - Q (n - 1)) + 1 := by
        have h1 : Q (n - 1) ≤ n := hid_n.2.2.1
        have h2 : Q (n + 1) ≤ n + 2 := by simpa [show n + 2 - 1 = n + 1 by omega] using hid_n2.2.2.1
        dsimp [Δ] at hΔ_n1 hΔ_np1; omega
      dsimp [Δ] at hΔ_an hΔ_an2; omega
  · -- Teil 2: +3/4-Stokes-Teleskop
    intro Q n1 n2 hn1 hle hrec
    induction n2, hle using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      dsimp only
      rw [show Finset.Ioc n1 (m + 1) = insert (m + 1) (Finset.Ioc n1 m) by ext x; simp; omega,
          Finset.sum_insert (by simp)]
      have hih := ih (fun n h1 h2 => hrec n h1 (by omega))
      have ⟨h1, h2, hr⟩ := hrec (m + 1) (by omega) le_rfl
      have hstep := hpt Q (m + 1) (by omega) h1 h2 hr
      dsimp only at hstep hih ⊢
      rw [hih, hstep, show m + 1 - 1 = m by omega]; push_cast; ring
  · -- Teil 3: Globale periodische -3P-Obstruktion
    intro P hP E D hEper hDper hrec
    set cD : ℕ → ℕ := fun k =>
      ((Finset.range (2 * P)).filter (fun m : ℕ => (D (m : ℤ) % (P : ℤ)).toNat = k)).card
    have hPpos : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP
    have hEmod : ∀ x : ℤ, E x = E ((x % (P : ℤ)).toNat : ℤ) := by
      intro x
      have hnn := Int.emod_nonneg x (ne_of_gt hPpos)
      rw [Int.toNat_of_nonneg hnn]
      have hdiv : x = x % (P : ℤ) + (P : ℤ) * (x / (P : ℤ)) := by
        have := Int.emod_add_mul_ediv x (P : ℤ); linarith
      have hshift : ∀ q : ℤ, E (x % (P : ℤ) + (P : ℤ) * q) = E (x % (P : ℤ)) := by
        intro q; induction q using Int.induction_on with
        | zero => simp
        | succ i ih =>
          rw [show x % (P : ℤ) + (P : ℤ) * (↑i + 1) = (x % (P : ℤ) + (P : ℤ) * ↑i) + (P : ℤ) by ring, hEper, ih]
        | pred i ih =>
          rw [← hEper (x % (P : ℤ) + (P : ℤ) * (-(↑i : ℤ) - 1)),
              show (x % (P : ℤ) + (P : ℤ) * (-(↑i : ℤ) - 1)) + (P : ℤ) = x % (P : ℤ) + (P : ℤ) * (-(↑i : ℤ)) by ring, ih]
      conv_lhs => rw [hdiv]; exact hshift (x / (P : ℤ))
    have hsum_shift : ∀ (f : ℤ → ℤ), (∀ n, f (n + (2 * P : ℤ)) = f n) →
        ∀ s : ℕ, (∑ n ∈ Finset.range (2 * P), f ((n : ℤ) - (s : ℤ))) = ∑ n ∈ Finset.range (2 * P), f (n : ℤ) := by
      intro f hf s; induction s with
      | zero => simp
      | succ s ih =>
        rw [← ih]
        have hstep : ∀ g : ℤ → ℤ, (∀ n, g (n + (2 * P : ℤ)) = g n) →
            (∑ n ∈ Finset.range (2 * P), g ((n : ℤ) - 1)) = ∑ n ∈ Finset.range (2 * P), g (n : ℤ) := by
          intro g hg
          have h1 : Finset.range (2 * P) = insert 0 ((Finset.range (2 * P - 1)).image (· + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hx; by_cases hx0 : x = 0; · left; exact hx0
              · right; exact ⟨x - 1, by omega, by omega⟩
            · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
          have h2 : Finset.range (2 * P) = insert (2 * P - 1) (Finset.range (2 * P - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
          conv_lhs => rw [h1, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
          conv_rhs => rw [h2, Finset.sum_insert (by simp)]
          have h0 : g ((0 : ℤ) - 1) = g ((2 * P - 1 : ℕ) : ℤ) := by
            have := hg ((0 : ℤ) - 1); rw [show ((0 : ℤ) - 1) + (2 * P : ℤ) = ((2 * P - 1 : ℕ) : ℤ) by omega] at this
            exact this.symm
          simp only [Nat.cast_zero]; rw [h0]; congr 1
          exact Finset.sum_congr rfl fun y _ => by rw [show ((y + 1 : ℕ) : ℤ) - 1 = (y : ℤ) by push_cast; ring]
        refine Eq.trans ?_ (hstep (fun n => f (n - (s : ℤ))) (fun n => by
          dsimp only; rw [show n + (2 * P : ℤ) - (s : ℤ) = (n - (s : ℤ)) + (2 * P : ℤ) by ring]; exact hf (n - (s : ℤ))))
        exact Finset.sum_congr rfl fun n _ => by rw [show (n : ℤ) - ((s + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) - (s : ℤ) by push_cast; ring]
    have hED_per : ∀ c : ℤ, ∀ n, E (D (n + (2 * P : ℤ)) + c) = E (D n + c) := by
      intro c n; rw [hEmod (D (n + (2 * P : ℤ)) + c), hEmod (D n + c)]
      have hcong : D (n + (2 * P : ℤ)) + c ≡ D n + c [ZMOD (P : ℤ)] :=
        (by simpa [show (2 * P : ℤ) = 2 * (P : ℤ) by ring] using hDper n : D (n + (2 * P : ℤ)) ≡ D n [ZMOD (P : ℤ)]).add_right c
      rw [Int.ModEq] at hcong; rw [hcong]
    have hpush : ∀ c : ℕ, c ≤ P →
        (∑ m ∈ Finset.range (2 * P), E (D (m : ℤ) + (c : ℤ))) =
          ∑ k ∈ Finset.range P, (cD ((k + P - c) % P) : ℤ) * E (k : ℤ) := by
      intro c hc
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : ℕ => (D (m : ℤ) % (P : ℤ)).toNat) (t := Finset.range P)
        (fun m _ => by rw [Finset.mem_range]; dsimp only; have := Int.emod_lt_of_pos (D (m : ℤ)) hPpos; have := Int.emod_nonneg (D (m : ℤ)) (ne_of_gt hPpos); omega)]
      have hinner : ∀ r ∈ Finset.range P,
          (∑ m ∈ (Finset.range (2 * P)).filter (fun m : ℕ => (D (m : ℤ) % (P : ℤ)).toNat = r),
            E (D (m : ℤ) + (c : ℤ))) = (cD r : ℤ) * E (((r + c) % P : ℕ) : ℤ) := by
        intro r hr
        have hconst : ∀ m ∈ (Finset.range (2 * P)).filter (fun m : ℕ => (D (m : ℤ) % (P : ℤ)).toNat = r),
            E (D (m : ℤ) + (c : ℤ)) = E (((r + c) % P : ℕ) : ℤ) := by
          intro m hm; rw [Finset.mem_filter] at hm
          rw [hEmod (D (m : ℤ) + (c : ℤ)), hEmod (((r + c) % P : ℕ) : ℤ)]
          have hnn := Int.emod_nonneg (D (m : ℤ)) (ne_of_gt hPpos)
          have hDm : D (m : ℤ) % (P : ℤ) = (r : ℤ) := by omega
          have hr_lt : (r : ℤ) < (P : ℤ) := by exact_mod_cast Finset.mem_range.mp hr
          have heq : (D (m : ℤ) + (c : ℤ)) % (P : ℤ) = (((r + c) % P : ℕ) : ℤ) % (P : ℤ) := by
            rw [Int.add_emod, hDm, ← Int.emod_eq_of_lt (Int.natCast_nonneg r) hr_lt, ← Int.add_emod]
            norm_cast; simp
          rw [heq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner]
      refine Finset.sum_bij (fun r _ => (r + c) % P) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hP)) ?_ ?_ ?_
      · intro r1 hr1 r2 hr2 heq; rw [Finset.mem_range] at hr1 hr2
        have := congrArg (fun x => (x + (P - c)) % P) heq; dsimp only at this
        rw [Nat.mod_add_mod, Nat.mod_add_mod, show r1 + c + (P - c) = r1 + P by omega,
            show r2 + c + (P - c) = r2 + P by omega, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at this; exact this
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨(k + P - c) % P, Finset.mem_range.mpr (Nat.mod_lt _ hP), ?_⟩
        dsimp only
        rw [Nat.mod_add_mod, show k + P - c + c = k + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · intro r hr; rw [Finset.mem_range] at hr
        have hmodlt := Nat.mod_lt (r + c) hP
        rw [show (r + c) % P + P - c = (r + c) % P + (P - c) by omega, Nat.mod_add_mod,
            show r + c + (P - c) = r + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hsum_rec := Finset.sum_congr (s₁ := Finset.range (2 * P)) rfl fun n _ => hrec (n : ℤ)
    have hE2P : ∀ n, E (n + (2 * P : ℤ)) = E n := fun n => by
      rw [show n + (2 * P : ℤ) = (n + (P : ℤ)) + (P : ℤ) by ring, hEper, hEper]
    have hsum_E2P : (∑ n ∈ Finset.range (2 * P), E (n : ℤ)) = 2 * ∑ k ∈ Finset.range P, E (k : ℤ) := by
      have hsplit : Finset.range (2 * P) = Finset.range P ∪ (Finset.range P).image (· + P) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx; by_cases h : x < P; · left; exact h
          · right; exact ⟨x - P, by omega, by omega⟩
        · rintro (h | ⟨y, hy, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2; rcases hx2 with ⟨y, _, rfl⟩; omega),
          Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
      have h2 : (∑ y ∈ Finset.range P, E ((y + P : ℕ) : ℤ)) = ∑ y ∈ Finset.range P, E (y : ℤ) :=
        Finset.sum_congr rfl fun y _ => by push_cast; exact hEper (y : ℤ)
      rw [h2]; ring
    have hLHS : (∑ n ∈ Finset.range (2 * P), (2 * E (n : ℤ) + E ((n : ℤ) - 1) + E ((n : ℤ) - 2) - 3)) =
        8 * (∑ k ∈ Finset.range P, E (k : ℤ)) - 6 * (P : ℤ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs1 := hsum_shift E hE2P 1; have hs2 := hsum_shift E hE2P 2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hs1 hs2
      rw [hs1, hs2, hsum_E2P]; push_cast; ring
    have hRHS : (∑ n ∈ Finset.range (2 * P), 2 * (E (D ((n : ℤ) - 1) + 1) + E (D ((n : ℤ) - 2) + 2))) =
        2 * (∑ k ∈ Finset.range P, ((cD ((k + P - 1) % P) : ℤ) + (cD ((k + P - 2) % P) : ℤ)) * E (k : ℤ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hs1 := hsum_shift (fun x => E (D x + 1)) (hED_per 1) 1
      have hs2 := hsum_shift (fun x => E (D x + 2)) (hED_per 2) 2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hs1 hs2; rw [hs1, hs2]
      have hp1 := hpush 1 (by omega); simp only [Nat.cast_one] at hp1
      have hp2 : (∑ m ∈ Finset.range (2 * P), E (D (m : ℤ) + 2)) =
          ∑ k ∈ Finset.range P, (cD ((k + P - 2) % P) : ℤ) * E (k : ℤ) := by
        by_cases hP1 : P = 1
        · subst hP1; simp only [Finset.range_one, Finset.sum_singleton, Nat.mod_one, Nat.cast_zero, cD]
          have hL : ∀ m ∈ Finset.range (2 * 1), E (D (m : ℤ) + 2) = E 0 := fun m _ => by
            rw [hEmod (D (m : ℤ) + 2)]; simp
          rw [Finset.sum_congr rfl hL, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hflt : (Finset.range (2 * 1)).filter (fun m : ℕ => (D (m : ℤ) % (1 : ℤ)).toNat = 0) = Finset.range (2 * 1) := by
            ext m; simp
          simp only [Nat.cast_one]; rw [hflt, Finset.card_range]
        · simpa using hpush 2 (by omega)
      rw [hp1, hp2, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    have hmain : (∑ k ∈ Finset.range P, ((cD ((k + P - 1) % P) : ℤ) + (cD ((k + P - 2) % P) : ℤ) - 4) * E (k : ℤ)) =
        -3 * (P : ℤ) := by
      have : (∑ k ∈ Finset.range P, ((cD ((k + P - 1) % P) : ℤ) + (cD ((k + P - 2) % P) : ℤ) - 4) * E (k : ℤ)) =
          (∑ k ∈ Finset.range P, ((cD ((k + P - 1) % P) : ℤ) + (cD ((k + P - 2) % P) : ℤ)) * E (k : ℤ)) -
          4 * (∑ k ∈ Finset.range P, E (k : ℤ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; linarith [hsum_rec, hLHS, hRHS]
    refine ⟨hmain, fun hle2 => ?_⟩
    have hsum_cD : (∑ k ∈ Finset.range P, cD k) = 2 * P := by
      simpa [cD] using (Finset.card_eq_sum_card_fiberwise
        (f := fun m : ℕ => (D (m : ℤ) % (P : ℤ)).toNat) (s := Finset.range (2 * P)) (t := Finset.range P)
        (fun m _ => by rw [Finset.mem_coe, Finset.mem_range]; dsimp only; have := Int.emod_lt_of_pos (D (m : ℤ)) hPpos; have := Int.emod_nonneg (D (m : ℤ)) (ne_of_gt hPpos); omega)).symm
    have halleq2 : ∀ k ∈ Finset.range P, cD k = 2 := by
      by_contra hnot; push_neg at hnot; rcases hnot with ⟨k0, hk0, hne⟩
      have hsum_lt := Finset.sum_lt_sum (fun k hk => hle2 k hk) ⟨k0, hk0, Nat.lt_of_le_of_ne (hle2 k0 hk0) hne⟩
      simp at hsum_lt; omega
    have hzero : (∑ k ∈ Finset.range P, ((cD ((k + P - 1) % P) : ℤ) + (cD ((k + P - 2) % P) : ℤ) - 4) * E (k : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [halleq2 _ (Finset.mem_range.mpr (Nat.mod_lt _ hP)), halleq2 _ (Finset.mem_range.mpr (Nat.mod_lt _ hP))]; norm_num
    rw [hzero] at hmain; omega
  · -- Teil 4: Unbedingtes P = 2-Halbsteigungs-Fixpunktverbot (10 Zeilen!)
    intro E hper hpar hrec
    have hEmod : ∀ x : ℤ, E x = if x % 2 = 0 then E 0 else E 1 := by
      intro x
      have hdiv : x = x % 2 + 2 * (x / 2) := by have := Int.emod_add_mul_ediv x 2; linarith
      have hsh : ∀ q : ℤ, E (x % 2 + 2 * q) = E (x % 2) := by
        intro q; induction q using Int.induction_on with
        | zero => simp
        | succ i ih => rw [show x % 2 + 2 * (↑i + 1) = (x % 2 + 2 * ↑i) + 2 by ring, hper, ih]
        | pred i ih => rw [← hper (x % 2 + 2 * (-(↑i : ℤ) - 1)), show (x % 2 + 2 * (-(↑i : ℤ) - 1)) + 2 = x % 2 + 2 * (-(↑i : ℤ)) by ring, ih]
      conv_lhs => rw [hdiv]; rw [hsh]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have h0 := hrec 0; have h1 := hrec 1; have h2 := hrec 2; have h3 := hrec 3
    have hpar0 := hpar 0; have hpar1 := hpar 1
    -- Summiere die 4 Gleichungen für n = 0, 1, 2, 3:
    -- Links: 4*(2*E0 + 2*E1) - 12 = 8*(E0 + E1) - 12
    -- Rechts: jede der 4 Summen (E(d+1) + E(d+2)) hat zwei aufeinanderfolgende Argumente ⇒ exakt E0 + E1!
    have hpair : ∀ d : ℤ, E (d + 1) + E (d + 2) = E 0 + E 1 := fun d => by
      rw [hEmod (d + 1), hEmod (d + 2)]
      by_cases h : (d + 1) % 2 = 0
      · have h' : (d + 2) % 2 ≠ 0 := by omega
        simp only [h, h', ↓reduceIte]
      · have h' : (d + 2) % 2 = 0 := by omega
        simp only [h, h', ↓reduceIte]; ring
    have hEm1 : E (-1) = E 1 := by rw [hEmod (-1)]; norm_num
    have hEm2 : E (-2) = E 0 := by rw [hEmod (-2)]; norm_num
    have hE2 : E 2 = E 0 := by simpa using hper 0
    have hE3 : E 3 = E 1 := by simpa using hper 1
    norm_num at h0 h1 h2 h3
    rw [hEm1, hEm2] at h0
    rw [hEm1] at h1
    rw [hE2] at h2
    rw [hE3, hE2] at h3
    have h01 : E ((-1 - E 1) / 2 + 1) + E ((-1 - E 1) / 2 + 2) = E 0 + E 1 := hpair _
    have h12 : E ((-E 0) / 2 + 1) + E ((-E 0) / 2 + 2) = E 0 + E 1 := hpair _
    have h23 : E ((1 - E 1) / 2 + 1) + E ((1 - E 1) / 2 + 2) = E 0 + E 1 := hpair _
    have h30 : E ((2 - E 0) / 2 + 1) + E ((-2 - E 0) / 2 + 2) = E 0 + E 1 := by
      have ha : (2 - E 0) / 2 + 1 = ((-2 - E 0) / 2 + 1) + 2 := by omega
      have hb : (-2 - E 0) / 2 + 2 = ((-2 - E 0) / 2 + 1) + 1 := by omega
      rw [ha, hb, add_comm]; exact hpair ((-2 - E 0) / 2 + 1)
    linarith

-- ============================================================================
-- BLOCK V — SATZ 15: APERIODISCHE & PERIODISCHE MOD-1-QUANTISIERUNG,
--                    MINIMAX-KOVARIANZ ≥ 1/4 & PERIODE-2-VERKLEBEVERBOT
-- ============================================================================

/-- **Satz 15 (Aperiodische & periodische Mod-1-Quantisierung, Minimax-Kovarianz `|Cov_A| ≥ 1/4`
    und unbedingtes Periode-2-Verklebeverbot `8 ∣ P_1`):**
1. **Aperiodische Block-Mod-1-Quantisierung (NEU!):** Bildet `Q` den Block `Ico N1 (N1 + 2M)`
   exakt 2-zu-1 auf `Ico V1 (V1 + M)` ab, so gilt unbedingt `∑ (2 Q n - n) ≡ M [ZMOD 2M]`.
2. **Periodische Mod-1-Quantisierung & Minimax-Kovarianzschranke `|(2 e_v - 2 e_u) - 3/4| ≥ 1/4`**
   (exakt saturiert durch den neuen Gegner `p8_2to1_hit` mit `Cov_A = +1/4`!).
3. **Unbedingtes Periode-2-Verklebeverbot:** Jeder Periode-2-Seed erzwingt in Gen 1 exakt
   `2 S = r (8 c0 + 4 d + 5)`, Periodenvervierfachung `4 ∣ r` (`8 ∣ P_1`) und `¬ (S ≡ r [ZMOD 2r])`
   (schließt `c_{Q_1} ∈ {1, 2}` für jeden Periode-2-Seed aus!). -/
theorem satz15_aperiodische_und_periodische_mod1_quantisierung_minimax_kovarianz_und_periode2_verbot :
    -- Teil 1: Aperiodische exakte 2-zu-1-Block-Mod-1-Quantisierung
    (∀ (Q : ℕ → ℕ) (N1 V1 M : ℕ),
      (∀ n ∈ Finset.Ico N1 (N1 + 2 * M), Q n ∈ Finset.Ico V1 (V1 + M)) →
      (∀ v ∈ Finset.Ico V1 (V1 + M), ((Finset.Ico N1 (N1 + 2 * M)).filter (fun n => Q n = v)).card = 2) →
      (∑ n ∈ Finset.Ico N1 (N1 + 2 * M), (2 * (Q n : ℤ) - (n : ℤ))) ≡ (M : ℤ) [ZMOD (2 * M : ℤ)]) ∧
    -- Teil 2: Periodische Mod-1-Quantisierung & Minimax-Kovarianzschranke |Cov_A| ≥ 1/4
    (∀ (r : ℕ) (_hr : 0 < r) (E : ℕ → ℤ),
      (∀ s, s < 2 * r → (2 : ℤ) ∣ ((s : ℤ) + E s)) →
      let q : ℕ → ℤ := fun s => ((s : ℤ) + E s) / 2
      let cQ : ℕ → ℕ := fun u => ((Finset.range (2 * r)).filter (fun s => (q s % (r : ℤ)).toNat = u)).card
      (∀ u ∈ Finset.range r, cQ u ≤ 2) →
      (∀ u ∈ Finset.range r, cQ u = 2) ∧
      ((∑ s ∈ Finset.range (2 * r), E s) ≡ (r : ℤ) [ZMOD (2 * r : ℤ)])) ∧
    (∀ (r : ℕ) (_hr : 0 < r) (Su Sv : ℤ),
      Su ≡ (r : ℤ) [ZMOD (2 * r : ℤ)] → Sv ≡ (r : ℤ) [ZMOD (2 * r : ℤ)] →
      let covA : ℝ := ((Sv : ℝ) - (Su : ℝ)) / (2 * (r : ℝ)) - 3 / 4
      1 / 4 ≤ |covA|) ∧
    -- Teil 3: Unbedingtes Periode-2-Verklebeverbot & Periodenvervierfachung 4 ∣ r
    (∀ (c0 d : ℤ) (r : ℕ) (_hr : 0 < r) (E1 : ℤ → ℤ),
      let E0 : ℤ → ℤ := fun k => 2 * c0 + (2 * d + 1) * (k % 2)
      let D1 : ℤ → ℤ := fun m => (m - E1 m) / 2
      (∀ n, E1 (n + 2 * r) = E1 n) → (∀ n, (2 : ℤ) ∣ (n - E1 n)) →
      (∀ n, 2 * E1 n + E1 (n - 1) + E1 (n - 2) - 3 =
        2 * (E0 (D1 (n - 1) + 1) + E0 (D1 (n - 2) + 2))) →
      let S := ∑ s ∈ Finset.range (2 * r), E1 (s : ℤ)
      2 * S = (r : ℤ) * (8 * c0 + 4 * d + 5) ∧ 4 ∣ r ∧ ¬ (S ≡ (r : ℤ) [ZMOD (2 * r : ℤ)])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Teil 1: Aperiodische Block-Mod-1-Quantisierung
    intro Q N1 V1 M hmaps h2to1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsumQ : ∑ n ∈ Finset.Ico N1 (N1 + 2 * M), (Q n : ℤ) =
        ∑ v ∈ Finset.Ico V1 (V1 + M), 2 * (v : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Q) (t := Finset.Ico V1 (V1 + M)) hmaps]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hconst : ∑ n ∈ (Finset.Ico N1 (N1 + 2 * M)).filter (fun n => Q n = v), (Q n : ℤ) =
          ∑ _n ∈ (Finset.Ico N1 (N1 + 2 * M)).filter (fun n => Q n = v), (v : ℤ) :=
        Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
      rw [hconst, Finset.sum_const, h2to1 v hv, nsmul_eq_mul]; norm_num
    have hgaussIco : ∀ a L : ℕ, 2 * ∑ k ∈ Finset.Ico a (a + L), (k : ℤ) =
        (L : ℤ) * (2 * (a : ℤ) + (L : ℤ) - 1) := by
      intro a L; induction L with
      | zero => simp
      | succ L ih =>
        rw [show Finset.Ico a (a + (L + 1)) = insert (a + L) (Finset.Ico a (a + L)) by ext x; simp; omega,
            Finset.sum_insert (by simp)]
        push_cast; linarith
    have hQval : ∑ v ∈ Finset.Ico V1 (V1 + M), 2 * (v : ℤ) = (M : ℤ) * (2 * (V1 : ℤ) + (M : ℤ) - 1) := by
      rw [← Finset.mul_sum]; exact hgaussIco V1 M
    have hNval : 2 * ∑ n ∈ Finset.Ico N1 (N1 + 2 * M), (n : ℤ) =
        (2 * (M : ℤ)) * (2 * (N1 : ℤ) + 2 * (M : ℤ) - 1) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hgaussIco N1 (2 * M)
    have hNval' : ∑ n ∈ Finset.Ico N1 (N1 + 2 * M), (n : ℤ) =
        (M : ℤ) * (2 * (N1 : ℤ) + 2 * (M : ℤ) - 1) := by linarith
    rw [hsumQ, hQval, hNval', Int.modEq_iff_dvd]
    refine ⟨(N1 : ℤ) + (M : ℤ) - (2 * (V1 : ℤ) + (M : ℤ) - 1), ?_⟩
    ring
  · -- Teil 2a: Periodische Mod-1-Quantisierung
    intro r hr E hpar q cQ hle2
    have hrpos : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
    have hsum_cQ : (∑ u ∈ Finset.range r, cQ u) = 2 * r := by
      simpa [cQ] using (Finset.card_eq_sum_card_fiberwise
        (f := fun s => (q s % (r : ℤ)).toNat) (s := Finset.range (2 * r)) (t := Finset.range r)
        (fun s _ => by rw [Finset.mem_coe, Finset.mem_range]; dsimp only; have := Int.emod_lt_of_pos (q s) hrpos; have := Int.emod_nonneg (q s) (ne_of_gt hrpos); omega)).symm
    have halleq2 : ∀ u ∈ Finset.range r, cQ u = 2 := by
      by_contra hnot; push_neg at hnot; rcases hnot with ⟨u0, hu0, hne⟩
      have hsum_lt := Finset.sum_lt_sum (fun u hu => hle2 u hu) ⟨u0, hu0, Nat.lt_of_le_of_ne (hle2 u0 hu0) hne⟩
      simp at hsum_lt; omega
    refine ⟨halleq2, ?_⟩
    have hsum_q_mod : (∑ s ∈ Finset.range (2 * r), q s) ≡ (∑ u ∈ Finset.range r, 2 * (u : ℤ)) [ZMOD (r : ℤ)] := by
      have h1 : (∑ s ∈ Finset.range (2 * r), q s) ≡
          (∑ s ∈ Finset.range (2 * r), ((q s % (r : ℤ)).toNat : ℤ)) [ZMOD (r : ℤ)] := by
        have h1_aux : ∀ S : Finset ℕ,
            (∀ s ∈ S, q s ≡ ((q s % (r : ℤ)).toNat : ℤ) [ZMOD (r : ℤ)]) →
            (∑ s ∈ S, q s) ≡ (∑ s ∈ S, ((q s % (r : ℤ)).toNat : ℤ)) [ZMOD (r : ℤ)] := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | insert a S ha ih =>
            intro hpt
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (hpt a (Finset.mem_insert_self a S)).add
              (ih fun s hs => hpt s (Finset.mem_insert_of_mem hs))
        exact h1_aux (Finset.range (2 * r)) fun s _ => by
          rw [Int.toNat_of_nonneg (Int.emod_nonneg (q s) (ne_of_gt hrpos))]
          exact (Int.mod_modEq (q s) (r : ℤ)).symm
      have h2 : (∑ s ∈ Finset.range (2 * r), ((q s % (r : ℤ)).toNat : ℤ)) = ∑ u ∈ Finset.range r, 2 * (u : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => (q s % (r : ℤ)).toNat) (t := Finset.range r)
          (fun s _ => by rw [Finset.mem_range]; dsimp only; have := Int.emod_lt_of_pos (q s) hrpos; have := Int.emod_nonneg (q s) (ne_of_gt hrpos); omega)]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hcard_u : ((Finset.range (2 * r)).filter (fun s => (q s % (r : ℤ)).toNat = u)).card = 2 :=
          halleq2 u hu
        rw [Finset.sum_congr rfl fun s hs => (by rw [(Finset.mem_filter.mp hs).2] : ((q s % (r : ℤ)).toNat : ℤ) = (u : ℤ)),
            Finset.sum_const, nsmul_eq_mul, hcard_u]; norm_num
      rwa [h2] at h1
    have htri_r : (∑ u ∈ Finset.range r, 2 * (u : ℤ)) = (r : ℤ) * ((r : ℤ) - 1) := by
      have hnat : ∀ m : ℕ, (∑ u ∈ Finset.range m, 2 * u) = m * (m - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          cases m with
          | zero => simp
          | succ k =>
            rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
            ring
      have hcast : ((∑ u ∈ Finset.range r, 2 * u : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := congrArg Nat.cast (hnat r)
      push_cast at hcast; rwa [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega] at hcast
    have hdiv_r : (r : ℤ) ∣ (∑ s ∈ Finset.range (2 * r), q s) := by
      rw [htri_r] at hsum_q_mod
      exact Int.modEq_zero_iff_dvd.mp (hsum_q_mod.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
    have h2q : (∑ s ∈ Finset.range (2 * r), ((s : ℤ) + E s)) = 2 * (∑ s ∈ Finset.range (2 * r), q s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs => (Int.mul_ediv_cancel' (hpar s (Finset.mem_range.mp hs))).symm
    have hdiv_2r : (2 * r : ℤ) ∣ (∑ s ∈ Finset.range (2 * r), ((s : ℤ) + E s)) := by
      rw [h2q]; rcases hdiv_r with ⟨k, hk⟩; exact ⟨k, by linarith⟩
    have hsum_s : (∑ s ∈ Finset.range (2 * r), (s : ℤ)) = (r : ℤ) * (2 * (r : ℤ) - 1) := by
      have hcast : ((2 * ∑ s ∈ Finset.range (2 * r), s : ℕ) : ℤ) = ((2 * r * (2 * r - 1) : ℕ) : ℤ) :=
        congrArg Nat.cast (by linarith [Finset.sum_range_id_mul_two (2 * r)])
      push_cast at hcast; rw [show ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 by omega] at hcast; linarith
    rw [Finset.sum_add_distrib, hsum_s] at hdiv_2r
    rw [Int.modEq_iff_dvd]; rcases hdiv_2r with ⟨k, hk⟩; exact ⟨(r : ℤ) - k, by linarith⟩
  · -- Teil 2b: Minimax-Kovarianzschranke |Cov_A| ≥ 1/4
    intro r hr Su Sv hSu hSv covA
    have hdiff : Sv - Su ≡ 0 [ZMOD (2 * r : ℤ)] := by
      have := hSv.sub hSu; simpa using this
    rcases Int.modEq_zero_iff_dvd.mp hdiff with ⟨k, hk⟩
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hcov_eq : covA = (k : ℝ) - 3 / 4 := by
      dsimp only [covA]
      have hkR : (Sv : ℝ) - (Su : ℝ) = (2 * (r : ℝ)) * (k : ℝ) := by exact_mod_cast hk
      rw [hkR]; field_simp [ne_of_gt hrR]
    rw [hcov_eq]
    by_cases hk1 : (1 : ℤ) ≤ k
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  · -- Teil 3: Unbedingtes Periode-2-Verklebeverbot & Periodenvervierfachung 4 ∣ r
    intro c0 d r hr E1 E0 D1 hE1per hE1par hrec S
    have hD1_4r : ∀ m, D1 (m + 4 * (r : ℤ)) = D1 m + 2 * (r : ℤ) := fun m => by
      dsimp only [D1]
      have hE4r : E1 (m + 4 * (r : ℤ)) = E1 m := by
        rw [show m + 4 * (r : ℤ) = (m + 2 * (r : ℤ)) + 2 * (r : ℤ) by ring, hE1per, hE1per]
      rw [hE4r, show m + 4 * (r : ℤ) - E1 m = (m - E1 m) + 2 * (2 * (r : ℤ)) by ring,
          Int.add_mul_ediv_left _ _ (by norm_num)]
    have hD1_mod2 : ∀ m, D1 (m + (4 * r : ℤ)) % 2 = D1 m % 2 := fun m => by
      rw [show (4 * r : ℤ) = 4 * (r : ℤ) by ring, hD1_4r]; omega
    have hshift4r : ∀ (f : ℤ → ℤ), (∀ n, f (n + (4 * r : ℤ)) = f n) →
        ∀ s : ℕ, (∑ n ∈ Finset.range (4 * r), f ((n : ℤ) - (s : ℤ))) = ∑ n ∈ Finset.range (4 * r), f (n : ℤ) := by
      intro f hf s; induction s with
      | zero => simp
      | succ s ih =>
        rw [← ih]
        have hstep : ∀ g : ℤ → ℤ, (∀ n, g (n + (4 * r : ℤ)) = g n) →
            (∑ n ∈ Finset.range (4 * r), g ((n : ℤ) - 1)) = ∑ n ∈ Finset.range (4 * r), g (n : ℤ) := by
          intro g hg
          have h1 : Finset.range (4 * r) = insert 0 ((Finset.range (4 * r - 1)).image (· + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hx; by_cases hx0 : x = 0; · left; exact hx0
              · right; exact ⟨x - 1, by omega, by omega⟩
            · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
          have h2 : Finset.range (4 * r) = insert (4 * r - 1) (Finset.range (4 * r - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
          conv_lhs => rw [h1, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
          conv_rhs => rw [h2, Finset.sum_insert (by simp)]
          have h0 : g ((0 : ℤ) - 1) = g ((4 * r - 1 : ℕ) : ℤ) := by
            have := hg ((0 : ℤ) - 1); rw [show ((0 : ℤ) - 1) + (4 * r : ℤ) = ((4 * r - 1 : ℕ) : ℤ) by omega] at this
            exact this.symm
          simp only [Nat.cast_zero]; rw [h0]; congr 1
          exact Finset.sum_congr rfl fun y _ => by rw [show ((y + 1 : ℕ) : ℤ) - 1 = (y : ℤ) by push_cast; ring]
        refine Eq.trans ?_ (hstep (fun n => f (n - (s : ℤ))) (fun n => by
          dsimp only; rw [show n + (4 * r : ℤ) - (s : ℤ) = (n - (s : ℤ)) + (4 * r : ℤ) by ring]; exact hf (n - (s : ℤ))))
        exact Finset.sum_congr rfl fun n _ => by rw [show (n : ℤ) - ((s + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) - (s : ℤ) by push_cast; ring]
    have hsum_rec := Finset.sum_congr (s₁ := Finset.range (4 * r)) rfl fun n _ => hrec (n : ℤ)
    have hE1_4r : ∀ n, E1 (n + (4 * r : ℤ)) = E1 n := fun n => by
      rw [show n + (4 * r : ℤ) = (n + 2 * (r : ℤ)) + 2 * (r : ℤ) by ring, hE1per, hE1per]
    have hsum_E1_4r : (∑ n ∈ Finset.range (4 * r), E1 (n : ℤ)) = 2 * S := by
      have hsplit : Finset.range (4 * r) = Finset.range (2 * r) ∪ (Finset.range (2 * r)).image (· + 2 * r) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx; by_cases h : x < 2 * r; · left; exact h
          · right; exact ⟨x - 2 * r, by omega, by omega⟩
        · rintro (h | ⟨y, hy, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2; rcases hx2 with ⟨y, _, rfl⟩; omega),
          Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
      have h2 : (∑ y ∈ Finset.range (2 * r), E1 ((y + 2 * r : ℕ) : ℤ)) = S :=
        Finset.sum_congr rfl fun y _ => by push_cast; exact hE1per (y : ℤ)
      rw [h2]; ring
    have hLHS : (∑ n ∈ Finset.range (4 * r), (2 * E1 (n : ℤ) + E1 ((n : ℤ) - 1) + E1 ((n : ℤ) - 2) - 3)) =
        8 * S - 12 * (r : ℤ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs1 := hshift4r E1 hE1_4r 1; have hs2 := hshift4r E1 hE1_4r 2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hs1 hs2
      rw [hs1, hs2, hsum_E1_4r]; push_cast; ring
    have hRHS : (∑ n ∈ Finset.range (4 * r), 2 * (E0 (D1 ((n : ℤ) - 1) + 1) + E0 (D1 ((n : ℤ) - 2) + 2))) =
        2 * ((4 * r : ℤ) * (4 * c0 + 2 * d + 1)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hs1 := hshift4r (fun x => E0 (D1 x + 1)) (fun n => by
        dsimp only [E0]; have h1 := hD1_mod2 n
        have h2 : (D1 (n + (4 * r : ℤ)) + 1) % 2 = (D1 n + 1) % 2 := by omega
        rw [h2]) 1
      have hs2 := hshift4r (fun x => E0 (D1 x + 2)) (fun n => by
        dsimp only [E0]; have h1 := hD1_mod2 n
        have h2 : (D1 (n + (4 * r : ℤ)) + 2) % 2 = (D1 n + 2) % 2 := by omega
        rw [h2]) 2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hs1 hs2
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      have hconst : ∀ m ∈ Finset.range (4 * r), E0 (D1 (m : ℤ) + 1) + E0 (D1 (m : ℤ) + 2) = 4 * c0 + 2 * d + 1 :=
        fun m _ => by
          dsimp only [E0]
          have hmod : (D1 (m : ℤ) + 1) % 2 + (D1 (m : ℤ) + 2) % 2 = 1 := by omega
          linear_combination (2 * d + 1) * hmod
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h2S : 2 * S = (r : ℤ) * (8 * c0 + 4 * d + 5) := by linarith [hsum_rec, hLHS, hRHS]
    have hS_par : (2 : ℤ) ∣ ((∑ s ∈ Finset.range (2 * r), (s : ℤ)) - S) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun s _ => hE1par (s : ℤ)
    have hsum_s : (∑ s ∈ Finset.range (2 * r), (s : ℤ)) = (r : ℤ) * (2 * (r : ℤ) - 1) := by
      have hcast : ((2 * ∑ s ∈ Finset.range (2 * r), s : ℕ) : ℤ) = ((2 * r * (2 * r - 1) : ℕ) : ℤ) :=
        congrArg Nat.cast (by linarith [Finset.sum_range_id_mul_two (2 * r)])
      push_cast at hcast; rw [show ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 by omega] at hcast; linarith
    rw [hsum_s] at hS_par
    have h4r : 4 ∣ r := by
      rcases hS_par with ⟨t, ht⟩
      have h2r : (2 : ℤ) ∣ (r : ℤ) := ⟨S - (r : ℤ) * (4 * c0 + 2 * d + 2), by linarith⟩
      rcases h2r with ⟨k, hk⟩
      have hSk : S = k * (8 * c0 + 4 * d + 5) := by
        have : 2 * S = 2 * (k * (8 * c0 + 4 * d + 5)) := by rw [h2S, hk]; ring
        linarith
      have h2k : (2 : ℤ) ∣ k := by
        have ht2 : 2 * t = (2 * k) * (2 * (2 * k) - 1) - k * (8 * c0 + 4 * d + 5) := by rw [← ht, hk, hSk]
        exact ⟨k * (4 * k - 1 - 4 * c0 - 2 * d - 2) - t, by linarith⟩
      rcases h2k with ⟨q, hq⟩
      have hr4 : (r : ℤ) = 4 * q := by rw [hk, hq]; ring
      exact ⟨q.toNat, by omega⟩
    have hnot_mod : ¬ (S ≡ (r : ℤ) [ZMOD (2 * r : ℤ)]) := by
      intro hmod; rw [Int.modEq_iff_dvd] at hmod; rcases hmod with ⟨m, hm⟩
      have hcancel := mul_left_cancel₀ (show (r : ℤ) ≠ 0 by omega)
        (by linarith : (r : ℤ) * (8 * c0 + 4 * d + 5) = (r : ℤ) * (2 - 4 * m))
      omega
    exact ⟨h2S, h4r, hnot_mod⟩

-- ============================================================================
-- AXIOM-AUDIT ALLER 15 HAUPTSÄTZE (NUR STANDARD-AXIOME!)
-- ============================================================================

#print axioms satz1_conolly_dyadische_und_2adische_algebra
#print axioms satz2_chirale_asymmetrie_und_t1_8block_vollbeweis
#print axioms satz3_profinite_2adische_verklebung_und_2m_stosswelle
#print axioms satz4_q1_erste_haelfte_conolly_und_soliton_plateau
#print axioms satz5_q1_rand_rg_reset_attraktor_und_oberer_diamant
#print axioms satz6_q1_conolly_lipschitz_fluss_und_3schritt_jsr_nogo
#print axioms satz7_sequentieller_rechtshorizont_und_profinite_universalitaet
#print axioms satz8_turm_mod3_dichotomie_nilpotenz_vs_pascal
#print axioms satz9_galois_md_spektrum_m2_entkopplung_und_a10_mannigfaltigkeiten
#print axioms satz10_kanonischer_todes_hals_und_minimalzeuge
#print axioms satz11_cutset_perelman_radius_binomiale_tiefe_und_184m_chirurgie
#print axioms satz12_hilbert_lyapunov_isometrie_und_rationales_12eck_gen1_zertifikat
#print axioms satz13_dual_alter_multiplizitaets_obstruktion_und_zweiseitiges_liminf_limsup
#print axioms satz14_bandbreite_w2_stokes_fluss_minus3P_und_periode2_fixpunkt
#print axioms satz15_aperiodische_und_periodische_mod1_quantisierung_minimax_kovarianz_und_periode2_verbot

end Erdos422NeueMethodenPhase2
