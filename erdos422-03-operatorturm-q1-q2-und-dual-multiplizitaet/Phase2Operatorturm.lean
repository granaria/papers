import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Erdős #422 — Phase-2-Operatorturm & Direkte Kern-2-Sätze (Fassung vom 6. Dezember 2026)

Dieses eigenständige Lean-4-Modul formalisiert die **10 vom adversarialen Referee abgenommenen,
vollständig recyclingfreien Phase-2-Sätze** zu Erdős #422 (Hofstadters Q-Folge) in den beiden
Arbeitssträngen **Meilenstein 2A** (`Q^{(1)} = K(C)`), **Meilenstein 2B** (Operator-Turm
`Q^{(m)} = K^m(C)` und universelle `QuietMod_q`-Barrieren) sowie **direkte Kern-2-Sätze** für
klassische Lösungen `Q`:

1. `satz1_conolly_dyadische_algebra_und_palindromie`: Vollständige 9-teilige dyadische
   Block-Shift-Algebra von Conolly `C` einschließlich exakter Mittelpunkts-Anker (entlastet
   Phase-1 `satz8` von allen Conolly-Hypothesen) und exakter Conolly-Palindromie
   `C(2^g - g - j) + C(j + 2) = 2^{g-1}`.
2. `satz2_q1_erste_haelfte_lock_in_und_soliton_plateau`: Exakter Erste-Hälfte-Lock-in
   `Q^{(1)}(2^g + r) = 2^{g-1} + C(r+2) = C(2^g + r + 1)` ohne Ausnahme und exaktes
   Soliton-Plateau der Länge `g` bei `3·2^{g-1} - k` (`1 ≤ k ≤ g`).
3. `satz3_q1_antikorrelation_blockwand_und_reset_attraktor`: Exakte Zweite-Hälfte-Reduktion
   `(U1)` & `(H4)`, 2-Schritt-Antikorrelations-Beweis der Soliton-Blockwand `(L1)` mit Marge 3,
   autonome Rand-Defizit-RG-Gleichung und selbstheilender Reset-Attraktor (`L → L`, `g-2 → g-1`).
4. `satz4_q2_viertel_einbettung_und_quadratischer_soliton_schock`: Exakte dyadische
   Viertel-Einbettung `Q^{(1)} ↪ Q^{(2)}` (`Q^{(2)}(5·2^{g-2} - 3 + s) = 5·2^{g-3} + Q^{(1)}(s)`
   ab scharfem `g ≥ 5`) und quadratischer Soliton-Schock `Q^{(2)}(3·2^{g-1}) = 3·2^{g-2} + C(g-1, 2) + 1`.
5. `satz5_turm_kausale_rechtstiefen_koinzidenz`: Scharfe kausale Rechts-Tiefe `dR_causal`
   (Basis `0` auf `[0..L]`) und exakte Koinzidenz `dR_causal n ≤ m → Q^{(m)}(n) = Q(n)`.
6. `satz6_turm_praefix_konvergenz_und_globale_aequivalenz`: Kausaler 1-Schritt-Präfix-Fortschritt
   und unbedingte Äquivalenz der legalen Turm-Existenz zu einer globalen Lösung `Q` von Erdős #422(A).
7. `satz7_universelle_quiet_mod_q_invarianz_und_stufe1_instabilitaetsband`: Universelle
   `QuietMod_q`-Invarianz (`∀ q ≥ 2`) für `Q` und `K`, exaktes Stufe-1-Instabilitätsband
   `-1/2 < u < -1/4` (`|λ^{(1)}|^2 > 1`, Maximum `8/7` bei `u = -3/8`) und minimaler
   algebraischer Zeuge `q = 10, j = 3` (`u10 = (1 - √5)/4`, `|λ^{(1)}|^2 = (13 + 5√5)/22 > 1`).
   (Verweist auf Modul 30 Satz 2 für die Grundschranke `D(u) ≥ 7/32`.)
8. `satz8_k_mod3_bruch_und_truncated_binomial_turm`: Exakte Mod-3-Bruch-Charakterisierung für `K`,
   Sofort-Tod von `K_{[1,1]}` auf `M_3` bei `n = 4` und exakte Truncated-Binomial-Lösung des
   gekoppelten `K^m`-Turms auf dem mittelwertfreien Mod-3-Eigenraum.
9. `satz9_unbedingte_dual_multiplizitaet_sqrt_n_dichotomie`: Exaktes `2M`-Teleskop, scharfe
   dyadische Schrittungleichung unter `N_R ≤ 2` und unbedingte schließliche `√n`-Dichotomie für
   jede globale legale Lösung mit schließlichem `N_R ≤ 2` und scharfer Konstante `√(3/32)`.
10. `satz10_paritaets_obstruktion_halb_band_und_injektivitaets_doppelwerte_schranke`: 7-Punkte-
    Paritätsobstruktion gegen `|2Q(n) - n| ≤ 1`, Unmöglichkeit schließlicher Index-Injektivität
    und exakte Doppelwerte-Schranke `s2(N)/N ≥ (3 - √3)/6 - o(1)` (sowie `→ 1/2` unter `∑ Q ≤ N²/4`).

Status: Beide Hauptfragen von Erdős #422 bleiben offen.
Prüfkriterien: 0 `sorry`, 0 `native_decide`, 0 Warnungen, nur Standardaxiome
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Erdos422Phase2Operatorturm

open Finset BigOperators

private lemma two_pow_succ_eq (g : ℕ) : 2 ^ (g + 1) = 2 * 2 ^ g := by
  rw [pow_succ]; ring

private lemma two_pow_pred_mul (g : ℕ) (hg : 1 ≤ g) : 2 ^ g = 2 * 2 ^ (g - 1) := by
  conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ]
  ring

private lemma two_pow_sub1 (g : ℕ) (h : 2 ≤ g) : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
  conv_lhs => rw [show g - 1 = (g - 2) + 1 by omega, pow_succ]
  ring

private lemma two_pow_sub2 (g : ℕ) (h : 3 ≤ g) : 2 ^ (g - 2) = 2 * 2 ^ (g - 3) := by
  conv_lhs => rw [show g - 2 = (g - 3) + 1 by omega, pow_succ]
  ring

private lemma two_pow_sub3 (g : ℕ) (h : 4 ≤ g) : 2 ^ (g - 3) = 2 * 2 ^ (g - 4) := by
  conv_lhs => rw [show g - 3 = (g - 4) + 1 by omega, pow_succ]
  ring

private lemma ge_add_two_le_two_pow (g : ℕ) (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  induction g, hg using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hp := two_pow_succ_eq k
    omega

-- ============================================================================
-- SATZ 1: VOLLSTÄNDIGE DYADISCHE CONOLLY-ALGEBRA & PALINDROMIE
-- ============================================================================

/-- **Satz 1 (Vollständige dyadische Conolly-Algebra & Conolly-Palindromie):**
Für jede Lösung `C : ℕ → ℕ` der Conolly-Rekursion `C 1 = C 2 = 1`,
`C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))` (`n ≥ 3`) gelten unbedingt alle 9 Identitäten:
1. `C (2 ^ g) = 2 ^ (g - 1)` für `g ≥ 1`.
2. Exakter dyadischer Block-Shift: `C (2 ^ g + r) = 2 ^ (g - 1) + C (r + 1)` für `g ≥ 1`, `1 ≤ r < 2 ^ g`.
3. Slowness: `C (n - 1) ≤ C n ≤ C (n - 1) + 1` für `n ≥ 2`.
4. End-Plateau der Länge `g`: `C (2 ^ g - k) = 2 ^ (g - 1)` für `g ≥ 1`, `k < g`.
5. Mittelpunkts-Plateau: `C (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2)` für `g ≥ 2`, `1 ≤ k < g`.
6. Mittelpunkts-Anker 0: `C (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) + 1` für `g ≥ 2`.
7. Mittelpunkts-Anker 1: `C (3 * 2 ^ (g - 1) + 1) = 3 * 2 ^ (g - 2) + 2` für `g ≥ 3`.
8. Scharfe Abweichung: `n ≤ 2 * C n ≤ n + g` für `g ≥ 1`, `2 ^ g ≤ n < 2 ^ (g + 1)`.
9. **Exakte Conolly-Palindromie:** `C (2 ^ g - g - j) + C (j + 2) = 2 ^ (g - 1)`
   für alle `g ≥ 2` und `j ≤ 2 ^ g - g - 2`. -/
theorem satz1_conolly_dyadische_algebra_und_palindromie
    (C : ℕ → ℕ)
    (h1 : C 1 = 1) (h2 : C 2 = 1)
    (hrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) :
    (∀ g, 1 ≤ g → C (2 ^ g) = 2 ^ (g - 1)) ∧
    (∀ g r, 1 ≤ g → 1 ≤ r → r < 2 ^ g → C (2 ^ g + r) = 2 ^ (g - 1) + C (r + 1)) ∧
    (∀ n, 2 ≤ n → C (n - 1) ≤ C n ∧ C n ≤ C (n - 1) + 1) ∧
    (∀ g k, 1 ≤ g → k < g → C (2 ^ g - k) = 2 ^ (g - 1)) ∧
    (∀ g k, 2 ≤ g → 1 ≤ k → k < g → C (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2)) ∧
    (∀ g, 2 ≤ g → C (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) + 1) ∧
    (∀ g, 3 ≤ g → C (3 * 2 ^ (g - 1) + 1) = 3 * 2 ^ (g - 2) + 2) ∧
    (∀ g n, 1 ≤ g → 2 ^ g ≤ n → n < 2 ^ (g + 1) → n ≤ 2 * C n ∧ 2 * C n ≤ n + g) ∧
    (∀ g, 2 ≤ g → ∀ j, j ≤ 2 ^ g - g - 2 → C (2 ^ g - g - j) + C (j + 2) = 2 ^ (g - 1)) := by
  have h3 : C 3 = 2 := by
    have := hrec 3 (by omega); simp [h1, h2] at this; exact this
  have h4 : C 4 = 2 := by
    have := hrec 4 (by omega); simp [h2, h3] at this; exact this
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
        · have hg2 : 2 ≤ g := by omega
          have hp := two_pow_pred_mul g (by omega)
          have hp2 := two_pow_pred_mul (g - 1) (by omega)
          have h2gm1 : 2 ≤ 2 ^ (g - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hsub : 2 ^ g - 1 = 2 ^ (g - 1) + (2 ^ (g - 1) - 1) := by omega
          rw [hsub, ih_shift (g - 1) (2 ^ (g - 1) - 1) (by omega) (by omega) (by omega) (by omega),
              show 2 ^ (g - 1) - 1 + 1 = 2 ^ (g - 1) by omega,
              ih_pow (g - 1) (by omega) (by omega)]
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
          have hg2 : 2 ≤ g := by omega
          have hp := two_pow_pred_mul g (by omega)
          have hp2 := two_pow_pred_mul (g - 1) (by omega)
          have h2gm1 : 2 ≤ 2 ^ (g - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          by_cases hr_eq1 : r = 1
          · subst hr_eq1
            have hn := hrec (2 ^ g + 1) (by omega)
            rw [show 2 ^ g + 1 - 1 = 2 ^ g by omega,
                show 2 ^ g + 1 - 2 = 2 ^ g - 1 by omega,
                h_pow_g, h_prev_end] at hn
            have ha : 2 ^ g + 1 - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 := by omega
            have hb : 2 ^ g - 2 ^ (g - 1) = 2 ^ (g - 1) := by omega
            rw [ha, hb, ih_shift (g - 1) 1 (by omega) (by omega) le_rfl (by omega),
                ih_pow (g - 1) (by omega) (by omega), show 1 + 1 = 2 by omega, h2] at hn
            rw [hn, show 1 + 1 = 2 by omega, h2]; omega
          · by_cases hr_eq2 : r = 2
            · subst hr_eq2
              have h1step : C (2 ^ g + 1) = 2 ^ (g - 1) + 1 := by
                have := ihr 1 (by omega) le_rfl (by omega)
                simpa [h2] using this
              have hn := hrec (2 ^ g + 2) (by omega)
              rw [show 2 ^ g + 2 - 1 = 2 ^ g + 1 by omega,
                  show 2 ^ g + 2 - 2 = 2 ^ g by omega,
                  h1step, h_pow_g] at hn
              have ha : 2 ^ g + 2 - (2 ^ (g - 1) + 1) = 2 ^ (g - 1) + 1 := by omega
              have hb : 2 ^ g + 1 - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 := by omega
              rw [ha, hb, ih_shift (g - 1) 1 (by omega) (by omega) le_rfl (by omega),
                  show 1 + 1 = 2 by omega, h2] at hn
              rw [hn, show 2 + 1 = 3 by omega, h3]; omega
            · have hr3 : 3 ≤ r := by omega
              have hrm1 := ihr (r - 1) (by omega) (by omega) (by omega)
              have hrm2 := ihr (r - 2) (by omega) (by omega) (by omega)
              rw [show r - 1 + 1 = r by omega] at hrm1
              rw [show r - 2 + 1 = r - 1 by omega] at hrm2
              have hn := hrec (2 ^ g + r) (by omega)
              rw [show 2 ^ g + r - 1 = 2 ^ g + (r - 1) by omega,
                  show 2 ^ g + r - 2 = 2 ^ g + (r - 2) by omega,
                  hrm1, hrm2] at hn
              have hdiff_le : ∀ a b, 2 ≤ a → a ≤ b → b ≤ 2 ^ g →
                  a - C a ≤ b - C b := by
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
              have ha_eq : 2 ^ g + r - (2 ^ (g - 1) + C r) = 2 ^ (g - 1) + (r - C r) := by omega
              have hb_eq : 2 ^ g + (r - 1) - (2 ^ (g - 1) + C (r - 1)) =
                  2 ^ (g - 1) + (r - 1 - C (r - 1)) := by omega
              rw [ha_eq, hb_eq] at hn
              rw [ih_shift (g - 1) (r - C r) (by omega) (by omega) h_sa_lo h_sa_hi,
                  ih_shift (g - 1) (r - 1 - C (r - 1)) (by omega) (by omega) h_sb_lo h_sb_hi] at hn
              have hCrp1 := hrec (r + 1) (by omega)
              rw [show r + 1 - 1 = r by omega, show r + 1 - 2 = r - 1 by omega] at hCrp1
              rw [show r - C r + 1 = r + 1 - C r by omega,
                  show r - 1 - C (r - 1) + 1 = r - C (r - 1) by omega] at hn
              omega
      have h_pow_succ : C (2 ^ (g + 1)) = 2 ^ g := by
        by_cases hg1 : g = 1
        · subst hg1; simpa using h4
        have hg2 : 2 ≤ g := by omega
        have hp := two_pow_succ_eq g
        have hp1 := two_pow_pred_mul g (by omega)
        have h4g : 4 ≤ 2 ^ g := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg2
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
            show 2 ^ (g + 1) - 1 - 2 ^ g = 2 ^ g - 1 by omega,
            h_pow_g, h_prev_end] at hn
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
        · have hp := two_pow_succ_eq g
          have hp1 := two_pow_pred_mul g hg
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
              have hr2 : 2 ≤ r := by omega
              have hrlt : r < 2 ^ g := by omega
              rw [show n = 2 ^ g + r by omega, show 2 ^ g + r - 1 = 2 ^ g + (r - 1) by omega,
                  hshift_g r (by omega) hrlt, hshift_g (r - 1) (by omega) (by omega),
                  show r - 1 + 1 = r by omega]
              have hs := ih_step (r + 1) (by omega) (by omega)
              rw [show r + 1 - 1 = r by omega] at hs; omega
      · intro k hk1 hk2
        by_cases hle : k ≤ 2 ^ g
        · exact ih_bnd k hk1 hle
        · have hp := two_pow_succ_eq g
          have hp1 := two_pow_pred_mul g hg
          by_cases hke : k = 2 ^ (g + 1)
          · subst hke; rw [h_pow_succ]; omega
          · let r := k - 2 ^ g
            have hr1 : 1 ≤ r := by omega
            have hrlt : r < 2 ^ g := by omega
            rw [show k = 2 ^ g + r by omega, hshift_g r hr1 hrlt]
            have hb := ih_bnd (r + 1) (by omega) (by omega)
            omega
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
        have hp := two_pow_succ_eq g
        have hp1 := two_pow_pred_mul g hg1
        have hkg : g < 2 ^ g := Nat.lt_two_pow_self
        rw [show 2 ^ (g + 1) - k = 2 ^ g + (2 ^ g - k) by omega,
            hshift g (2 ^ g - k) hg1 (by omega) (by omega),
            show 2 ^ g - k + 1 = 2 ^ g - (k - 1) by omega,
            ih (k - 1) hg1 (by omega)]
        simp only [Nat.add_sub_cancel]; omega
  have hmid_plat : ∀ g k, 2 ≤ g → 1 ≤ k → k < g → C (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2) := by
    intro g k hg hk1 hkg
    have hp := two_pow_pred_mul g (by omega)
    have hp1 := two_pow_sub1 g (by omega)
    have hlt : g - 1 < 2 ^ (g - 1) := Nat.lt_two_pow_self
    rw [show 3 * 2 ^ (g - 1) - k = 2 ^ g + (2 ^ (g - 1) - k) by omega,
        hshift g (2 ^ (g - 1) - k) (by omega) (by omega) (by omega),
        show 2 ^ (g - 1) - k + 1 = 2 ^ (g - 1) - (k - 1) by omega,
        hplat (g - 1) (k - 1) (by omega) (by omega),
        show g - 1 - 1 = g - 2 by omega]
    omega
  have hmid0 : ∀ g, 2 ≤ g → C (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) + 1 := by
    intro g hg
    have hp := two_pow_pred_mul g (by omega)
    have hp1 := two_pow_sub1 g (by omega)
    have hpos : 2 ≤ 2 ^ (g - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 3 * 2 ^ (g - 1) = 2 ^ g + 2 ^ (g - 1) by omega,
        hshift g (2 ^ (g - 1)) (by omega) (by omega) (by omega),
        hshift (g - 1) 1 (by omega) le_rfl (by omega),
        show 1 + 1 = 2 by omega, h2, show g - 1 - 1 = g - 2 by omega]
    omega
  have hmid1 : ∀ g, 3 ≤ g → C (3 * 2 ^ (g - 1) + 1) = 3 * 2 ^ (g - 2) + 2 := by
    intro g hg
    have hp := two_pow_pred_mul g (by omega)
    have hp1 := two_pow_sub1 g (by omega)
    have h4g : 4 ≤ 2 ^ (g - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 3 * 2 ^ (g - 1) + 1 = 2 ^ g + (2 ^ (g - 1) + 1) by omega,
        hshift g (2 ^ (g - 1) + 1) (by omega) (by omega) (by omega),
        show 2 ^ (g - 1) + 1 + 1 = 2 ^ (g - 1) + 2 by omega,
        hshift (g - 1) 2 (by omega) (by omega) (by omega),
        show 2 + 1 = 3 by omega, h3, show g - 1 - 1 = g - 2 by omega]
    omega
  have hdev : ∀ g n, 1 ≤ g → 2 ^ g ≤ n → n < 2 ^ (g + 1) → n ≤ 2 * C n ∧ 2 * C n ≤ n + g := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      intro n hg hn1 hn2
      have hlo : n ≤ 2 * C n := ((hmain (g + 1) (by omega)).2.2.2 n (by omega) (by omega)).1
      refine ⟨hlo, ?_⟩
      by_cases hg1 : g = 1
      · subst hg1
        have : n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl <;> simp [h2, h3]
      have hg2 : 2 ≤ g := by omega
      by_cases heq : n = 2 ^ g
      · subst heq; rw [hpow g hg]
        have hp := two_pow_pred_mul g hg
        omega
      · let r := n - 2 ^ g
        have hr1 : 1 ≤ r := by omega
        have hrlt : r < 2 ^ g := by have := two_pow_succ_eq g; omega
        rw [show n = 2 ^ g + r by omega, hshift g r hg hr1 hrlt]
        have hp := two_pow_pred_mul g hg
        by_cases hrtop : r + 1 = 2 ^ g
        · rw [hrtop, hpow g hg]; omega
        · let j := Nat.log 2 (r + 1)
          have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
          have hjlt : j < g := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega)
          have hjm1 : 2 ^ j ≤ r + 1 := Nat.pow_log_le_self 2 (by omega)
          have hjm2 : r + 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (r + 1)
          have hub := (ih j hjlt (r + 1) hj1 hjm1 hjm2).2
          omega
  -- Teil 9: Exakte Conolly-Palindromie C(2^g - g - j) + C(j + 2) = 2^(g-1)
  have hpal : ∀ g, 2 ≤ g → ∀ j, j ≤ 2 ^ g - g - 2 →
      C (2 ^ g - g - j) + C (j + 2) = 2 ^ (g - 1) := by
    intro g hg
    induction g, hg using Nat.le_induction with
    | base =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; norm_num [h2]
    | succ g hg ih =>
      intro j hj
      have hp := two_pow_succ_eq g
      have hp1 := two_pow_pred_mul g (by omega)
      have hge := ge_add_two_le_two_pow g hg
      have hcase1 : ∀ t, t ≤ 2 ^ g - g - 2 →
          C (2 ^ (g + 1) - (g + 1) - t) + C (t + 2) = 2 ^ g := by
        intro t ht
        have hr1 : 1 ≤ 2 ^ g - g - 1 - t := by omega
        have hrlt : 2 ^ g - g - 1 - t < 2 ^ g := by omega
        rw [show 2 ^ (g + 1) - (g + 1) - t = 2 ^ g + (2 ^ g - g - 1 - t) by omega,
            hshift g (2 ^ g - g - 1 - t) (by omega) hr1 hrlt,
            show 2 ^ g - g - 1 - t + 1 = 2 ^ g - g - t by omega]
        have hih := ih t ht
        omega
      simp only [Nat.add_sub_cancel]
      by_cases h1j : j ≤ 2 ^ g - g - 2
      · exact hcase1 j h1j
      · by_cases h2j : j ≤ 2 ^ g - 2
        · -- Mittelzone: beide Terme liegen im End-Plateau C(2^g - k) = 2^(g-1)
          have hk1 : 2 ^ g - (j + 2) < g := by omega
          have hk2 : j + g + 1 - 2 ^ g < g := by omega
          rw [show j + 2 = 2 ^ g - (2 ^ g - (j + 2)) by omega,
              show 2 ^ (g + 1) - (g + 1) - j = 2 ^ g - (j + g + 1 - 2 ^ g) by omega,
              hplat g (2 ^ g - (j + 2)) (by omega) hk1,
              hplat g (j + g + 1 - 2 ^ g) (by omega) hk2]
          omega
        · -- Spiegelzone: j' = 2^(g+1) - (g+1) - 2 - j liegt in Fall 1
          let j' := 2 ^ (g + 1) - (g + 1) - 2 - j
          have hj' : j' ≤ 2 ^ g - g - 2 := by omega
          have h1eq : 2 ^ (g + 1) - (g + 1) - j = j' + 2 := by omega
          have h2eq : j + 2 = 2 ^ (g + 1) - (g + 1) - j' := by omega
          rw [h1eq, h2eq, add_comm]
          exact hcase1 j' hj'
  exact ⟨hpow, hshift, hstep, hplat, hmid_plat, hmid0, hmid1, hdev, hpal⟩

-- ============================================================================
-- SATZ 2: EXAKTER ERSTE-HÄLFTE-LOCK-IN & SOLITON-PLATEAU VON Q^(1)
-- ============================================================================

/-- **Satz 2 (Exakter Erste-Hälfte-Lock-in & Soliton-Plateau von `Q^{(1)} = K(C)`):**
Für `g ≥ 3` vererben sich aus der Vorgänger-Hälfte `[2^{g-1}, 3·2^{g-2}-1]` und den beiden
Randankern `Q1(2^g - 2) = Q1(2^g - 1) = 2^{g-1}` rein algebraisch:
1. `Q1 (2^g + r) = 2^{g-1} + C (r + 2)` für alle `0 ≤ r ≤ 2^{g-1} - 2` (0 Ausnahmen),
2. `Q1 (2^g + r) = C (2^g + r + 1)` für alle `0 ≤ r ≤ 2^{g-1} - 2` (exakter Conolly-Shift),
3. `Q1 (3·2^{g-1} - 1) = 3·2^{g-2}`,
4. Volles Soliton-Plateau der Länge `g`: `Q1 (3·2^{g-1} - k) = 3·2^{g-2}` für `1 ≤ k ≤ g`. -/
theorem satz2_q1_erste_haelfte_lock_in_und_soliton_plateau
    (Q1 C : ℕ → ℕ) (g : ℕ) (hg : 3 ≤ g)
    (hC1 : C 1 = 1) (hC2 : C 2 = 1)
    (hCrec : ∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2)))
    (hQrec : ∀ n, 2 ^ g ≤ n → n < 3 * 2 ^ (g - 1) →
      Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)))
    (hprev_fh : ∀ r, r ≤ 2 ^ (g - 2) - 2 → Q1 (2 ^ (g - 1) + r) = 2 ^ (g - 2) + C (r + 2))
    (hprev_end : Q1 (3 * 2 ^ (g - 2) - 1) = 3 * 2 ^ (g - 3))
    (hanch1 : Q1 (2 ^ g - 2) = 2 ^ (g - 1))
    (hanch2 : Q1 (2 ^ g - 1) = 2 ^ (g - 1)) :
    (∀ r, r ≤ 2 ^ (g - 1) - 2 → Q1 (2 ^ g + r) = 2 ^ (g - 1) + C (r + 2)) ∧
    (∀ r, r ≤ 2 ^ (g - 1) - 2 → Q1 (2 ^ g + r) = C (2 ^ g + r + 1)) ∧
    Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) ∧
    (∀ k, 1 ≤ k → k ≤ g → Q1 (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2)) := by
  obtain ⟨hCpow, hCshift, hCstep, hCplat, hCmid_plat, _, _, hCdev, _⟩ :=
    satz1_conolly_dyadische_algebra_und_palindromie C hC1 hC2 hCrec
  have hC3 : C 3 = 2 := by have := hCrec 3 le_rfl; simp [hC1, hC2] at this; exact this
  have hp_g := two_pow_pred_mul g (by omega)
  have hp_gm1 := two_pow_sub1 g (by omega)
  have hp_gm2 := two_pow_sub2 g (by omega)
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
      have hs := hCstep (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs; omega
  have hC_ge_half : ∀ k, 1 ≤ k → k ≤ 2 * C k := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1; simp [hC1]
    · let j := Nat.log 2 k
      have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact (hCdev j k hj1 (Nat.pow_log_le_self 2 (by omega))
        (Nat.lt_pow_succ_log_self (by norm_num) k)).1
  have hdiff_mono : ∀ a b, 2 ≤ a → a ≤ b → a - C a ≤ b - C b := by
    intro a b ha hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => simp
    | succ t iht =>
      have h1' := iht (by omega)
      have hs := hCstep (a + t + 1) (by omega)
      have hle1 := hC_le (a + t) (by omega)
      have hle2 := hC_le (a + t + 1) (by omega)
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
        have h0 := hprev_fh 0 (by omega)
        simp only [add_zero, zero_add] at h0
        rw [h0, hCpow (g - 1) (by omega), show g - 1 - 1 = g - 2 by omega] at hn
        simp only [add_zero, zero_add]; omega
      · by_cases hr1 : r = 1
        · subst hr1
          have hq0 : Q1 (2 ^ g) = 2 ^ (g - 1) + 1 := by
            have := ihr 0 (by omega) (by omega); simpa [hC2] using this
          have hn := hQrec (2 ^ g + 1) (by omega) (by omega)
          rw [show 2 ^ g + 1 - 1 = 2 ^ g by omega,
              show 2 ^ g + 1 - 2 = 2 ^ g - 1 by omega,
              hq0, hanch2] at hn
          have ha : 2 ^ g + 1 - (2 ^ (g - 1) + 1) = 2 ^ (g - 1) := by omega
          have hb : 2 ^ g + 1 - 2 ^ (g - 1) = 2 ^ (g - 1) + 1 := by omega
          have h0 := hprev_fh 0 (by omega)
          simp only [add_zero, zero_add] at h0
          rw [ha, hb, h0, hCshift (g - 1) 1 (by omega) le_rfl (by omega),
              show 1 + 1 = 2 by omega, hC2, show g - 1 - 1 = g - 2 by omega] at hn
          rw [hn, show 1 + 2 = 3 by omega, hC3]; omega
        · have hr2 : 2 ≤ r := by omega
          have hq1 := ihr (r - 1) (by omega) (by omega)
          have hq2 := ihr (r - 2) (by omega) (by omega)
          rw [show r - 1 + 2 = r + 1 by omega] at hq1
          rw [show r - 2 + 2 = r by omega] at hq2
          have hn := hQrec (2 ^ g + r) (by omega) (by omega)
          rw [show 2 ^ g + r - 1 = 2 ^ g + (r - 1) by omega,
              show 2 ^ g + r - 2 = 2 ^ g + (r - 2) by omega,
              hq1, hq2] at hn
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
            rw [hCend] at h1'
            have := hC_le (r + 1) (by omega); omega
          have h_sb_lo : 1 ≤ r - C r := by omega
          have h_sb_hi : r - C r < 2 ^ (g - 1) := by omega
          have ha_eq : 2 ^ g + r - (2 ^ (g - 1) + C (r + 1)) = 2 ^ (g - 1) + (r - C (r + 1)) := by omega
          have hb_eq : 2 ^ g + r - (2 ^ (g - 1) + C r) = 2 ^ (g - 1) + (r - C r) := by omega
          rw [ha_eq, hb_eq, hprev_fh (r - C (r + 1)) h_sa_hi,
              hCshift (g - 1) (r - C r) (by omega) h_sb_lo h_sb_hi,
              show g - 1 - 1 = g - 2 by omega] at hn
          have hCrp2 := hCrec (r + 2) (by omega)
          rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega] at hCrp2
          rw [show r - C (r + 1) + 2 = r + 2 - C (r + 1) by omega,
              show r - C r + 1 = r + 1 - C r by omega] at hn
          omega
  have hfh_shift : ∀ r, r ≤ 2 ^ (g - 1) - 2 → Q1 (2 ^ g + r) = C (2 ^ g + r + 1) := by
    intro r hr
    rw [hfh r hr, show 2 ^ g + r + 1 = 2 ^ g + (r + 1) by omega,
        hCshift g (r + 1) (by omega) (by omega) (by omega)]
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
    have hC_mid_prev : C (3 * 2 ^ (g - 2) - 1) = 3 * 2 ^ (g - 3) := by
      simpa [show g - 1 - 1 = g - 2 by omega, show g - 1 - 2 = g - 3 by omega] using
        hCmid_plat (g - 1) 1 (by omega) le_rfl (by omega)
    rw [hq1, hq2, show 3 * 2 ^ (g - 1) - 1 - 3 * 2 ^ (g - 2) = 3 * 2 ^ (g - 2) - 1 by omega,
        hprev_end, hC_mid_prev] at hn
    omega
  have hsol_plat : ∀ k, 1 ≤ k → k ≤ g → Q1 (3 * 2 ^ (g - 1) - k) = 3 * 2 ^ (g - 2) := by
    intro k hk1 hkg
    by_cases hk_eq1 : k = 1
    · subst hk_eq1; exact hend
    · have hlt : g - 1 < 2 ^ (g - 1) := Nat.lt_two_pow_self
      rw [show 3 * 2 ^ (g - 1) - k = 2 ^ g + (2 ^ (g - 1) - k) by omega,
          hfh (2 ^ (g - 1) - k) (by omega),
          show 2 ^ (g - 1) - k + 2 = 2 ^ (g - 1) - (k - 2) by omega,
          hCplat (g - 1) (k - 2) (by omega) (by omega),
          show g - 1 - 1 = g - 2 by omega]
      omega
  exact ⟨hfh, hfh_shift, hend, hsol_plat⟩

-- ============================================================================
-- SATZ 3: ZWEITE-HÄLFTE-REDUKTION, 2-SCHRITT-ANTIKORRELATION & RESET-ATTRAKTOR
-- ============================================================================

/-- **Satz 3 (Zweite-Hälfte-Reduktion, 2-Schritt-Antikorrelations-Blockwand & Reset-Attraktor):**
1. **Teil A (Obergrenze `(U1)` & Endanker `(H4)`):** Unter der unteren Diamantschräge `(C-Right)`
   `k + 2 - 2^g ≤ Q1 k` auf `[3·2^{g-1}, 2^{g+1}-2]` folgen rein algebraisch `Q1 n ≤ 2^g` auf
   `[3·2^{g-1}, 2^{g+1}-1]` sowie `Q1(2^{g+1}-2) = Q1(2^{g+1}-1) = 2^g`.
2. **Teil B (2-Schritt-Antikorrelations-Blockwand `(L1)` mit Marge 3):** Unter `(C-Right)`,
   `(C-Left)` (`Q1 k ≤ k - 3·2^{g-2} + (g - 1)`) und den Vorgänger-Invariants (`Q1 j ≤ 3·2^{g-3}`
   für `j < 3·2^{g-2}`, Vorgänger-Plateau der Länge `g-1` und Vorgänger-Blockwand
   `Q1 j ≥ 3·2^{g-3} + 2` auf `[3·2^{g-2}, 2^g-1]`) folgt per starker Induktion und
   2-Schritt-Antikorrelation `Q1 n ≥ 3·2^{g-2} + 2` für alle `n ∈ [3·2^{g-1}, 2^{g+1}-1]`
   (Widerspruchsmarge 3 im Schritt `k ≥ 3`!).
3. **Teil C (Autonome Rand-Defizit-RG & Selbstheilender Reset-Attraktor):** Exakte
   Rand-Defizit-RG-Gleichung `q_g(k) = q_{g-1}(k - q_g(k+1)) + c_g(k - q_g(k+2))` sowie
   Erhaltung (`L → L`) und automatisches Wachstum (`g-2 → g-1`) des End-Reset-Plateaus. -/
theorem satz3_q1_antikorrelation_blockwand_und_reset_attraktor :
    -- Teil A: (C-Right) ⟹ (U1) und (H4)
    (∀ (Q1 C : ℕ → ℕ) (g : ℕ), 3 ≤ g →
      C 1 = 1 → C 2 = 1 →
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      (∀ m, m < 2 ^ g → Q1 m ≤ 2 ^ (g - 1)) →
      Q1 (2 ^ g - 2) = 2 ^ (g - 1) →
      Q1 (2 ^ g - 1) = 2 ^ (g - 1) →
      (Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) ∧
       Q1 (3 * 2 ^ (g - 1) - 2) = 3 * 2 ^ (g - 2)) →
      (∀ k, 3 * 2 ^ (g - 1) ≤ k → k ≤ 2 ^ (g + 1) - 2 → k + 2 - 2 ^ g ≤ Q1 k) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → Q1 n ≤ 2 ^ g) ∧
      Q1 (2 ^ (g + 1) - 2) = 2 ^ g ∧
      Q1 (2 ^ (g + 1) - 1) = 2 ^ g) ∧
    -- Teil B: 2-Schritt-Antikorrelation ⟹ Soliton-Blockwand (L1) auf [M_g, 2^(g+1)-1]
    (∀ (Q1 C : ℕ → ℕ) (g : ℕ), 4 ≤ g →
      C 1 = 1 → C 2 = 1 →
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      (∀ m, m < 2 ^ g → Q1 m ≤ 2 ^ (g - 1)) →
      Q1 (2 ^ g - 2) = 2 ^ (g - 1) →
      Q1 (2 ^ g - 1) = 2 ^ (g - 1) →
      (Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) ∧
       Q1 (3 * 2 ^ (g - 1) - 2) = 3 * 2 ^ (g - 2)) →
      (∀ j, j < 3 * 2 ^ (g - 2) → Q1 j ≤ 3 * 2 ^ (g - 3)) →
      (∀ j, 1 ≤ j → j ≤ g - 1 → Q1 (3 * 2 ^ (g - 2) - j) = 3 * 2 ^ (g - 3)) →
      (∀ j, 3 * 2 ^ (g - 2) ≤ j → j < 2 ^ g → 3 * 2 ^ (g - 3) + 2 ≤ Q1 j) →
      (∀ k, 3 * 2 ^ (g - 1) ≤ k → k ≤ 2 ^ (g + 1) - 2 → k + 2 - 2 ^ g ≤ Q1 k) →
      (∀ k, 3 * 2 ^ (g - 1) ≤ k → k ≤ 2 ^ (g + 1) - 2 → Q1 k ≤ k - 3 * 2 ^ (g - 2) + (g - 1)) →
      ∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → 3 * 2 ^ (g - 2) + 2 ≤ Q1 n) ∧
    -- Teil C: Autonome Rand-Defizit-RG & Selbstheilender Reset-Attraktor
    ((∀ (C Q1 : ℕ → ℕ) (g k : ℕ), 2 ≤ g → 1 ≤ k → k + 2 < 2 ^ g →
        let n := 2 ^ (g + 1) - k
        let q1 := 2 ^ g - Q1 (n - 1)
        let q2 := 2 ^ g - Q1 (n - 2)
        Q1 (n - 1) ≤ 2 ^ g → Q1 (n - 2) ≤ 2 ^ g →
        q1 ≤ k → q2 ≤ k →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2)) →
        ((2 ^ g : ℤ) - (Q1 n : ℤ)) =
          ((2 ^ (g - 1) : ℤ) - (Q1 (2 ^ g - (k - q1)) : ℤ)) +
          ((2 ^ (g - 1) : ℤ) - (C (2 ^ g - (k - q2)) : ℤ))) ∧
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
          ∀ k, 1 ≤ k → k ≤ g - 1 → Q1 (2 ^ (g + 1) - k) = 2 ^ g))) := by
  have hPartA :
      ∀ (Q1 C : ℕ → ℕ) (g : ℕ), 3 ≤ g →
      C 1 = 1 → C 2 = 1 →
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) →
        Q1 n = Q1 (n - Q1 (n - 1)) + C (n - Q1 (n - 2))) →
      (∀ m, m < 2 ^ g → Q1 m ≤ 2 ^ (g - 1)) →
      Q1 (2 ^ g - 2) = 2 ^ (g - 1) →
      Q1 (2 ^ g - 1) = 2 ^ (g - 1) →
      (Q1 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) ∧
       Q1 (3 * 2 ^ (g - 1) - 2) = 3 * 2 ^ (g - 2)) →
      (∀ k, 3 * 2 ^ (g - 1) ≤ k → k ≤ 2 ^ (g + 1) - 2 → k + 2 - 2 ^ g ≤ Q1 k) →
      (∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → Q1 n ≤ 2 ^ g) ∧
      Q1 (2 ^ (g + 1) - 2) = 2 ^ g ∧
      Q1 (2 ^ (g + 1) - 1) = 2 ^ g := by
    intro Q1 C g hg hC1 hC2 hCrec hQrec hprev_ub hprev_end1 hprev_end2 hplat_pre hslant
    obtain ⟨hCpow, _, hCstep, hCplat, _, _, _, _, _⟩ :=
      satz1_conolly_dyadische_algebra_und_palindromie C hC1 hC2 hCrec
    have hp_g1 := two_pow_succ_eq g
    have hp_g := two_pow_pred_mul g (by omega)
    have hp_gm1 := two_pow_sub1 g (by omega)
    have h8g : 8 ≤ 2 ^ g := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    have hC_mono : ∀ a b, 1 ≤ a → a ≤ b → C a ≤ C b := by
      intro a b ha hab
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction t with
      | zero => simp
      | succ t iht =>
        have h1' := iht (by omega)
        have hs := (hCstep (a + t + 1) (by omega)).1
        rw [show a + t + 1 - 1 = a + t by omega] at hs
        rw [show a + (t + 1) = a + t + 1 by omega]; exact le_trans h1' hs
    have hC_ub : ∀ m, 1 ≤ m → m ≤ 2 ^ g → C m ≤ 2 ^ (g - 1) := by
      intro m hm1 hm2
      calc C m ≤ C (2 ^ g) := hC_mono m (2 ^ g) hm1 hm2
        _ = 2 ^ (g - 1) := hCpow g (by omega)
    have hslant_ext : ∀ k, 3 * 2 ^ (g - 1) - 2 ≤ k → k ≤ 2 ^ (g + 1) - 2 →
        k + 2 - 2 ^ g ≤ Q1 k := by
      intro k hk1 hk2
      by_cases hk : 3 * 2 ^ (g - 1) ≤ k
      · exact hslant k hk hk2
      · have : k = 3 * 2 ^ (g - 1) - 1 ∨ k = 3 * 2 ^ (g - 1) - 2 := by omega
        rcases this with rfl | rfl
        · rw [hplat_pre.1]; omega
        · rw [hplat_pre.2]; omega
    have hub' : ∀ n, 3 * 2 ^ (g - 1) ≤ n → n < 2 ^ (g + 1) → Q1 n ≤ 2 ^ g := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro hn1 hn2
        rw [hQrec n hn1 hn2]
        have hq1_le : Q1 (n - 1) ≤ 2 ^ g := by
          by_cases h1 : 3 * 2 ^ (g - 1) ≤ n - 1
          · exact ihn (n - 1) (by omega) h1 (by omega)
          · have : n - 1 = 3 * 2 ^ (g - 1) - 1 := by omega
            rw [this, hplat_pre.1]; omega
        have hq2_le : Q1 (n - 2) ≤ 2 ^ g := by
          by_cases h2 : 3 * 2 ^ (g - 1) ≤ n - 2
          · exact ihn (n - 2) (by omega) h2 (by omega)
          · have : n - 2 = 3 * 2 ^ (g - 1) - 1 ∨ n - 2 = 3 * 2 ^ (g - 1) - 2 := by omega
            rcases this with heq | heq
            · rw [heq, hplat_pre.1]; omega
            · rw [heq, hplat_pre.2]; omega
        have ha_lt : n - Q1 (n - 1) < 2 ^ g := by
          have := hslant_ext (n - 1) (by omega) (by omega); omega
        have hb_le : n - Q1 (n - 2) ≤ 2 ^ g := by
          have := hslant_ext (n - 2) (by omega) (by omega); omega
        have hb_pos : 1 ≤ n - Q1 (n - 2) := by omega
        have hQa := hprev_ub (n - Q1 (n - 1)) ha_lt
        have hCb := hC_ub (n - Q1 (n - 2)) hb_pos hb_le
        omega
    have hend2 : Q1 (2 ^ (g + 1) - 2) = 2 ^ g := by
      have hn := hQrec (2 ^ (g + 1) - 2) (by omega) (by omega)
      have hq3_ub : Q1 (2 ^ (g + 1) - 3) ≤ 2 ^ g := hub' (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hq3_lb : 2 ^ g - 1 ≤ Q1 (2 ^ (g + 1) - 3) := by
        have := hslant (2 ^ (g + 1) - 3) (by omega) (by omega); omega
      have hq4_ub : Q1 (2 ^ (g + 1) - 4) ≤ 2 ^ g := by
        by_cases h4 : 3 * 2 ^ (g - 1) ≤ 2 ^ (g + 1) - 4
        · exact hub' (2 ^ (g + 1) - 4) h4 (by omega)
        · have : 2 ^ (g + 1) - 4 = 3 * 2 ^ (g - 1) - 1 ∨ 2 ^ (g + 1) - 4 = 3 * 2 ^ (g - 1) - 2 := by omega
          rcases this with heq | heq <;> [rw [heq, hplat_pre.1]; rw [heq, hplat_pre.2]] <;> omega
      have hq4_lb : 2 ^ g - 2 ≤ Q1 (2 ^ (g + 1) - 4) := by
        have := hslant_ext (2 ^ (g + 1) - 4) (by omega) (by omega); omega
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
      have ha : 2 ^ (g + 1) - 1 - 2 ^ g = 2 ^ g - 1 := by omega
      have hq3_ub : Q1 (2 ^ (g + 1) - 3) ≤ 2 ^ g := hub' (2 ^ (g + 1) - 3) (by omega) (by omega)
      have hq3_lb : 2 ^ g - 1 ≤ Q1 (2 ^ (g + 1) - 3) := by
        have := hslant (2 ^ (g + 1) - 3) (by omega) (by omega); omega
      have hb_cases : 2 ^ (g + 1) - 1 - Q1 (2 ^ (g + 1) - 3) = 2 ^ g - 1 ∨
                      2 ^ (g + 1) - 1 - Q1 (2 ^ (g + 1) - 3) = 2 ^ g := by omega
      have hCb : C (2 ^ (g + 1) - 1 - Q1 (2 ^ (g + 1) - 3)) = 2 ^ (g - 1) := by
        rcases hb_cases with hb | hb <;> rw [hb]
        · exact hCplat g 1 (by omega) (by omega)
        · exact hCpow g (by omega)
      rw [hn, ha, hprev_end2, hCb]; omega
    exact ⟨hub', hend2, hend1⟩
  refine ⟨hPartA, ?_, ?_⟩
  · -- Teil B: 2-Schritt-Antikorrelations-Blockwand (L1) mit Marge 3
    intro Q1 C g hg hC1 hC2 hCrec hQrec hprev_ub hprev_end1 hprev_end2 hplat_pre
      hprev_left_ub hprev_plat hprev_wall hslant hleft
    obtain ⟨hub, _, _⟩ := hPartA Q1 C g (by omega) hC1 hC2 hCrec hQrec
      hprev_ub hprev_end1 hprev_end2 hplat_pre hslant
    obtain ⟨_, _, hCstep, _, hCmid_plat, hCmid0, hCmid1, _, _⟩ :=
      satz1_conolly_dyadische_algebra_und_palindromie C hC1 hC2 hCrec
    have hp_g1 := two_pow_succ_eq g
    have hp_g := two_pow_pred_mul g (by omega)
    have hp_gm1 := two_pow_sub1 g (by omega)
    have hp_gm2 := two_pow_sub2 g (by omega)
    have h4gm2 : 4 ≤ 2 ^ (g - 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (g - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hg_lt_pow : g < 2 ^ (g - 1) := by
      have := ge_add_two_le_two_pow (g - 1) (by omega); omega
    have hC_mono : ∀ a b, 1 ≤ a → a ≤ b → C a ≤ C b := by
      intro a b ha hab
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction t with
      | zero => simp
      | succ t iht =>
        have h1' := iht (by omega)
        have hs := (hCstep (a + t + 1) (by omega)).1
        rw [show a + t + 1 - 1 = a + t by omega] at hs
        rw [show a + (t + 1) = a + t + 1 by omega]; exact le_trans h1' hs
    have hC_lip : ∀ a b, 1 ≤ a → a ≤ b → C b ≤ C a + (b - a) := by
      intro a b ha hab
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction t with
      | zero => simp
      | succ t iht =>
        have h1' := iht (by omega)
        have hs := (hCstep (a + t + 1) (by omega)).2
        rw [show a + t + 1 - 1 = a + t by omega] at hs
        rw [show a + (t + 1) = a + t + 1 by omega]; omega
    have hC_Mprev : C (3 * 2 ^ (g - 2)) = 3 * 2 ^ (g - 3) + 1 := by
      simpa [show g - 1 - 1 = g - 2 by omega, show g - 1 - 2 = g - 3 by omega] using
        hCmid0 (g - 1) (by omega)
    have hC_Mprev1 : C (3 * 2 ^ (g - 2) + 1) = 3 * 2 ^ (g - 3) + 2 := by
      simpa [show g - 1 - 1 = g - 2 by omega, show g - 1 - 2 = g - 3 by omega] using
        hCmid1 (g - 1) (by omega)
    -- Vorab: k = 0 (Q1 M_g ≥ V_g + 3) und k = 1 (Q1 (M_g + 1) = V_g + 2)
    have hM0_ge : 3 * 2 ^ (g - 2) + 3 ≤ Q1 (3 * 2 ^ (g - 1)) := by
      have hn := hQrec (3 * 2 ^ (g - 1)) le_rfl (by omega)
      rw [hplat_pre.1, hplat_pre.2,
          show 3 * 2 ^ (g - 1) - 3 * 2 ^ (g - 2) = 3 * 2 ^ (g - 2) by omega] at hn
      have hw := hprev_wall (3 * 2 ^ (g - 2)) le_rfl (by omega)
      rw [hn, hC_Mprev]; omega
    have hM0_le : Q1 (3 * 2 ^ (g - 1)) ≤ 3 * 2 ^ (g - 2) + (g - 1) := by
      have := hleft (3 * 2 ^ (g - 1)) le_rfl (by omega); omega
    have hM1_eq : Q1 (3 * 2 ^ (g - 1) + 1) = 3 * 2 ^ (g - 2) + 2 := by
      have hn := hQrec (3 * 2 ^ (g - 1) + 1) (by omega) (by omega)
      rw [show 3 * 2 ^ (g - 1) + 1 - 1 = 3 * 2 ^ (g - 1) by omega,
          show 3 * 2 ^ (g - 1) + 1 - 2 = 3 * 2 ^ (g - 1) - 1 by omega,
          hplat_pre.1] at hn
      set j := Q1 (3 * 2 ^ (g - 1)) - 3 * 2 ^ (g - 2) - 1
      have hj1 : 1 ≤ j := by omega
      have hjg : j ≤ g - 1 := by omega
      have ha : 3 * 2 ^ (g - 1) + 1 - Q1 (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) - j := by omega
      have hb : 3 * 2 ^ (g - 1) + 1 - 3 * 2 ^ (g - 2) = 3 * 2 ^ (g - 2) + 1 := by omega
      rw [ha, hb, hprev_plat j hj1 hjg, hC_Mprev1] at hn
      omega
    have hM2_ge : 3 * 2 ^ (g - 2) + 2 ≤ Q1 (3 * 2 ^ (g - 1) + 2) := by
      have hn := hQrec (3 * 2 ^ (g - 1) + 2) (by omega) (by omega)
      rw [show 3 * 2 ^ (g - 1) + 2 - 1 = 3 * 2 ^ (g - 1) + 1 by omega,
          show 3 * 2 ^ (g - 1) + 2 - 2 = 3 * 2 ^ (g - 1) by omega,
          hM1_eq] at hn
      set j := Q1 (3 * 2 ^ (g - 1)) - 3 * 2 ^ (g - 2) - 2
      have hj1 : 1 ≤ j := by omega
      have hjg : j < g - 1 := by omega
      have ha : 3 * 2 ^ (g - 1) + 2 - (3 * 2 ^ (g - 2) + 2) = 3 * 2 ^ (g - 2) := by omega
      have hb : 3 * 2 ^ (g - 1) + 2 - Q1 (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) - j := by omega
      have hCb : C (3 * 2 ^ (g - 2) - j) = 3 * 2 ^ (g - 3) := by
        simpa [show g - 1 - 1 = g - 2 by omega, show g - 1 - 2 = g - 3 by omega] using
          hCmid_plat (g - 1) j (by omega) hj1 hjg
      have hw := hprev_wall (3 * 2 ^ (g - 2)) le_rfl (by omega)
      rw [ha, hb, hCb] at hn; omega
    -- Starke Induktion über k = n - 3*2^(g-1)
    have hind : ∀ k, k < 2 ^ (g - 1) → 3 * 2 ^ (g - 2) + 2 ≤ Q1 (3 * 2 ^ (g - 1) + k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro hk_lt
        by_cases hk0 : k = 0
        · subst hk0; simp only [add_zero]; omega
        by_cases hk1 : k = 1
        · subst hk1; omega
        by_cases hk2 : k = 2
        · subst hk2; exact hM2_ge
        have hk3 : 3 ≤ k := by omega
        set n := 3 * 2 ^ (g - 1) + k
        have hn_lo : 3 * 2 ^ (g - 1) ≤ n := by omega
        have hn_hi : n < 2 ^ (g + 1) := by omega
        have hn_rec := hQrec n hn_lo hn_hi
        have hnm1 : n - 1 = 3 * 2 ^ (g - 1) + (k - 1) := by omega
        have hnm2 : n - 2 = 3 * 2 ^ (g - 1) + (k - 2) := by omega
        -- Fallunterscheidung über Q1(n-1) ≤ V_g + k
        by_cases hcase1 : Q1 (n - 1) ≤ 3 * 2 ^ (g - 2) + k
        · -- Fall 1: a_n ≥ M_{g-1}, also Q1(a_n) ≥ V_{g-1} + 2, und C(b_n) ≥ V_{g-1}
          have ha_lo : 3 * 2 ^ (g - 2) ≤ n - Q1 (n - 1) := by omega
          have ha_hi : n - Q1 (n - 1) < 2 ^ g := by
            have := hslant (n - 1) (by omega) (by omega); omega
          have hQa := hprev_wall (n - Q1 (n - 1)) ha_lo ha_hi
          have hlb2 := hleft (n - 2) (by omega) (by omega)
          have hb_lo : 3 * 2 ^ (g - 2) - (g - 3) ≤ n - Q1 (n - 2) := by omega
          have hC_base : C (3 * 2 ^ (g - 2) - (g - 3)) = 3 * 2 ^ (g - 3) := by
            simpa [show g - 1 - 1 = g - 2 by omega, show g - 1 - 2 = g - 3 by omega] using
              hCmid_plat (g - 1) (g - 3) (by omega) (by omega) (by omega)
          have hCb : 3 * 2 ^ (g - 3) ≤ C (n - Q1 (n - 2)) := by
            rw [← hC_base]
            exact hC_mono _ _ (by omega) hb_lo
          rw [hn_rec]; omega
        · -- Fall 2: Q1(n-1) ≥ V_g + k + 1. Per 2-Schritt-Antikorrelation gilt Q1(n-2) ≤ V_g + k - 1!
          have hanti : Q1 (n - 2) ≤ 3 * 2 ^ (g - 2) + k - 1 := by
            by_contra hboth
            push_neg at hboth
            set m := n - 1
            have hm_rec := hQrec m (by omega) (by omega)
            have hm1 : m - 1 = n - 2 := by omega
            have hm2 : m - 2 = 3 * 2 ^ (g - 1) + (k - 3) := by omega
            have ham_lt : m - Q1 (m - 1) < 3 * 2 ^ (g - 2) := by rw [hm1]; omega
            have hQam : Q1 (m - Q1 (m - 1)) ≤ 3 * 2 ^ (g - 3) := hprev_left_ub _ ham_lt
            have hq_m2_ge : 3 * 2 ^ (g - 2) + 2 ≤ Q1 (m - 2) := by
              rw [hm2]; exact ihk (k - 3) (by omega) (by omega)
            have hq_m2_ub : Q1 (m - 2) ≤ 2 ^ g := by
              rw [hm2]; exact hub _ (by omega) (by omega)
            have hbm_pos : 1 ≤ m - Q1 (m - 2) := by omega
            have hbm_ub : m - Q1 (m - 2) ≤ 3 * 2 ^ (g - 2) + (k - 3) := by omega
            have hCbm : C (m - Q1 (m - 2)) ≤ 3 * 2 ^ (g - 3) + k - 2 := by
              by_cases hbm_cmp : m - Q1 (m - 2) ≤ 3 * 2 ^ (g - 2)
              · have := hC_mono _ _ hbm_pos hbm_cmp
                rw [hC_Mprev] at this; omega
              · have := hC_lip (3 * 2 ^ (g - 2)) (m - Q1 (m - 2)) (by omega) (by omega)
                rw [hC_Mprev] at this; omega
            -- Widerspruch mit Marge 3: Q1 m ≤ V_g + k - 2 < V_g + k + 1 ≤ Q1 m!
            omega
          -- Nun liegt a_n im Vorgänger-Plateau (Q1(a_n) = V_{g-1}) und b_n ≥ M_{g-1} + 1 (C(b_n) ≥ V_{g-1} + 2)
          have hlb1 := hleft (n - 1) (by omega) (by omega)
          set j := 3 * 2 ^ (g - 2) - (n - Q1 (n - 1))
          have hj1 : 1 ≤ j := by omega
          have hjg : j ≤ g - 1 := by omega
          have ha_eq : n - Q1 (n - 1) = 3 * 2 ^ (g - 2) - j := by omega
          have hQa : Q1 (n - Q1 (n - 1)) = 3 * 2 ^ (g - 3) := by
            rw [ha_eq]; exact hprev_plat j hj1 hjg
          have hb_lo : 3 * 2 ^ (g - 2) + 1 ≤ n - Q1 (n - 2) := by omega
          have hCb : 3 * 2 ^ (g - 3) + 2 ≤ C (n - Q1 (n - 2)) := by
            rw [← hC_Mprev1]; exact hC_mono _ _ (by omega) hb_lo
          rw [hn_rec, hQa]; omega
    intro n hn1 hn2
    have hk := hind (n - 3 * 2 ^ (g - 1)) (by omega)
    simpa [show 3 * 2 ^ (g - 1) + (n - 3 * 2 ^ (g - 1)) = n by omega] using hk
  · -- Teil C: Rand-Defizit-RG & Selbstheilender Reset-Attraktor
    constructor
    · intro C Q1 g k hg hk hlt n q1 q2 hle1 hle2 hqk1 hqk2 hrec
      have hpow_g1 := two_pow_succ_eq g
      have hpow_g := two_pow_pred_mul g (by omega)
      have ha : n - Q1 (n - 1) = 2 ^ g - (k - q1) := by dsimp only [n, q1] at hle1 hqk1 ⊢; omega
      have hb : n - Q1 (n - 2) = 2 ^ g - (k - q2) := by dsimp only [n, q2] at hle2 hqk2 ⊢; omega
      rw [hrec, ha, hb]
      have hpowZ : (2 ^ g : ℤ) = (2 ^ (g - 1) : ℤ) + (2 ^ (g - 1) : ℤ) := by
        exact_mod_cast (show 2 ^ g = 2 ^ (g - 1) + 2 ^ (g - 1) by omega)
      push_cast; linarith
    · intro C Q1 g L hg hL2 hLg hrec hQprev hCprev hdiam
      have hpow_g1 := two_pow_succ_eq g
      have hpow_g := two_pow_pred_mul g (by omega)
      have hg_lt_pow : g + 2 < 2 ^ g := by
        have := ge_add_two_le_two_pow (g - 1) (by omega); omega
      have hfixed : ∀ k, 1 ≤ k → k ≤ L → Q1 (2 ^ (g + 1) - k) = 2 ^ g := by
        intro k hk1 hkL
        set n := 2 ^ (g + 1) - k
        have hn3 : 3 ≤ n := by omega
        have hd1 := hdiam (n - 1) (by omega) (by omega)
        have hd2 := hdiam (n - 2) (by omega) (by omega)
        have ha_lo : 2 ^ g - L ≤ n - Q1 (n - 1) := by omega
        have ha_hi : n - Q1 (n - 1) ≤ 2 ^ g - 1 := by omega
        have hb_lo : 2 ^ g - (g - 1) ≤ n - Q1 (n - 2) := by omega
        have hb_hi : n - Q1 (n - 2) ≤ 2 ^ g := by omega
        rw [hrec n hn3, hQprev _ ha_lo ha_hi, hCprev _ hb_lo hb_hi]; omega
      refine ⟨hfixed, ?_⟩
      intro hLeq hQstep hlb1 hlb2 hub2 k hk1 hk_le
      by_cases hkL : k ≤ L
      · exact hfixed k hk1 hkL
      · have hkeq : k = g - 1 := by omega
        subst hkeq
        set n := 2 ^ (g + 1) - (g - 1)
        have hn3 : 3 ≤ n := by omega
        rw [hrec n hn3,
            show n - 1 = 2 ^ (g + 1) - g by omega,
            show n - 2 = 2 ^ (g + 1) - g - 1 by omega]
        have ha_lo : 2 ^ g - L ≤ n - Q1 (2 ^ (g + 1) - g) := by omega
        have ha_hi : n - Q1 (2 ^ (g + 1) - g) ≤ 2 ^ g - 1 := by omega
        have hb_lo : 2 ^ g - (g - 1) ≤ n - Q1 (2 ^ (g + 1) - g - 1) := by omega
        have hb_hi : n - Q1 (2 ^ (g + 1) - g - 1) ≤ 2 ^ g := by omega
        rw [hQprev _ ha_lo ha_hi, hCprev _ hb_lo hb_hi]; omega

-- ============================================================================
-- SATZ 4: VIERTEL-EINBETTUNG Q^(1) ↪ Q^(2) & QUADRATISCHER SOLITON-SCHOCK
-- ============================================================================

/-- **Satz 4 (Dyadische Viertel-Einbettung `Q^{(1)} ↪ Q^{(2)}` & Quadratischer Soliton-Schock):**
1. **Teil A (Exakte Viertel-Einbettung, scharf ab `g ≥ 5`):** Mit `N_g = 5·2^{g-2} - 3` und
   `W_g = 5·2^{g-3}` gilt für alle `1 ≤ s ≤ 2^{g-2} - 1` exakt
   `Q2 (N_g + s) = W_g + Q1 s` (vererbt aus `g - 1`, dem Erste-Hälfte-Lock-in von `Q1`,
   Conollys Block-Shift und den zwei Startankern `s = 1, 2`).
2. **Teil B (Quadratischer Soliton-Schock, `g ≥ 4`):** Aus dem Vorgänger-Schock
   `Q2(3·2^{g-2}) = 3·2^{g-3} + C(g-2, 2) + 1` und `Q1(3·2^{g-2}) = 3·2^{g-3} + (g-2)` folgt
   `Q2(3·2^{g-1}) = 3·2^{g-2} + C(g-1, 2) + 1`. -/
theorem satz4_q2_viertel_einbettung_und_quadratischer_soliton_schock :
    -- Teil A: Exakte Viertel-Einbettung Q^(1) ↪ Q^(2) (scharf ab g ≥ 5)
    (∀ (C Q1 Q2 : ℕ → ℕ) (g : ℕ), 5 ≤ g →
      C 1 = 1 → C 2 = 1 →
      (∀ n, 3 ≤ n → C n = C (n - C (n - 1)) + C (n - 1 - C (n - 2))) →
      Q1 1 = 1 → Q1 2 = 1 →
      (∀ s, 3 ≤ s → s ≤ 2 ^ (g - 2) - 1 →
        Q1 s = Q1 (s - Q1 (s - 1)) + C (s - Q1 (s - 2))) →
      (∀ k, 1 ≤ k → k ≤ 2 ^ (g - 2) - 2 → 1 ≤ Q1 k ∧ Q1 k ≤ k) →
      (∀ k, 2 ^ (g - 3) ≤ k → k ≤ 2 ^ (g - 2) - 2 → k + 2 - 2 ^ (g - 3) ≤ Q1 k) →
      (∀ r, r ≤ 2 ^ (g - 2) - 2 → Q1 (2 ^ (g - 1) + r) = 2 ^ (g - 2) + C (r + 2)) →
      (∀ s, 3 ≤ s → s ≤ 2 ^ (g - 2) - 1 →
        Q2 (5 * 2 ^ (g - 2) - 3 + s) =
          Q2 (5 * 2 ^ (g - 2) - 3 + s - Q2 (5 * 2 ^ (g - 2) - 3 + s - 1)) +
          Q1 (5 * 2 ^ (g - 2) - 3 + s - Q2 (5 * 2 ^ (g - 2) - 3 + s - 2))) →
      (∀ t, 1 ≤ t → t ≤ 2 ^ (g - 3) - 1 →
        Q2 (5 * 2 ^ (g - 3) - 3 + t) = 5 * 2 ^ (g - 4) + Q1 t) →
      Q2 (5 * 2 ^ (g - 2) - 3 + 1) = 5 * 2 ^ (g - 3) + 1 →
      Q2 (5 * 2 ^ (g - 2) - 3 + 2) = 5 * 2 ^ (g - 3) + 1 →
      ∀ s, 1 ≤ s → s ≤ 2 ^ (g - 2) - 1 →
        Q2 (5 * 2 ^ (g - 2) - 3 + s) = 5 * 2 ^ (g - 3) + Q1 s) ∧
    -- Teil B: Quadratischer Soliton-Schock Q2(3·2^{g-1}) = 3·2^{g-2} + C(g-1, 2) + 1
    (∀ (Q1 Q2 : ℕ → ℕ) (g : ℕ), 4 ≤ g →
      Q2 (3 * 2 ^ (g - 1)) =
        Q2 (3 * 2 ^ (g - 1) - Q2 (3 * 2 ^ (g - 1) - 1)) +
        Q1 (3 * 2 ^ (g - 1) - Q2 (3 * 2 ^ (g - 1) - 2)) →
      Q2 (3 * 2 ^ (g - 1) - 1) = 3 * 2 ^ (g - 2) →
      Q2 (3 * 2 ^ (g - 1) - 2) = 3 * 2 ^ (g - 2) →
      Q2 (3 * 2 ^ (g - 2)) = 3 * 2 ^ (g - 3) + Nat.choose (g - 2) 2 + 1 →
      Q1 (3 * 2 ^ (g - 2)) = 3 * 2 ^ (g - 3) + (g - 2) →
      Q2 (3 * 2 ^ (g - 1)) = 3 * 2 ^ (g - 2) + Nat.choose (g - 1) 2 + 1) := by
  constructor
  · intro C Q1 Q2 g hg hC1 hC2 hCrec hQ1_1 hQ1_2 hQ1_rec hQ1_bnd hQ1_slant
      hQ1_fh hQ2_rec hQ2_prev hanch1 hanch2 s
    obtain ⟨_, hCshift, _, _, _, _, _, _, _⟩ :=
      satz1_conolly_dyadische_algebra_und_palindromie C hC1 hC2 hCrec
    have hp1 := two_pow_sub1 g (by omega)
    have hp2 := two_pow_sub2 g (by omega)
    have hp3 := two_pow_sub3 g (by omega)
    have h2gm4 : 2 ≤ 2 ^ (g - 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (g - 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    induction s using Nat.strong_induction_on with
    | h s ihs =>
      intro hs1 hs_hi
      by_cases h1 : s = 1
      · subst h1; rw [hQ1_1]; exact hanch1
      by_cases h2 : s = 2
      · subst h2; rw [hQ1_2]; exact hanch2
      have hs3 : 3 ≤ s := by omega
      have hq1 := ihs (s - 1) (by omega) (by omega) (by omega)
      have hq2 := ihs (s - 2) (by omega) (by omega) (by omega)
      have hn := hQ2_rec s hs3 hs_hi
      rw [show 5 * 2 ^ (g - 2) - 3 + s - 1 = 5 * 2 ^ (g - 2) - 3 + (s - 1) by omega,
          show 5 * 2 ^ (g - 2) - 3 + s - 2 = 5 * 2 ^ (g - 2) - 3 + (s - 2) by omega,
          hq1, hq2] at hn
      have hb1 := hQ1_bnd (s - 1) (by omega) (by omega)
      have hb2 := hQ1_bnd (s - 2) (by omega) (by omega)
      -- Linke Adresse: t_a = s - Q1(s-1) ∈ [1, 2^(g-3) - 1]
      have hta_lo : 1 ≤ s - Q1 (s - 1) := by omega
      have hta_hi : s - Q1 (s - 1) ≤ 2 ^ (g - 3) - 1 := by
        by_cases hcmp : s - 1 < 2 ^ (g - 3)
        · omega
        · have := hQ1_slant (s - 1) (by omega) (by omega); omega
      -- Rechte Adresse: t_b = s - Q1(s-2) ∈ [2, 2^(g-3)]
      have htb_lo : 2 ≤ s - Q1 (s - 2) := by omega
      have htb_hi : s - Q1 (s - 2) ≤ 2 ^ (g - 3) := by
        by_cases hcmp : s - 2 < 2 ^ (g - 3)
        · omega
        · have := hQ1_slant (s - 2) (by omega) (by omega); omega
      have ha_eq : 5 * 2 ^ (g - 2) - 3 + s - (5 * 2 ^ (g - 3) + Q1 (s - 1)) =
          5 * 2 ^ (g - 3) - 3 + (s - Q1 (s - 1)) := by omega
      have hb_eq : 5 * 2 ^ (g - 2) - 3 + s - (5 * 2 ^ (g - 3) + Q1 (s - 2)) =
          2 ^ (g - 1) + (2 ^ (g - 3) - 3 + (s - Q1 (s - 2))) := by omega
      rw [ha_eq, hb_eq, hQ2_prev (s - Q1 (s - 1)) hta_lo hta_hi,
          hQ1_fh (2 ^ (g - 3) - 3 + (s - Q1 (s - 2))) (by omega),
          show 2 ^ (g - 3) - 3 + (s - Q1 (s - 2)) + 2 = 2 ^ (g - 3) + (s - Q1 (s - 2) - 1) by omega,
          hCshift (g - 3) (s - Q1 (s - 2) - 1) (by omega) (by omega) (by omega),
          show s - Q1 (s - 2) - 1 + 1 = s - Q1 (s - 2) by omega,
          show g - 3 - 1 = g - 4 by omega] at hn
      have hQ1s := hQ1_rec s hs3 hs_hi
      rw [hn, hQ1s]
      omega
  · intro Q1 Q2 g hg hrec hp1 hp2 hQ2p hQ1p
    have hpow := two_pow_sub1 g (by omega)
    have hpow2 := two_pow_sub2 g (by omega)
    rw [hrec, hp1, hp2,
        show 3 * 2 ^ (g - 1) - 3 * 2 ^ (g - 2) = 3 * 2 ^ (g - 2) by omega,
        hQ2p, hQ1p]
    have hch : Nat.choose (g - 1) 2 = Nat.choose (g - 2) 2 + (g - 2) := by
      have hg1 : g - 1 = (g - 2) + 1 := by omega
      rw [hg1, Nat.choose_succ_succ, Nat.choose_one_right]; ring
    omega

-- ============================================================================
-- SATZ 5: SCHARFE KAUSALE RECHTS-TIEFEN-KOINZIDENZ DES OPERATOR-TURMS
-- ============================================================================

/-- Scharfe kausale Rechts-Tiefe `dR_causal Q L hleg n` mit Basis `0` auf `[0..L]`
(genau 1 Stufe schärfer als `tauL`):
`dR_causal n = 0` für `n ≤ L`, und `max (dR_causal (n-1)) (1 + dR_causal (n - Q(n-2)))` für `n > L`. -/
def dR_causal (Q : ℕ → ℕ) (L : ℕ)
    (hleg : ∀ n, L < n → Q (n - 2) < n ∧ 1 ≤ Q (n - 2)) (n : ℕ) : ℕ :=
  if h : n ≤ L then 0
  else
    max (dR_causal Q L hleg (n - 1)) (1 + dR_causal Q L hleg (n - Q (n - 2)))
termination_by n
decreasing_by
  · omega
  · have := (hleg n (by omega)).2; omega

private lemma dR_causal_mono (Q : ℕ → ℕ) (L : ℕ)
    (hleg : ∀ n, L < n → Q (n - 2) < n ∧ 1 ≤ Q (n - 2)) :
    ∀ a b, a ≤ b → dR_causal Q L hleg a ≤ dR_causal Q L hleg b := by
  intro a b hab
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := ih (by omega)
    by_cases hL : a + (t + 1) ≤ L
    · have haL : a ≤ L := by omega
      rw [dR_causal, dif_pos haL, dR_causal, dif_pos hL]
    · have hstep : dR_causal Q L hleg (a + t) ≤ dR_causal Q L hleg (a + (t + 1)) := by
        conv_rhs => rw [dR_causal]
        simp only [hL, ↓reduceDIte]
        rw [show a + (t + 1) - 1 = a + t by omega]
        exact le_max_left _ _
      exact le_trans h1 hstep

/-- **Satz 5 (Scharfe kausale Rechts-Tiefen-Koinzidenz des Operator-Turms `K^m`):**
Für jedes Startpräfix `[0..L]` (`L ≥ 2`), jede legale Lösung `Q` oberhalb `L` und jeden
Operator-Turm `Qm : ℕ → ℕ → ℕ` mit `Qm m n = Q n` für `n ≤ L` (`∀ m ≥ 0`) und
`Qm (m+1) n = Qm (m+1) (n - Qm (m+1) (n-1)) + Qm m (n - Qm (m+1) (n-2))` für `n > L` gilt:
1. `dR_causal Q L hleg n = 0 ↔ n ≤ L`,
2. **`∀ m n, dR_causal Q L hleg n ≤ m → Qm m n = Q n`**!
Dies korrigiert sowohl die Heuristik `n ≤ 3·2^m` (bricht bei `m = 9`) als auch die reine
DAG-Rechtstiefe (bricht bei `m = 12`). -/
theorem satz5_turm_kausale_rechtstiefen_koinzidenz
    (Q : ℕ → ℕ) (Qm : ℕ → ℕ → ℕ) (L : ℕ) (hL : 2 ≤ L)
    (hleg : ∀ n, L < n → Q (n - 2) < n ∧ 1 ≤ Q (n - 2))
    (hleg1 : ∀ n, L < n → Q (n - 1) < n ∧ 1 ≤ Q (n - 1))
    (hQrec : ∀ n, L < n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hPref : ∀ m n, n ≤ L → Qm m n = Q n)
    (hKrec : ∀ m n, L < n →
      Qm (m + 1) n = Qm (m + 1) (n - Qm (m + 1) (n - 1)) + Qm m (n - Qm (m + 1) (n - 2))) :
    (∀ n, dR_causal Q L hleg n = 0 ↔ n ≤ L) ∧
    (∀ m n, dR_causal Q L hleg n ≤ m → Qm m n = Q n) := by
  have hzero : ∀ n, dR_causal Q L hleg n = 0 ↔ n ≤ L := by
    intro n
    constructor
    · intro h0
      by_contra hgt
      rw [dR_causal, dif_neg hgt] at h0
      have : 1 ≤ max (dR_causal Q L hleg (n - 1)) (1 + dR_causal Q L hleg (n - Q (n - 2))) := by
        exact le_trans (by omega) (le_max_right _ _)
      omega
    · intro hle
      rw [dR_causal, dif_pos hle]
  refine ⟨hzero, ?_⟩
  intro m
  induction m with
  | zero =>
    intro n hle
    have hnL : n ≤ L := (hzero n).mp (Nat.eq_zero_of_le_zero hle)
    exact hPref 0 n hnL
  | succ m' ih_m =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih_n =>
      intro hd
      by_cases hnL : n ≤ L
      · exact hPref (m' + 1) n hnL
      · have hd_unfold :
            max (dR_causal Q L hleg (n - 1)) (1 + dR_causal Q L hleg (n - Q (n - 2))) ≤ m' + 1 := by
          rwa [dR_causal, dif_neg hnL] at hd
        have hd_nm1 : dR_causal Q L hleg (n - 1) ≤ m' + 1 := le_trans (le_max_left _ _) hd_unfold
        have hd_nm2 : dR_causal Q L hleg (n - 2) ≤ m' + 1 :=
          le_trans (dR_causal_mono Q L hleg (n - 2) (n - 1) (by omega)) hd_nm1
        have hd_b : dR_causal Q L hleg (n - Q (n - 2)) ≤ m' := by
          have := le_trans (le_max_right _ _) hd_unfold; omega
        have h1 : Qm (m' + 1) (n - 1) = Q (n - 1) := ih_n (n - 1) (by omega) hd_nm1
        have h2 : Qm (m' + 1) (n - 2) = Q (n - 2) := ih_n (n - 2) (by omega) hd_nm2
        have ha_lt : n - Q (n - 1) < n := by have := (hleg1 n (by omega)).2; omega
        have hd_a : dR_causal Q L hleg (n - Q (n - 1)) ≤ m' + 1 :=
          le_trans (dR_causal_mono Q L hleg _ n (le_of_lt ha_lt)) hd
        have h3 : Qm (m' + 1) (n - Q (n - 1)) = Q (n - Q (n - 1)) := ih_n _ ha_lt hd_a
        have h4 : Qm m' (n - Q (n - 2)) = Q (n - Q (n - 2)) := ih_m _ hd_b
        rw [hKrec m' n (by omega), h1, h2, h3, h4, ← hQrec n (by omega)]

-- ============================================================================
-- SATZ 6: EXAKTE PRÄFIX-KONVERGENZ & UNBEDINGTE GLOBALE TURM-ÄQUIVALENZ
-- ============================================================================

/-- **Satz 6 (Exakte kausale Präfix-Konvergenz & Unbedingte globale Turm-Äquivalenz):**
1. **Ein-Schritt-Konvergenz:** Stimmt `u` auf `[1..N]` mit einer legalen Lösung `Q` überein,
   so stimmt `v = K(u)` auf `[1..M]` mit `Q` überein für jedes `M`, für das
   `∀ k ∈ [3..M], k - Q(k - 2) ≤ N`.
2. **Unbedingte globale Turm-Äquivalenz für Erdős #422(A):** Existiert für eine beliebige
   Startfolge `u_0` (mit `u_0 1 = u_0 2 = 1`) die legale Turm-Familie `T : ℕ → ℕ → ℕ` auf dem
   kausalen Dreieck `n ≤ m + 3`, dann existiert eine globale legale Lösung `Q` der klassischen
   Hofstadter-Rekursion mit `Q 1 = Q 2 = 1` und `T m n = Q n` für alle `1 ≤ n ≤ m + 2`. -/
theorem satz6_turm_praefix_konvergenz_und_globale_aequivalenz :
    (∀ (Q u v : ℕ → ℕ) (N M : ℕ),
      2 ≤ N →
      (∀ k, 1 ≤ k → k ≤ N → u k = Q k) →
      v 1 = Q 1 → v 2 = Q 2 →
      (∀ k, 3 ≤ k → k ≤ M → 1 ≤ Q (k - 1) ∧ Q (k - 1) < k ∧ 1 ≤ Q (k - 2) ∧ Q (k - 2) < k) →
      (∀ k, 3 ≤ k → k ≤ M → Q k = Q (k - Q (k - 1)) + Q (k - Q (k - 2))) →
      (∀ k, 3 ≤ k → k ≤ M → v k = v (k - v (k - 1)) + u (k - v (k - 2))) →
      (∀ k, 3 ≤ k → k ≤ M → k - Q (k - 2) ≤ N) →
      ∀ k, 1 ≤ k → k ≤ M → v k = Q k) ∧
    (∀ (T : ℕ → ℕ → ℕ),
      (∀ m, T m 1 = 1 ∧ T m 2 = 1) →
      (∀ m n, 3 ≤ n → n ≤ m + 3 →
        1 ≤ T (m + 1) (n - 1) ∧ T (m + 1) (n - 1) < n ∧
        1 ≤ T (m + 1) (n - 2) ∧ T (m + 1) (n - 2) < n ∧
        T (m + 1) n = T (m + 1) (n - T (m + 1) (n - 1)) + T m (n - T (m + 1) (n - 2))) →
      ∃ Q : ℕ → ℕ,
        Q 1 = 1 ∧ Q 2 = 1 ∧
        (∀ n, 3 ≤ n → 1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n) ∧
        (∀ n, 3 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) ∧
        (∀ m n, 1 ≤ n → n ≤ m + 2 → T m n = Q n)) := by
  constructor
  · intro Q u v N M hN hu hv1 hv2 hQleg hQrec hvrec hbound k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hkM
      match k with
      | 0 => omega
      | 1 => exact hv1
      | 2 => exact hv2
      | n + 3 =>
        have hleg := hQleg (n + 3) (by omega) hkM
        have h1 : v (n + 2) = Q (n + 2) := ih (n + 2) (by omega) (by omega) (by omega)
        have h2 : v (n + 1) = Q (n + 1) := ih (n + 1) (by omega) (by omega) (by omega)
        have ha_lt : n + 3 - Q (n + 2) < n + 3 := by
          have : n + 3 - 1 = n + 2 := by omega
          rw [this] at hleg; omega
        have ha_pos : 1 ≤ n + 3 - Q (n + 2) := by
          have : n + 3 - 1 = n + 2 := by omega
          rw [this] at hleg; omega
        have hb_pos : 1 ≤ n + 3 - Q (n + 1) := by
          have : n + 3 - 2 = n + 1 := by omega
          rw [this] at hleg; omega
        have hb_le : n + 3 - Q (n + 1) ≤ N := by
          have := hbound (n + 3) (by omega) hkM
          simpa [show n + 3 - 2 = n + 1 by omega] using this
        have hva : v (n + 3 - Q (n + 2)) = Q (n + 3 - Q (n + 2)) :=
          ih _ ha_lt ha_pos (by omega)
        have hub : u (n + 3 - Q (n + 1)) = Q (n + 3 - Q (n + 1)) :=
          hu _ hb_pos hb_le
        have hvr := hvrec (n + 3) (by omega) hkM
        have hQr := hQrec (n + 3) (by omega) hkM
        rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at hvr hQr
        rw [hvr, h1, h2, hva, hub, hQr]
  · intro T hinit hstep
    have hstab : ∀ n, 1 ≤ n → ∀ m, n ≤ m + 2 → T m n = T (n - 2) n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn1 m hm
        match n with
        | 0 => omega
        | 1 => rw [(hinit m).1, (hinit 0).1]
        | 2 => rw [(hinit m).2, (hinit 0).2]
        | k + 3 =>
          have hm1 : 1 ≤ m := by omega
          have hs_m := hstep (m - 1) (k + 3) (by omega) (by omega)
          have hs_0 := hstep k (k + 3) (by omega) (by omega)
          rw [show m - 1 + 1 = m by omega,
              show k + 3 - 1 = k + 2 by omega,
              show k + 3 - 2 = k + 1 by omega] at hs_m
          rw [show k + 3 - 1 = k + 2 by omega,
              show k + 3 - 2 = k + 1 by omega] at hs_0
          have hq1 : T m (k + 2) = T (k + 1) (k + 2) := by
            rw [ih (k + 2) (by omega) (by omega) m (by omega),
                ih (k + 2) (by omega) (by omega) (k + 1) (by omega)]
          have hq2 : T m (k + 1) = T (k + 1) (k + 1) := by
            rw [ih (k + 1) (by omega) (by omega) m (by omega),
                ih (k + 1) (by omega) (by omega) (k + 1) (by omega)]
          have ha_lt : k + 3 - T (k + 1) (k + 2) < k + 3 := by omega
          have ha_pos : 1 ≤ k + 3 - T (k + 1) (k + 2) := by omega
          have hb_lt : k + 3 - T (k + 1) (k + 1) < k + 3 := by omega
          have hb_pos : 1 ≤ k + 3 - T (k + 1) (k + 1) := by omega
          have hva : T m (k + 3 - T (k + 1) (k + 2)) = T (k + 1) (k + 3 - T (k + 1) (k + 2)) := by
            rw [ih _ ha_lt ha_pos m (by omega), ih _ ha_lt ha_pos (k + 1) (by omega)]
          have hvb : T (m - 1) (k + 3 - T (k + 1) (k + 1)) = T k (k + 3 - T (k + 1) (k + 1)) := by
            rw [ih _ hb_lt hb_pos (m - 1) (by omega), ih _ hb_lt hb_pos k (by omega)]
          rw [show k + 3 - 2 = k + 1 by omega]
          rw [hs_m.2.2.2.2, hq1, hq2, hva, hvb, ← hs_0.2.2.2.2]
    refine ⟨fun n => T (n - 2) n, (hinit 0).1, (hinit 0).2, ?_, ?_, ?_⟩
    · intro n hn
      have hs := hstep (n - 3) n hn (by omega)
      rw [show n - 3 + 1 = n - 2 by omega] at hs
      have h1 : T (n - 2) (n - 1) = T (n - 1 - 2) (n - 1) :=
        hstab (n - 1) (by omega) (n - 2) (by omega)
      have h2 : T (n - 2) (n - 2) = T (n - 2 - 2) (n - 2) :=
        hstab (n - 2) (by omega) (n - 2) (by omega)
      dsimp only
      rw [← h1, ← h2]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
    · intro n hn
      have hs := hstep (n - 3) n hn (by omega)
      rw [show n - 3 + 1 = n - 2 by omega] at hs
      have h1 : T (n - 2) (n - 1) = T (n - 1 - 2) (n - 1) :=
        hstab (n - 1) (by omega) (n - 2) (by omega)
      have h2 : T (n - 2) (n - 2) = T (n - 2 - 2) (n - 2) :=
        hstab (n - 2) (by omega) (n - 2) (by omega)
      have ha_pos : 1 ≤ n - T (n - 2) (n - 1) := by omega
      have hb_pos : 1 ≤ n - T (n - 2) (n - 2) := by omega
      have hva : T (n - 2) (n - T (n - 2) (n - 1)) =
          T ((n - T (n - 2) (n - 1)) - 2) (n - T (n - 2) (n - 1)) :=
        hstab _ ha_pos (n - 2) (by omega)
      have hvb : T (n - 3) (n - T (n - 2) (n - 2)) =
          T ((n - T (n - 2) (n - 2)) - 2) (n - T (n - 2) (n - 2)) :=
        hstab _ hb_pos (n - 3) (by omega)
      dsimp only
      rw [hs.2.2.2.2, hva, hvb, h1, h2]
    · intro m n hn1 hnm
      exact hstab n hn1 m hnm

-- ============================================================================
-- SATZ 7: UNIVERSELLE QUIETMOD_q-INVARIANZ & STUFE-1-INSTABILITÄTSBAND
-- ============================================================================

/-- Nenner-Polynom `D(u) = |1 + ½ e^{iθ} + ½ e^{2iθ}|² = 2u² + 3/2 u + 1/2` mit `u = cos θ`
(Grundschranke `D(u) ≥ 7/32` aus Modul 30 Satz 2). -/
noncomputable def denomQuiet (u : ℝ) : ℝ :=
  2 * u ^ 2 + (3 / 2 : ℝ) * u + (1 / 2 : ℝ)

/-- **Satz 7 (Universelle `QuietMod_q`-Invarianz & Stufe-1-Instabilitätsband):**
1. **Universelle `q ∣ Q`-Invarianz (`∀ q ≥ 2`):** Sowohl für die klassische Hofstadter-Rekursion
   als auch für den 1-Schritt-Operator `v = K(u)` gilt auf dem Teilbarkeits-Unterraum `q ∣ ·`:
   exakte Restklassen-Entkopplung `(n - a) % q = n % q` für beide Elternadressen und Erhaltung
   der Teilbarkeit `q ∣ Q n` bzw. `q ∣ v n`.
2. **Stufe-1-Instabilitätsband & minimaler algebraischer Zeuge (`q = 10, j = 3`):**
   Über dem bekannten Nenner `D(u) = 2u² + 3/2 u + 1/2 ≥ 7/32` (Modul 30 Satz 2) gilt die exakte
   Faktorisierung `D(u) - 1/4 = ¼ (4u + 1)(2u + 1)`. Folglich ist das Stufe-1-Operator-Eigenwert-
   quadrat `|λ^{(1)}|² = 1/(4 D(u)) > 1` (und `|λ_Q|² = 1/D(u) > 4`) exakt auf dem offenen Band
   `u ∈ (-1/2, -1/4)` mit scharfem Maximum `8/7` bei `u = -3/8`. Der minimale algebraische Zeuge
   `u10 = (1 - √5)/4 = cos(3π/5)` (`q = 10, j = 3`) liegt im Band und erfüllt exakt
   `D(u10) = (13 - 5√5)/8` sowie `|λ^{(1)}|² = (13 + 5√5)/22 > 1`. -/
theorem satz7_universelle_quiet_mod_q_invarianz_und_stufe1_instabilitaetsband :
    -- Teil 1a: Universelle QuietMod_q-Invarianz für klassisches Q
    (∀ (Q : ℕ → ℕ) (q n : ℕ), 2 ≤ q → 3 ≤ n →
      1 ≤ Q (n - 1) → Q (n - 1) < n →
      1 ≤ Q (n - 2) → Q (n - 2) < n →
      (∀ k < n, q ∣ Q k) →
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)) →
      (n - Q (n - 1)) % q = n % q ∧
      (n - Q (n - 2)) % q = n % q ∧
      q ∣ Q n) ∧
    -- Teil 1b: Universelle QuietMod_q-Invarianz für den 1-Schritt-Operator v = K(u)
    (∀ (u v : ℕ → ℕ) (q n : ℕ), 2 ≤ q → 3 ≤ n →
      1 ≤ v (n - 1) → v (n - 1) < n →
      1 ≤ v (n - 2) → v (n - 2) < n →
      (∀ k < n, q ∣ v k) →
      (∀ k < n, q ∣ u k) →
      v n = v (n - v (n - 1)) + u (n - v (n - 2)) →
      (n - v (n - 1)) % q = n % q ∧
      (n - v (n - 2)) % q = n % q ∧
      q ∣ v n) ∧
    -- Teil 2: Exaktes Stufe-1-Instabilitätsband & minimaler algebraischer Zeuge u10 = (1 - √5)/4
    ((∀ u : ℝ, 7 / 32 ≤ denomQuiet u ∧
        denomQuiet u - 1 / 4 = (1 / 4 : ℝ) * (4 * u + 1) * (2 * u + 1)) ∧
     (∀ u : ℝ, denomQuiet u < 1 / 4 ↔ -(1 / 2 : ℝ) < u ∧ u < -(1 / 4 : ℝ)) ∧
     (∀ u : ℝ, denomQuiet u < 1 / 4 →
        1 < 1 / (4 * denomQuiet u) ∧ 4 < 1 / denomQuiet u) ∧
     (denomQuiet (-(3 / 8 : ℝ)) = 7 / 32 ∧ 1 / (4 * denomQuiet (-(3 / 8 : ℝ))) = 8 / 7) ∧
     (let u10 : ℝ := (1 - Real.sqrt 5) / 4;
      -(1 / 2 : ℝ) < u10 ∧ u10 < -(1 / 4 : ℝ) ∧
      denomQuiet u10 = (13 - 5 * Real.sqrt 5) / 8 ∧
      1 / (4 * denomQuiet u10) = (13 + 5 * Real.sqrt 5) / 22 ∧
      1 < 1 / (4 * denomQuiet u10))) := by
  have hmod_sub : ∀ (q n a : ℕ), a < n → q ∣ a → (n - a) % q = n % q := by
    intro q n a hlt hdvd
    rcases hdvd with ⟨t, rfl⟩
    have hEq : n = (n - q * t) + q * t := by omega
    conv_rhs => rw [hEq]
    rw [Nat.add_mul_mod_self_left]
  refine ⟨?_, ?_, ?_⟩
  · intro Q q n hq hn h1p h1lt h2p h2lt hall hrec
    have hd1 : q ∣ Q (n - 1) := hall (n - 1) (by omega)
    have hd2 : q ∣ Q (n - 2) := hall (n - 2) (by omega)
    refine ⟨hmod_sub q n _ h1lt hd1, hmod_sub q n _ h2lt hd2, ?_⟩
    rw [hrec]
    exact dvd_add (hall _ (by omega)) (hall _ (by omega))
  · intro u v q n hq hn h1p h1lt h2p h2lt hallv hallu hrec
    have hd1 : q ∣ v (n - 1) := hallv (n - 1) (by omega)
    have hd2 : q ∣ v (n - 2) := hallv (n - 2) (by omega)
    refine ⟨hmod_sub q n _ h1lt hd1, hmod_sub q n _ h2lt hd2, ?_⟩
    rw [hrec]
    exact dvd_add (hallv _ (by omega)) (hallu _ (by omega))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u
      constructor
      · dsimp only [denomQuiet]
        nlinarith [sq_nonneg (u + (3 / 8 : ℝ))]
      · dsimp only [denomQuiet]; ring
    · intro u
      have hfac : denomQuiet u - 1 / 4 = (1 / 4 : ℝ) * (4 * u + 1) * (2 * u + 1) := by
        dsimp only [denomQuiet]; ring
      constructor
      · intro hlt
        have hprod : (4 * u + 1) * (2 * u + 1) < 0 := by linarith
        constructor <;> nlinarith
      · rintro ⟨hlo, hhi⟩
        nlinarith
    · intro u hlt
      have hpos : 0 < denomQuiet u := by
        dsimp only [denomQuiet]; nlinarith [sq_nonneg (u + (3 / 8 : ℝ))]
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [lt_div_iff₀ hpos]; linarith
    · constructor <;> (dsimp only [denomQuiet]; norm_num)
    · dsimp only
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have h5lo : (2 : ℝ) < Real.sqrt 5 := by nlinarith
      have h5hi : Real.sqrt 5 < 3 := by nlinarith
      have hD : denomQuiet ((1 - Real.sqrt 5) / 4) = (13 - 5 * Real.sqrt 5) / 8 := by
        dsimp only [denomQuiet]
        nlinarith [hsq5]
      have hDpos : 0 < 4 * denomQuiet ((1 - Real.sqrt 5) / 4) := by
        dsimp only [denomQuiet]; nlinarith [sq_nonneg ((1 - Real.sqrt 5) / 4 + (3 / 8 : ℝ))]
      have hinv : 1 / (4 * denomQuiet ((1 - Real.sqrt 5) / 4)) = (13 + 5 * Real.sqrt 5) / 22 := by
        rw [div_eq_iff (ne_of_gt hDpos), hD]
        nlinarith [hsq5]
      refine ⟨by linarith, by linarith, hD, hinv, ?_⟩
      rw [hinv]; linarith

-- ============================================================================
-- SATZ 8: MOD-3-BRUCH FÜR K & TRUNCATED-BINOMIAL-TURM
-- ============================================================================

/-- Abgeschnittene Binomialsumme `∑_{j=0}^{min(m-1, g)} C(g, j)` (für `m ≥ 1`). -/
def truncBinom (m g : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min m (g + 1)), Nat.choose g j

private lemma truncBinom_zero (g : ℕ) : truncBinom 0 g = 0 := by
  simp [truncBinom]

private lemma truncBinom_base (m : ℕ) (hm : 1 ≤ m) : truncBinom m 0 = 1 := by
  have : min m 1 = 1 := by omega
  simp [truncBinom, this]

private lemma truncBinom_step (m g : ℕ) (hm : 1 ≤ m) :
    truncBinom m (g + 1) = truncBinom m g + truncBinom (m - 1) g := by
  have hdrop : ∀ k n, truncBinom k n = ∑ j ∈ Finset.range k, Nat.choose n j := by
    intro k n
    dsimp only [truncBinom]
    by_cases hk : k ≤ n + 1
    · rw [Nat.min_eq_left hk]
    · rw [Nat.min_eq_right (by omega)]
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hdrop m (g + 1), hdrop m g, hdrop (m - 1) g]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    rw [ih, Finset.sum_range_succ (fun j => Nat.choose g j) (k + 1),
        Finset.sum_range_succ (fun j => Nat.choose g j) k, Nat.choose_succ_succ]
    ring

private lemma truncBinom_saturate (m g : ℕ) (hmg : g + 1 ≤ m) :
    truncBinom m g = 2 ^ g := by
  dsimp only [truncBinom]
  rw [Nat.min_eq_right hmg]
  exact Nat.sum_range_choose g

/-- **Satz 8 (Mod-3-Bruch-Charakterisierung für `K` & Truncated-Binomial-Turm):**
1. Ist `3 ∣ v k` für alle `k < n`, so gilt `3 ∣ v n ↔ 3 ∣ u (n - v (n - 2))` und jeder
   erste Bruch erzwingt sofort den Restklassen-Sprung `(n + 1 - v n) % 3 ≠ (n + 1) % 3`.
2. Für jedes positive `u ∈ M_3` stürzt `v = K_{[1,1]}(u)` sofort bei `n = 4` ab (`v 3 ≥ 4`).
3. Auf dem mittelwertfreien Mod-3-Eigenraum `d0 + d1 + d2 = 0` löst die gekoppelte
   Turm-Schalengleichung exakt `e_r^{(m,g)} = truncBinom(m, g) · d_r` mit Eigenwert `1` für
   `m = 1` (`truncBinom 1 g = 1`), polynomiellem Wachstum `O(g^{m-1})` und exakter Sättigung
   an `2^g` ab `m ≥ g + 1`. -/
theorem satz8_k_mod3_bruch_und_truncated_binomial_turm :
    (∀ (u v : ℕ → ℕ) (n : ℕ), 3 ≤ n →
      1 ≤ v (n - 1) → v (n - 1) < n →
      (∀ k < n, 3 ∣ v k) →
      v n = v (n - v (n - 1)) + u (n - v (n - 2)) →
      (3 ∣ v n ↔ 3 ∣ u (n - v (n - 2))) ∧
      (¬ (3 ∣ u (n - v (n - 2))) → v n < n + 1 → (n + 1 - v n) % 3 ≠ (n + 1) % 3)) ∧
    (∀ (u v : ℕ → ℕ),
      (∀ k, 1 ≤ k → 1 ≤ u k ∧ 3 ∣ u k) →
      v 1 = 1 → v 2 = 1 → v 3 = v (3 - v 2) + u (3 - v 1) →
      4 ≤ v 3) ∧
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
  refine ⟨?_, ?_, ?_⟩
  · intro u v n hn hv1p hv1 hall hrec
    have ha_lt : n - v (n - 1) < n := by omega
    have hva : 3 ∣ v (n - v (n - 1)) := hall _ ha_lt
    constructor
    · rw [hrec]
      exact Nat.dvd_add_right hva
    · intro hndvd hvn_lt
      have hvn_ndvd : ¬ (3 ∣ v n) := by
        rw [hrec, Nat.dvd_add_right hva]; exact hndvd
      omega
  · intro u v hu hv1 hv2 hv3
    have hu2 := hu 2 (by omega)
    rw [hv3, hv1, hv2, show 3 - 1 = 2 by omega, hv2]
    omega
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
        · have hm1 : 1 ≤ m := by omega
          have hb := hbase m hm1
          simp [hb.1, hb.2.1, hb.2.2, truncBinom_base m hm1]
      | succ g ih =>
        intro m
        by_cases hm0 : m = 0
        · subst hm0; simp [hzero (g + 1), truncBinom_zero]
        · have hm1 : 1 ≤ m := by omega
          have hs := hshell m g hm1
          have ih_m := ih m
          have ih_m1 := ih (m - 1)
          have hstep_tb : (truncBinom m (g + 1) : ℝ) =
              (truncBinom m g : ℝ) + (truncBinom (m - 1) g : ℝ) := by
            exact_mod_cast truncBinom_step m g hm1
          have hsum_e : e0 m (g + 1) + e1 m (g + 1) + e2 m (g + 1) = 0 := by
            have h1 := hs.1; have h2 := hs.2.1; have h3 := hs.2.2
            rw [ih_m.1, ih_m1.1] at h1
            rw [ih_m.2.1, ih_m1.2.1] at h2
            rw [ih_m.2.2, ih_m1.2.2] at h3
            nlinarith
          refine ⟨?_, ?_, ?_⟩
          · have h1 := hs.1; rw [ih_m.1, ih_m1.1] at h1; rw [hstep_tb]; linarith
          · have h2 := hs.2.1; rw [ih_m.2.1, ih_m1.2.1] at h2; rw [hstep_tb]; linarith
          · have h3 := hs.2.2; rw [ih_m.2.2, ih_m1.2.2] at h3; rw [hstep_tb]; linarith
    refine ⟨fun m g => hsol g m, ?_, fun m g hmg => truncBinom_saturate m g hmg⟩
    intro g
    simp [truncBinom]

-- ============================================================================
-- SATZ 9: UNBEDINGTE DUAL-MULTIPLIZITÄTS-√n-DICHOTOMIE (SCHARFE KONSTANTE √(3/32))
-- ============================================================================

/-- Ganzzahlige Zentrierung `Z_Q(k) = 2 Q(k) - k`. -/
def Zval (Q : ℕ → ℕ) (k : ℕ) : ℤ :=
  2 * (Q k : ℤ) - (k : ℤ)

/-- Kumulative Summe `S_Q(N) = ∑_{k=1}^N (2 Q(k) - k)`. -/
def Zsum (Q : ℕ → ℕ) (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 N, Zval Q k

section Satz9Hilfslemmas

/-- Elementare Hilfsidentität: `2 * ∑_{k=1}^N k = N * (N + 1)` über `ℤ`. -/
private lemma two_mul_sum_Icc_eq (N : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 N, (k : ℤ)) = (N : ℤ) * ((N : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = Finset.Icc 1 n ∪ {n + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) ({n + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    push_cast; linarith

/-- Schichtkuchen-Hilfslemma (Layer-Cake) über `ℕ`:
Hat eine Funktion `f : ℕ → ℕ` auf einer endlichen Menge `A` für alle `m ≥ 1` höchstens
Multiplizität `2`, und gilt `∀ k ∈ A, 1 ≤ f k`, dann gilt für jedes `L : ℕ` mit `2 * L ≤ A.card + 1`:
`L * (A.card + 1 - L) ≤ ∑ k ∈ A, f k` (insbesondere für `A.card = 2*M - 1`, `L = M`: `M^2 ≤ ∑ f`). -/
private lemma layer_cake_mult2_lower
    (A : Finset ℕ) (f : ℕ → ℕ) (L : ℕ)
    (hpos : ∀ k ∈ A, 1 ≤ f k)
    (hmult : ∀ m, 1 ≤ m → (A.filter (fun k => f k = m)).card ≤ 2)
    (hL : 2 * L ≤ A.card + 1) :
    L * (A.card + 1 - L) ≤ ∑ k ∈ A, f k := by
  -- 1. Für jedes t ∈ [1..L]: #{k ∈ A : t ≤ f k} ≥ A.card - 2*(t - 1)
  have hstep : ∀ t ∈ Finset.Icc 1 L,
      A.card - 2 * (t - 1) ≤ (A.filter (fun k => t ≤ f k)).card := by
    intro t ht
    have ht1 := (Finset.mem_Icc.mp ht).1
    have hlt_sub : A.filter (fun k => f k < t) ⊆
        (Finset.Icc 1 (t - 1)).biUnion (fun m => A.filter (fun k => f k = m)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc] at hk ⊢
      exact ⟨f k, ⟨hpos k hk.1, by omega⟩, hk.1, rfl⟩
    have hlt_card : (A.filter (fun k => f k < t)).card ≤ 2 * (t - 1) := by
      calc (A.filter (fun k => f k < t)).card
          ≤ ((Finset.Icc 1 (t - 1)).biUnion (fun m => A.filter (fun k => f k = m))).card :=
            Finset.card_le_card hlt_sub
        _ ≤ ∑ m ∈ Finset.Icc 1 (t - 1), (A.filter (fun k => f k = m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 (t - 1), 2 :=
            Finset.sum_le_sum (fun m hm => hmult m (Finset.mem_Icc.mp hm).1)
        _ = 2 * (t - 1) := by
            simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega
    have hpart : (A.filter (fun k => f k < t)).card + (A.filter (fun k => t ≤ f k)).card = A.card := by
      have hnot : A.filter (fun k => ¬ (f k < t)) = A.filter (fun k => t ≤ f k) := by
        ext k; simp only [Finset.mem_filter, not_lt]
      rw [← hnot]
      exact Finset.card_filter_add_card_filter_not (fun k => f k < t)
    omega
  -- 2. Doppelzählung: ∑_{t=1}^L #{k ∈ A : t ≤ f k} ≤ ∑_{k ∈ A} f k
  have hdouble : ∑ t ∈ Finset.Icc 1 L, (A.filter (fun k => t ≤ f k)).card ≤ ∑ k ∈ A, f k := by
    calc ∑ t ∈ Finset.Icc 1 L, (A.filter (fun k => t ≤ f k)).card
        = ∑ t ∈ Finset.Icc 1 L, ∑ k ∈ A, (if t ≤ f k then 1 else 0) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [Finset.card_filter]
      _ = ∑ k ∈ A, ∑ t ∈ Finset.Icc 1 L, (if t ≤ f k then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ k ∈ A, f k := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [← Finset.card_filter]
          have hsub : (Finset.Icc 1 L).filter (fun t => t ≤ f k) ⊆ Finset.Icc 1 (f k) := by
            intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
          calc ((Finset.Icc 1 L).filter (fun t => t ≤ f k)).card
              ≤ (Finset.Icc 1 (f k)).card := Finset.card_le_card hsub
            _ = f k := by rw [Nat.card_Icc]; omega
  -- 3. Auswertung von ∑_{t=1}^L (A.card - 2*(t - 1)) = L * (A.card + 1 - L)
  have hrhs : ∑ t ∈ Finset.Icc 1 L, (A.card - 2 * (t - 1)) = L * (A.card + 1 - L) := by
    clear hpos hmult hstep hdouble
    induction L with
    | zero => simp
    | succ l ihl =>
      have hsplit : Finset.Icc 1 (l + 1) = Finset.Icc 1 l ∪ {l + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Icc 1 l) ({l + 1} : Finset ℕ) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, ihl (by omega)]
      have h1 : l + 1 ≤ A.card + 1 := by omega
      have h2 : 2 * l ≤ A.card := by omega
      zify [h1, h2, (show l ≤ A.card + 1 by omega), (show l + 1 - 1 = l by omega)]
      ring
  calc L * (A.card + 1 - L)
      = ∑ t ∈ Finset.Icc 1 L, (A.card - 2 * (t - 1)) := hrhs.symm
    _ ≤ ∑ t ∈ Finset.Icc 1 L, (A.filter (fun k => t ≤ f k)).card := Finset.sum_le_sum hstep
    _ ≤ ∑ k ∈ A, f k := hdouble

/-- Abstraktes L1-Abweichungs-Lemma für eine Abbildung `g : ℕ → ℕ` von einer Indexmenge `I` nach `[1..2M]`
mit Faser-Multiplizität `≤ 2` und Überlauf `E := #{k ∈ I : M < g k}`:
Gilt `|Z j| ≤ B` auf `[1..2M]`, dann weicht `∑_{k ∈ I} Z (g k)` von `2 * ∑_{j=1}^M Z j`
um höchstens `B * (2 * M - I.card + 2 * E)` ab (als untere Schranke). -/
private lemma fiber_sum_approx_lower
    (I : Finset ℕ) (g : ℕ → ℕ) (Z : ℕ → ℤ) (M B : ℕ)
    (himg : ∀ k ∈ I, 1 ≤ g k ∧ g k ≤ 2 * M)
    (hmult : ∀ j ∈ Finset.Icc 1 (2 * M), (I.filter (fun k => g k = j)).card ≤ 2)
    (hB : ∀ j ∈ Finset.Icc 1 (2 * M), -(B : ℤ) ≤ Z j ∧ Z j ≤ (B : ℤ)) :
    2 * (∑ j ∈ Finset.Icc 1 M, Z j) - (∑ k ∈ I, Z (g k)) ≤
      (B : ℤ) * ((2 * M - I.card : ℤ) + 2 * ((I.filter (fun k => M < g k)).card : ℤ)) := by
  let c : ℕ → ℕ := fun j => (I.filter (fun k => g k = j)).card
  -- Faser-Zerlegung: ∑_{k ∈ I} Z (g k) = ∑_{j=1}^{2M} c(j) * Z j
  have hfib : ∑ k ∈ I, Z (g k) = ∑ j ∈ Finset.Icc 1 (2 * M), (c j : ℤ) * Z j := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := I) (t := Finset.Icc 1 (2 * M))
      (g := g) (f := fun k => Z (g k)) (fun k hk => Finset.mem_Icc.mpr (himg k hk))
    rw [← h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hcongr : ∑ x ∈ I.filter (fun k => g k = j), Z (g x) =
        ∑ _x ∈ I.filter (fun k => g k = j), Z j :=
      Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  -- Gesamtsumme der Fasern = I.card
  have htot : ∑ j ∈ Finset.Icc 1 (2 * M), c j = I.card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := I) (t := Finset.Icc 1 (2 * M))
      (g := g) (f := fun _ => (1 : ℕ)) (fun k hk => Finset.mem_Icc.mpr (himg k hk))
    simpa [c] using h1
  -- Überlauf-Summe = #{k ∈ I : M < g k}
  have hhi_eq : ∑ j ∈ Finset.Icc (M + 1) (2 * M), c j = (I.filter (fun k => M < g k)).card := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := I.filter (fun k => M < g k)) (t := Finset.Icc (M + 1) (2 * M))
      (g := g) (f := fun _ => (1 : ℕ))
      (fun k hk => by
        simp only [Finset.mem_filter] at hk
        have := himg k hk.1
        exact Finset.mem_Icc.mpr (by omega))
    have hcongr : ∑ j ∈ Finset.Icc (M + 1) (2 * M),
        ((I.filter (fun k => M < g k)).filter (fun k => g k = j)).card =
        ∑ j ∈ Finset.Icc (M + 1) (2 * M), c j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlo := (Finset.mem_Icc.mp hj).1
      congr 1; ext k; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hk, _⟩, hgj⟩; exact ⟨hk, hgj⟩
      · rintro ⟨hk, hgj⟩; exact ⟨⟨hk, by omega⟩, hgj⟩
    simpa [hcongr] using h1
  -- Zerlege [1..2M] = [1..M] ∪ [M+1..2M]
  have hunion : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsplit_fib : ∑ j ∈ Finset.Icc 1 (2 * M), (c j : ℤ) * Z j =
      (∑ j ∈ Finset.Icc 1 M, (c j : ℤ) * Z j) +
      (∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) * Z j) := by
    rw [hunion, Finset.sum_union hdisj]
  have hsplit_c : (∑ j ∈ Finset.Icc 1 M, c j) + (∑ j ∈ Finset.Icc (M + 1) (2 * M), c j) = I.card := by
    rw [← Finset.sum_union hdisj, ← hunion, htot]
  -- Punktweise Schranken auf [1..M] (2 - c j ≥ 0) und [M+1..2M] (c j ≥ 0)
  have hlo_bnd : ∑ j ∈ Finset.Icc 1 M, ((2 : ℤ) - (c j : ℤ)) * Z j ≤
      (B : ℤ) * ∑ j ∈ Finset.Icc 1 M, ((2 : ℤ) - (c j : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj2M : j ∈ Finset.Icc 1 (2 * M) := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    have hc2 : (c j : ℤ) ≤ 2 := by exact_mod_cast hmult j hj2M
    have hZj := (hB j hj2M).2
    nlinarith
  have hhi_bnd : -(∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) * Z j) ≤
      (B : ℤ) * ∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj2M : j ∈ Finset.Icc 1 (2 * M) := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    have hc0 : (0 : ℤ) ≤ (c j : ℤ) := Nat.cast_nonneg _
    have hZj := (hB j hj2M).1
    nlinarith
  have hsum_lo : ∑ j ∈ Finset.Icc 1 M, ((2 : ℤ) - (c j : ℤ)) =
      2 * (M : ℤ) - (∑ j ∈ Finset.Icc 1 M, (c j : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]; simp; ring
  have hdiff_eq : 2 * (∑ j ∈ Finset.Icc 1 M, Z j) - (∑ k ∈ I, Z (g k)) =
      (∑ j ∈ Finset.Icc 1 M, ((2 : ℤ) - (c j : ℤ)) * Z j) -
      (∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) * Z j) := by
    rw [hfib, hsplit_fib, Finset.mul_sum]
    have hsub : (∑ j ∈ Finset.Icc 1 M, (2 : ℤ) * Z j) - (∑ j ∈ Finset.Icc 1 M, (c j : ℤ) * Z j) =
        ∑ j ∈ Finset.Icc 1 M, ((2 : ℤ) - (c j : ℤ)) * Z j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  have hsplit_cZ : (∑ j ∈ Finset.Icc 1 M, (c j : ℤ)) +
      (∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ)) = (I.card : ℤ) := by
    exact_mod_cast hsplit_c
  have hhi_eqZ : ∑ j ∈ Finset.Icc (M + 1) (2 * M), (c j : ℤ) =
      ((I.filter (fun k => M < g k)).card : ℤ) := by
    exact_mod_cast hhi_eq
  rw [hdiff_eq]
  have hcombine := add_le_add hlo_bnd hhi_bnd
  rw [hsum_lo] at hcombine
  nlinarith

/-- Allgemeine Teleskop-Identität ab beliebigem `Nstart ≥ 3` bis `N ≥ Nstart`. -/
private lemma general_telescope
    (Q : ℕ → ℕ) (Nstart N : ℕ) (hNs : 3 ≤ Nstart)
    (hleg : ∀ n, Nstart ≤ n → n ≤ N → Q (n - 1) < n ∧ Q (n - 2) < n)
    (hrec : ∀ n, Nstart ≤ n → n ≤ N → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) :
    2 * (∑ n ∈ Finset.Icc Nstart N, Zval Q n) +
    (∑ n ∈ Finset.Icc Nstart N, Zval Q (n - 1)) +
    (∑ n ∈ Finset.Icc Nstart N, Zval Q (n - 2)) =
      2 * (∑ n ∈ Finset.Icc Nstart N, Zval Q (n - Q (n - 1))) +
      2 * (∑ n ∈ Finset.Icc Nstart N, Zval Q (n - Q (n - 2))) +
      3 * ((N + 1 - Nstart : ℕ) : ℤ) := by
  have hpt : ∀ n ∈ Finset.Icc Nstart N,
      2 * Zval Q n + Zval Q (n - 1) + Zval Q (n - 2) =
        2 * Zval Q (n - Q (n - 1)) + 2 * Zval Q (n - Q (n - 2)) + 3 := by
    intro n hn
    have hns := (Finset.mem_Icc.mp hn).1
    have hnN := (Finset.mem_Icc.mp hn).2
    have hl := hleg n hns hnN
    have hr := hrec n hns hnN
    dsimp only [Zval]
    have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hsub2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have hsuba : ((n - Q (n - 1) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 1) : ℤ) := by omega
    have hsubb : ((n - Q (n - 2) : ℕ) : ℤ) = (n : ℤ) - (Q (n - 2) : ℤ) := by omega
    rw [hr, hsub1, hsub2, hsuba, hsubb]
    push_cast; ring
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul] at hsum
  linarith

private lemma sum_Icc_shift (f : ℕ → ℤ) (a b d : ℕ) (hd : d ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, f (n - d) = ∑ k ∈ Finset.Icc (a - d) (b - d), f k := by
  refine Finset.sum_nbij (fun n => n - d) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro x hx y hy hxy
    dsimp only at hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨k + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
    dsimp only; omega
  · intro _ _; rfl

private lemma sum_Icc_split (f : ℕ → ℤ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ k ∈ Finset.Icc a c, f k =
      (∑ k ∈ Finset.Icc a b, f k) + (∑ k ∈ Finset.Icc (b + 1) c, f k) := by
  have hu : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hu, Finset.sum_union hd]

/-- Ausgegliederter dyadischer Schritt für Teil 9c (mit einfachem Parameter `Nstart`, ohne `max`-Entfaltung). -/
private lemma satz9c_dyadic_step
    (Q : ℕ → ℕ) (Nstart m0 M B : ℕ)
    (hNs : 5 ≤ Nstart) (hM : Nstart ≤ M)
    (hQbnd : ∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k)
    (hQrec : ∀ n, Nstart ≤ n → Q (n - 1) < n ∧ Q (n - 2) < n ∧
      Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hR_ge_m0 : ∀ k, Nstart - 2 ≤ k → m0 ≤ k - Q k)
    (hmult : ∀ m, m0 ≤ m → ∀ N, ((Finset.Icc 1 N).filter (fun k => k - Q k = m)).card ≤ 2)
    (hB : ∀ k, 1 ≤ k → k ≤ 2 * M → -(B : ℤ) ≤ Zval Q k ∧ Zval Q k ≤ (B : ℤ)) :
    let Cpref : ℤ :=
      2 * (∑ k ∈ Finset.Icc 1 (Nstart - 1), Zval Q k) +
      (∑ k ∈ Finset.Icc 1 (Nstart - 2), Zval Q k) +
      (∑ k ∈ Finset.Icc 1 (Nstart - 3), Zval Q k) -
      3 * ((Nstart - 1 : ℕ) : ℤ)
    6 * (M : ℤ) - 8 * (B : ℤ) ^ 2 - (4 * (Nstart : ℤ) + 7) * (B : ℤ) - |Cpref| ≤
      4 * Zsum Q (2 * M) - 8 * Zsum Q M := by
  intro Cpref
  have htele := general_telescope Q Nstart (2 * M) (by omega)
    (fun n hn1 _ => ⟨(hQrec n hn1).1, (hQrec n hn1).2.1⟩)
    (fun n hn1 _ => (hQrec n hn1).2.2)
  have hs0 : ∑ n ∈ Finset.Icc Nstart (2 * M), Zval Q n =
      Zsum Q (2 * M) - ∑ k ∈ Finset.Icc 1 (Nstart - 1), Zval Q k := by
    dsimp only [Zsum]
    have h := sum_Icc_split (Zval Q) 1 (Nstart - 1) (2 * M) (by omega) (by omega)
    rw [show Nstart - 1 + 1 = Nstart by omega] at h; linarith
  have hs1 : ∑ n ∈ Finset.Icc Nstart (2 * M), Zval Q (n - 1) =
      Zsum Q (2 * M) - Zval Q (2 * M) - ∑ k ∈ Finset.Icc 1 (Nstart - 2), Zval Q k := by
    rw [sum_Icc_shift (Zval Q) Nstart (2 * M) 1 (by omega) (by omega)]
    dsimp only [Zsum]
    have h1 := sum_Icc_split (Zval Q) 1 (2 * M - 1) (2 * M) (by omega) (by omega)
    have h2 := sum_Icc_split (Zval Q) 1 (Nstart - 2) (2 * M - 1) (by omega) (by omega)
    rw [show 2 * M - 1 + 1 = 2 * M by omega] at h1
    rw [show Nstart - 2 + 1 = Nstart - 1 by omega] at h2
    simp only [Finset.Icc_self, Finset.sum_singleton] at h1; linarith
  have hs2 : ∑ n ∈ Finset.Icc Nstart (2 * M), Zval Q (n - 2) =
      Zsum Q (2 * M) - Zval Q (2 * M) - Zval Q (2 * M - 1) -
      ∑ k ∈ Finset.Icc 1 (Nstart - 3), Zval Q k := by
    rw [sum_Icc_shift (Zval Q) Nstart (2 * M) 2 (by omega) (by omega)]
    dsimp only [Zsum]
    have h1 := sum_Icc_split (Zval Q) 1 (2 * M - 1) (2 * M) (by omega) (by omega)
    have h2 := sum_Icc_split (Zval Q) 1 (2 * M - 2) (2 * M - 1) (by omega) (by omega)
    have h3 := sum_Icc_split (Zval Q) 1 (Nstart - 3) (2 * M - 2) (by omega) (by omega)
    rw [show 2 * M - 1 + 1 = 2 * M by omega] at h1
    rw [show 2 * M - 2 + 1 = 2 * M - 1 by omega] at h2
    rw [show Nstart - 3 + 1 = Nstart - 2 by omega] at h3
    simp only [Finset.Icc_self, Finset.sum_singleton] at h1 h2; linarith
  have hsum_a : ∑ n ∈ Finset.Icc Nstart (2 * M), Zval Q (n - Q (n - 1)) =
      ∑ k ∈ Finset.Icc (Nstart - 1) (2 * M - 1), Zval Q ((k - Q k) + 1) := by
    have h1 := sum_Icc_shift (fun k => Zval Q ((k - Q k) + 1)) Nstart (2 * M) 1 (by omega) (by omega)
    rw [← h1]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' := Finset.mem_Icc.mp hn
    have hq := (hQbnd (n - 1) (by omega)).2
    congr 1; omega
  have hsum_b : ∑ n ∈ Finset.Icc Nstart (2 * M), Zval Q (n - Q (n - 2)) =
      ∑ k ∈ Finset.Icc (Nstart - 2) (2 * M - 2), Zval Q ((k - Q k) + 2) := by
    have h1 := sum_Icc_shift (fun k => Zval Q ((k - Q k) + 2)) Nstart (2 * M) 2 (by omega) (by omega)
    rw [← h1]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' := Finset.mem_Icc.mp hn
    have hq := (hQbnd (n - 2) (by omega)).2
    congr 1; omega
  have hfib_a := fiber_sum_approx_lower (Finset.Icc (Nstart - 1) (2 * M - 1))
    (fun k => (k - Q k) + 1) (Zval Q) M B
    (fun k hk => by
      dsimp only
      have hk' := Finset.mem_Icc.mp hk
      have hq := (hQbnd k (by omega)).1; omega)
    (fun j _ => by
      by_cases hjm : m0 + 1 ≤ j
      · calc ((Finset.Icc (Nstart - 1) (2 * M - 1)).filter (fun k => k - Q k + 1 = j)).card
            ≤ ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = j - 1)).card := by
              refine Finset.card_le_card (fun k hk => ?_)
              simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
          _ ≤ 2 := hmult (j - 1) (by omega) (2 * M)
      · have hemp : (Finset.Icc (Nstart - 1) (2 * M - 1)).filter (fun k => k - Q k + 1 = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k hk
          have := hR_ge_m0 k (by have := (Finset.mem_Icc.mp hk).1; omega); omega
        rw [hemp]; simp)
    (fun j hj => hB j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have hov_a : ((Finset.Icc (Nstart - 1) (2 * M - 1)).filter (fun k => M < (k - Q k) + 1)).card ≤ B := by
    have hsub : (Finset.Icc (Nstart - 1) (2 * M - 1)).filter (fun k => M < (k - Q k) + 1) ⊆
        Finset.Icc (2 * M - B) (2 * M - 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hZk := (hB k (by omega) (by omega)).1
      have hqk := (hQbnd k (by omega)).2
      dsimp only [Zval] at hZk; omega
    calc ((Finset.Icc (Nstart - 1) (2 * M - 1)).filter (fun k => M < (k - Q k) + 1)).card
        ≤ (Finset.Icc (2 * M - B) (2 * M - 1)).card := Finset.card_le_card hsub
      _ ≤ B := by rw [Nat.card_Icc]; omega
  have hfib_b := fiber_sum_approx_lower (Finset.Icc (Nstart - 2) (2 * M - 2))
    (fun k => (k - Q k) + 2) (Zval Q) M B
    (fun k hk => by
      dsimp only
      have hk' := Finset.mem_Icc.mp hk
      have hq := (hQbnd k (by omega)).1; omega)
    (fun j _ => by
      by_cases hjm : m0 + 2 ≤ j
      · calc ((Finset.Icc (Nstart - 2) (2 * M - 2)).filter (fun k => k - Q k + 2 = j)).card
            ≤ ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = j - 2)).card := by
              refine Finset.card_le_card (fun k hk => ?_)
              simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
          _ ≤ 2 := hmult (j - 2) (by omega) (2 * M)
      · have hemp : (Finset.Icc (Nstart - 2) (2 * M - 2)).filter (fun k => k - Q k + 2 = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k hk
          have := hR_ge_m0 k (by have := (Finset.mem_Icc.mp hk).1; omega); omega
        rw [hemp]; simp)
    (fun j hj => hB j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have hov_b : ((Finset.Icc (Nstart - 2) (2 * M - 2)).filter (fun k => M < (k - Q k) + 2)).card ≤ B + 1 := by
    have hsub : (Finset.Icc (Nstart - 2) (2 * M - 2)).filter (fun k => M < (k - Q k) + 2) ⊆
        Finset.Icc (2 * M - 2 - B) (2 * M - 2) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hZk := (hB k (by omega) (by omega)).1
      have hqk := (hQbnd k (by omega)).2
      dsimp only [Zval] at hZk; omega
    calc ((Finset.Icc (Nstart - 2) (2 * M - 2)).filter (fun k => M < (k - Q k) + 2)).card
        ≤ (Finset.Icc (2 * M - 2 - B) (2 * M - 2)).card := Finset.card_le_card hsub
      _ ≤ B + 1 := by rw [Nat.card_Icc]; omega
  have hcard_a : ((Finset.Icc (Nstart - 1) (2 * M - 1)).card : ℤ) = 2 * (M : ℤ) - (Nstart : ℤ) + 1 := by
    rw [Nat.card_Icc]; omega
  have hcard_b : ((Finset.Icc (Nstart - 2) (2 * M - 2)).card : ℤ) = 2 * (M : ℤ) - (Nstart : ℤ) + 1 := by
    rw [Nat.card_Icc]; omega
  have hcnt : ((2 * M + 1 - Nstart : ℕ) : ℤ) = 2 * (M : ℤ) - ((Nstart - 1 : ℕ) : ℤ) := by omega
  have hZ2M := (hB (2 * M) (by omega) le_rfl).1
  have hZ2Mm1 := (hB (2 * M - 1) (by omega) (by omega)).1
  have hov_aZ : (((Finset.Icc (Nstart - 1) (2 * M - 1)).filter (fun k => M < k - Q k + 1)).card : ℤ) ≤ (B : ℤ) := by
    exact_mod_cast hov_a
  have hov_bZ : (((Finset.Icc (Nstart - 2) (2 * M - 2)).filter (fun k => M < k - Q k + 2)).card : ℤ) ≤ (B : ℤ) + 1 := by
    exact_mod_cast hov_b
  have hB0' : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
  have hCp : -|Cpref| ≤ Cpref := neg_abs_le Cpref
  rw [hcard_a] at hfib_a
  rw [hcard_b] at hfib_b
  rw [hs0, hs1, hs2, hsum_a, hsum_b, hcnt] at htele
  have ha_err : 2 * Zsum Q M -
      (∑ k ∈ Finset.Icc (Nstart - 1) (2 * M - 1), Zval Q ((k - Q k) + 1)) ≤
      2 * (B : ℤ) ^ 2 + ((Nstart : ℤ) - 1) * (B : ℤ) := by
    dsimp only [Zsum]; nlinarith only [hfib_a, hov_aZ, hB0']
  have hb_err : 2 * Zsum Q M -
      (∑ k ∈ Finset.Icc (Nstart - 2) (2 * M - 2), Zval Q ((k - Q k) + 2)) ≤
      2 * (B : ℤ) ^ 2 + ((Nstart : ℤ) + 1) * (B : ℤ) := by
    dsimp only [Zsum]; nlinarith only [hfib_b, hov_bZ, hB0']
  have htele_clean : 4 * Zsum Q (2 * M) =
      2 * (∑ k ∈ Finset.Icc (Nstart - 1) (2 * M - 1), Zval Q ((k - Q k) + 1)) +
      2 * (∑ k ∈ Finset.Icc (Nstart - 2) (2 * M - 2), Zval Q ((k - Q k) + 2)) +
      6 * (M : ℤ) + 2 * Zval Q (2 * M) + Zval Q (2 * M - 1) + Cpref := by
    dsimp only [Cpref]; linarith only [htele]
  linarith only [htele_clean, ha_err, hb_err, hZ2M, hZ2Mm1, hCp, hB0']

/-- Ausgegliederte dyadische Widerspruchs-Iteration für Teil 9c (mit opaken Parametern `K0, B0, Nstart, Cpref`). -/
private lemma satz9c_iteration
    (Q : ℕ → ℕ) (K0 B0 Nstart : ℕ) (Cpref : ℤ) (c : ℝ)
    (hNs_eq : Nstart = K0 + 2) (hc0 : 0 ≤ c) (hc_sq : c ^ 2 < 3 / 32)
    (hB0 : ∀ k, 1 ≤ k → k ≤ K0 + 2 → (Zval Q k).natAbs ≤ B0)
    (hZ_real : ∀ n, K0 + 2 < n → |(Zval Q n : ℝ)| ≤ 2 * c * Real.sqrt (n : ℝ))
    (hS_lin_ub : ∀ M, K0 + 1 ≤ M → Zsum Q (2 * M) ≤ (4 * (K0 : ℤ) + 1) * (M : ℤ))
    (hdyad_step : ∀ (M B : ℕ), Nstart ≤ M →
      (∀ k, 1 ≤ k → k ≤ 2 * M → -(B : ℤ) ≤ Zval Q k ∧ Zval Q k ≤ (B : ℤ)) →
      6 * (M : ℤ) - 8 * (B : ℤ) ^ 2 - (4 * (Nstart : ℤ) + 7) * (B : ℤ) - |Cpref| ≤
        4 * Zsum Q (2 * M) - 8 * Zsum Q M) :
    False := by
  let δ : ℝ := (6 - 64 * c ^ 2) / 16
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hc_sq]
  let A1 : ℝ := (B0 : ℝ) + 1
  let Csqrt : ℝ := (32 * c * A1 + (4 * (Nstart : ℝ) + 7) * 2 * c) * 2
  let Cconst : ℝ := 8 * A1 ^ 2 + (4 * (Nstart : ℝ) + 7) * A1 + |(Cpref : ℝ)| + 1
  have hA1_pos : 0 < A1 := by dsimp only [A1]; positivity
  have hCsqrt_nn : 0 ≤ Csqrt := by dsimp only [Csqrt]; positivity
  have hCconst_pos : 0 < Cconst := by dsimp only [Cconst]; positivity
  obtain ⟨M0_raw, hM0_raw⟩ := exists_nat_gt (((Csqrt + Cconst) / (8 * δ) + 1) ^ 2)
  let M0 : ℕ := max Nstart (max M0_raw 1)
  have hM0_Ns : Nstart ≤ M0 := le_max_left _ _
  have hM0_pos : 1 ≤ M0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0_gt : ((Csqrt + Cconst) / (8 * δ) + 1) ^ 2 < (M0 : ℝ) := by
    have h1 : (M0_raw : ℝ) ≤ (M0 : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith only [hM0_raw, h1]
  have hstep_ratio : ∀ M, M0 ≤ M →
      (Zsum Q M : ℝ) / (M : ℝ) + δ ≤ (Zsum Q (2 * M) : ℝ) / ((2 * M : ℕ) : ℝ) := by
    intro M hM
    let B : ℕ := B0 + Nat.ceil (2 * c * Real.sqrt ((2 * M : ℕ) : ℝ))
    have hB_le : (B : ℝ) ≤ 2 * c * Real.sqrt ((2 * M : ℕ) : ℝ) + A1 := by
      dsimp only [B, A1]; rw [Nat.cast_add]
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * c * Real.sqrt ((2 * M : ℕ) : ℝ) by positivity)
      linarith only [hceil]
    have hB_ok : ∀ k, 1 ≤ k → k ≤ 2 * M → -(B : ℤ) ≤ Zval Q k ∧ Zval Q k ≤ (B : ℤ) := by
      intro k hk1 hk2
      by_cases hk : k ≤ K0 + 2
      · have h1 := hB0 k hk1 hk
        have h2 : (Zval Q k).natAbs ≤ B := le_trans h1 (Nat.le_add_right _ _)
        omega
      · have hZr := hZ_real k (by omega)
        have hsqrt_mono : Real.sqrt (k : ℝ) ≤ Real.sqrt ((2 * M : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hk2)
        have hceil_ge : 2 * c * Real.sqrt ((2 * M : ℕ) : ℝ) ≤
            (Nat.ceil (2 * c * Real.sqrt ((2 * M : ℕ) : ℝ)) : ℝ) := Nat.le_ceil _
        have hB_ge : |(Zval Q k : ℝ)| ≤ (B : ℝ) := by
          dsimp only [B]; rw [Nat.cast_add]
          have hB0_nn : (0 : ℝ) ≤ (B0 : ℝ) := Nat.cast_nonneg _
          nlinarith only [hZr, hsqrt_mono, hceil_ge, hB0_nn, hc0]
        have hZ_int : |(Zval Q k : ℤ)| ≤ (B : ℤ) := by exact_mod_cast hB_ge
        exact abs_le.mp hZ_int
    have hdyad := hdyad_step M B (le_trans hM0_Ns hM) hB_ok
    have hdyadR : 6 * (M : ℝ) - 8 * (B : ℝ) ^ 2 - (4 * (Nstart : ℝ) + 7) * (B : ℝ) - |(Cpref : ℝ)| ≤
        4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ) := by
      exact_mod_cast hdyad
    have hsq2M : Real.sqrt ((2 * M : ℕ) : ℝ) ^ 2 = 2 * (M : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hsqrt2M : Real.sqrt ((2 * M : ℕ) : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      have h2 : (2 * Real.sqrt (M : ℝ)) ^ 2 = 4 * (M : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hM_nn]; ring
      nlinarith only [hsq2M, h2, hM_nn, Real.sqrt_nonneg ((2 * M : ℕ) : ℝ), Real.sqrt_nonneg (M : ℝ)]
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
    have hBsq : 8 * (B : ℝ) ^ 2 + (4 * (Nstart : ℝ) + 7) * (B : ℝ) + |(Cpref : ℝ)| ≤
        64 * c ^ 2 * (M : ℝ) + Csqrt * Real.sqrt (M : ℝ) + Cconst := by
      have h1 : (B : ℝ) ^ 2 ≤ (2 * c * Real.sqrt ((2 * M : ℕ) : ℝ) + A1) ^ 2 := by
        nlinarith only [hB_le, hB_nn]
      have h2 : (2 * c * Real.sqrt ((2 * M : ℕ) : ℝ) + A1) ^ 2 =
          8 * c ^ 2 * (M : ℝ) + 4 * c * A1 * Real.sqrt ((2 * M : ℕ) : ℝ) + A1 ^ 2 := by
        nlinarith only [hsq2M]
      have hNs_nn : (0 : ℝ) ≤ (Nstart : ℝ) := Nat.cast_nonneg _
      have hcoeff_nn : 0 ≤ 32 * c * A1 + (4 * (Nstart : ℝ) + 7) * 2 * c := by positivity
      have hmul_s : (32 * c * A1 + (4 * (Nstart : ℝ) + 7) * 2 * c) * Real.sqrt ((2 * M : ℕ) : ℝ) ≤
          Csqrt * Real.sqrt (M : ℝ) := by
        dsimp only [Csqrt]
        nlinarith only [hsqrt2M, hcoeff_nn]
      have hlin_b : (4 * (Nstart : ℝ) + 7) * (B : ℝ) ≤
          (4 * (Nstart : ℝ) + 7) * (2 * c * Real.sqrt ((2 * M : ℕ) : ℝ) + A1) := by
        nlinarith only [hB_le, hNs_nn]
      dsimp only [Cconst]
      linarith only [h1, h2, hmul_s, hlin_b]
    have hsqM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    have hsqrtM_gt : (Csqrt + Cconst) / (8 * δ) + 1 < Real.sqrt (M : ℝ) := by
      have hMM0 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hpos_lhs : 0 < (Csqrt + Cconst) / (8 * δ) + 1 := by positivity
      nlinarith only [hM0_gt, hMM0, hsqM, hpos_lhs, Real.sqrt_nonneg (M : ℝ)]
    have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have h0 : (0 : ℝ) ≤ (Csqrt + Cconst) / (8 * δ) := by positivity
      linarith only [hsqrtM_gt, h0]
    have herr_le : Csqrt * Real.sqrt (M : ℝ) + Cconst ≤ 8 * δ * (M : ℝ) := by
      have h1 : (Csqrt + Cconst) / (8 * δ) < Real.sqrt (M : ℝ) := by linarith only [hsqrtM_gt]
      have h2 : Csqrt + Cconst < Real.sqrt (M : ℝ) * (8 * δ) := (div_lt_iff₀ (by linarith only [hδ_pos])).mp h1
      have h3 : (Csqrt + Cconst) * Real.sqrt (M : ℝ) < (Real.sqrt (M : ℝ) * (8 * δ)) * Real.sqrt (M : ℝ) :=
        mul_lt_mul_of_pos_right h2 (by linarith only [hsqrtM_ge1])
      have hCmul : Cconst ≤ Cconst * Real.sqrt (M : ℝ) :=
        le_mul_of_one_le_right (le_of_lt hCconst_pos) hsqrtM_ge1
      have hrhs : (Real.sqrt (M : ℝ) * (8 * δ)) * Real.sqrt (M : ℝ) = 8 * δ * (M : ℝ) := by
        calc (Real.sqrt (M : ℝ) * (8 * δ)) * Real.sqrt (M : ℝ)
            = 8 * δ * Real.sqrt (M : ℝ) ^ 2 := by ring
          _ = 8 * δ * (M : ℝ) := by rw [hsqM]
      rw [add_mul, hrhs] at h3
      linarith only [h3, hCmul]
    have hmain : 8 * δ * (M : ℝ) ≤ 4 * (Zsum Q (2 * M) : ℝ) - 8 * (Zsum Q M : ℝ) := by
      have hδ_eq : 6 * (M : ℝ) - 64 * c ^ 2 * (M : ℝ) = 16 * δ * (M : ℝ) := by
        dsimp only [δ]; ring
      linarith only [hdyadR, hBsq, herr_le, hδ_eq]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have h2M_cast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [h2M_cast, le_div_iff₀ (by linarith only [hMpos] : (0 : ℝ) < 2 * (M : ℝ))]
    have hmul : ((Zsum Q M : ℝ) / (M : ℝ) + δ) * (2 * (M : ℝ)) =
        2 * (Zsum Q M : ℝ) + 2 * δ * (M : ℝ) := by field_simp
    rw [hmul]; linarith only [hmain]
  have hiter : ∀ r : ℕ,
      (Zsum Q M0 : ℝ) / (M0 : ℝ) + (r : ℝ) * δ ≤
        (Zsum Q (2 ^ r * M0) : ℝ) / ((2 ^ r * M0 : ℕ) : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hpow_ge : M0 ≤ 2 ^ r * M0 := Nat.le_mul_of_pos_left M0 (Nat.pow_pos (by norm_num))
      have hst := hstep_ratio (2 ^ r * M0) hpow_ge
      have heq : 2 ^ (r + 1) * M0 = 2 * (2 ^ r * M0) := by rw [pow_succ]; ring
      rw [heq, Nat.cast_add, Nat.cast_one]
      linarith only [ih, hst]
  obtain ⟨r, hr⟩ := exists_nat_gt (((2 * (K0 : ℝ) + 1) - (Zsum Q M0 : ℝ) / (M0 : ℝ)) / δ)
  have hlow := hiter (r + 1)
  have hub_r := hS_lin_ub (2 ^ r * M0) (by
    have : 1 ≤ 2 ^ r := Nat.pow_pos (by norm_num)
    have : M0 ≤ 2 ^ r * M0 := Nat.le_mul_of_pos_left M0 this
    omega)
  have hpow_eq : 2 ^ (r + 1) * M0 = 2 * (2 ^ r * M0) := by rw [pow_succ]; ring
  have hden_pos : (0 : ℝ) < ((2 * (2 ^ r * M0) : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ r * M0 := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    exact_mod_cast (show 0 < 2 * (2 ^ r * M0) by omega)
  have hub_ratio : (Zsum Q (2 ^ (r + 1) * M0) : ℝ) / ((2 ^ (r + 1) * M0 : ℕ) : ℝ) ≤
      2 * (K0 : ℝ) + 1 := by
    rw [hpow_eq, div_le_iff₀ hden_pos]
    have hcast : (Zsum Q (2 * (2 ^ r * M0)) : ℝ) ≤
        (4 * (K0 : ℝ) + 1) * ((2 ^ r * M0 : ℕ) : ℝ) := by exact_mod_cast hub_r
    have h2cast : ((2 * (2 ^ r * M0) : ℕ) : ℝ) = 2 * ((2 ^ r * M0 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h2cast]
    have hnn : (0 : ℝ) ≤ ((2 ^ r * M0 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hcast, hnn]
  have hr_mul : (2 * (K0 : ℝ) + 1) - (Zsum Q M0 : ℝ) / (M0 : ℝ) < (r : ℝ) * δ :=
    (div_lt_iff₀ hδ_pos).mp hr
  rw [Nat.cast_add, Nat.cast_one] at hlow
  linarith only [hlow, hub_ratio, hr_mul, hδ_pos]

private lemma satz9a_telescope :
    ∀ (Q : ℕ → ℕ) (M : ℕ), 2 ≤ M →
      (∀ n, 3 ≤ n → n ≤ 2 * M → Q (n - 1) < n ∧ Q (n - 2) < n) →
      (∀ n, 3 ≤ n → n ≤ 2 * M → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      4 * Zsum Q (2 * M) - 3 * Zval Q 1 - 2 * Zval Q 2 - 2 * Zval Q (2 * M) - Zval Q (2 * M - 1) =
        2 * (∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 1))) +
        2 * (∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 2))) +
        6 * (M : ℤ) - 6 := by
  intro Q M hM hleg hrec
  have ht := general_telescope Q 3 (2 * M) le_rfl hleg hrec
  have hs0 : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q n =
      Zsum Q (2 * M) - Zval Q 1 - Zval Q 2 := by
    dsimp only [Zsum]
    have h1 := sum_Icc_split (Zval Q) 1 2 (2 * M) (by omega) (by omega)
    have h2 := sum_Icc_split (Zval Q) 1 1 2 le_rfl (by omega)
    simp only [Finset.Icc_self, Finset.sum_singleton] at h2
    linarith
  have hs1 : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - 1) =
      Zsum Q (2 * M) - Zval Q 1 - Zval Q (2 * M) := by
    rw [sum_Icc_shift (Zval Q) 3 (2 * M) 1 (by omega) (by omega)]
    dsimp only [Zsum]
    have h1 := sum_Icc_split (Zval Q) 1 (2 * M - 1) (2 * M) (by omega) (by omega)
    have h2 := sum_Icc_split (Zval Q) 1 1 (2 * M - 1) le_rfl (by omega)
    rw [show 2 * M - 1 + 1 = 2 * M by omega] at h1
    simp only [Finset.Icc_self, Finset.sum_singleton] at h1 h2
    linarith
  have hs2 : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - 2) =
      Zsum Q (2 * M) - Zval Q (2 * M) - Zval Q (2 * M - 1) := by
    rw [sum_Icc_shift (Zval Q) 3 (2 * M) 2 (by omega) (by omega)]
    dsimp only [Zsum]
    have h1 := sum_Icc_split (Zval Q) 1 (2 * M - 1) (2 * M) (by omega) (by omega)
    have h2 := sum_Icc_split (Zval Q) 1 (2 * M - 2) (2 * M - 1) (by omega) (by omega)
    rw [show 2 * M - 1 + 1 = 2 * M by omega] at h1
    rw [show 2 * M - 2 + 1 = 2 * M - 1 by omega] at h2
    simp only [Finset.Icc_self, Finset.sum_singleton] at h1 h2
    linarith
  have hcnt : ((2 * M + 1 - 3 : ℕ) : ℤ) = 2 * (M : ℤ) - 2 := by omega
  rw [hs0, hs1, hs2, hcnt] at ht
  linarith

private lemma satz9b_dyadic_step :
    ∀ (Q : ℕ → ℕ) (M B : ℕ), 2 ≤ M →
      Q 1 = 1 → Q 2 = 1 →
      (∀ k, 2 ≤ k → k ≤ 2 * M → 1 ≤ Q k ∧ Q k < k) →
      (∀ n, 3 ≤ n → n ≤ 2 * M → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m, 1 ≤ m → ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = m)).card ≤ 2) →
      (∀ k, 1 ≤ k → k ≤ 2 * M → -(B : ℤ) ≤ Zval Q k ∧ Zval Q k ≤ (B : ℤ)) →
      Zsum Q (2 * M) ≤ (M : ℤ) ∧
      6 * (M : ℤ) - 8 * (B : ℤ) ^ 2 - 15 * (B : ℤ) - 3 ≤
        4 * Zsum Q (2 * M) - 8 * Zsum Q M := by
  intro Q M B hM hQ1 hQ2 hleg hrec hmult hB
  have hR_sum_lb : M * M ≤ ∑ k ∈ Finset.Icc 2 (2 * M), (k - Q k) := by
    have hAcard : (Finset.Icc 2 (2 * M)).card = 2 * M - 1 := by rw [Nat.card_Icc]; omega
    have hlc := layer_cake_mult2_lower (Finset.Icc 2 (2 * M)) (fun k => k - Q k) M
      (fun k hk => by
        dsimp only
        have hk' := Finset.mem_Icc.mp hk
        have := hleg k hk'.1 hk'.2; omega)
      (fun m hm => by
        calc ((Finset.Icc 2 (2 * M)).filter (fun k => k - Q k = m)).card
            ≤ ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = m)).card := by
              refine Finset.card_le_card (fun k hk => ?_)
              simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
          _ ≤ 2 := hmult m hm)
      (by rw [hAcard]; omega)
    rw [hAcard, show 2 * M - 1 + 1 - M = M by omega] at hlc
    exact hlc
  have hS_ub : Zsum Q (2 * M) ≤ (M : ℤ) := by
    have hZ_eq : Zsum Q (2 * M) =
        (∑ k ∈ Finset.Icc 1 (2 * M), (k : ℤ)) - 2 * (∑ k ∈ Finset.Icc 1 (2 * M), ((k - Q k : ℕ) : ℤ)) := by
      dsimp only [Zsum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_Icc.mp hk
      have hle : Q k ≤ k := by
        by_cases hk1 : k = 1
        · subst hk1; omega
        · have := hleg k (by omega) hk'.2; omega
      dsimp only [Zval]; omega
    have hsplitR : ∑ k ∈ Finset.Icc 1 (2 * M), ((k - Q k : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc 2 (2 * M), ((k - Q k : ℕ) : ℤ) := by
      have h1 := sum_Icc_split (fun k => ((k - Q k : ℕ) : ℤ)) 1 1 (2 * M) le_rfl (by omega)
      simp only [Finset.Icc_self, Finset.sum_singleton, hQ1, Nat.sub_self, Nat.cast_zero,
        zero_add] at h1
      exact h1
    have hlin := two_mul_sum_Icc_eq (2 * M)
    have hR_Z : (M : ℤ) * (M : ℤ) ≤ ∑ k ∈ Finset.Icc 2 (2 * M), ((k - Q k : ℕ) : ℤ) := by
      exact_mod_cast hR_sum_lb
    rw [hZ_eq, hsplitR]; push_cast at hlin; linarith
  have hleg_rec : ∀ n, 3 ≤ n → n ≤ 2 * M → Q (n - 1) < n ∧ Q (n - 2) < n := by
    intro n hn1 hn2
    have h1 := hleg (n - 1) (by omega) (by omega)
    have h2 : Q (n - 2) ≤ n - 2 := by
      by_cases hn3 : n = 3
      · subst hn3; simp [hQ1]
      · have := hleg (n - 2) (by omega) (by omega); omega
    omega
  have htele := satz9a_telescope Q M hM hleg_rec hrec
  have hsum_a : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 1)) =
      ∑ k ∈ Finset.Icc 2 (2 * M - 1), Zval Q ((k - Q k) + 1) := by
    have h1 := sum_Icc_shift (fun k => Zval Q ((k - Q k) + 1)) 3 (2 * M) 1 (by omega) (by omega)
    rw [← h1]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' := Finset.mem_Icc.mp hn
    have hq := (hleg (n - 1) (by omega) (by omega)).2
    congr 1; omega
  have hsum_b : ∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 2)) =
      ∑ k ∈ Finset.Icc 1 (2 * M - 2), Zval Q ((k - Q k) + 2) := by
    have h1 := sum_Icc_shift (fun k => Zval Q ((k - Q k) + 2)) 3 (2 * M) 2 (by omega) (by omega)
    rw [← h1]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' := Finset.mem_Icc.mp hn
    have hq : Q (n - 2) ≤ n - 2 := by
      by_cases hn3 : n = 3
      · subst hn3; simp [hQ1]
      · have := hleg (n - 2) (by omega) (by omega); omega
    congr 1; omega
  have hfib_a := fiber_sum_approx_lower (Finset.Icc 2 (2 * M - 1)) (fun k => (k - Q k) + 1)
    (Zval Q) M B
    (fun k hk => by
      dsimp only
      have hk' := Finset.mem_Icc.mp hk
      have := hleg k hk'.1 (by omega); omega)
    (fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      by_cases hj1 : j = 1
      · subst hj1
        have hemp : (Finset.Icc 2 (2 * M - 1)).filter (fun k => k - Q k + 1 = 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k hk
          have hk' := Finset.mem_Icc.mp hk
          have := hleg k hk'.1 (by omega); omega
        rw [hemp]; simp
      · calc ((Finset.Icc 2 (2 * M - 1)).filter (fun k => k - Q k + 1 = j)).card
            ≤ ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = j - 1)).card := by
              refine Finset.card_le_card (fun k hk => ?_)
              simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
          _ ≤ 2 := hmult (j - 1) (by omega))
    (fun j hj => hB j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have hov_a : ((Finset.Icc 2 (2 * M - 1)).filter (fun k => M < (k - Q k) + 1)).card ≤ B := by
    have hsub : (Finset.Icc 2 (2 * M - 1)).filter (fun k => M < (k - Q k) + 1) ⊆
        Finset.Icc (2 * M - B) (2 * M - 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hZk := (hB k (by omega) (by omega)).1
      have hqk := (hleg k hk.1.1 (by omega)).2
      dsimp only [Zval] at hZk
      omega
    calc ((Finset.Icc 2 (2 * M - 1)).filter (fun k => M < (k - Q k) + 1)).card
        ≤ (Finset.Icc (2 * M - B) (2 * M - 1)).card := Finset.card_le_card hsub
      _ ≤ B := by rw [Nat.card_Icc]; omega
  have hfib_b := fiber_sum_approx_lower (Finset.Icc 1 (2 * M - 2)) (fun k => (k - Q k) + 2)
    (Zval Q) M B
    (fun k hk => by
      dsimp only
      have hk' := Finset.mem_Icc.mp hk
      by_cases hk1 : k = 1
      · subst hk1; simp [hQ1]; omega
      · have := hleg k (by omega) (by omega); omega)
    (fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      by_cases hj1 : j = 1
      · subst hj1
        have hemp : (Finset.Icc 1 (2 * M - 2)).filter (fun k => k - Q k + 2 = 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _; omega
        rw [hemp]; simp
      · by_cases hj2 : j = 2
        · subst hj2
          have hsub : (Finset.Icc 1 (2 * M - 2)).filter (fun k => k - Q k + 2 = 2) ⊆ {1} := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hk ⊢
            by_contra hne
            have := hleg k (by omega) (by omega); omega
          calc ((Finset.Icc 1 (2 * M - 2)).filter (fun k => k - Q k + 2 = 2)).card
              ≤ ({1} : Finset ℕ).card := Finset.card_le_card hsub
            _ ≤ 2 := by simp
        · calc ((Finset.Icc 1 (2 * M - 2)).filter (fun k => k - Q k + 2 = j)).card
              ≤ ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = j - 2)).card := by
                refine Finset.card_le_card (fun k hk => ?_)
                simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
            _ ≤ 2 := hmult (j - 2) (by omega))
    (fun j hj => hB j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have hov_b : ((Finset.Icc 1 (2 * M - 2)).filter (fun k => M < (k - Q k) + 2)).card ≤ B + 1 := by
    have hsub : (Finset.Icc 1 (2 * M - 2)).filter (fun k => M < (k - Q k) + 2) ⊆
        Finset.Icc (2 * M - 2 - B) (2 * M - 2) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hZk := (hB k (by omega) (by omega)).1
      have hqk : Q k ≤ k := by
        by_cases hk1 : k = 1
        · subst hk1; omega
        · have := hleg k (by omega) (by omega); omega
      dsimp only [Zval] at hZk
      omega
    calc ((Finset.Icc 1 (2 * M - 2)).filter (fun k => M < (k - Q k) + 2)).card
        ≤ (Finset.Icc (2 * M - 2 - B) (2 * M - 2)).card := Finset.card_le_card hsub
      _ ≤ B + 1 := by rw [Nat.card_Icc]; omega
  have hcard_a : ((Finset.Icc 2 (2 * M - 1)).card : ℤ) = 2 * (M : ℤ) - 2 := by
    rw [Nat.card_Icc]; omega
  have hcard_b : ((Finset.Icc 1 (2 * M - 2)).card : ℤ) = 2 * (M : ℤ) - 2 := by
    rw [Nat.card_Icc]; omega
  have hZ1 : Zval Q 1 = 1 := by dsimp only [Zval]; rw [hQ1]; norm_num
  have hZ2 : Zval Q 2 = 0 := by dsimp only [Zval]; rw [hQ2]; norm_num
  have hZ2M := (hB (2 * M) (by omega) le_rfl).1
  have hZ2Mm1 := (hB (2 * M - 1) (by omega) (by omega)).1
  have hov_aZ : (((Finset.Icc 2 (2 * M - 1)).filter (fun k => M < k - Q k + 1)).card : ℤ) ≤ (B : ℤ) := by
    exact_mod_cast hov_a
  have hov_bZ : (((Finset.Icc 1 (2 * M - 2)).filter (fun k => M < k - Q k + 2)).card : ℤ) ≤ (B : ℤ) + 1 := by
    exact_mod_cast hov_b
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
  rw [hcard_a] at hfib_a
  rw [hcard_b] at hfib_b
  rw [hsum_a, hsum_b, hZ1, hZ2] at htele
  dsimp only [Zsum] at htele hfib_a hfib_b ⊢
  have ha_err : 2 * (∑ j ∈ Finset.Icc 1 M, Zval Q j) -
      (∑ k ∈ Finset.Icc 2 (2 * M - 1), Zval Q ((k - Q k) + 1)) ≤ 2 * (B : ℤ) ^ 2 + 2 * (B : ℤ) := by
    nlinarith only [hfib_a, hov_aZ, hB0]
  have hb_err : 2 * (∑ j ∈ Finset.Icc 1 M, Zval Q j) -
      (∑ k ∈ Finset.Icc 1 (2 * M - 2), Zval Q ((k - Q k) + 2)) ≤ 2 * (B : ℤ) ^ 2 + 4 * (B : ℤ) := by
    nlinarith only [hfib_b, hov_bZ, hB0]
  exact ⟨hS_ub, by linarith only [htele, ha_err, hb_err, hZ2M, hZ2Mm1]⟩

private lemma satz9c_dichotomy :
    ∀ (Q : ℕ → ℕ) (N0 m0 : ℕ), 3 ≤ N0 → 1 ≤ m0 →
      (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ n, N0 ≤ n → Q (n - 1) < n ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m, m0 ≤ m → ∀ N, ((Finset.Icc 1 N).filter (fun k => k - Q k = m)).card ≤ 2) →
      ∀ c : ℝ, 0 ≤ c → c < Real.sqrt (3 / 32) →
      ∀ N1 : ℕ, ∃ n, N1 ≤ n ∧ c * Real.sqrt (n : ℝ) < |(Q n : ℝ) - (n : ℝ) / 2| := by
  intro Q N0 m0 hN0 hm0 hQbnd hQrec hmult c hc0 hc_lt N1
  by_contra hno
  push_neg at hno
  have hZ_real : ∀ n, N1 ≤ n → |(Zval Q n : ℝ)| ≤ 2 * c * Real.sqrt (n : ℝ) := by
    intro n hn
    have h := hno n hn
    have heq : (Zval Q n : ℝ) = 2 * ((Q n : ℝ) - (n : ℝ) / 2) := by
      dsimp only [Zval]; push_cast; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hc_sq : c ^ 2 < 3 / 32 := by
    have h1 : Real.sqrt (3 / 32) ^ 2 = 3 / 32 := Real.sq_sqrt (by norm_num)
    nlinarith only [hc0, hc_lt, h1, Real.sqrt_nonneg (3 / 32)]
  have hc_half : 2 * c < 1 := by nlinarith only [hc0, hc_sq]
  let K0 : ℕ := max N0 (max N1 (4 * m0 + 8))
  have hK0_N0 : N0 ≤ K0 := le_max_left _ _
  have hK0_N1 : N1 ≤ K0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK0_m0 : 4 * m0 + 8 ≤ K0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hR_ge_m0 : ∀ k, K0 ≤ k → m0 ≤ k - Q k ∧ 1 ≤ k - Q k := by
    intro k hk
    have hZ := hZ_real k (le_trans hK0_N1 hk)
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) / 2 := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
      nlinarith only [hk4, hsq, Real.sqrt_nonneg (k : ℝ)]
    have hZk_le : (Zval Q k : ℝ) ≤ (k : ℝ) / 2 := by
      have h1 := (abs_le.mp hZ).2
      nlinarith only [h1, hc_half, hc0, hsqrt_le, Real.sqrt_nonneg (k : ℝ)]
    have hQk_le : Q k ≤ k := (hQbnd k (by omega)).2
    have h2R : (k : ℝ) / 2 ≤ 2 * ((k - Q k : ℕ) : ℝ) := by
      have h1 : (Zval Q k : ℝ) = (k : ℝ) - 2 * ((k - Q k : ℕ) : ℝ) := by
        dsimp only [Zval]
        have : ((k - Q k : ℕ) : ℝ) = (k : ℝ) - (Q k : ℝ) := Nat.cast_sub hQk_le
        push_cast; linarith
      linarith
    have hR_real : (m0 : ℝ) ≤ ((k - Q k : ℕ) : ℝ) := by
      have hm0_le : (4 * m0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 * m0 ≤ k by omega)
      linarith
    have hRm0 : m0 ≤ k - Q k := by exact_mod_cast hR_real
    exact ⟨hRm0, by omega⟩
  have hS_lin_ub : ∀ M, K0 + 1 ≤ M → Zsum Q (2 * M) ≤ (4 * (K0 : ℤ) + 1) * (M : ℤ) := by
    intro M hM
    let A := Finset.Icc K0 (2 * M)
    have hAcard : A.card = 2 * M + 1 - K0 := by dsimp only [A]; rw [Nat.card_Icc]
    have hlc := layer_cake_mult2_lower A (fun k => k - Q k) (M - K0)
      (fun k hk => (hR_ge_m0 k (Finset.mem_Icc.mp hk).1).2)
      (fun m _ => by
        by_cases hm' : m0 ≤ m
        · calc (A.filter (fun k => k - Q k = m)).card
              ≤ ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = m)).card := by
                refine Finset.card_le_card (fun k hk => ?_)
                simp only [A, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
            _ ≤ 2 := hmult m hm' (2 * M)
        · have hemp : A.filter (fun k => k - Q k = m) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro k hk
            have := (hR_ge_m0 k (Finset.mem_Icc.mp hk).1).1; omega
          rw [hemp]; simp)
      (by rw [hAcard]; omega)
    have hR_tot : (M - K0) * (M + 2) ≤ ∑ k ∈ Finset.Icc 1 (2 * M), (k - Q k) := by
      have hsub : A ⊆ Finset.Icc 1 (2 * M) := by
        intro k hk; simp only [A, Finset.mem_Icc] at hk ⊢; omega
      have h1 : (M - K0) * (M + 2) ≤ (M - K0) * (A.card + 1 - (M - K0)) := by
        rw [hAcard]; exact Nat.mul_le_mul_left _ (by omega)
      exact le_trans h1 (le_trans hlc (Finset.sum_le_sum_of_subset hsub))
    have hZ_eq : Zsum Q (2 * M) =
        (∑ k ∈ Finset.Icc 1 (2 * M), (k : ℤ)) - 2 * (∑ k ∈ Finset.Icc 1 (2 * M), ((k - Q k : ℕ) : ℤ)) := by
      dsimp only [Zsum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_Icc.mp hk
      have hle : Q k ≤ k := (hQbnd k hk'.1).2
      dsimp only [Zval]; omega
    have hlin := two_mul_sum_Icc_eq (2 * M)
    have hRZ : ((M : ℤ) - (K0 : ℤ)) * ((M : ℤ) + 2) ≤
        ∑ k ∈ Finset.Icc 1 (2 * M), ((k - Q k : ℕ) : ℤ) := by
      have hcast : (((M - K0) * (M + 2) : ℕ) : ℤ) ≤
          ∑ k ∈ Finset.Icc 1 (2 * M), ((k - Q k : ℕ) : ℤ) := by exact_mod_cast hR_tot
      have hsub : ((M - K0 : ℕ) : ℤ) = (M : ℤ) - (K0 : ℤ) := by omega
      push_cast at hcast; rw [hsub] at hcast; exact hcast
    rw [hZ_eq]; push_cast at hlin
    have hM_Z : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (show 2 ≤ M by omega)
    have hK0_Z : (0 : ℤ) ≤ (K0 : ℤ) := Nat.cast_nonneg _
    nlinarith only [hlin, hRZ, hM_Z, hK0_Z]
  let B0 : ℕ := (Finset.Icc 1 (K0 + 2)).sup (fun k => (Zval Q k).natAbs)
  have hB0 : ∀ k, 1 ≤ k → k ≤ K0 + 2 → (Zval Q k).natAbs ≤ B0 := fun k hk1 hk2 =>
    Finset.le_sup (f := fun j => (Zval Q j).natAbs) (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  let Nstart : ℕ := K0 + 2
  let Cpref : ℤ :=
    2 * (∑ k ∈ Finset.Icc 1 (Nstart - 1), Zval Q k) +
    (∑ k ∈ Finset.Icc 1 (Nstart - 2), Zval Q k) +
    (∑ k ∈ Finset.Icc 1 (Nstart - 3), Zval Q k) -
    3 * ((Nstart - 1 : ℕ) : ℤ)
  exact satz9c_iteration Q K0 B0 Nstart Cpref c rfl hc0 hc_sq hB0
    (fun n hn => hZ_real n (by omega)) hS_lin_ub
    (fun M B hM hB =>
      satz9c_dyadic_step Q Nstart m0 M B (by omega) hM hQbnd
        (fun n hn => hQrec n (by omega))
        (fun k hk => (hR_ge_m0 k (by omega)).1)
        hmult hB)

end Satz9Hilfslemmas

/-- **Satz 9 (Unbedingte Dual-Multiplizitäts-`√n`-Dichotomie mit scharfer Konstante `√(3/32)`):**
Mit `Zval Q k = 2 Q(k) - k` und `Zsum Q N = ∑_{k=1}^N Zval Q k` gelten:
1. **Teil 9a (Exaktes `2M`-Teleskop):** Für jede legale Lösung auf `[1..2M]` (`M ≥ 2`) gilt
   `4·S(2M) - 3·Z(1) - 2·Z(2) - 2·Z(2M) - Z(2M-1) = 2 ∑_{n=3}^{2M} Z(a_n) + 2 ∑_{n=3}^{2M} Z(b_n) + 6M - 6`.
2. **Teil 9b (Exakte dyadische Schrittungleichung unter `N_R ≤ 2`):** Gilt zusätzlich `Q 1 = Q 2 = 1`,
   `1 ≤ k - Q k` auf `[2..2M]`, Multiplizität `≤ 2` von `R(k) = k - Q(k)` für alle `m ≥ 1` und
   `|Zval Q k| ≤ B` auf `[1..2M]` (ohne Nebenbedingung an `B` vs. `M`!), so folgen:
   - `Zsum Q (2 * M) ≤ M`,
   - **`4 * Zsum Q (2 * M) - 8 * Zsum Q M ≥ 6 * M - 8 * B^2 - 15 * B - 3`**.
3. **Teil 9c (Unbedingte schließliche `√n`-Dichotomie für alle globalen Lösungen):**
   Erfüllt eine globale legale Lösung `Q` (ab beliebigem `N0 ≥ 3`, mit `1 ≤ Q k ≤ k`) schließlich
   `N_R(m) ≤ 2` für alle `m ≥ m0`, so gilt für **jedes** `0 ≤ c < √(3/32)` und **jedes** `N1`:
   **`∃ n ≥ N1, |(Q n : ℝ) - n / 2| > c * √n`**! -/
theorem satz9_unbedingte_dual_multiplizitaet_sqrt_n_dichotomie :
    -- Teil 9a: Exaktes 2M-Teleskop
    (∀ (Q : ℕ → ℕ) (M : ℕ), 2 ≤ M →
      (∀ n, 3 ≤ n → n ≤ 2 * M → Q (n - 1) < n ∧ Q (n - 2) < n) →
      (∀ n, 3 ≤ n → n ≤ 2 * M → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      4 * Zsum Q (2 * M) - 3 * Zval Q 1 - 2 * Zval Q 2 - 2 * Zval Q (2 * M) - Zval Q (2 * M - 1) =
        2 * (∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 1))) +
        2 * (∑ n ∈ Finset.Icc 3 (2 * M), Zval Q (n - Q (n - 2))) +
        6 * (M : ℤ) - 6) ∧
    -- Teil 9b: Exakte dyadische Schrittungleichung unter N_R ≤ 2
    (∀ (Q : ℕ → ℕ) (M B : ℕ), 2 ≤ M →
      Q 1 = 1 → Q 2 = 1 →
      (∀ k, 2 ≤ k → k ≤ 2 * M → 1 ≤ Q k ∧ Q k < k) →
      (∀ n, 3 ≤ n → n ≤ 2 * M → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m, 1 ≤ m → ((Finset.Icc 1 (2 * M)).filter (fun k => k - Q k = m)).card ≤ 2) →
      (∀ k, 1 ≤ k → k ≤ 2 * M → -(B : ℤ) ≤ Zval Q k ∧ Zval Q k ≤ (B : ℤ)) →
      Zsum Q (2 * M) ≤ (M : ℤ) ∧
      6 * (M : ℤ) - 8 * (B : ℤ) ^ 2 - 15 * (B : ℤ) - 3 ≤
        4 * Zsum Q (2 * M) - 8 * Zsum Q M) ∧
    -- Teil 9c: Unbedingte schließliche √n-Dichotomie mit scharfer Konstante √(3/32)
    (∀ (Q : ℕ → ℕ) (N0 m0 : ℕ), 3 ≤ N0 → 1 ≤ m0 →
      (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ n, N0 ≤ n → Q (n - 1) < n ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m, m0 ≤ m → ∀ N, ((Finset.Icc 1 N).filter (fun k => k - Q k = m)).card ≤ 2) →
      ∀ c : ℝ, 0 ≤ c → c < Real.sqrt (3 / 32) →
      ∀ N1 : ℕ, ∃ n, N1 ≤ n ∧ c * Real.sqrt (n : ℝ) < |(Q n : ℝ) - (n : ℝ) / 2|) :=
  ⟨satz9a_telescope, satz9b_dyadic_step, satz9c_dichotomy⟩

-- ============================================================================
-- SATZ 10: PARITÄTS-OBSTRUKTION, KEINE INJEKTIVITÄT & DOPPELWERTE-SCHRANKE
-- ============================================================================

section Satz10Hilfslemmas

/-- Layer-Cake-Untergrenze für jede endliche Menge positiver natürlicher Zahlen:
`T.card * (T.card + 1) ≤ 2 * ∑ m ∈ T, m`. -/
private lemma two_mul_sum_pos_finset_ge (T : Finset ℕ) (hpos : ∀ m ∈ T, 1 ≤ m) :
    T.card * (T.card + 1) ≤ 2 * ∑ m ∈ T, m := by
  have hstep : ∀ t ∈ Finset.Icc 1 T.card,
      T.card + 1 - t ≤ (T.filter (fun m => t ≤ m)).card := by
    intro t ht
    have ht1 := (Finset.mem_Icc.mp ht).1
    have hlt_sub : T.filter (fun m => m < t) ⊆ Finset.Icc 1 (t - 1) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨hpos m hm.1, by omega⟩
    have hlt_card : (T.filter (fun m => m < t)).card ≤ t - 1 := by
      calc (T.filter (fun m => m < t)).card
          ≤ (Finset.Icc 1 (t - 1)).card := Finset.card_le_card hlt_sub
        _ = t - 1 := by rw [Nat.card_Icc]; omega
    have hpart : (T.filter (fun m => m < t)).card + (T.filter (fun m => t ≤ m)).card = T.card := by
      have hnot : T.filter (fun m => ¬ (m < t)) = T.filter (fun m => t ≤ m) := by
        ext m; simp only [Finset.mem_filter, not_lt]
      rw [← hnot]
      exact Finset.card_filter_add_card_filter_not (fun m => m < t)
    omega
  have hdouble : ∑ t ∈ Finset.Icc 1 T.card, (T.filter (fun m => t ≤ m)).card ≤ ∑ m ∈ T, m := by
    calc ∑ t ∈ Finset.Icc 1 T.card, (T.filter (fun m => t ≤ m)).card
        = ∑ t ∈ Finset.Icc 1 T.card, ∑ m ∈ T, (if t ≤ m then 1 else 0) := by
          refine Finset.sum_congr rfl (fun t _ => by rw [Finset.card_filter])
      _ = ∑ m ∈ T, ∑ t ∈ Finset.Icc 1 T.card, (if t ≤ m then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ m ∈ T, m := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          rw [← Finset.card_filter]
          have hsub : (Finset.Icc 1 T.card).filter (fun t => t ≤ m) ⊆ Finset.Icc 1 m := by
            intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
          calc ((Finset.Icc 1 T.card).filter (fun t => t ≤ m)).card
              ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
            _ = m := by rw [Nat.card_Icc]; omega
  have hrhs : 2 * ∑ t ∈ Finset.Icc 1 T.card, (T.card + 1 - t) = T.card * (T.card + 1) := by
    have hbij : ∑ t ∈ Finset.Icc 1 T.card, (T.card + 1 - t) = ∑ k ∈ Finset.Icc 1 T.card, k := by
      refine Finset.sum_nbij (fun t => T.card + 1 - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro x hx y hy hxy
        dsimp only at hxy
        simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨T.card + 1 - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
        dsimp only; omega
      · intro _ _; rfl
    rw [hbij]
    zify
    exact two_mul_sum_Icc_eq T.card
  have hle := Finset.sum_le_sum hstep
  omega

/-- Eigenständige kompakte Dual-Alter-Energie-Obergrenze für globale legale Lösungen:
`3 * ∑_{k=1}^N Q k ≤ N*(N + 1) + (∑_{k=1}^{N0-1} Q k) + 3 * N`. -/
private lemma dual_age_energy_sum_Q_ub
    (Q : ℕ → ℕ) (N0 : ℕ) (hN0 : 3 ≤ N0)
    (hleg : ∀ k, 1 ≤ k → Q k ≤ k)
    (hrec : ∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))
    (hpos_arg : ∀ n, N0 ≤ n → 1 ≤ n - Q (n - 1) ∧ 1 ≤ n - Q (n - 2)) :
    ∀ N, N0 ≤ N →
      3 * (∑ k ∈ Finset.Icc 1 N, (Q k : ℤ)) ≤
        (N : ℤ) * ((N : ℤ) + 1) + (∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℤ)) + 3 * (N : ℤ) := by
  intro N hN
  have hpt : ∀ n ∈ Finset.Icc N0 N,
      (Q n : ℤ) ≤ (((n - 1 : ℕ) : ℤ) - (Q (n - 1) : ℤ)) +
                  (((n - 2 : ℕ) : ℤ) - (Q (n - 2) : ℤ)) + 3 := by
    intro n hn
    have hns := (Finset.mem_Icc.mp hn).1
    have h1 := hrec n hns
    have hp := hpos_arg n hns
    have hl1 := hleg (n - Q (n - 1)) hp.1
    have hl2 := hleg (n - Q (n - 2)) hp.2
    have hq1 := hleg (n - 1) (by omega)
    have hq2 := hleg (n - 2) (by omega)
    omega
  have hsum_tail := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_tail
  let A : ℕ → ℤ := fun k => (k : ℤ) - (Q k : ℤ)
  have hA_nn : ∀ k ∈ Finset.Icc 1 N, 0 ≤ A k := by
    intro k hk; dsimp only [A]
    have := hleg k (Finset.mem_Icc.mp hk).1; omega
  have hshift1 : ∑ n ∈ Finset.Icc N0 N, A (n - 1) ≤ ∑ k ∈ Finset.Icc 1 N, A k := by
    rw [sum_Icc_shift A N0 N 1 (by omega) hN]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk _ => hA_nn k hk)
  have hshift2 : ∑ n ∈ Finset.Icc N0 N, A (n - 2) ≤ ∑ k ∈ Finset.Icc 1 N, A k := by
    rw [sum_Icc_shift A N0 N 2 (by omega) hN]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk _ => hA_nn k hk)
  have hsplit : ∑ k ∈ Finset.Icc 1 N, (Q k : ℤ) =
      (∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℤ)) + (∑ n ∈ Finset.Icc N0 N, (Q n : ℤ)) := by
    have h := sum_Icc_split (fun k => (Q k : ℤ)) 1 (N0 - 1) N (by omega) (by omega)
    rw [show N0 - 1 + 1 = N0 by omega] at h; exact h
  have hAsum : ∑ k ∈ Finset.Icc 1 N, A k =
      (∑ k ∈ Finset.Icc 1 N, (k : ℤ)) - (∑ k ∈ Finset.Icc 1 N, (Q k : ℤ)) := by
    dsimp only [A]; rw [Finset.sum_sub_distrib]
  have hlin := two_mul_sum_Icc_eq N
  have hcnt : ((N + 1 - N0 : ℕ) : ℤ) ≤ (N : ℤ) := by omega
  dsimp only [A] at hshift1 hshift2 hAsum
  linarith

end Satz10Hilfslemmas

/-- Anzahl der Werte `m`, die von `Q` auf `[1..N]` genau zweimal angenommen werden. -/
def doubleHitCount (Q : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((Finset.image Q (Finset.Icc 1 N)).filter
    (fun m => ((Finset.Icc 1 N).filter (fun k => Q k = m)).card = 2)).card

/-- **Satz 10 (Paritäts-Obstruktion, Unmöglichkeit schließlicher Injektivität & Doppelwerte-Schranke):**
1. **Teil A (Lokale 7-Punkte- & globale Paritäts-Obstruktion gegen `|2Q(n) - n| ≤ 1`):**
   Für kein `t ≥ 1` existiert eine Folge `Q` mit `|2Q(k) - k| ≤ 1` auf den 7 Indizes
   `{2t+2, 4t, 4t+1, 4t+2, 8t, 8t+1, 8t+2}` und der Hofstadter-Rekursion bei `4t+2` und `8t+2`.
   Folglich erfüllt keine globale Lösung schließlich `|2Q(n) - n| ≤ 1`.
2. **Teil B1 (Unmöglichkeit schließlicher Index-Injektivität):**
   Keine globale legale Lösung `Q` der Hofstadter-Rekursion ist ab irgendeinem `M0` injektiv.
3. **Teil B2 (Exakte Doppelwerte-Ungleichung & scharfe Schranke `(3 - √3)/6 ≈ 21,13%`):**
   - Für jedes `Q` mit `1 ≤ Q k` und Faser-Multiplizität `≤ 2` auf `[1..N]` gilt mit
     `s2 = doubleHitCount Q N` exakt:
     **`2 * s2^2 - 2 * N * s2 + N^2 + N ≤ 2 * ∑_{k=1}^N Q k`** (sowie `2 * s2 ≤ N`).
   - Für jede globale legale Hofstadter-Lösung mit `N_Q ≤ 2` gilt für jedes `ε > 0` ab einem `N_ε`:
     **`(doubleHitCount Q N : ℝ) / N ≥ (3 - √3) / 6 - ε`**!
   - Gilt schärfer `∑_{k=1}^N Q k ≤ (1/4 + δ) * N^2` (`δ ≥ 0`), so folgt sofort
     **`(doubleHitCount Q N : ℝ) / N ≥ 1/2 - √δ`**. -/
theorem satz10_paritaets_obstruktion_halb_band_und_injektivitaets_doppelwerte_schranke :
    -- Teil A1: Lokale 7-Punkte-Paritäts-Obstruktion
    (∀ (Q : ℕ → ℕ) (t : ℕ), 1 ≤ t →
      |Zval Q (2 * t + 2)| ≤ 1 →
      |Zval Q (4 * t)| ≤ 1 → |Zval Q (4 * t + 1)| ≤ 1 → |Zval Q (4 * t + 2)| ≤ 1 →
      |Zval Q (8 * t)| ≤ 1 → |Zval Q (8 * t + 1)| ≤ 1 → |Zval Q (8 * t + 2)| ≤ 1 →
      Q (4 * t + 2) = Q (4 * t + 2 - Q (4 * t + 1)) + Q (4 * t + 2 - Q (4 * t)) →
      Q (8 * t + 2) = Q (8 * t + 2 - Q (8 * t + 1)) + Q (8 * t + 2 - Q (8 * t)) →
      False) ∧
    -- Teil A2: Globale Unmöglichkeit von schließlich |2Q(n) - n| ≤ 1
    (∀ (Q : ℕ → ℕ) (N0 : ℕ), 3 ≤ N0 →
      (∀ n, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      ¬ ∃ N1, ∀ n, N1 ≤ n → |Zval Q n| ≤ 1) ∧
    -- Teil B1: Keine globale legale Lösung ist schließlich index-injektiv
    (∀ (Q : ℕ → ℕ) (N0 : ℕ), 3 ≤ N0 →
      (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ n, N0 ≤ n → 1 ≤ n - Q (n - 1) ∧ 1 ≤ n - Q (n - 2) ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      ¬ ∃ M0, ∀ i j, M0 ≤ i → M0 ≤ j → Q i = Q j → i = j) ∧
    -- Teil B2a: Exakte ganzzahlige Doppelwerte-Ungleichung
    (∀ (Q : ℕ → ℕ) (N : ℕ),
      (∀ k, 1 ≤ k → k ≤ N → 1 ≤ Q k) →
      (∀ m, 1 ≤ m → ((Finset.Icc 1 N).filter (fun k => Q k = m)).card ≤ 2) →
      2 * doubleHitCount Q N ≤ N ∧
      2 * (doubleHitCount Q N : ℤ) ^ 2 - 2 * (N : ℤ) * (doubleHitCount Q N : ℤ) +
        (N : ℤ) ^ 2 + (N : ℤ) ≤ 2 * (∑ k ∈ Finset.Icc 1 N, (Q k : ℤ))) ∧
    -- Teil B2b: Scharfe asymptotische Untergrenze (3 - √3)/6 für globale Hofstadter-Lösungen mit N_Q ≤ 2
    (∀ (Q : ℕ → ℕ) (N0 : ℕ), 3 ≤ N0 →
      (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ n, N0 ≤ n → 1 ≤ n - Q (n - 1) ∧ 1 ≤ n - Q (n - 2) ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m N, 1 ≤ m → ((Finset.Icc 1 N).filter (fun k => Q k = m)).card ≤ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ Nε, ∀ N, Nε ≤ N →
        (3 - Real.sqrt 3) / 6 - ε ≤ (doubleHitCount Q N : ℝ) / (N : ℝ)) ∧
    -- Teil B2c: Verschärfung auf 1/2 - √δ unter ∑ Q ≤ (1/4 + δ) N²
    (∀ (Q : ℕ → ℕ) (N : ℕ) (δ : ℝ), 1 ≤ N → 0 ≤ δ →
      (∀ k, 1 ≤ k → k ≤ N → 1 ≤ Q k) →
      (∀ m, 1 ≤ m → ((Finset.Icc 1 N).filter (fun k => Q k = m)).card ≤ 2) →
      (∑ k ∈ Finset.Icc 1 N, (Q k : ℝ)) ≤ (1 / 4 + δ) * (N : ℝ) ^ 2 →
      1 / 2 - Real.sqrt δ ≤ (doubleHitCount Q N : ℝ) / (N : ℝ)) := by
  have hA1 :
      ∀ (Q : ℕ → ℕ) (t : ℕ), 1 ≤ t →
      |Zval Q (2 * t + 2)| ≤ 1 →
      |Zval Q (4 * t)| ≤ 1 → |Zval Q (4 * t + 1)| ≤ 1 → |Zval Q (4 * t + 2)| ≤ 1 →
      |Zval Q (8 * t)| ≤ 1 → |Zval Q (8 * t + 1)| ≤ 1 → |Zval Q (8 * t + 2)| ≤ 1 →
      Q (4 * t + 2) = Q (4 * t + 2 - Q (4 * t + 1)) + Q (4 * t + 2 - Q (4 * t)) →
      Q (8 * t + 2) = Q (8 * t + 2 - Q (8 * t + 1)) + Q (8 * t + 2 - Q (8 * t)) →
      False := by
    intro Q t ht h22 h40 h41 h42 h80 h81 h82 hrec4 hrec8
    have heven : ∀ m, |Zval Q (2 * m)| ≤ 1 → Q (2 * m) = m := by
      intro m hm; dsimp only [Zval] at hm
      have := abs_le.mp hm; omega
    have hodd : ∀ m, |Zval Q (2 * m + 1)| ≤ 1 → Q (2 * m + 1) = m ∨ Q (2 * m + 1) = m + 1 := by
      intro m hm; dsimp only [Zval] at hm
      have := abs_le.mp hm; omega
    have hQ22 : Q (2 * t + 2) = t + 1 := by
      simpa [show 2 * (t + 1) = 2 * t + 2 by ring] using heven (t + 1) (by simpa [show 2 * (t + 1) = 2 * t + 2 by ring] using h22)
    have hQ40 : Q (4 * t) = 2 * t := by
      simpa [show 2 * (2 * t) = 4 * t by ring] using heven (2 * t) (by simpa [show 2 * (2 * t) = 4 * t by ring] using h40)
    have hQ42 : Q (4 * t + 2) = 2 * t + 1 := by
      simpa [show 2 * (2 * t + 1) = 4 * t + 2 by ring] using heven (2 * t + 1) (by simpa [show 2 * (2 * t + 1) = 4 * t + 2 by ring] using h42)
    have hQ80 : Q (8 * t) = 4 * t := by
      simpa [show 2 * (4 * t) = 8 * t by ring] using heven (4 * t) (by simpa [show 2 * (4 * t) = 8 * t by ring] using h80)
    have hQ82 : Q (8 * t + 2) = 4 * t + 1 := by
      simpa [show 2 * (4 * t + 1) = 8 * t + 2 by ring] using heven (4 * t + 1) (by simpa [show 2 * (4 * t + 1) = 8 * t + 2 by ring] using h82)
    have hQ41_cases : Q (4 * t + 1) = 2 * t ∨ Q (4 * t + 1) = 2 * t + 1 := by
      simpa [show 2 * (2 * t) + 1 = 4 * t + 1 by ring] using hodd (2 * t) (by simpa [show 2 * (2 * t) + 1 = 4 * t + 1 by ring] using h41)
    have hQ81_cases : Q (8 * t + 1) = 4 * t ∨ Q (8 * t + 1) = 4 * t + 1 := by
      simpa [show 2 * (4 * t) + 1 = 8 * t + 1 by ring] using hodd (4 * t) (by simpa [show 2 * (4 * t) + 1 = 8 * t + 1 by ring] using h81)
    have hQ41 : Q (4 * t + 1) = 2 * t + 1 := by
      rcases hQ41_cases with h | h
      · rw [hQ42, hQ40, h, show 4 * t + 2 - 2 * t = 2 * t + 2 by omega, hQ22] at hrec4
        omega
      · exact h
    rw [hQ82, hQ80, show 8 * t + 2 - 4 * t = 4 * t + 2 by omega, hQ42] at hrec8
    rcases hQ81_cases with h | h
    · rw [h, show 8 * t + 2 - 4 * t = 4 * t + 2 by omega, hQ42] at hrec8; omega
    · rw [h, show 8 * t + 2 - (4 * t + 1) = 4 * t + 1 by omega, hQ41] at hrec8; omega
  have hB2a :
      ∀ (Q : ℕ → ℕ) (N : ℕ),
      (∀ k, 1 ≤ k → k ≤ N → 1 ≤ Q k) →
      (∀ m, 1 ≤ m → ((Finset.Icc 1 N).filter (fun k => Q k = m)).card ≤ 2) →
      2 * doubleHitCount Q N ≤ N ∧
      2 * (doubleHitCount Q N : ℤ) ^ 2 - 2 * (N : ℤ) * (doubleHitCount Q N : ℤ) +
        (N : ℤ) ^ 2 + (N : ℤ) ≤ 2 * (∑ k ∈ Finset.Icc 1 N, (Q k : ℤ)) := by
    intro Q N hpos hmult
    let A : Finset ℕ := Finset.image Q (Finset.Icc 1 N)
    let c : ℕ → ℕ := fun m => ((Finset.Icc 1 N).filter (fun k => Q k = m)).card
    let B : Finset ℕ := A.filter (fun m => c m = 2)
    have hB_card : B.card = doubleHitCount Q N := rfl
    have hA_pos : ∀ m ∈ A, 1 ≤ m := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact hpos k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    have hB_pos : ∀ m ∈ B, 1 ≤ m := fun m hm => hA_pos m (Finset.mem_filter.mp hm).1
    -- Für jedes m ∈ A gilt c m ∈ {1, 2}, also c m = 1 + (if m ∈ B then 1 else 0)
    have hc_eq : ∀ m ∈ A, c m = 1 + (if m ∈ B then 1 else 0) := by
      intro m hm
      have hge1 : 1 ≤ c m := by
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
      have hle2 : c m ≤ 2 := hmult m (hA_pos m hm)
      by_cases h2 : c m = 2
      · have hmem : m ∈ B := Finset.mem_filter.mpr ⟨hm, h2⟩
        simp [hmem, h2]
      · have hnot : m ∉ B := by simp [B, h2]
        simp [hnot]; omega
    -- Zählidentität: N = A.card + B.card
    have hN_eq : N = A.card + B.card := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := A)
        (g := Q) (f := fun _ => (1 : ℕ)) (fun k hk => Finset.mem_image_of_mem Q hk)
      have hcardI : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
      have hsum_c : ∑ m ∈ A, c m = N := by simpa [c, hcardI] using h1
      have hsum_split : ∑ m ∈ A, c m = A.card + B.card := by
        calc ∑ m ∈ A, c m
            = ∑ m ∈ A, (1 + (if m ∈ B then 1 else 0)) := Finset.sum_congr rfl hc_eq
          _ = (∑ _m ∈ A, 1) + (∑ m ∈ A, (if m ∈ B then 1 else 0)) := Finset.sum_add_distrib
          _ = A.card + (A.filter (fun m => m ∈ B)).card := by simp [Finset.card_filter]
          _ = A.card + B.card := by
              congr 1; congr 1; ext m; simp only [B, Finset.mem_filter]; tauto
      omega
    have hB_le_A : B.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    -- Summen-Zerlegung: ∑_{k=1}^N Q k = ∑_{m ∈ A} m + ∑_{m ∈ B} m
    have hQsum_eq : ∑ k ∈ Finset.Icc 1 N, Q k = (∑ m ∈ A, m) + (∑ m ∈ B, m) := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := A)
        (g := Q) (f := Q) (fun k hk => Finset.mem_image_of_mem Q hk)
      have hfib : ∑ m ∈ A, c m * m = ∑ k ∈ Finset.Icc 1 N, Q k := by
        rw [← h1]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have hcongr : ∑ x ∈ (Finset.Icc 1 N).filter (fun k => Q k = m), Q x =
            ∑ _x ∈ (Finset.Icc 1 N).filter (fun k => Q k = m), m :=
          Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        rw [hcongr, Finset.sum_const, smul_eq_mul]
      rw [← hfib]
      calc ∑ m ∈ A, c m * m
          = ∑ m ∈ A, (m + (if m ∈ B then m else 0)) := by
            refine Finset.sum_congr rfl (fun m hm => ?_)
            rw [hc_eq m hm]; split_ifs <;> ring
        _ = (∑ m ∈ A, m) + (∑ m ∈ A, (if m ∈ B then m else 0)) := Finset.sum_add_distrib
        _ = (∑ m ∈ A, m) + (∑ m ∈ B, m) := by
            congr 1; rw [← Finset.sum_filter]
            congr 1; ext m; simp only [B, Finset.mem_filter]; tauto
    -- Zweimalige Anwendung von two_mul_sum_pos_finset_ge
    have hA_lb := two_mul_sum_pos_finset_ge A hA_pos
    have hB_lb := two_mul_sum_pos_finset_ge B hB_pos
    refine ⟨by omega, ?_⟩
    have hsumZ : (A.card : ℤ) * ((A.card : ℤ) + 1) + (B.card : ℤ) * ((B.card : ℤ) + 1) ≤
        2 * (∑ k ∈ Finset.Icc 1 N, (Q k : ℤ)) := by
      have hnat : A.card * (A.card + 1) + B.card * (B.card + 1) ≤ 2 * ∑ k ∈ Finset.Icc 1 N, Q k := by
        rw [hQsum_eq]; omega
      exact_mod_cast hnat
    have hAZ : (A.card : ℤ) = (N : ℤ) - (doubleHitCount Q N : ℤ) := by
      rw [← hB_card]; omega
    rw [hAZ, hB_card] at hsumZ
    nlinarith
  refine ⟨hA1, ?_, ?_, hB2a, ?_, ?_⟩
  · -- Teil A2: Globales Korollar
    intro Q N0 hN0 hrec
    rintro ⟨N1, hband⟩
    let t := max N0 N1 + 1
    have ht1 : 1 ≤ t := by omega
    exact hA1 Q t ht1
      (hband (2 * t + 2) (by omega))
      (hband (4 * t) (by omega)) (hband (4 * t + 1) (by omega)) (hband (4 * t + 2) (by omega))
      (hband (8 * t) (by omega)) (hband (8 * t + 1) (by omega)) (hband (8 * t + 2) (by omega))
      (by simpa [show 4 * t + 2 - 1 = 4 * t + 1 by omega, show 4 * t + 2 - 2 = 4 * t by omega] using
        hrec (4 * t + 2) (by omega))
      (by simpa [show 8 * t + 2 - 1 = 8 * t + 1 by omega, show 8 * t + 2 - 2 = 8 * t by omega] using
        hrec (8 * t + 2) (by omega))
  · -- Teil B1: Keine schließliche Index-Injektivität
    intro Q N0 hN0 hQbnd hQrec
    rintro ⟨M0, hinj⟩
    let M : ℕ := max M0 1
    let C0 : ℕ := ∑ k ∈ Finset.Icc 1 (N0 - 1), Q k
    let N : ℕ := max N0 (6 * M + 2 * C0 + 20)
    have hE := dual_age_energy_sum_Q_ub Q N0 hN0
      (fun k hk => (hQbnd k hk).2)
      (fun n hn => (hQrec n hn).2.2)
      (fun n hn => ⟨(hQrec n hn).1, (hQrec n hn).2.1⟩)
      N (le_max_left _ _)
    let S := Finset.Icc M N
    have hinjS : Set.InjOn Q (S : Set ℕ) := by
      intro i hi j hj hij
      simp only [S, Finset.mem_coe, Finset.mem_Icc] at hi hj
      exact hinj i j (by omega) (by omega) hij
    have hcard_img : (Finset.image Q S).card = N + 1 - M := by
      rw [Finset.card_image_of_injOn hinjS]; dsimp only [S]; rw [Nat.card_Icc]
    have hsum_img : ∑ m ∈ Finset.image Q S, m = ∑ k ∈ S, Q k :=
      Finset.sum_image (fun i hi j hj hij => hinjS hi hj hij)
    have himg_lb := two_mul_sum_pos_finset_ge (Finset.image Q S) (fun m hm => by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact (hQbnd k (by have := (Finset.mem_Icc.mp hk).1; omega)).1)
    rw [hcard_img, hsum_img] at himg_lb
    have hsubS : S ⊆ Finset.Icc 1 N := by
      intro k hk; simp only [S, Finset.mem_Icc] at hk ⊢; omega
    have hsum_le : ∑ k ∈ S, Q k ≤ ∑ k ∈ Finset.Icc 1 N, Q k :=
      Finset.sum_le_sum_of_subset hsubS
    have hlbZ : ((N + 1 - M : ℕ) : ℤ) * (((N + 1 - M : ℕ) : ℤ) + 1) ≤
        2 * (∑ k ∈ Finset.Icc 1 N, (Q k : ℤ)) := by
      have : (N + 1 - M) * (N + 1 - M + 1) ≤ 2 * ∑ k ∈ Finset.Icc 1 N, Q k := by omega
      exact_mod_cast this
    have hNM : ((N + 1 - M : ℕ) : ℤ) = (N : ℤ) + 1 - (M : ℤ) := by omega
    have hC0Z : ∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℤ) = (C0 : ℤ) := by
      dsimp only [C0]; push_cast; rfl
    rw [hNM] at hlbZ
    rw [hC0Z] at hE
    have hN_big : 6 * (M : ℤ) + 2 * (C0 : ℤ) + 20 ≤ (N : ℤ) := by
      exact_mod_cast (le_max_right N0 (6 * M + 2 * C0 + 20))
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (le_max_right M0 1)
    have hC0_nn : (0 : ℤ) ≤ (C0 : ℤ) := Nat.cast_nonneg _
    nlinarith
  · -- Teil B2b: Scharfe asymptotische Doppelwerte-Schranke (3 - √3)/6 - ε
    intro Q N0 hN0 hQbnd hQrec hmult ε hε
    let C0 : ℕ := ∑ k ∈ Finset.Icc 1 (N0 - 1), Q k
    obtain ⟨Kε, hKε⟩ := exists_nat_gt ((12 * (C0 : ℝ) + 48) / (36 * ε ^ 2 + 12 * Real.sqrt 3 * ε))
    refine ⟨max N0 (max Kε 1), fun N hN => ?_⟩
    have hN_N0 : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hN_Kε : Kε ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hE := dual_age_energy_sum_Q_ub Q N0 hN0
      (fun k hk => (hQbnd k hk).2)
      (fun n hn => (hQrec n hn).2.2)
      (fun n hn => ⟨(hQrec n hn).1, (hQrec n hn).2.1⟩)
      N hN_N0
    have hD := hB2a Q N (fun k hk1 _ => (hQbnd k hk1).1) (fun m hm => hmult m N hm)
    have hC0Z : ∑ k ∈ Finset.Icc 1 (N0 - 1), (Q k : ℤ) = (C0 : ℤ) := by
      dsimp only [C0]; push_cast; rfl
    rw [hC0Z] at hE
    -- Aus 3 * (2s^2 - 2Ns + N^2 + N) ≤ 6∑Q ≤ 2(N^2 + N + C0 + 3N) folgt
    -- (3N - 6s)^2 ≤ 3N^2 + 12 C0 + 48 N
    set s := doubleHitCount Q N
    have hquadZ : (3 * (N : ℤ) - 6 * (s : ℤ)) ^ 2 ≤
        3 * (N : ℤ) ^ 2 + 12 * (C0 : ℤ) + 48 * (N : ℤ) := by
      have h1 := hD.2
      nlinarith
    have hquadR : (3 * (N : ℝ) - 6 * (s : ℝ)) ^ 2 ≤
        3 * (N : ℝ) ^ 2 + 12 * (C0 : ℝ) + 48 * (N : ℝ) := by
      exact_mod_cast hquadZ
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_1
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hden_pos : 0 < 36 * ε ^ 2 + 12 * Real.sqrt 3 * ε := by positivity
    have hN_gt : (12 * (C0 : ℝ) + 48) / (36 * ε ^ 2 + 12 * Real.sqrt 3 * ε) < (N : ℝ) := by
      have : (Kε : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_Kε
      linarith
    have hrem : 12 * (C0 : ℝ) + 48 * (N : ℝ) ≤ (36 * ε ^ 2 + 12 * Real.sqrt 3 * ε) * (N : ℝ) ^ 2 := by
      have h1 : 12 * (C0 : ℝ) + 48 < (N : ℝ) * (36 * ε ^ 2 + 12 * Real.sqrt 3 * ε) :=
        (div_lt_iff₀ hden_pos).mp hN_gt
      have hC0_nn : (0 : ℝ) ≤ (C0 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq_bnd : (3 * (N : ℝ) - 6 * (s : ℝ)) ^ 2 ≤ ((Real.sqrt 3 + 6 * ε) * (N : ℝ)) ^ 2 := by
      nlinarith [hquadR, hrem, hsq3]
    have hdiff_nn : 0 ≤ 3 * (N : ℝ) - 6 * (s : ℝ) := by
      have : 2 * (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hD.1
      linarith
    have hrhs_nn : 0 ≤ (Real.sqrt 3 + 6 * ε) * (N : ℝ) := by positivity
    have hlin : 3 * (N : ℝ) - 6 * (s : ℝ) ≤ (Real.sqrt 3 + 6 * ε) * (N : ℝ) := by
      nlinarith [hsq_bnd, hdiff_nn, hrhs_nn]
    rw [le_div_iff₀ hNpos]
    linarith
  · -- Teil B2c: Verschärfung auf 1/2 - √δ unter ∑ Q ≤ (1/4 + δ) N²
    intro Q N δ hN hδ hpos hmult hQub
    have hD := hB2a Q N hpos hmult
    set s := doubleHitCount Q N
    have hDR : 2 * (s : ℝ) ^ 2 - 2 * (N : ℝ) * (s : ℝ) + (N : ℝ) ^ 2 ≤
        2 * (∑ k ∈ Finset.Icc 1 N, (Q k : ℝ)) := by
      have h1 : 2 * (s : ℝ) ^ 2 - 2 * (N : ℝ) * (s : ℝ) + (N : ℝ) ^ 2 + (N : ℝ) ≤
          2 * (∑ k ∈ Finset.Icc 1 N, (Q k : ℝ)) := by exact_mod_cast hD.2
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hdiff_nn : 0 ≤ (N : ℝ) - 2 * (s : ℝ) := by
      have : 2 * (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hD.1
      linarith
    have hsq : ((N : ℝ) - 2 * (s : ℝ)) ^ 2 ≤ (2 * Real.sqrt δ * (N : ℝ)) ^ 2 := by
      have hsqδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
      nlinarith [hDR, hQub, hsqδ]
    have hrhs_nn : 0 ≤ 2 * Real.sqrt δ * (N : ℝ) := by positivity
    have hlin : (N : ℝ) - 2 * (s : ℝ) ≤ 2 * Real.sqrt δ * (N : ℝ) := by
      nlinarith [hsq, hdiff_nn, hrhs_nn]
    rw [le_div_iff₀ hNpos]
    linarith

-- ============================================================================
-- AXIOM-AUDIT ALLER 10 PHASE-2-SÄTZE
-- ============================================================================

#print axioms satz1_conolly_dyadische_algebra_und_palindromie
#print axioms satz2_q1_erste_haelfte_lock_in_und_soliton_plateau
#print axioms satz3_q1_antikorrelation_blockwand_und_reset_attraktor
#print axioms satz4_q2_viertel_einbettung_und_quadratischer_soliton_schock
#print axioms satz5_turm_kausale_rechtstiefen_koinzidenz
#print axioms satz6_turm_praefix_konvergenz_und_globale_aequivalenz
#print axioms satz7_universelle_quiet_mod_q_invarianz_und_stufe1_instabilitaetsband
#print axioms satz8_k_mod3_bruch_und_truncated_binomial_turm
#print axioms satz9_unbedingte_dual_multiplizitaet_sqrt_n_dichotomie
#print axioms satz10_paritaets_obstruktion_halb_band_und_injektivitaets_doppelwerte_schranke

end Erdos422Phase2Operatorturm
