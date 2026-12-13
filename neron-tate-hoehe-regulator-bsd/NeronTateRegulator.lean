import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.Regulator
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

/-!
# Canonical Heights, Northcott Property, and Strict Positivity of the BSD Regulator

Self-contained Lean 4.33.1 formalization proving, unconditionally on standard axioms
`[propext, Classical.choice, Quot.sound]`, the complete height and regulator chain for elliptic
curves over fields with admissible absolute values and number fields:

1. `addSubMap_sym2x`: projective identity `(W.addSubMap).eval (P.sym2x Q) = c • (P+Q).sym2x (P-Q)`
   over any field of arbitrary characteristic (closes the `TODO` in
   `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean`).
2. `abs_logHeight_sym2x_sub_add_le` and `approx_parallelogram_law`: the Tate–Silverman approximate
   parallelogram law (closes the `TODO` in `Mathlib/NumberTheory/Height/EllipticCurve.lean`).
3. `tendsto_canonicalHeight` and `abs_canonicalHeight_sub_naiveHeight_le`: convergence of Tate's
   telescoping sequence `4⁻ⁿ hₓ(2ⁿ P) → ĥ(P)`.
4. `canonicalHeight_parallelogram`, `canonicalHeight_zsmul`, `neronTatePairing_add_left`,
   `neronTatePairing_zsmul_left`, `neronTatePairing_add_torsion`: exact quadraticity and
   `ℤ`-bilinearity of the Néron–Tate height pairing.
5. `regulatorOf_eq_of_mkQ_eq`, `regulatorOf_eq_of_basis`, `regulatorOf_eq_regulator`: lift- and
   `GL_r(ℤ)`-basis-independence of the elliptic regulator and exact agreement with
   `WeierstrassCurve.Affine.Point.regulator`.
6. `finite_naiveHeight_le`, `finite_canonicalHeight_le`, `canonicalHeight_eq_zero_iff_torsion`,
   `canonicalHeight_pos_of_not_torsion`, `regulatorOf_pos_of_linearIndependent`, `regulator_pos`:
   Northcott property on `W.Point`, torsion characterization `ĥ(P) = 0 ↔ P ∈ tors`, and strict
   positivity `0 < Point.regulator W` via integer-floor approximation `⌊k · wᵢ⌋`.
-/

open Filter
open scoped Topology BigOperators

/- ## Section 1: Algebraic identity for `WeierstrassCurve.addSubMap` on `Point.sym2x` -/

namespace WeierstrassCurve.Affine.Point

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

private lemma eval_addSubMap_zero (v : Fin 3 → K) :
    (W.addSubMap 0).eval v =
      v 0 ^ 2 - W.b₄ * v 0 * v 2 - W.b₆ * v 1 * v 2 - W.b₈ * v 2 ^ 2 := by
  simp [addSubMap]

private lemma eval_addSubMap_one (v : Fin 3 → K) :
    (W.addSubMap 1).eval v =
      2 * v 1 * v 0 + W.b₂ * v 0 * v 2 + W.b₄ * v 1 * v 2 + W.b₆ * v 2 ^ 2 := by
  simp [addSubMap]

private lemma eval_addSubMap_two (v : Fin 3 → K) :
    (W.addSubMap 2).eval v = v 1 ^ 2 - 4 * v 0 * v 2 := by
  simp [addSubMap]

variable [DecidableEq K]

private lemma addSubMap_sym2x_self [W.IsElliptic] {x₁ y₁ : K} (h₁ : W.Nonsingular x₁ y₁) :
    ∃ c : K, c ≠ 0 ∧
      (fun i : Fin 3 ↦ (W.addSubMap i).eval ((some x₁ y₁ h₁).sym2x (some x₁ y₁ h₁))) =
        c • (some x₁ y₁ h₁ + some x₁ y₁ h₁).sym2x (some x₁ y₁ h₁ - some x₁ y₁ h₁) := by
  have heq : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ -
      (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) = 0 :=
    sub_eq_zero.mpr ((W.equation_iff x₁ y₁).mp h₁.1)
  rw [sub_self]
  by_cases hy : y₁ = W.negY x₁ y₁
  · have hsum : some x₁ y₁ h₁ + some x₁ y₁ h₁ = 0 := add_self_of_Y_eq hy
    have hM : 2 * y₁ + W.a₁ * x₁ + W.a₃ = 0 := by
      have hy' : y₁ = -y₁ - W.a₁ * x₁ - W.a₃ := hy
      linear_combination hy'
    have h1 : (W.addSubMap 1).eval ((some x₁ y₁ h₁).sym2x (some x₁ y₁ h₁)) = 0 := by
      rw [sym2x_some_some, eval_addSubMap_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination (2 * y₁ + W.a₁ * x₁ + W.a₃) * hM - 4 * heq
    have h2 : (W.addSubMap 2).eval ((some x₁ y₁ h₁).sym2x (some x₁ y₁ h₁)) = 0 := by
      rw [sym2x_some_some, eval_addSubMap_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hne : (fun i : Fin 3 ↦ (W.addSubMap i).eval ((some x₁ y₁ h₁).sym2x (some x₁ y₁ h₁))) ≠ 0 :=
      W.addSubMap_ne_zero (sym2x_ne_zero _ _)
    have h0 : (W.addSubMap 0).eval ((some x₁ y₁ h₁).sym2x (some x₁ y₁ h₁)) ≠ 0 := by
      intro hz
      apply hne
      ext i
      fin_cases i
      · exact hz
      · exact h1
      · exact h2
    refine ⟨(W.addSubMap 0).eval ((some x₁ y₁ h₁).sym2x (some x₁ y₁ h₁)), h0, ?_⟩
    rw [hsum, sym2x_zero_zero]
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [mul_one]
    · dsimp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [mul_zero]
      exact h1
    · dsimp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      rw [mul_zero]
      exact h2
  · have hsum : some x₁ y₁ h₁ + some x₁ y₁ h₁ =
        some _ _ (nonsingular_add h₁ h₁ fun hxy ↦ hy hxy.2) := add_self_of_Y_ne hy
    have hM : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hM_eq : y₁ - W.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      rw [WeierstrassCurve.Affine.negY]; ring
    refine ⟨(y₁ - W.negY x₁ y₁) ^ 2, pow_ne_zero 2 hM, ?_⟩
    rw [hsum, sym2x_some_zero]
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [sym2x_some_some, eval_addSubMap_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        WeierstrassCurve.Affine.addX, slope_of_Y_ne rfl hy]
      rw [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      field_simp [hM]
      rw [hM_eq]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x₁) * heq
    · dsimp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [sym2x_some_some, eval_addSubMap_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
      rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hM_eq]
      linear_combination -4 * heq
    · dsimp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      rw [sym2x_some_some, eval_addSubMap_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero]
      ring

private lemma addSubMap_sym2x_ne {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ c : K, c ≠ 0 ∧
      (fun i : Fin 3 ↦ (W.addSubMap i).eval ((some x₁ y₁ h₁).sym2x (some x₂ y₂ h₂))) =
        c • (some x₁ y₁ h₁ + some x₂ y₂ h₂).sym2x (some x₁ y₁ h₁ - some x₂ y₂ h₂) := by
  have heq₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ -
      (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) = 0 :=
    sub_eq_zero.mpr ((W.equation_iff x₁ y₁).mp h₁.1)
  have heq₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ -
      (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) = 0 :=
    sub_eq_zero.mpr ((W.equation_iff x₂ y₂).mp h₂.1)
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hadd : some x₁ y₁ h₁ + some x₂ y₂ h₂ =
      some _ _ (nonsingular_add h₁ h₂ fun hxy ↦ hx hxy.1) := add_of_X_ne hx
  have hsub : some x₁ y₁ h₁ - some x₂ y₂ h₂ =
      some _ _ (nonsingular_add h₁ ((W.nonsingular_neg x₂ y₂).mpr h₂) fun hxy ↦ hx hxy.1) := by
    rw [sub_eq_add_neg, neg_some, add_of_X_ne hx]
  refine ⟨(x₁ - x₂) ^ 2, pow_ne_zero 2 hD, ?_⟩
  rw [hadd, hsub, sym2x_some_some, sym2x_some_some]
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [eval_addSubMap_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WeierstrassCurve.Affine.addX, slope_of_X_ne hx, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    field_simp [hD]
    linear_combination
      (-W.a₁ ^ 2 * x₁ * x₂ + W.a₁ ^ 2 * x₂ ^ 2 - W.a₁ * W.a₃ * x₁ + W.a₁ * W.a₃ * x₂
        - W.a₁ * x₁ * y₁ + 2 * W.a₁ * x₂ * y₂ + W.a₂ * x₁ ^ 2 - 4 * W.a₂ * x₁ * x₂
        + 2 * W.a₂ * x₂ ^ 2 - W.a₃ * y₁ + 2 * W.a₃ * y₂ - W.a₄ * x₁ - W.a₆ + x₁ ^ 3
        - 2 * x₁ ^ 2 * x₂ - 2 * x₁ * x₂ ^ 2 + 2 * x₂ ^ 3 - y₁ ^ 2 + 2 * y₂ ^ 2) * heq₁ +
      (W.a₁ ^ 2 * x₁ ^ 2 - W.a₁ ^ 2 * x₁ * x₂ + W.a₁ * W.a₃ * x₁ - W.a₁ * W.a₃ * x₂
        - W.a₁ * x₂ * y₂ + 4 * W.a₂ * x₁ ^ 2 - 4 * W.a₂ * x₁ * x₂ + W.a₂ * x₂ ^ 2
        - W.a₃ * y₂ + 2 * W.a₄ * x₁ - W.a₄ * x₂ + W.a₆ + 4 * x₁ ^ 3 - 2 * x₁ ^ 2 * x₂
        - 2 * x₁ * x₂ ^ 2 + x₂ ^ 3 - y₂ ^ 2) * heq₂
  · dsimp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [eval_addSubMap_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WeierstrassCurve.Affine.addX, slope_of_X_ne hx, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    field_simp [hD]
    linear_combination -2 * heq₁ - 2 * heq₂
  · dsimp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    rw [eval_addSubMap_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
    ring

theorem addSubMap_sym2x [W.IsElliptic] (P Q : W.Point) :
    ∃ c : K, c ≠ 0 ∧
      (fun i : Fin 3 ↦ (W.addSubMap i).eval (P.sym2x Q)) = c • (P + Q).sym2x (P - Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [← zero_def, add_zero, sub_self, sym2x_zero_zero, one_smul]
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [eval_addSubMap_zero]; simp
      · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [eval_addSubMap_one]; simp
      · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [eval_addSubMap_two]; simp
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [← zero_def, zero_add, zero_sub, sym2x_neg_right, sym2x_zero_some,
        sym2x_some_some, one_smul]
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [eval_addSubMap_zero]; simp; ring
      · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [eval_addSubMap_one]; simp; ring
      · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [eval_addSubMap_two]; simp
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [← zero_def, add_zero, sub_zero, sym2x_some_zero, sym2x_some_some, one_smul]
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [eval_addSubMap_zero]; simp; ring
      · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [eval_addSubMap_one]; simp; ring
      · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [eval_addSubMap_two]; simp
    · by_cases hx : x₁ = x₂
      · rcases (X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx with hPQ | hPQ
        · rw [← hPQ]
          exact addSubMap_sym2x_self W h₁
        · have hQ : some x₂ y₂ h₂ = -some x₁ y₁ h₁ := by
            rw [hPQ, neg_neg]
          rw [hQ, sym2x_neg_right, add_neg_cancel, sub_neg_eq_add]
          simpa only [sub_self, sym2x_comm] using addSubMap_sym2x_self W h₁
      · exact addSubMap_sym2x_ne W h₁ h₂ hx

end WeierstrassCurve.Affine.Point

/- ## Section 2: Heights, Canonical Height Convergence, Néron–Tate Bilinearity & Regulator -/

namespace WeierstrassCurve.Affine.Point

open Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {W : Affine K}

theorem logHeight_xRep_eq_naiveHeight (P : W.Point) :
    logHeight P.xRep = P.naiveHeight := by
  cases P with
  | zero =>
    change logHeight ![(1 : K), 0] = 0
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_zero]
  | some x y h =>
    exact (logHeight₁_eq_logHeight x).symm

private lemma iSup_fin2 (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 0) (f 1) := by
  apply eq_of_forall_ge_iff
  simp [ciSup_le_iff, Fin.forall_fin_two]

private lemma iSup_fin3 (f : Fin 3 → ℝ) :
    (⨆ i, f i) = max (f 0) (max (f 1) (f 2)) := by
  apply eq_of_forall_ge_iff
  simp [ciSup_le_iff, Fin.forall_fin_succ]

omit [AdmissibleAbsValues K] in
private lemma local_sym2x_cross (v : AbsoluteValue K ℝ) {a b c d : K} {M : ℝ}
    (hu : v a * v c ≤ M) (hw : v b * v d ≤ M) (hm : v (a * d + b * c) ≤ M) :
    v a * v d ≤ 2 * M ∧ (IsNonarchimedean v → v a * v d ≤ M) := by
  have hp : 0 ≤ v a * v d := mul_nonneg (v.nonneg _) (v.nonneg _)
  have hM : 0 ≤ M := (mul_nonneg (v.nonneg _) (v.nonneg _)).trans hu
  have hprod : (v a * v d) * (v b * v c) ≤ M * M := by
    calc
      _ = (v a * v c) * (v b * v d) := by ring
      _ ≤ _ := mul_le_mul hu hw (mul_nonneg (v.nonneg _) (v.nonneg _)) hM
  have he : a * d = (a * d + b * c) + -(b * c) := by ring
  have ht : v a * v d ≤ M + v b * v c := by
    calc
      _ = v (a * d) := (map_mul v _ _).symm
      _ ≤ v (a * d + b * c) + v (b * c) := by
        conv_lhs => rw [he]
        simpa using v.add_le (a * d + b * c) (-(b * c))
      _ ≤ _ := by
        rw [map_mul]
        gcongr
  constructor
  · have hs := mul_le_mul_of_nonneg_left ht hp
    nlinarith [sq_nonneg (v a * v d - M)]
  · intro hn
    by_contra! h
    have hq : v a * v d ≤ v b * v c := by
      have hh := hn (a * d + b * c) (-(b * c))
      rw [← he, map_mul, map_neg_eq_map, map_mul] at hh
      rcases le_max_iff.mp hh with hh | hh
      · exact False.elim (h.not_ge (hh.trans hm))
      · exact hh
    have hs := mul_le_mul_of_nonneg_left hq hp
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v a * v d + M by linarith)]

omit [AdmissibleAbsValues K] in
private lemma local_sym2x (v : AbsoluteValue K ℝ) (P Q : W.Point) :
    let A := ⨆ i, v (P.xRep i)
    let B := ⨆ i, v (Q.xRep i)
    let M := ⨆ i, v (P.sym2x Q i)
    A * B ≤ 2 * M ∧ M ≤ 2 * (A * B) ∧ (IsNonarchimedean v → M = A * B) := by
  let a := P.xRep 0
  let b := P.xRep 1
  let c := Q.xRep 0
  let d := Q.xRep 1
  simp only [iSup_fin2, iSup_fin3, sym2x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  change let A := max (v a) (v b)
         let B := max (v c) (v d)
         let M := max (v (a * c)) (max (v (a * d + b * c)) (v (b * d)))
         A * B ≤ 2 * M ∧ M ≤ 2 * (A * B) ∧ (IsNonarchimedean v → M = A * B)
  intro A B M
  have bound (x y : K) (hx : v x ≤ A) (hy : v y ≤ B) : v (x * y) ≤ A * B := by
    rw [map_mul]
    exact mul_le_mul hx hy (v.nonneg _) ((v.nonneg _).trans hx)
  have hac := bound a c (le_max_left ..) (le_max_left ..)
  have had := bound a d (le_max_left ..) (le_max_right ..)
  have hbc := bound b c (le_max_right ..) (le_max_left ..)
  have hbd := bound b d (le_max_right ..) (le_max_right ..)
  have hAB : 0 ≤ A * B := (v.nonneg _).trans hac
  have hu : v (a * c) ≤ M := le_max_left ..
  have hw : v (b * d) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hm : v (a * d + b * c) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM : 0 ≤ M := (v.nonneg _).trans hu
  have lower : A * B ≤ 2 * M ∧ (IsNonarchimedean v → A * B ≤ M) := by
    rcases le_total (v a) (v b) with hab | hab <;>
      rcases le_total (v c) (v d) with hcd | hcd
    · dsimp only [A, B]
      rw [max_eq_right hab, max_eq_right hcd, ← map_mul]
      exact ⟨by linarith, fun _ ↦ hw⟩
    · dsimp only [A, B]
      rw [max_eq_right hab, max_eq_left hcd]
      apply local_sym2x_cross v (a := b) (b := a) (c := d) (d := c)
      · simpa only [map_mul] using hw
      · simpa only [map_mul] using hu
      · simpa only [add_comm] using hm
    · dsimp only [A, B]
      rw [max_eq_left hab, max_eq_right hcd]
      exact local_sym2x_cross v (by simpa only [map_mul] using hu)
        (by simpa only [map_mul] using hw) hm
    · dsimp only [A, B]
      rw [max_eq_left hab, max_eq_left hcd, ← map_mul]
      exact ⟨by linarith, fun _ ↦ hu⟩
  refine ⟨lower.1, max_le (by linarith) (max_le ?_ (by linarith)), ?_⟩
  · linarith [v.add_le (a * d) (b * c)]
  · intro hn
    exact le_antisymm (max_le hac (max_le ((hn _ _).trans (max_le had hbc)) hbd)) (lower.2 hn)

theorem abs_logHeight_sym2x_sub_add_le :
    ∃ C : ℝ, ∀ P Q : W.Point,
      |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  refine ⟨(archAbsVal (K := K)).card * Real.log 2, fun P Q ↦ ?_⟩
  let A (v : AbsoluteValue K ℝ) := ⨆ i, v (P.xRep i)
  let B (v : AbsoluteValue K ℝ) := ⨆ i, v (Q.xRep i)
  let M (v : AbsoluteValue K ℝ) := ⨆ i, v (P.sym2x Q i)
  let places := archAbsVal (K := K)
  have hA (v : AbsoluteValue K ℝ) : 0 < A v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp P.xRep_ne_zero
    exact (v.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  have hB (v : AbsoluteValue K ℝ) : 0 < B v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp Q.xRep_ne_zero
    exact (v.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  have hM (v : AbsoluteValue K ℝ) : 0 < M v := by
    have h := (local_sym2x v P Q).1
    change A v * B v ≤ 2 * M v at h
    linarith [mul_pos (hA v) (hB v)]
  have hsA : (fun v : nonarchAbsVal (K := K) ↦ A v.val).HasFiniteMulSupport := by
    change (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (P.xRep i)).HasFiniteMulSupport
    fun_prop (disch := exact P.xRep_ne_zero)
  have hsB : (fun v : nonarchAbsVal (K := K) ↦ B v.val).HasFiniteMulSupport := by
    change (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (Q.xRep i)).HasFiniteMulSupport
    fun_prop (disch := exact Q.xRep_ne_zero)
  have hn : (∏ᶠ v : nonarchAbsVal (K := K), M v.val) =
      (∏ᶠ v : nonarchAbsVal (K := K), A v.val) *
      (∏ᶠ v : nonarchAbsVal (K := K), B v.val) := by
    rw [← finprod_mul_distrib hsA hsB]
    congr 1
    funext v
    exact (local_sym2x v.val P Q).2.2 (isNonarchimedean _ v.prop)
  let N := ∏ᶠ v : nonarchAbsVal (K := K), M v.val
  have hN : N ≠ 0 := finprod_ne_zero fun v ↦ (hM v.val).ne'
  have hlogs (v : AbsoluteValue K ℝ) :
      |Real.log (M v) - Real.log (A v * B v)| ≤ Real.log 2 := by
    have hl := (local_sym2x v P Q).1
    have hu := (local_sym2x v P Q).2.1
    change A v * B v ≤ 2 * M v at hl
    change M v ≤ 2 * (A v * B v) at hu
    have hl' := Real.log_le_log (mul_pos (hA v) (hB v)) hl
    have hu' := Real.log_le_log (hM v) hu
    rw [Real.log_mul (by norm_num) (hM v).ne'] at hl'
    rw [Real.log_mul (by norm_num) (mul_pos (hA v) (hB v)).ne'] at hu'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← logHeight_xRep_eq_naiveHeight P, ← logHeight_xRep_eq_naiveHeight Q,
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (mulHeight_pos P.xRep).ne' (mulHeight_pos Q.xRep).ne',
    mulHeight_eq (P.sym2x_ne_zero Q), mulHeight_eq P.xRep_ne_zero, mulHeight_eq Q.xRep_ne_zero]
  change |Real.log ((places.map M).prod * N) -
    Real.log (((places.map A).prod * (∏ᶠ v : nonarchAbsVal (K := K), A v.val)) *
      ((places.map B).prod * (∏ᶠ v : nonarchAbsVal (K := K), B v.val)))| ≤ _
  rw [mul_mul_mul_comm, ← hn, ← Multiset.prod_map_mul]
  change |Real.log ((places.map M).prod * N) -
    Real.log ((places.map fun v ↦ A v * B v).prod * N)| ≤ _
  have hm0 : ∀ x ∈ places.map M, x ≠ 0 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (hM v).ne'
  have hab0 : ∀ x ∈ places.map (fun v ↦ A v * B v), x ≠ 0 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mul_pos (hA v) (hB v)).ne'
  rw [Real.log_mul (Multiset.prod_ne_zero (fun hz ↦ hm0 0 hz rfl)) hN,
    Real.log_mul (Multiset.prod_ne_zero (fun hz ↦ hab0 0 hz rfl)) hN, add_sub_add_right_eq_sub,
    Real.log_multiset_prod hm0, Real.log_multiset_prod hab0]
  simp only [Multiset.map_map, Function.comp_apply]
  have sum_bound (s : Multiset (AbsoluteValue K ℝ)) :
      |(s.map fun v ↦ Real.log (M v)).sum -
        (s.map fun v ↦ Real.log (A v * B v)).sum| ≤ s.card * Real.log 2 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons v s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [show Real.log (M v) + (s.map fun v ↦ Real.log (M v)).sum -
          (Real.log (A v * B v) + (s.map fun v ↦ Real.log (A v * B v)).sum) =
          (Real.log (M v) - Real.log (A v * B v)) +
          ((s.map fun v ↦ Real.log (M v)).sum -
            (s.map fun v ↦ Real.log (A v * B v)).sum) by ring]
      exact (abs_add_le ..).trans (by linarith [hlogs v])
  exact sum_bound places

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine.Point

open Height

variable {K : Type*} [Field K] [DecidableEq K] [AdmissibleAbsValues K] {W : Affine K}
  [W.IsElliptic]

/-- **Tate–Silverman Approximate Parallelogram Law** for any elliptic curve over any field
with admissible absolute values. -/
theorem approx_parallelogram_law :
    ∃ C : ℝ, ∀ P Q : W.Point,
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * P.naiveHeight -
        2 * Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := W.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
  obtain ⟨D, hD⟩ := abs_logHeight_sym2x_sub_add_le (W := W)
  refine ⟨C + 3 * D, fun P Q ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := addSubMap_sym2x W P Q
  have hh := hC (P.sym2x Q)
  rw [he, logHeight_smul_eq_logHeight _ hc] at hh
  have huv := abs_le.mp (hD (P + Q) (P - Q))
  have hpq := abs_le.mp (hD P Q)
  rcases abs_le.mp hh with ⟨hl, hu⟩
  apply abs_le.mpr
  constructor <;> linarith [huv.1, huv.2, hpq.1, hpq.2]

private noncomputable def tateSequence (P : W.Point) (n : ℕ) : ℝ :=
  (2 ^ n • P).naiveHeight / 4 ^ n

omit [W.IsElliptic] in
private lemma tateSequence_step_bound {C : ℝ}
    (hd : ∀ P : W.Point, |((2 : ℕ) • P).naiveHeight - 4 * P.naiveHeight| ≤ C)
    (P : W.Point) (n : ℕ) :
    dist (tateSequence P n) (tateSequence P (n + 1)) ≤
      (C / 4) * (1 / 4 : ℝ) ^ n := by
  have hs : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
    rw [smul_smul, pow_succ']
  have hp : 0 < (4 : ℝ) ^ n := by positivity
  rw [Real.dist_eq, tateSequence, tateSequence, hs, pow_succ]
  change |((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n -
    ((2 : ℕ) • ((2 ^ n : ℕ) • P)).naiveHeight / (4 ^ n * 4)| ≤ _
  rw [show ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n -
      ((2 : ℕ) • ((2 ^ n : ℕ) • P)).naiveHeight / (4 ^ n * 4) =
      -(((2 : ℕ) • ((2 ^ n : ℕ) • P)).naiveHeight -
        4 * ((2 ^ n : ℕ) • P).naiveHeight) / (4 ^ n * 4) by
        field_simp
        ring]
  rw [abs_div, abs_of_pos (mul_pos hp (by norm_num)), abs_neg, div_pow, one_pow]
  calc
    _ ≤ C / (4 ^ n * 4) := div_le_div_of_nonneg_right (hd _) (mul_nonneg hp.le (by norm_num))
    _ = _ := by ring

private lemma naiveHeight_doubling_bound :
    ∃ C : ℝ, ∀ P : W.Point, |((2 : ℕ) • P).naiveHeight - 4 * P.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law (W := W)
  refine ⟨C, fun P ↦ ?_⟩
  have h := hC P P
  rw [sub_self, show (0 : W.Point).naiveHeight = 0 from rfl, add_zero, ← two_nsmul] at h
  convert h using 2
  ring

theorem tendsto_canonicalHeight (P : W.Point) :
    Tendsto (fun n : ℕ ↦ (2 ^ n • P).naiveHeight / 4 ^ n) atTop (𝓝 P.canonicalHeight) := by
  change Tendsto (tateSequence P) atTop (𝓝 P.canonicalHeight)
  obtain ⟨C, hC⟩ := naiveHeight_doubling_bound (W := W)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num)
      (tateSequence_step_bound hC P))
  rw [show P.canonicalHeight = l from hl.limUnder_eq]
  exact hl

theorem abs_canonicalHeight_sub_naiveHeight_le :
    ∃ C : ℝ, ∀ P : W.Point, |P.canonicalHeight - P.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := naiveHeight_doubling_bound (W := W)
  refine ⟨(C / 4) / (1 - 1 / 4), fun P ↦ ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C / 4) (by norm_num)
    (tateSequence_step_bound hC P) (tendsto_canonicalHeight P)
  simpa [tateSequence, Real.dist_eq, abs_sub_comm P.naiveHeight P.canonicalHeight] using h

omit [W.IsElliptic] in
theorem canonicalHeight_zero : canonicalHeight (0 : W.Point) = 0 := by
  have he : tateSequence (0 : W.Point) = fun _ ↦ 0 := by
    funext n
    simp [tateSequence, show (0 : W.Point).naiveHeight = 0 from rfl]
  exact (he.symm ▸ (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))).limUnder_eq

omit [W.IsElliptic] in
theorem canonicalHeight_neg (P : W.Point) : (-P).canonicalHeight = P.canonicalHeight := by
  unfold canonicalHeight
  congr 1
  funext n
  rw [smul_neg, ← logHeight_xRep_eq_naiveHeight, xRep_neg, logHeight_xRep_eq_naiveHeight]

theorem canonicalHeight_nonneg (P : W.Point) : 0 ≤ P.canonicalHeight :=
  ge_of_tendsto (tendsto_canonicalHeight P) <| .of_forall fun n ↦ by
    rw [← logHeight_xRep_eq_naiveHeight]
    exact div_nonneg (logHeight_nonneg _) (by positivity)

theorem canonicalHeight_parallelogram (P Q : W.Point) :
    (P + Q).canonicalHeight + (P - Q).canonicalHeight =
      2 * P.canonicalHeight + 2 * Q.canonicalHeight := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law (W := W)
  let d (n : ℕ) := tateSequence (P + Q) n + tateSequence (P - Q) n -
    2 * tateSequence P n - 2 * tateSequence Q n
  have hd : ∀ n, |d n| ≤ C * (1 / 4 : ℝ) ^ n := by
    intro n
    unfold d tateSequence
    have hp : 0 < (4 : ℝ) ^ n := by positivity
    rw [nsmul_add, nsmul_sub, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sub_div,
      ← sub_div, abs_div, abs_of_pos hp, div_pow, one_pow, mul_one_div]
    exact div_le_div_of_nonneg_right (hC _ _) hp.le
  have hz : Tendsto (fun n ↦ C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 4 : ℝ) by norm_num) (by norm_num)).const_mul C
  have hzero := squeeze_zero' (.of_forall fun n ↦ abs_nonneg (d n)) (.of_forall hd) hz
  have ht := ((tendsto_canonicalHeight (P + Q)).add
    (tendsto_canonicalHeight (P - Q))).sub
      ((tendsto_canonicalHeight P).const_mul 2) |>.sub
      ((tendsto_canonicalHeight Q).const_mul 2)
  have he := tendsto_nhds_unique (continuous_abs.continuousAt.tendsto.comp ht) hzero
  have he' := abs_eq_zero.mp he
  linarith

theorem canonicalHeight_zsmul (n : ℤ) (P : W.Point) :
    (n • P).canonicalHeight = (n : ℝ) ^ 2 * P.canonicalHeight := by
  have hn (m : ℕ) : ((m : ℤ) • P).canonicalHeight = (m : ℝ) ^ 2 * P.canonicalHeight := by
    induction m using Nat.twoStepInduction with
    | zero => simp [canonicalHeight_zero]
    | one => simp
    | more m hm hnext =>
      have h := canonicalHeight_parallelogram (((m + 1 : ℕ) : ℤ) • P) P
      have ha : (((m + 1 : ℕ) : ℤ) • P) + P = (((m + 2 : ℕ) : ℤ) • P) := by
        rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by omega,
          add_zsmul, one_zsmul]
      have hs : (((m + 1 : ℕ) : ℤ) • P) - P = (m : ℤ) • P := by
        rw [show (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 by omega, sub_zsmul, one_zsmul, sub_eq_add_neg]
      rw [ha, hs, hm, hnext] at h
      push_cast at h ⊢
      nlinarith
  cases n with
  | ofNat m => simpa using hn m
  | negSucc m =>
    have he : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [he, neg_zsmul, canonicalHeight_neg, hn, Int.cast_neg, Int.cast_natCast, neg_sq]

theorem canonicalHeight_eq_zero_of_torsion {T : W.Point}
    (hT : T ∈ Submodule.torsion ℤ W.Point) : T.canonicalHeight = 0 := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp hT
  change (n : ℤ) • T = 0 at hn
  have hz := canonicalHeight_zsmul (n : ℤ) T
  rw [hn, canonicalHeight_zero] at hz
  have hn0 : (n : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn0))

omit [W.IsElliptic] in
private lemma pairing_comm (P Q : W.Point) : neronTatePairing P Q = neronTatePairing Q P := by
  unfold neronTatePairing
  rw [add_comm P Q]
  ring

private lemma pairing_neg_left (P Q : W.Point) :
    neronTatePairing (-P) Q = -neronTatePairing P Q := by
  have h := canonicalHeight_parallelogram Q P
  rw [sub_eq_add_neg, add_comm Q (-P), add_comm Q P] at h
  unfold neronTatePairing
  rw [canonicalHeight_neg]
  linarith

private lemma pairing_add_sub (P R Q : W.Point) :
    neronTatePairing (P + R) Q + neronTatePairing (P - R) Q = 2 * neronTatePairing P Q := by
  have h₁ := canonicalHeight_parallelogram P R
  have h₂ := canonicalHeight_parallelogram (P + Q) R
  rw [show P + Q + R = P + R + Q by abel,
      show P + Q - R = P - R + Q by abel] at h₂
  unfold neronTatePairing
  linarith

theorem neronTatePairing_add_left (P R Q : W.Point) :
    neronTatePairing (P + R) Q = neronTatePairing P Q + neronTatePairing R Q := by
  have h₁ := pairing_add_sub P R Q
  have h₂ := pairing_add_sub R P Q
  rw [add_comm R P, show R - P = -(P - R) by abel, pairing_neg_left] at h₂
  linarith

private noncomputable def pairingLinearLeft (Q : W.Point) : W.Point →ₗ[ℤ] ℝ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun P ↦ neronTatePairing P Q
      map_zero' := by simp [neronTatePairing, canonicalHeight_zero]
      map_add' := fun P R ↦ neronTatePairing_add_left P R Q }

theorem neronTatePairing_zsmul_left (n : ℤ) (P Q : W.Point) :
    neronTatePairing (n • P) Q = (n : ℝ) * neronTatePairing P Q := by
  change pairingLinearLeft Q (n • P) = (n : ℝ) * pairingLinearLeft Q P
  simpa only [zsmul_eq_mul] using (pairingLinearLeft Q).map_smul n P

theorem neronTatePairing_eq_zero_of_torsion_left {T : W.Point}
    (hT : T ∈ Submodule.torsion ℤ W.Point) (Q : W.Point) : neronTatePairing T Q = 0 := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp hT
  change (n : ℤ) • T = 0 at hn
  have hz := neronTatePairing_zsmul_left (n : ℤ) T Q
  rw [hn, show neronTatePairing 0 Q = 0 from (pairingLinearLeft Q).map_zero] at hz
  have hn0 : (n : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  exact (mul_eq_zero.mp hz.symm).resolve_left (by exact_mod_cast hn0)

theorem neronTatePairing_eq_zero_of_torsion_right {T : W.Point}
    (hT : T ∈ Submodule.torsion ℤ W.Point) (P : W.Point) : neronTatePairing P T = 0 :=
  (pairing_comm P T).trans (neronTatePairing_eq_zero_of_torsion_left hT P)

theorem neronTatePairing_add_torsion (P Q : W.Point) {T U : W.Point}
    (hT : T ∈ Submodule.torsion ℤ W.Point) (hU : U ∈ Submodule.torsion ℤ W.Point) :
    neronTatePairing (P + T) (Q + U) = neronTatePairing P Q := by
  rw [neronTatePairing_add_left, neronTatePairing_eq_zero_of_torsion_left hT, add_zero,
      pairing_comm P (Q + U), neronTatePairing_add_left,
      neronTatePairing_eq_zero_of_torsion_left hU, add_zero, pairing_comm Q P]

local notation "Tors" => Submodule.torsion ℤ W.Point

omit [W.IsElliptic] in
noncomputable def regulatorOf {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → W.Point) : ℝ :=
  |(neronTateMatrix P).det|

theorem regulatorOf_eq_of_mkQ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' : ι → W.Point} (h : ∀ i, (Tors).mkQ (P i) = (Tors).mkQ (P' i)) :
    regulatorOf P = regulatorOf P' := by
  have ht (i : ι) : P' i - P i ∈ Tors := by
    rw [← Submodule.ker_mkQ (Tors), LinearMap.mem_ker, map_sub, h, sub_self]
  have hm : neronTateMatrix P = neronTateMatrix P' := by
    ext i j
    change neronTatePairing (P i) (P j) = neronTatePairing (P' i) (P' j)
    simpa only [add_sub_cancel, add_comm (P i), add_comm (P j), sub_add_cancel] using
      (neronTatePairing_add_torsion (P i) (P j) (ht i) (ht j)).symm
  unfold regulatorOf
  rw [hm]

theorem regulatorOf_eq_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι ℤ (W.Point ⧸ Tors)) (P₁ P₂ : ι → W.Point)
    (h₁ : ∀ i, (Tors).mkQ (P₁ i) = b₁ i) (h₂ : ∀ i, (Tors).mkQ (P₂ i) = b₂ i) :
    regulatorOf P₁ = regulatorOf P₂ := by
  let C := b₁.toMatrix b₂
  let D := b₂.toMatrix b₁
  let A := C.map (Int.castRingHom ℝ)
  let Q : ι → W.Point := fun j ↦ ∑ i, C i j • P₁ i
  have hQ (j : ι) : (Tors).mkQ (Q j) = (Tors).mkQ (P₂ j) := by
    rw [h₂]
    simp only [Q, map_sum, map_smul, h₁, C, Module.Basis.toMatrix_apply]
    exact b₁.sum_repr (b₂ j)
  have gram : neronTateMatrix Q = A.transpose * (neronTateMatrix P₁ * A) := by
    have hs (j : ι) (R : W.Point) :
        neronTatePairing (Q j) R = ∑ i, A i j * neronTatePairing (P₁ i) R := by
      change pairingLinearLeft R (∑ i, C i j • P₁ i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact neronTatePairing_zsmul_left (C i j) (P₁ i) R
    ext i j
    change neronTatePairing (Q i) (Q j) = _
    rw [hs]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pairing_comm (P₁ k), hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change A k i * (A l j * neronTatePairing (P₁ l) (P₁ k)) =
      A k i * (neronTatePairing (P₁ k) (P₁ l) * A l j)
    rw [pairing_comm (P₁ l), mul_comm (A l j)]
  have hCD : C * D = 1 :=
    (b₁.toMatrix_mul_toMatrix b₂ b₁).trans b₁.toMatrix_self
  have hunit : IsUnit C.det := by
    apply IsUnit.of_mul_eq_one D.det
    rw [← Matrix.det_mul, hCD, Matrix.det_one]
  rw [← regulatorOf_eq_of_mkQ_eq hQ]
  unfold regulatorOf
  rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdet : A.det = (C.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) C).symm
  rcases Int.isUnit_iff.mp hunit with he | he <;> simp [hdet, he]

theorem regulatorOf_eq_regulator [Module.Finite ℤ (W.Point ⧸ Tors)]
    (b : Module.Basis (Fin (Module.finrank ℤ W.Point)) ℤ (W.Point ⧸ Tors))
    (P : Fin (Module.finrank ℤ W.Point) → W.Point) (hP : ∀ i, (Tors).mkQ (P i) = b i) :
    regulatorOf P = regulator W := by
  let b₀ := Module.finBasis ℤ (W.Point ⧸ Tors)
  let e := finCongr (finrank_quotient_eq_of_le_torsion (R := ℤ) (M := W.Point) le_rfl)
  let P₀ : Fin (Module.finrank ℤ (W.Point ⧸ Tors)) → W.Point := Quotient.out ∘ b₀
  have h₀ (i : Fin (Module.finrank ℤ W.Point)) :
      (Tors).mkQ (P₀ (e.symm i)) = b₀.reindex e i := by
    rw [Module.Basis.reindex_apply]
    exact Quotient.out_eq _
  rw [regulatorOf_eq_of_basis b (b₀.reindex e) P (P₀ ∘ e.symm) hP h₀]
  change |(neronTateMatrix (P₀ ∘ e.symm)).det| = |(neronTateMatrix P₀).det|
  rw [show neronTateMatrix (P₀ ∘ e.symm) =
    Matrix.reindex e e (neronTateMatrix P₀) from rfl, Matrix.det_reindex_self]

/- ## Section 3: Northcott Property, Torsion Characterization, and Strict Positivity of Regulator -/

private lemma canonicalHeight_self_eq_pairing (P : W.Point) :
    neronTatePairing P P = P.canonicalHeight := by
  unfold neronTatePairing
  have h2 := canonicalHeight_zsmul (W := W) 2 P
  rw [two_zsmul] at h2
  push_cast at h2
  linarith

private lemma canonicalHeight_linear_comb {ι : Type*} [Fintype ι] (u : ι → ℤ) (P : ι → W.Point) :
    (∑ i, u i • P i).canonicalHeight =
      ∑ i, ∑ j, (u i : ℝ) * neronTatePairing (P i) (P j) * (u j : ℝ) := by
  have hself : (∑ i, u i • P i).canonicalHeight =
      neronTatePairing (∑ i, u i • P i) (∑ j, u j • P j) :=
    (canonicalHeight_self_eq_pairing _).symm
  rw [hself]
  have hl (R : W.Point) :
      neronTatePairing (∑ i, u i • P i) R = ∑ i, (u i : ℝ) * neronTatePairing (P i) R := by
    change pairingLinearLeft R (∑ i, u i • P i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact neronTatePairing_zsmul_left (u i) (P i) R
  rw [hl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pairing_comm (P i), hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairing_comm (P j)]
  ring

section Northcott

variable [Northcott (Height.logHeight₁ (K := K))]

omit [DecidableEq K] [W.IsElliptic] in
/-- Northcott property for the naïve `x`-height on any elliptic curve over a field with
the Northcott property (in particular any number field). -/
theorem finite_naiveHeight_le (B : ℝ) : {P : W.Point | P.naiveHeight ≤ B}.Finite := by
  let xCoord : W.Point → Option K
    | .zero => none
    | .some x _ _ => Option.some x
  have hImg : (xCoord '' {P : W.Point | P.naiveHeight ≤ B}).Finite := by
    refine ((Northcott.finite_le (h := Height.logHeight₁ (K := K)) B).image Option.some
      |>.insert none).subset ?_
    rintro _ ⟨P, hP, rfl⟩
    cases P with
    | zero => exact Set.mem_insert none _
    | some x y h =>
      exact Set.mem_insert_of_mem none ⟨x, hP, rfl⟩
  have hSub : {P : W.Point | P.naiveHeight ≤ B} ⊆
      ⋃ ox ∈ xCoord '' {P : W.Point | P.naiveHeight ≤ B}, {P : W.Point | xCoord P = ox} := by
    intro P hP
    exact Set.mem_biUnion ⟨P, hP, rfl⟩ rfl
  refine (hImg.biUnion fun ox _ ↦ ?_).subset hSub
  cases ox with
  | none =>
    refine (Set.finite_singleton (0 : W.Point)).subset ?_
    rintro P hPx
    cases P with
    | zero => rfl
    | some x y h => simp [xCoord] at hPx
  | some x =>
    by_cases hex : ∃ P₀ : W.Point, xCoord P₀ = Option.some x
    · obtain ⟨P₀, hP₀⟩ := hex
      cases P₀ with
      | zero => simp [xCoord] at hP₀
      | some x₀ y₀ h₀ =>
        simp only [xCoord, Option.some.injEq] at hP₀
        subst hP₀
        refine ({some x₀ y₀ h₀, -some x₀ y₀ h₀} : Set W.Point).toFinite.subset ?_
        rintro P hPx
        cases P with
        | zero => simp [xCoord] at hPx
        | some x₁ y₁ h₁ =>
          simp only [Set.mem_ofPred_eq, xCoord, Option.some.injEq] at hPx
          exact (X_eq_iff (h₁ := h₁) (h₂ := h₀)).mp hPx
    · refine Set.finite_empty.subset ?_
      rintro P hPx
      exact hex ⟨P, hPx⟩

/-- Northcott property for the Néron–Tate canonical height on any elliptic curve. -/
theorem finite_canonicalHeight_le (B : ℝ) : {P : W.Point | P.canonicalHeight ≤ B}.Finite := by
  obtain ⟨C, hC⟩ := abs_canonicalHeight_sub_naiveHeight_le (W := W)
  refine (finite_naiveHeight_le (W := W) (B + C)).subset fun P hP ↦ ?_
  have h := (abs_le.mp (hC P)).1
  have hP' : P.canonicalHeight ≤ B := hP
  change P.naiveHeight ≤ B + C
  linarith

/-- **Torsion characterization of the Néron–Tate canonical height**:
`P.canonicalHeight = 0 ↔ P ∈ Submodule.torsion ℤ W.Point`. -/
theorem canonicalHeight_eq_zero_iff_torsion (P : W.Point) :
    P.canonicalHeight = 0 ↔ P ∈ Submodule.torsion ℤ W.Point := by
  refine ⟨fun h0 ↦ ?_, canonicalHeight_eq_zero_of_torsion⟩
  have hfin : (Set.range fun n : ℕ ↦ (n : ℤ) • P).Finite := by
    refine (finite_canonicalHeight_le (W := W) 0).subset ?_
    rintro _ ⟨n, rfl⟩
    change ((n : ℤ) • P).canonicalHeight ≤ 0
    rw [canonicalHeight_zsmul, h0, mul_zero]
  have : Finite (Set.range fun n : ℕ ↦ (n : ℤ) • P) := hfin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (⟨(k : ℤ) • P, ⟨k, rfl⟩⟩ : Set.range fun k : ℕ ↦ (k : ℤ) • P))
  have heq' : (m : ℤ) • P = (n : ℤ) • P := congrArg Subtype.val heq
  have hsub : ((m : ℤ) - (n : ℤ)) • P = 0 := by
    rw [sub_zsmul, heq', add_neg_cancel]
  have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
  exact (Submodule.mem_torsion_iff _).mpr ⟨⟨(m : ℤ) - (n : ℤ), mem_nonZeroDivisors_of_ne_zero hne⟩,
    hsub⟩

/-- Non-torsion points have strictly positive canonical height. -/
theorem canonicalHeight_pos_of_not_torsion {P : W.Point}
    (hP : P ∉ Submodule.torsion ℤ W.Point) : 0 < P.canonicalHeight :=
  lt_of_le_of_ne (canonicalHeight_nonneg P)
    (Ne.symm fun h0 ↦ hP ((canonicalHeight_eq_zero_iff_torsion P).mp h0))

/-- **Strict positivity (non-degeneracy) of the Néron–Tate regulator** for any `ℤ`-linearly
independent family in `W.Point ⧸ Submodule.torsion ℤ W.Point` (via `⌊k · wᵢ⌋` + Northcott). -/
theorem regulatorOf_pos_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → W.Point) (hlin : LinearIndependent ℤ (fun i ↦ (Tors).mkQ (P i))) :
    0 < regulatorOf P := by
  unfold regulatorOf
  refine abs_pos.mpr fun hdet ↦ ?_
  obtain ⟨w, hw0, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  let G := neronTateMatrix P
  let u : ℕ → ι → ℤ := fun k i ↦ ⌊(k : ℝ) * w i⌋
  let Q : ℕ → W.Point := fun k ↦ ∑ i, u k i • P i
  let B : ℝ := ∑ i : ι, ∑ j : ι, |G i j|
  have hbound : ∀ k : ℕ, (Q k).canonicalHeight ≤ B := by
    intro k
    let δ : ι → ℝ := fun i ↦ (u k i : ℝ) - (k : ℝ) * w i
    have hδ : ∀ i, |δ i| ≤ 1 := by
      intro i
      have h1 : (u k i : ℝ) ≤ (k : ℝ) * w i := Int.floor_le _
      have h2 : (k : ℝ) * w i - 1 < (u k i : ℝ) := Int.sub_one_lt_floor _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hquad : (Q k).canonicalHeight = ∑ i, ∑ j, δ i * G i j * δ j := by
      rw [canonicalHeight_linear_comb]
      have hGwu : ∀ i, ∑ j, G i j * ((k : ℝ) * w j) = 0 := by
        intro i
        have hrow := congrFun hGw i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        calc ∑ j, G i j * ((k : ℝ) * w j)
            = (k : ℝ) * ∑ j, G i j * w j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (k : ℝ) * 0 := by rw [hrow]
          _ = 0 := mul_zero _
      have hGwu' : ∀ j, ∑ i, ((k : ℝ) * w i) * G i j = 0 := by
        intro j
        calc ∑ i, ((k : ℝ) * w i) * G i j
            = ∑ i, G j i * ((k : ℝ) * w i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hGij : G i j = G j i := pairing_comm (P i) (P j)
                rw [hGij]; ring
          _ = 0 := hGwu j
      have hstep1 : ∀ i, ∑ j, (u k i : ℝ) * G i j * (u k j : ℝ) =
          ∑ j, (u k i : ℝ) * G i j * δ j := by
        intro i
        have h0 : ∑ j, (u k i : ℝ) * G i j * ((k : ℝ) * w j) = 0 := by
          calc ∑ j, (u k i : ℝ) * G i j * ((k : ℝ) * w j)
              = (u k i : ℝ) * ∑ j, G i j * ((k : ℝ) * w j) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 0 := by rw [hGwu i, mul_zero]
        have hsub : ∑ j, (u k i : ℝ) * G i j * δ j =
            ∑ j, (u k i : ℝ) * G i j * (u k j : ℝ) -
              ∑ j, (u k i : ℝ) * G i j * ((k : ℝ) * w j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp [δ]; ring
        linarith
      calc ∑ i, ∑ j, (u k i : ℝ) * G i j * (u k j : ℝ)
          = ∑ i, ∑ j, (u k i : ℝ) * G i j * δ j := Finset.sum_congr rfl fun i _ ↦ hstep1 i
        _ = ∑ j, ∑ i, (u k i : ℝ) * G i j * δ j := Finset.sum_comm
        _ = ∑ j, ∑ i, δ i * G i j * δ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h0 : ∑ i, ((k : ℝ) * w i) * G i j * δ j = 0 := by
              calc ∑ i, ((k : ℝ) * w i) * G i j * δ j
                  = (∑ i, ((k : ℝ) * w i) * G i j) * δ j := (Finset.sum_mul ..).symm
                _ = 0 := by rw [hGwu' j, zero_mul]
            have hsub : ∑ i, δ i * G i j * δ j =
                ∑ i, (u k i : ℝ) * G i j * δ j - ∑ i, ((k : ℝ) * w i) * G i j * δ j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by dsimp [δ]; ring
            linarith
        _ = ∑ i, ∑ j, δ i * G i j * δ j := Finset.sum_comm
    rw [hquad]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hmul : |δ i * G i j * δ j| ≤ |G i j| := by
      rw [abs_mul, abs_mul]
      have hdi : |δ i| ≤ 1 := hδ i
      have hdj : |δ j| ≤ 1 := hδ j
      have h1 : |δ i| * |G i j| ≤ 1 * |G i j| := mul_le_mul_of_nonneg_right hdi (abs_nonneg _)
      have h2 : |δ i| * |G i j| * |δ j| ≤ (1 * |G i j|) * 1 :=
        mul_le_mul h1 hdj (abs_nonneg _) (by positivity)
      linarith
    exact (le_abs_self _).trans hmul
  have hfin : (Set.range Q).Finite := (finite_canonicalHeight_le (W := W) B).subset fun _ ⟨k, hk⟩ ↦
    hk ▸ hbound k
  have : Finite (Set.range Q) := hfin.to_subtype
  have hpos : 0 < |w i₀| := abs_pos.mpr hi₀
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / |w i₀|)
  have hmul : 2 < (N : ℝ) * |w i₀| := (div_lt_iff₀ hpos).mp hN
  have hmono : ∀ t₁ t₂ : ℕ, t₁ < t₂ → u (t₁ * N) i₀ ≠ u (t₂ * N) i₀ := by
    intro t₁ t₂ hlt heq
    have hgap : (1 : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
      have hnat : t₁ + 1 ≤ t₂ := hlt
      have hcast : (t₁ : ℝ) + 1 ≤ (t₂ : ℝ) := by exact_mod_cast hnat
      linarith
    have h1 := Int.floor_le (((t₁ * N : ℕ) : ℝ) * w i₀)
    have h2 := Int.sub_one_lt_floor (((t₁ * N : ℕ) : ℝ) * w i₀)
    have h3 := Int.floor_le (((t₂ * N : ℕ) : ℝ) * w i₀)
    have h4 := Int.sub_one_lt_floor (((t₂ * N : ℕ) : ℝ) * w i₀)
    have hcast : (u (t₁ * N) i₀ : ℝ) = (u (t₂ * N) i₀ : ℝ) := by exact_mod_cast heq
    have hdiff : |((t₂ * N : ℕ) : ℝ) * w i₀ - ((t₁ * N : ℕ) : ℝ) * w i₀| =
        ((t₂ : ℝ) - (t₁ : ℝ)) * ((N : ℝ) * |w i₀|) := by
      rw [show ((t₂ * N : ℕ) : ℝ) * w i₀ - ((t₁ * N : ℕ) : ℝ) * w i₀ =
            (((t₂ : ℝ) - (t₁ : ℝ)) * (N : ℝ)) * w i₀ by push_cast; ring,
        abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    have hle : |((t₂ * N : ℕ) : ℝ) * w i₀ - ((t₁ * N : ℕ) : ℝ) * w i₀| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [h1, h2, h3, h4, hcast]
    have hgt2 : 2 < ((t₂ : ℝ) - (t₁ : ℝ)) * ((N : ℝ) * |w i₀|) := by nlinarith
    linarith
  obtain ⟨a, b, hab, hQab⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : ℕ ↦ (⟨Q (t * N), ⟨t * N, rfl⟩⟩ : Set.range Q))
  have hQeq : Q (a * N) = Q (b * N) := congrArg Subtype.val hQab
  have hmkQ : (Tors).mkQ (Q (a * N)) = (Tors).mkQ (Q (b * N)) := congrArg (Tors).mkQ hQeq
  simp only [Q, map_sum, map_smul] at hmkQ
  have hcoeff : ∀ i, u (a * N) i = u (b * N) i := by
    have hzero := Fintype.linearIndependent_iff.mp hlin (fun i ↦ u (a * N) i - u (b * N) i) <| by
      simp only [sub_smul, Finset.sum_sub_distrib, hmkQ, sub_self]
    intro i
    exact sub_eq_zero.mp (hzero i)
  have hu_eq : u (a * N) i₀ = u (b * N) i₀ := hcoeff i₀
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hmono a b hlt hu_eq
  · exact hmono b a hgt hu_eq.symm

/-- **Strict positivity of `WeierstrassCurve.Affine.Point.regulator W`** over any field with the
Northcott property (including every number field `K`) whenever a clean `Module.Finite` instance is
provided. -/
theorem regulator_pos [Module.Finite ℤ (W.Point ⧸ Tors)] : 0 < regulator W := by
  let b₀ := Module.finBasis ℤ (W.Point ⧸ Tors)
  let P₀ : Fin (Module.finrank ℤ (W.Point ⧸ Tors)) → W.Point := Quotient.out ∘ b₀
  have hlin : LinearIndependent ℤ (fun i ↦ (Tors).mkQ (P₀ i)) := by
    have hfun : (fun i ↦ (Tors).mkQ (P₀ i)) = b₀ := by
      funext i; exact Quotient.out_eq (b₀ i)
    rw [hfun]
    exact b₀.linearIndependent
  exact regulatorOf_pos_of_linearIndependent P₀ hlin

/-- Specialization of `regulator_pos` to any algebraic number field `K`. -/
theorem numberField_regulator_pos {F : Type*} [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic] [Module.Finite ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)] :
    0 < regulator E :=
  regulator_pos (W := E)

end Northcott

end WeierstrassCurve.Affine.Point
