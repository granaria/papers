import OMAReductions.R_mo_225299_R1

namespace TeamClaudeLowerTree

open Filter MeasureTheory ProbabilityTheory Set
open OMA.S_mo_225299
open scoped ENNReal

/-! ### Deterministic part -/

section Det

variable {d : ℕ}

/-- The root edge with label `i`. -/
def rootE (i : Fin d) : Edge d := ⟨[i], List.cons_ne_nil _ _⟩

/-- Prepend the letter `i` to an edge. -/
def consE (i : Fin d) (e : Edge d) : Edge d := ⟨i :: e.val, List.cons_ne_nil _ _⟩

/-- The minimal average on the canonical space of weight configurations. -/
noncomputable def mA (n : ℕ) (y : Edge d → ℝ) : ℝ :=
  minAverage (fun e (z : Edge d → ℝ) => z e) n y

theorem minAverage_eq_mA {Ω : Type*} (weight : Edge d → Ω → ℝ) (n : ℕ) (ω : Ω) :
    minAverage weight n ω = mA n (fun e => weight e ω) := rfl

theorem rootE_injective : Function.Injective (rootE (d := d)) := by
  intro i j h
  simpa [rootE] using congrArg Subtype.val h

theorem consE_injective (i : Fin d) : Function.Injective (consE i) := by
  intro e f h
  have := congrArg Subtype.val h
  simp only [consE, List.cons.injEq, true_and] at this
  exact Subtype.ext this

theorem rooted_initial {T : Finset (Edge d)} (hT : Rooted T) :
    ∀ (n : ℕ) (l : List (Fin d)) (hl : l ≠ []), l.length = n → ⟨l, hl⟩ ∈ T →
      ∀ (p : List (Fin d)) (hp : p ≠ []), p <+: l → (⟨p, hp⟩ : Edge d) ∈ T := by
  intro n
  induction n with
  | zero =>
    intro l hl hlen
    exact absurd (List.length_eq_zero_iff.1 hlen) hl
  | succ n ih =>
    intro l hl hlen hmem p hp hpl
    by_cases hpe : p = l
    · subst hpe
      exact hmem
    · obtain ⟨t, rfl⟩ := hpl
      have ht : t ≠ [] := by
        intro h
        apply hpe
        simp [h]
      have hdl : (p ++ t).dropLast = p ++ t.dropLast := List.dropLast_append_of_ne_nil ht
      have hne : (p ++ t).dropLast ≠ [] := by
        rw [hdl]
        simp [hp]
      have hmem' := hT _ hmem hne
      refine ih _ hne ?_ hmem' p hp ?_
      · rw [List.length_dropLast, hlen]
        rfl
      · rw [hdl]
        exact ⟨_, rfl⟩

theorem rooted_length_le {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d} (he : e ∈ T) :
    e.val.length ≤ T.card := by
  have hsub : Finset.Icc 1 e.val.length ⊆ T.image (fun e => e.val.length) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hne : e.val.take k ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega
    refine Finset.mem_image.2 ⟨⟨_, hne⟩, ?_, ?_⟩
    · exact rooted_initial hT _ e.val e.property rfl he _ hne ⟨_, List.take_append_drop _ _⟩
    · simp only [List.length_take]
      omega
  calc e.val.length = (Finset.Icc 1 e.val.length).card := by simp
    _ ≤ (T.image (fun e => e.val.length)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le

theorem rooted_exists_root {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d} (he : e ∈ T) :
    ∃ i, rootE i ∈ T := by
  obtain ⟨l, hl⟩ := e
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    exact ⟨a, rooted_initial hT _ _ _ rfl he [a] (List.cons_ne_nil _ _) (by simp)⟩

/-- Edges of length at most `n`. -/
noncomputable def edgesLE (d n : ℕ) : Finset (Edge d) :=
  Set.Finite.toFinset (s := {e : Edge d | e.val.length ≤ n})
    ((List.finite_length_le (Fin d) n).preimage Subtype.val_injective.injOn)

theorem mem_edgesLE {n : ℕ} {e : Edge d} : e ∈ edgesLE d n ↔ e.val.length ≤ n := by
  simp [edgesLE]

open Classical in
/-- The finite family of rooted subtrees with `n` edges. -/
noncomputable def fam (d n : ℕ) : Finset (Finset (Edge d)) :=
  (edgesLE d n).powerset.filter (fun T => T.card = n ∧ Rooted T)

theorem mem_fam {n : ℕ} {T : Finset (Edge d)} : T ∈ fam d n ↔ T.card = n ∧ Rooted T := by
  classical
  simp only [fam, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨hc, hT⟩ e he
  rw [mem_edgesLE, ← hc]
  exact rooted_length_le hT he

theorem mA_eq (n : ℕ) (y : Edge d → ℝ) :
    mA n y = sInf ((fun T : Finset (Edge d) => (∑ e ∈ T, y e) / (n : ℝ)) '' (fam d n : Set _)) := by
  unfold mA minAverage
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_fam]
  constructor
  · rintro ⟨T, h1, h2, rfl⟩
    exact ⟨T, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨T, ⟨h1, h2⟩, rfl⟩
    exact ⟨T, h1, h2, rfl⟩

theorem mA_zero (y : Edge d → ℝ) : mA 0 y = 0 := by
  unfold mA minAverage
  apply le_antisymm
  · apply Real.sInf_nonpos
    rintro x ⟨T, -, -, rfl⟩
    simp
  · apply Real.sInf_nonneg
    rintro x ⟨T, -, -, rfl⟩
    simp

theorem mA_nonneg (n : ℕ) {y : Edge d → ℝ} (hy : ∀ e, 0 ≤ y e) : 0 ≤ mA n y := by
  unfold mA minAverage
  apply Real.sInf_nonneg
  rintro x ⟨T, -, -, rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun e _ => hy e) (Nat.cast_nonneg _)

theorem mul_mA_le {n : ℕ} (y : Edge d → ℝ) {T : Finset (Edge d)} (hc : T.card = n)
    (hT : Rooted T) : (n : ℝ) * mA n y ≤ ∑ e ∈ T, y e := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [Finset.card_eq_zero] at hc
    subst hc
    simp
  · have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hle : mA n y ≤ (∑ e ∈ T, y e) / (n : ℝ) := by
      rw [mA_eq]
      apply csInf_le
      · exact ((Finset.finite_toSet (fam d n)).image _).bddBelow
      · exact ⟨T, Finset.mem_coe.2 (mem_fam.2 ⟨hc, hT⟩), rfl⟩
    rw [le_div_iff₀ hpos'] at hle
    linarith

theorem exists_mul_mA_eq {n : ℕ} (hne : (fam d n).Nonempty) (y : Edge d → ℝ) :
    ∃ T : Finset (Edge d), T.card = n ∧ Rooted T ∧ (n : ℝ) * mA n y = ∑ e ∈ T, y e := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    obtain ⟨T, hT⟩ := hne
    obtain ⟨hc, hR⟩ := mem_fam.1 hT
    refine ⟨T, hc, hR, ?_⟩
    rw [Finset.card_eq_zero] at hc
    subst hc
    simp
  · have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hmem := Set.Nonempty.csInf_mem
      (s := (fun T : Finset (Edge d) => (∑ e ∈ T, y e) / (n : ℝ)) '' (fam d n : Set _))
      ((Finset.coe_nonempty.2 hne).image _) ((Finset.finite_toSet (fam d n)).image _)
    rw [← mA_eq] at hmem
    obtain ⟨T, hT, hTe⟩ := hmem
    obtain ⟨hc, hR⟩ := mem_fam.1 (Finset.mem_coe.1 hT)
    refine ⟨T, hc, hR, ?_⟩
    rw [← hTe]
    field_simp

/-- The edges of the leftmost ray. -/
def rayE (hd : 0 < d) (k : ℕ) : Edge d :=
  ⟨List.replicate (k + 1) ⟨0, hd⟩, by simp⟩

theorem rayE_injective (hd : 0 < d) : Function.Injective (rayE hd) := by
  intro a b h
  have := congrArg (fun e : Edge d => e.val.length) h
  simpa [rayE] using this

/-- The leftmost ray with `n` edges. -/
def rayT (hd : 0 < d) (n : ℕ) : Finset (Edge d) := (Finset.range n).image (rayE hd)

theorem rayT_card (hd : 0 < d) (n : ℕ) : (rayT hd n).card = n := by
  rw [rayT, Finset.card_image_of_injective _ (rayE_injective hd), Finset.card_range]

theorem rayT_rooted (hd : 0 < d) (n : ℕ) : Rooted (rayT hd n) := by
  intro e he h
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
  rw [Finset.mem_range] at hk
  cases k with
  | zero => simp [rayE] at h
  | succ k =>
    refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), ?_⟩
    apply Subtype.ext
    simp [rayE, List.dropLast_replicate]

theorem fam_nonempty (hd : 0 < d) (n : ℕ) : (fam d n).Nonempty :=
  ⟨rayT hd n, mem_fam.2 ⟨rayT_card hd n, rayT_rooted hd n⟩⟩

theorem mul_mA_le_ray (hd : 0 < d) (n : ℕ) (y : Edge d → ℝ) :
    (n : ℝ) * mA n y ≤ ∑ k ∈ Finset.range n, y (rayE hd k) := by
  have h := mul_mA_le y (rayT_card hd n) (rayT_rooted hd n)
  rwa [rayT, Finset.sum_image (fun a _ b _ hab => rayE_injective hd hab)] at h

/-- Graft a subtree below the root edge `i`. -/
def graft (i : Fin d) (T : Finset (Edge d)) : Finset (Edge d) := by
  classical
  exact insert (rootE i) (T.image (consE i))

theorem rootE_notMem_image (i : Fin d) (T : Finset (Edge d)) :
    rootE i ∉ T.image (consE i) := by
  intro h
  obtain ⟨e, -, he⟩ := Finset.mem_image.1 h
  have := congrArg Subtype.val he
  simp only [consE, rootE, List.cons.injEq, true_and] at this
  exact e.property this

theorem graft_card (i : Fin d) (T : Finset (Edge d)) : (graft i T).card = T.card + 1 := by
  classical
  rw [graft, Finset.card_insert_of_notMem (rootE_notMem_image i T),
    Finset.card_image_of_injective _ (consE_injective i)]

theorem graft_sum (i : Fin d) (T : Finset (Edge d)) (y : Edge d → ℝ) :
    ∑ e ∈ graft i T, y e = y (rootE i) + ∑ e ∈ T, y (consE i e) := by
  classical
  rw [graft, Finset.sum_insert (rootE_notMem_image i T),
    Finset.sum_image (fun a _ b _ hab => consE_injective i hab)]

theorem graft_head {i : Fin d} {T : Finset (Edge d)} {e : Edge d} (he : e ∈ graft i T) :
    e.val.head? = some i := by
  classical
  rw [graft, Finset.mem_insert, Finset.mem_image] at he
  rcases he with rfl | ⟨f, -, rfl⟩
  · rfl
  · rfl

theorem graft_rooted (i : Fin d) {T : Finset (Edge d)} (hT : Rooted T) : Rooted (graft i T) := by
  classical
  intro e he h
  rw [graft, Finset.mem_insert, Finset.mem_image] at he
  rcases he with rfl | ⟨f, hf, rfl⟩
  · simp [rootE] at h
  · rw [graft, Finset.mem_insert, Finset.mem_image]
    have hd1 : (consE i f).val.dropLast = i :: f.val.dropLast := by
      simp [consE, List.dropLast_cons_of_ne_nil f.property]
    by_cases hf' : f.val.dropLast = []
    · left
      apply Subtype.ext
      simp [hd1, hf', rootE]
    · right
      refine ⟨⟨f.val.dropLast, hf'⟩, hT f hf hf', ?_⟩
      apply Subtype.ext
      exact hd1.symm

theorem rooted_union {S T : Finset (Edge d)} [DecidableEq (Edge d)] (hS : Rooted S)
    (hT : Rooted T) : Rooted (S ∪ T) := by
  intro e he h
  rcases Finset.mem_union.1 he with he | he
  · exact Finset.mem_union_left _ (hS e he h)
  · exact Finset.mem_union_right _ (hT e he h)

theorem mA_step (hd : 0 < d) (n : ℕ) (i : Fin d) (y : Edge d → ℝ) :
    ((n + 1 : ℕ) : ℝ) * mA (n + 1) y ≤
      y (rootE i) + (n : ℝ) * mA n (fun e => y (consE i e)) := by
  obtain ⟨T, hc, hR, hT⟩ := exists_mul_mA_eq (fam_nonempty hd n) (fun e => y (consE i e))
  have h := mul_mA_le y (T := graft i T) (n := n + 1) (by rw [graft_card, hc]) (graft_rooted i hR)
  rw [graft_sum] at h
  rw [hT]
  exact h

theorem mA_two_step (hd : 0 < d) (m k : ℕ) {i j : Fin d} (hij : i ≠ j) (y : Edge d → ℝ) :
    ((m + k + 2 : ℕ) : ℝ) * mA (m + k + 2) y ≤
      y (rootE i) + y (rootE j) + (m : ℝ) * mA m (fun e => y (consE i e)) +
        (k : ℝ) * mA k (fun e => y (consE j e)) := by
  classical
  obtain ⟨T1, hc1, hR1, hT1⟩ := exists_mul_mA_eq (fam_nonempty hd m) (fun e => y (consE i e))
  obtain ⟨T2, hc2, hR2, hT2⟩ := exists_mul_mA_eq (fam_nonempty hd k) (fun e => y (consE j e))
  have hdisj : Disjoint (graft i T1) (graft j T2) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have := (graft_head h1).symm.trans (graft_head h2)
    exact hij (Option.some.inj this)
  have h := mul_mA_le y (T := graft i T1 ∪ graft j T2) (n := m + k + 2)
    (by rw [Finset.card_union_of_disjoint hdisj, graft_card, graft_card, hc1, hc2]; omega)
    (rooted_union (graft_rooted i hR1) (graft_rooted j hR2))
  rw [Finset.sum_union hdisj, graft_sum, graft_sum] at h
  rw [hT1, hT2]
  linarith


end Det

/-! ### Facts on the exponential law -/

section ExpLaw

theorem measurable_mA {d : ℕ} (n : ℕ) : Measurable (mA (d := d) n) := by
  have : Countable (fam d n : Set (Finset (Edge d))) := (Finset.countable_toSet _).to_subtype
  have h : mA (d := d) n = fun y =>
      ⨅ T : (fam d n : Set (Finset (Edge d))), (∑ e ∈ T.val, y e) / (n : ℝ) := by
    funext y
    rw [mA_eq, sInf_image']
  rw [h]
  refine Measurable.iInf fun T => ?_
  exact Measurable.div_const (Finset.measurable_sum _ fun e _ => measurable_pi_apply e) _

theorem expMeasure_eq (r : ℝ) : expMeasure r = volume.withDensity (exponentialPDF r) := rfl

theorem measurable_expPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

theorem expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [expMeasure_eq, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

theorem lintegral_exp_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(expMeasure r) = ENNReal.ofReal (r / (r - t)) := by
  have hrt : 0 < r - t := sub_pos.2 ht
  rw [expMeasure_eq, lintegral_withDensity_eq_lintegral_mul _ (measurable_expPDF r) (by fun_prop)]
  have key : ∀ x, (exponentialPDF r * fun x => ENNReal.ofReal (Real.exp (t * x))) x =
      ENNReal.ofReal (r / (r - t)) * exponentialPDF (r - t) x := by
    intro x
    simp only [Pi.mul_apply]
    rcases lt_or_ge x 0 with hx | hx
    · rw [exponentialPDF_of_neg hx, exponentialPDF_of_neg hx]
      simp
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : Real.exp (-((r - t) * x)) = Real.exp (-(r * x)) * Real.exp (t * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h1]
      field_simp
  rw [lintegral_congr key, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exponentialPDF_eq_one hrt, mul_one]

theorem lintegral_sq_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(expMeasure r) = ENNReal.ofReal (2 / r ^ 2) := by
  rw [expMeasure_eq, lintegral_withDensity_eq_lintegral_mul _ (measurable_expPDF r) (by fun_prop)]
  have hG : Real.Gamma 3 = 2 := by
    have h := Real.Gamma_nat_eq_factorial 2
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
    rw [h]
    norm_num [Nat.factorial]
  have key : ∀ x, (exponentialPDF r * fun x => ENNReal.ofReal (x ^ 2)) x =
      ENNReal.ofReal (2 / r ^ 2) * gammaPDF 3 r x := by
    intro x
    simp only [Pi.mul_apply]
    rcases lt_or_ge x 0 with hx | hx
    · rw [exponentialPDF_of_neg hx, gammaPDF_of_neg hx]
      simp
    · rw [exponentialPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h3 : r ^ (3 : ℝ) = r ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : x ^ ((3 : ℝ) - 1) = x ^ 2 := by
        rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h3, h2, hG]
      field_simp
  rw [lintegral_congr key, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gammaPDF_eq_one (by norm_num) hr, mul_one]

end ExpLaw

/-! ### Elementary probabilistic facts -/

section Basic

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {weight : Edge d → Ω → ℝ}

theorem measurable_family (hm : ∀ e, Measurable (weight e)) :
    Measurable (fun ω (e : Edge d) => weight e ω) :=
  measurable_pi_lambda _ hm

theorem measurable_minAverage_of (hm : ∀ e, Measurable (weight e)) (n : ℕ) :
    Measurable (minAverage weight n) :=
  (measurable_mA n).comp (measurable_family hm)

theorem integrable_of_lintegral_ofReal {f : Ω → ℝ} (hm : Measurable f) (h0 : ∀ ω, 0 ≤ f ω)
    {c : ℝ} (hc : 0 ≤ c) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ = c := by
  have h0' : 0 ≤ᵐ[μ] f := Eventually.of_forall h0
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0').2 ?_⟩, ?_⟩
  · rw [h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0' hm.aestronglyMeasurable, h,
      ENNReal.toReal_ofReal hc]

variable (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))

include hmap

theorem weight_nonneg_ae : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ weight e ω := by
  rw [ae_all_iff]
  intro e
  have h : μ (weight e ⁻¹' Iio 0) = 0 := by
    rw [← Measure.map_apply (hmap e).1 measurableSet_Iio, (hmap e).2]
    exact expMeasure_Iio_zero _
  filter_upwards [compl_mem_ae_iff.2 h] with ω hω
  exact not_lt.1 hω

theorem weight_exp (hd : 0 < d) (e : Edge d) {t : ℝ} (ht : t < 1 / (d : ℝ)) :
    Integrable (fun ω => Real.exp (t * weight e ω)) μ ∧
      ∫ ω, Real.exp (t * weight e ω) ∂μ = (1 - (d : ℝ) * t)⁻¹ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdt : 0 < 1 - (d : ℝ) * t := by
    rw [lt_div_iff₀ hd'] at ht
    linarith
  have hl : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * weight e ω)) ∂μ =
      ENNReal.ofReal ((1 - (d : ℝ) * t)⁻¹) := by
    rw [← lintegral_map (f := fun x => ENNReal.ofReal (Real.exp (t * x))) (by fun_prop)
      (hmap e).1, (hmap e).2, lintegral_exp_expMeasure (by positivity) ht]
    congr 1
    field_simp
  exact integrable_of_lintegral_ofReal ((hmap e).1.const_mul t).exp (fun ω => (Real.exp_pos _).le)
    (inv_nonneg.2 hdt.le) hl

theorem weight_sq (hd : 0 < d) (e : Edge d) :
    Integrable (fun ω => weight e ω ^ 2) μ ∧ ∫ ω, weight e ω ^ 2 ∂μ = 2 * (d : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : ∫⁻ ω, ENNReal.ofReal (weight e ω ^ 2) ∂μ = ENNReal.ofReal (2 * (d : ℝ) ^ 2) := by
    rw [← lintegral_map (f := fun x => ENNReal.ofReal (x ^ 2)) (by fun_prop)
      (hmap e).1, (hmap e).2, lintegral_sq_expMeasure (by positivity)]
    congr 1
    field_simp
  exact integrable_of_lintegral_ofReal ((hmap e).1.pow_const 2) (fun ω => sq_nonneg _)
    (by positivity) hl

theorem weight_integrable (hd : 0 < d) [IsFiniteMeasure μ] (e : Edge d) :
    Integrable (weight e) μ := by
  have hg : Integrable (fun ω => 1 + weight e ω ^ 2) μ :=
    (integrable_const 1).add (weight_sq hmap hd e).1
  refine hg.mono' (hmap e).1.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|weight e ω| - 1), sq_abs (weight e ω)]

end Basic

/-! ### Independence of blocks -/

section Blocks

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {weight : Edge d → Ω → ℝ}

theorem iIndepFun_blocks (hind : iIndepFun weight μ) (hm : ∀ e, Measurable (weight e))
    {κ : Type} {I : κ → Type} (g : (Σ k, I k) → Edge d) (hg : Function.Injective g) :
    iIndepFun (fun k ω => (fun j : I k => weight (g ⟨k, j⟩) ω)) μ := by
  have h1 : iIndepFun (fun p : Σ k, I k => weight (g ⟨p.1, p.2⟩)) μ := hind.precomp hg
  have hm1 : ∀ p : Σ k, I k, Measurable (weight (g ⟨p.1, p.2⟩)) := fun p => hm _
  have e1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hm1).1 h1
  have hprob : ∀ k (j : I k), IsProbabilityMeasure (μ.map (weight (g ⟨k, j⟩))) :=
    fun k j => Measure.isProbabilityMeasure_map (hm _).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => measurable_pi_lambda _ fun j => hm _)]
  have hc : (fun ω k (j : I k) => weight (g ⟨k, j⟩) ω) =
      (MeasurableEquiv.piCurry (fun (k : κ) (_ : I k) => ℝ)) ∘
        (fun ω (p : Σ k, I k) => weight (g ⟨p.1, p.2⟩) ω) := by
    funext ω
    rfl
  rw [hc, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_lambda _ hm1), e1,
    Measure.infinitePi_map_piCurry (fun k j => μ.map (weight (g ⟨k, j⟩)))]
  congr 1
  funext k
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => hm _)).1
    (hind.precomp (g := fun j => g ⟨k, j⟩) (fun a b h => by simpa using hg h))).symm

theorem integrable_prod_of_iIndepFun {κ : Type} {Y : κ → Ω → ℝ} (hY : iIndepFun Y μ)
    (hm : ∀ k, Measurable (Y k)) (hi : ∀ k, Integrable (Y k) μ) (s : Finset κ) :
    Integrable (fun ω => ∏ k ∈ s, Y k ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hindep : IndepFun (∏ j ∈ s, Y j) (Y a) μ := hY.indepFun_finsetProd_of_notMem hm ha
    have h1 : Integrable (∏ j ∈ s, Y j) μ := by
      convert ih using 1
      funext ω
      simp [Finset.prod_apply]
    have h2 := hindep.integrable_mul h1 (hi a)
    convert h2 using 1
    funext ω
    simp [Finset.prod_insert ha, Finset.prod_apply, mul_comm]

theorem map_family_eq (hind : iIndepFun weight μ)
    (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    Measure.map (fun ω e => weight e ω) μ =
      Measure.infinitePi (fun _ : Edge d => expMeasure (1 / (d : ℝ))) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun e => (hmap e).1)).1 hind]
  congr 1
  funext e
  exact (hmap e).2


theorem identDistrib_inj (hind : iIndepFun weight μ)
    (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {g : Edge d → Edge d} (hg : Function.Injective g) (n : ℕ) :
    IdentDistrib (minAverage (fun e => weight (g e)) n) (minAverage weight n) μ μ := by
  have hm' : ∀ e, Measurable (weight (g e)) := fun e => (hmap _).1
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  refine ⟨(measurable_minAverage_of hm' n).aemeasurable,
    (measurable_minAverage_of hm n).aemeasurable, ?_⟩
  have e1 : minAverage (fun e => weight (g e)) n =
      mA n ∘ (fun ω e => weight (g e) ω) := rfl
  have e2 : minAverage weight n = mA n ∘ (fun ω e => weight e ω) := rfl
  rw [e1, e2, ← Measure.map_map (measurable_mA n) (measurable_family hm'),
    ← Measure.map_map (measurable_mA n) (measurable_family hm),
    map_family_eq (hind.precomp hg) (fun e => hmap _), map_family_eq hind hmap]

theorem identDistrib_shift (hind : iIndepFun weight μ)
    (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (i : Fin d) (n : ℕ) :
    IdentDistrib (minAverage (fun e => weight (consE i e)) n) (minAverage weight n) μ μ :=
  identDistrib_inj hind hmap (consE_injective i) n

end Blocks

/-! ### Mean and distribution function of the weights -/

section More

theorem lintegral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure r) = ENNReal.ofReal (1 / r) := by
  rw [expMeasure_eq, lintegral_withDensity_eq_lintegral_mul _ (measurable_expPDF r) (by fun_prop)]
  have key : ∀ x, (exponentialPDF r * fun x => ENNReal.ofReal x) x =
      ENNReal.ofReal (1 / r) * gammaPDF 2 r x := by
    intro x
    simp only [Pi.mul_apply]
    rcases lt_or_ge x 0 with hx | hx
    · rw [exponentialPDF_of_neg hx, gammaPDF_of_neg hx]
      simp
    · rw [exponentialPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h3 : r ^ (2 : ℝ) = r ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : x ^ ((2 : ℝ) - 1) = x := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rw [h3, h2, Real.Gamma_two]
      field_simp
  rw [lintegral_congr key, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gammaPDF_eq_one (by norm_num) hr, mul_one]

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {weight : Edge d → Ω → ℝ}
  (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))

include hmap

theorem weight_mean (hd : 0 < d) (e : Edge d) : ∫ ω, weight e ω ∂μ = (d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ᵐ[μ] weight e := by
    filter_upwards [weight_nonneg_ae hmap] with ω hω using hω e
  rw [integral_eq_lintegral_of_nonneg_ae h0 (hmap e).1.aestronglyMeasurable,
    ← lintegral_map (f := fun x => ENNReal.ofReal x) (by fun_prop) (hmap e).1, (hmap e).2,
    lintegral_id_expMeasure (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simp

theorem weight_cdf (hd : 0 < d) (e : Edge d) {u : ℝ} (hu : 0 ≤ u) :
    μ.real (weight e ⁻¹' Iic u) = 1 - Real.exp (-u / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hprob := isProbabilityMeasure_expMeasure hr
  rw [measureReal_def, ← Measure.map_apply (hmap e).1 measurableSet_Iic, (hmap e).2,
    ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq hr, if_pos hu]
  congr 2
  ring

end More

/-! ### Blocks below two root edges -/

section TwoBlocks

variable {d : ℕ}

/-- Index types of the blocks: a root edge, or a whole subtree. -/
def BI (d : ℕ) {J : Type} : J ⊕ J → Type
  | Sum.inl _ => Unit
  | Sum.inr _ => Edge d

/-- The embedding of the blocks into the edge set. -/
def bg {J : Type} (c : J → Fin d) : (Σ k : J ⊕ J, BI d k) → Edge d
  | ⟨Sum.inl j, _⟩ => rootE (c j)
  | ⟨Sum.inr j, e⟩ => consE (c j) e

theorem bg_injective {J : Type} {c : J → Fin d} (hc : Function.Injective c) :
    Function.Injective (bg c) := by
  rintro ⟨k1 | k1, x1⟩ ⟨k2 | k2, x2⟩ h
  · have h' : [c k1] = [c k2] := congrArg Subtype.val h
    obtain rfl := hc (List.cons.inj h').1
    rfl
  · have h' : [c k1] = c k2 :: (x2 : Edge d).val := congrArg Subtype.val h
    exact absurd (List.cons.inj h').2.symm (x2 : Edge d).property
  · have h' : c k1 :: (x1 : Edge d).val = [c k2] := congrArg Subtype.val h
    exact absurd (List.cons.inj h').2 (x1 : Edge d).property
  · have h' : c k1 :: (x1 : Edge d).val = c k2 :: (x2 : Edge d).val := congrArg Subtype.val h
    obtain rfl := hc (List.cons.inj h').1
    have hx : (x1 : Edge d) = x2 := Subtype.ext (List.cons.inj h').2
    rw [show x1 = x2 from hx]

/-- The functions applied to the blocks. -/
noncomputable def bpsi {J : Type} (N : J → ℕ) : ∀ k : J ⊕ J, (BI d k → ℝ) → ℝ
  | Sum.inl _ => fun x => x ()
  | Sum.inr j => fun x => mA (N j) x

theorem measurable_bpsi {J : Type} (N : J → ℕ) (k : J ⊕ J) :
    Measurable (bpsi (d := d) N k) := by
  cases k with
  | inl j =>
    change Measurable (fun x : Unit → ℝ => x ())
    fun_prop
  | inr j =>
    change Measurable (fun x : Edge d → ℝ => mA (N j) x)
    exact measurable_mA _

end TwoBlocks

/-! ### Counting rooted subtrees -/

section Count

variable {d : ℕ}

/-- The subtree hanging below the root edge `i`. -/
noncomputable def subT (i : Fin d) (T : Finset (Edge d)) : Finset (Edge d) :=
  T.preimage (consE i) (consE_injective i).injOn

theorem mem_subT {i : Fin d} {T : Finset (Edge d)} {e : Edge d} :
    e ∈ subT i T ↔ consE i e ∈ T := Finset.mem_preimage

theorem subT_rooted (i : Fin d) {T : Finset (Edge d)} (hT : Rooted T) : Rooted (subT i T) := by
  intro e he h
  rw [mem_subT] at he ⊢
  have hd1 : (consE i e).val.dropLast = i :: e.val.dropLast := by
    simp [consE, List.dropLast_cons_of_ne_nil e.property]
  have hne : (consE i e).val.dropLast ≠ [] := by
    rw [hd1]
    exact List.cons_ne_nil _ _
  have h2 : consE i ⟨e.val.dropLast, h⟩ = ⟨(consE i e).val.dropLast, hne⟩ :=
    Subtype.ext hd1.symm
  rw [h2]
  exact hT _ he hne

/-- The first letter of an edge. -/
def hdE (e : Edge d) : Fin d := e.val.head e.property

open Classical in
/-- The code of a rooted subtree: its subtrees below the root edges. -/
noncomputable def code (T : Finset (Edge d)) (i : Fin d) : Option (Finset (Edge d)) :=
  if rootE i ∈ T then some (subT i T) else none

/-- The number of edges contributed by a coordinate of a code. -/
def cnt : Option (Finset (Edge d)) → ℕ
  | none => 0
  | some S => S.card + 1

theorem root_mem_of_cons {T : Finset (Edge d)} (hT : Rooted T) {a : Fin d} {t : List (Fin d)}
    {hl : a :: t ≠ []} (he : (⟨a :: t, hl⟩ : Edge d) ∈ T) : rootE a ∈ T :=
  rooted_initial hT _ _ _ rfl he [a] (List.cons_ne_nil _ _) (by simp)

theorem card_fiber {T : Finset (Edge d)} (hT : Rooted T) (i : Fin d) :
    (T.filter (fun e => hdE e = i)).card = cnt (code T i) := by
  classical
  by_cases h : rootE i ∈ T
  · have hfil : T.filter (fun e => hdE e = i) = graft i (subT i T) := by
      ext e
      rw [Finset.mem_filter, graft, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨he, hh⟩
        obtain ⟨l, hl⟩ := e
        cases l with
        | nil => exact absurd rfl hl
        | cons a t =>
          have hai : a = i := hh
          subst hai
          by_cases ht : t = []
          · left
            subst ht
            rfl
          · right
            exact ⟨⟨t, ht⟩, mem_subT.2 he, rfl⟩
      · rintro (rfl | ⟨f, hf, rfl⟩)
        · exact ⟨h, rfl⟩
        · exact ⟨mem_subT.1 hf, rfl⟩
    rw [hfil, graft_card]
    simp only [code, if_pos h, cnt]
  · have hfil : T.filter (fun e => hdE e = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hh
      apply h
      obtain ⟨l, hl⟩ := e
      cases l with
      | nil => exact absurd rfl hl
      | cons a t =>
        have hai : a = i := hh
        subst hai
        exact root_mem_of_cons hT he
    rw [hfil]
    simp only [code, if_neg h, cnt, Finset.card_empty]

theorem card_eq_sum_cnt {T : Finset (Edge d)} (hT : Rooted T) :
    T.card = ∑ i, cnt (code T i) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := hdE) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun i _ => card_fiber hT i

theorem code_inj {T T' : Finset (Edge d)} (hT : Rooted T) (hT' : Rooted T')
    (h : code T = code T') : T = T' := by
  have key : ∀ {T T' : Finset (Edge d)}, Rooted T → code T = code T' → T ⊆ T' := by
    intro T T' hT h e he
    obtain ⟨l, hl⟩ := e
    cases l with
    | nil => exact absurd rfl hl
    | cons a t =>
      have hr := root_mem_of_cons hT he
      have h1 := congrFun h a
      simp only [code, if_pos hr] at h1
      by_cases hr' : rootE a ∈ T'
      · rw [if_pos hr', Option.some.injEq] at h1
        by_cases ht : t = []
        · subst ht
          exact hr'
        · have h2 : (⟨t, ht⟩ : Edge d) ∈ subT a T := mem_subT.2 he
          rw [h1] at h2
          exact mem_subT.1 h2
      · rw [if_neg hr'] at h1
        exact absurd h1 (Option.some_ne_none _)
  exact Finset.Subset.antisymm (key hT h) (key hT' h.symm)

open Classical in
/-- The finite family of rooted subtrees with at most `N` edges. -/
noncomputable def famLE (d N : ℕ) : Finset (Finset (Edge d)) :=
  (edgesLE d N).powerset.filter (fun T => T.card ≤ N ∧ Rooted T)

theorem mem_famLE {N : ℕ} {T : Finset (Edge d)} : T ∈ famLE d N ↔ T.card ≤ N ∧ Rooted T := by
  classical
  simp only [famLE, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨hc, hT⟩ e he
  rw [mem_edgesLE]
  exact (rooted_length_le hT he).trans hc

/-- The truncated generating function of the rooted subtrees. -/
noncomputable def SS (d N : ℕ) (t : ℝ) : ℝ := ∑ T ∈ famLE d N, t ^ T.card

theorem SS_step (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : SS d (N + 1) t ≤ (1 + t * SS d N t) ^ d := by
  classical
  have h1 : SS d (N + 1) t = ∑ f ∈ (famLE d (N + 1)).image code, ∏ i, t ^ cnt (f i) := by
    rw [Finset.sum_image (fun T hT T' hT' h =>
      code_inj (mem_famLE.1 hT).2 (mem_famLE.1 hT').2 h)]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.prod_pow_eq_pow_sum, ← card_eq_sum_cnt (mem_famLE.1 hT).2]
  have hsub : (famLE d (N + 1)).image code ⊆
      Fintype.piFinset (fun _ : Fin d => Finset.insertNone (famLE d N)) := by
    intro f hf
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨hc, hR⟩ := mem_famLE.1 hT
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_insertNone]
    intro S hS
    rw [Option.mem_def] at hS
    have hle : cnt (code T i) ≤ ∑ j, cnt (code T j) :=
      Finset.single_le_sum (f := fun j => cnt (code T j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [← card_eq_sum_cnt hR, hS] at hle
    have hS' : S = subT i T := by
      unfold code at hS
      split_ifs at hS
      exact (Option.some.inj hS).symm
    rw [mem_famLE]
    refine ⟨?_, hS' ▸ subT_rooted i hR⟩
    simp only [cnt] at hle
    omega
  have h2 : ∑ f ∈ Fintype.piFinset (fun _ : Fin d => Finset.insertNone (famLE d N)),
      ∏ i, t ^ cnt (f i) = (1 + t * SS d N t) ^ d := by
    rw [← Finset.prod_univ_sum (fun _ : Fin d => Finset.insertNone (famLE d N))
      (fun _ o => t ^ cnt o), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_insertNone]
    congr 1
    change t ^ 0 + ∑ S ∈ famLE d N, t ^ (S.card + 1) = 1 + t * SS d N t
    rw [pow_zero, SS, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => pow_succ' t S.card
  rw [h1, ← h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ =>
    Finset.prod_nonneg fun i _ => pow_nonneg ht _

theorem SS_le_two (hd : 0 < d) (N : ℕ) : SS d N (4 * (d : ℝ))⁻¹ ≤ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : (0 : ℝ) ≤ (4 * (d : ℝ))⁻¹ := by positivity
  have hS0 : ∀ N, 0 ≤ SS d N (4 * (d : ℝ))⁻¹ := fun N =>
    Finset.sum_nonneg fun T _ => pow_nonneg ht _
  induction N with
  | zero =>
    classical
    have hsub : famLE d 0 ⊆ {∅} := by
      intro T hT
      rw [Finset.mem_singleton, ← Finset.card_eq_zero]
      exact Nat.le_zero.1 (mem_famLE.1 hT).1
    calc SS d 0 (4 * (d : ℝ))⁻¹
        ≤ ∑ T ∈ ({∅} : Finset (Finset (Edge d))), (4 * (d : ℝ))⁻¹ ^ T.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => pow_nonneg ht _
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  | succ N ih =>
    refine (SS_step N ht).trans ?_
    have h1 : 1 + (4 * (d : ℝ))⁻¹ * SS d N (4 * (d : ℝ))⁻¹ ≤ Real.exp ((2 * (d : ℝ))⁻¹) := by
      have h2 : (4 * (d : ℝ))⁻¹ * SS d N (4 * (d : ℝ))⁻¹ ≤ (4 * (d : ℝ))⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left ih ht
      have h2' : (4 * (d : ℝ))⁻¹ * 2 = (2 * (d : ℝ))⁻¹ := by
        field_simp
        norm_num
      have h3 := Real.add_one_le_exp ((2 * (d : ℝ))⁻¹)
      linarith
    have h4 : Real.exp ((2 * (d : ℝ))⁻¹) ^ d = Real.exp (1 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have h5 : Real.exp (1 / 2) ≤ 2 := by
      have h6 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have h7 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h8 : (0 : ℝ) ≤ 1 + (4 * (d : ℝ))⁻¹ * SS d N (4 * (d : ℝ))⁻¹ := by
      have := mul_nonneg ht (hS0 N)
      linarith
    calc (1 + (4 * (d : ℝ))⁻¹ * SS d N (4 * (d : ℝ))⁻¹) ^ d
        ≤ Real.exp ((2 * (d : ℝ))⁻¹) ^ d := pow_le_pow_left₀ h8 h1 d
      _ = Real.exp (1 / 2) := h4
      _ ≤ 2 := h5

theorem card_fam_le (hd : 0 < d) (n : ℕ) : ((fam d n).card : ℝ) ≤ 2 * (4 * (d : ℝ)) ^ n := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : (0 : ℝ) ≤ (4 * (d : ℝ))⁻¹ := by positivity
  have hsub : fam d n ⊆ famLE d n := fun T hT =>
    mem_famLE.2 ⟨(mem_fam.1 hT).1.le, (mem_fam.1 hT).2⟩
  have h0 : ∀ T ∈ fam d n, (4 * (d : ℝ))⁻¹ ^ T.card = (4 * (d : ℝ))⁻¹ ^ n := fun T hT => by
    rw [(mem_fam.1 hT).1]
  have h1 : ((fam d n).card : ℝ) * (4 * (d : ℝ))⁻¹ ^ n =
      ∑ T ∈ fam d n, (4 * (d : ℝ))⁻¹ ^ T.card := by
    rw [Finset.sum_congr rfl h0, Finset.sum_const, nsmul_eq_mul]
  have h2 : ((fam d n).card : ℝ) * (4 * (d : ℝ))⁻¹ ^ n ≤ 2 := by
    rw [h1]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => pow_nonneg ht _).trans
      (SS_le_two hd n)
  rwa [inv_pow, mul_inv_le_iff₀ (by positivity)] at h2

end Count

/-! ### The Chernoff bound for a fixed subtree -/

section Chernoff

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {weight : Edge d → Ω → ℝ}

theorem chernoff_tree (hind : iIndepFun weight μ)
    (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (hd : 0 < d) (T : Finset (Edge d)) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | ∑ e ∈ T, weight e ω ≤ (T.card : ℝ) * x} ≤
      (Real.exp 1 * x / (d : ℝ)) ^ T.card := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlt : -(1 / x) < 1 / (d : ℝ) := by
    have h1 : (0 : ℝ) < 1 / x := by positivity
    have h2 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    linarith
  let X : T → Ω → ℝ := fun e ω => Real.exp (-(1 / x) * weight e.val ω)
  have hXi : iIndepFun X μ :=
    (hind.precomp (g := fun e : T => e.val) Subtype.val_injective).comp
      (fun _ y => Real.exp (-(1 / x) * y)) (fun _ => by fun_prop)
  have hXm : ∀ e, Measurable (X e) := fun e => ((hmap e.val).1.const_mul _).exp
  have hXint : ∀ e, Integrable (X e) μ := fun e => (weight_exp hmap hd e.val hlt).1
  have hZint : Integrable (fun ω => ∏ e : T, X e ω) μ :=
    integrable_prod_of_iIndepFun hXi hXm hXint Finset.univ
  have hZ : ∫ ω, ∏ e : T, X e ω ∂μ = ((1 + (d : ℝ) / x)⁻¹) ^ T.card := by
    rw [hXi.integral_fun_prod_eq_prod_integral (fun e => (hXm e).aestronglyMeasurable)]
    have h1 : ∀ e : T, ∫ ω, X e ω ∂μ = (1 + (d : ℝ) / x)⁻¹ := fun e => by
      rw [(weight_exp hmap hd e.val hlt).2]
      congr 1
      ring
    rw [Finset.prod_congr rfl (fun e _ => h1 e), Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => ∏ e : T, X e ω)
    (Eventually.of_forall fun ω => Finset.prod_nonneg fun e _ => (Real.exp_pos _).le) hZint
    (Real.exp (-(T.card : ℝ)))
  have hsub : {ω | ∑ e ∈ T, weight e ω ≤ (T.card : ℝ) * x} ⊆
      {ω | Real.exp (-(T.card : ℝ)) ≤ ∏ e : T, X e ω} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    have hprod : ∏ e : T, X e ω = Real.exp (-(1 / x) * ∑ e ∈ T, weight e ω) := by
      rw [← Finset.sum_coe_sort T (fun e => weight e ω), Finset.mul_sum, Real.exp_sum]
    rw [hprod, Real.exp_le_exp]
    have h1 : (∑ e ∈ T, weight e ω) / x ≤ T.card := by
      rw [div_le_iff₀ hx]
      exact hω
    have h2 : -(1 / x) * ∑ e ∈ T, weight e ω = -((∑ e ∈ T, weight e ω) / x) := by ring
    rw [h2]
    linarith
  have h1 := measureReal_mono (μ := μ) hsub
  rw [hZ] at hmarkov
  have h3 : μ.real {ω | Real.exp (-(T.card : ℝ)) ≤ ∏ e : T, X e ω} ≤
      Real.exp (T.card : ℝ) * ((1 + (d : ℝ) / x)⁻¹) ^ T.card := by
    have h4 := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (T.card : ℝ)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  refine (h1.trans h3).trans ?_
  rw [← Real.exp_one_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
  rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
  linarith

end Chernoff

/-! ### Searching at depth `k` -/

section Depth

variable {d : ℕ}

/-- Prepend a word to an edge. -/
def appendL (l : List (Fin d)) (e : Edge d) : Edge d :=
  ⟨l ++ e.val, fun h => e.property (List.append_eq_nil_iff.1 h).2⟩

theorem appendL_ofFn_inj {k : ℕ} {v v' : Fin k → Fin d} {e e' : Edge d}
    (h : appendL (List.ofFn v) e = appendL (List.ofFn v') e') : v = v' ∧ e = e' := by
  have h' : List.ofFn v ++ e.val = List.ofFn v' ++ e'.val := congrArg Subtype.val h
  obtain ⟨h1, h2⟩ := List.append_inj h' (by simp)
  exact ⟨List.ofFn_injective h1, Subtype.ext h2⟩

/-- The edges on the path described by a word. -/
noncomputable def pathF : List (Fin d) → Finset (Edge d)
  | [] => ∅
  | i :: l => graft i (pathF l)

theorem pathF_card (l : List (Fin d)) : (pathF l).card = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pathF, graft_card, ih, List.length_cons]

theorem pathF_length (l : List (Fin d)) : ∀ e ∈ pathF l, e.val.length ≤ l.length := by
  induction l with
  | nil =>
    intro e he
    simp [pathF] at he
  | cons i l ih =>
    classical
    intro e he
    rw [pathF, graft, Finset.mem_insert, Finset.mem_image] at he
    rcases he with rfl | ⟨f, hf, rfl⟩
    · simp [rootE]
    · have := ih f hf
      simp only [consE, List.length_cons]
      omega

theorem mA_depth (hd : 0 < d) (n : ℕ) : ∀ (l : List (Fin d)) (y : Edge d → ℝ),
    ((l.length + n : ℕ) : ℝ) * mA (l.length + n) y ≤
      ∑ e ∈ pathF l, y e + (n : ℝ) * mA n (fun e => y (appendL l e)) := by
  intro l
  induction l with
  | nil =>
    intro y
    have h : (fun e => y (appendL [] e)) = y := by
      funext e
      rfl
    simp [pathF, h]
  | cons i l ih =>
    intro y
    have hlen : (i :: l).length + n = (l.length + n) + 1 := by
      simp only [List.length_cons]
      omega
    rw [hlen, pathF, graft_sum]
    have h1 := mA_step hd (l.length + n) i y
    have h2 : ((l.length + n : ℕ) : ℝ) * mA (l.length + n) (fun e => y (consE i e)) ≤
        ∑ e ∈ pathF l, y (consE i e) + (n : ℝ) * mA n (fun e => y (appendL (i :: l) e)) :=
      ih (fun e => y (consE i e))
    linarith

/-- Edges of length at most `k`. -/
abbrev ShortE (d k : ℕ) := {e : Edge d // e.val.length ≤ k}

/-- A vertex at depth `k` together with an edge below it. -/
abbrev LongI (d k : ℕ) := (Fin k → Fin d) × Edge d

/-- Index types for the short block and the deep block. -/
def RI (d k : ℕ) : Bool → Type
  | false => ShortE d k
  | true => LongI d k

/-- The embedding of the two blocks. -/
def rg {k : ℕ} : (Σ b, RI d k b) → Edge d
  | ⟨false, e⟩ => (e : ShortE d k).val
  | ⟨true, p⟩ => appendL (List.ofFn (p : LongI d k).1) (p : LongI d k).2

theorem short_ne_long {k : ℕ} (x1 : ShortE d k) (x2 : LongI d k) :
    x1.val ≠ appendL (List.ofFn x2.1) x2.2 := by
  intro h
  have h1 := x1.property
  rw [h] at h1
  have h2 := List.length_pos_of_ne_nil x2.2.property
  have h3 : (appendL (List.ofFn x2.1) x2.2).val.length = k + x2.2.val.length := by
    simp [appendL]
  omega

theorem rg_injective {k : ℕ} : Function.Injective (rg (d := d) (k := k)) := by
  rintro ⟨b1 | b1, x1⟩ ⟨b2 | b2, x2⟩ h
  · have hx : (x1 : ShortE d k) = x2 := Subtype.ext h
    rw [show x1 = x2 from hx]
  · exact absurd h (short_ne_long (x1 : ShortE d k) (x2 : LongI d k))
  · exact absurd h.symm (short_ne_long (x2 : ShortE d k) (x1 : LongI d k))
  · have h' : appendL (List.ofFn (x1 : LongI d k).1) (x1 : LongI d k).2 =
        appendL (List.ofFn (x2 : LongI d k).1) (x2 : LongI d k).2 := h
    obtain ⟨h1, h2⟩ := appendL_ofFn_inj h'
    have hx : (x1 : LongI d k) = x2 := Prod.ext h1 h2
    rw [show x1 = x2 from hx]

theorem exists_selector {α V : Type} [MeasurableSpace α] [Finite V] (y : V → α → ℝ)
    (hy : ∀ v, Measurable (y v)) (x : ℝ) (v0 : V) :
    ∃ τ : α → V, (∀ v, MeasurableSet {w | τ w = v}) ∧
      (∀ w, (∃ v, y v w ≤ x) → y (τ w) w ≤ x) ∧ (∀ w, (¬ ∃ v, y v w ≤ x) → τ w = v0) := by
  classical
  let F : (V → Bool) → V := fun β => if h : ∃ v, β v = true then h.choose else v0
  let bc : α → V → Bool := fun w v => decide (y v w ≤ x)
  have hbc : Measurable bc := by
    refine measurable_pi_lambda _ fun v => measurable_to_bool ?_
    convert measurableSet_le (hy v) (measurable_const (a := x)) using 1
    ext w
    simp [bc]
  refine ⟨fun w => F (bc w), fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · let _inst : MeasurableSpace V := ⊤
    have hF : Measurable F := measurable_of_finite F
    exact (hF.comp hbc) (MeasurableSpace.measurableSet_top (s := {v}))
  · have hex : ∃ v, bc w v = true := by
      obtain ⟨v, hv⟩ := hw
      exact ⟨v, decide_eq_true hv⟩
    have h1 : bc w (F (bc w)) = true := by
      change bc w (if h : ∃ v, bc w v = true then h.choose else v0) = true
      rw [dif_pos hex]
      exact hex.choose_spec
    exact of_decide_eq_true h1
  · have hex : ¬ ∃ v, bc w v = true := by
      rintro ⟨v, hv⟩
      exact hw ⟨v, of_decide_eq_true hv⟩
    change (if h : ∃ v, bc w v = true then h.choose else v0) = v0
    rw [dif_neg hex]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {weight : Edge d → Ω → ℝ}

theorem depth_indep (hind : iIndepFun weight μ) (hm : ∀ e, Measurable (weight e)) (k : ℕ) :
    IndepFun (fun ω (e : ShortE d k) => weight e.val ω)
      (fun ω (p : LongI d k) => weight (appendL (List.ofFn p.1) p.2) ω) μ :=
  (iIndepFun_blocks hind hm rg rg_injective).indepFun (i := false) (j := true) (by simp)

theorem depth_iIndep (hind : iIndepFun weight μ) (hm : ∀ e, Measurable (weight e)) (k n : ℕ) :
    iIndepFun (fun (v : Fin k → Fin d) =>
      minAverage (fun e => weight (appendL (List.ofFn v) e)) n) μ := by
  have h := (iIndepFun_blocks hind hm (I := fun _ : Fin k → Fin d => Edge d)
    (fun p => appendL (List.ofFn p.1) p.2) (by
      rintro ⟨v, e⟩ ⟨v', e'⟩ h
      obtain ⟨rfl, rfl⟩ := appendL_ofFn_inj h
      rfl)).comp (fun _ => mA n) (fun _ => measurable_mA n)
  exact h

theorem depth_miss (hind : iIndepFun weight μ)
    (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (k n : ℕ) (x : ℝ) :
    μ.real {ω | ∀ v : Fin k → Fin d,
        x < minAverage (fun e => weight (appendL (List.ofFn v) e)) n ω} =
      (1 - μ.real (minAverage weight n ⁻¹' Iic x)) ^ (d ^ k) := by
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  have hpr := (depth_iIndep hind hm k n).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => Ioi x) (fun _ _ => measurableSet_Ioi)
  have hset : {ω | ∀ v : Fin k → Fin d,
      x < minAverage (fun e => weight (appendL (List.ofFn v) e)) n ω} =
      ⋂ v ∈ (Finset.univ : Finset (Fin k → Fin d)),
        minAverage (fun e => weight (appendL (List.ofFn v) e)) n ⁻¹' Ioi x := by
    ext ω
    simp
  have hone : ∀ v : Fin k → Fin d,
      μ (minAverage (fun e => weight (appendL (List.ofFn v) e)) n ⁻¹' Ioi x) =
        1 - μ (minAverage weight n ⁻¹' Iic x) := by
    intro v
    have hinj : Function.Injective (fun e : Edge d => appendL (List.ofFn v) e) :=
      fun e e' h => (appendL_ofFn_inj h).2
    rw [(identDistrib_inj hind hmap hinj n).measure_mem_eq measurableSet_Ioi,
      ← prob_compl_eq_one_sub ((measurable_minAverage_of hm n) measurableSet_Iic)]
    congr 1
    ext ω
    simp
  rw [hset, measureReal_def, hpr, Finset.prod_congr rfl (fun v _ => hone v), Finset.prod_const,
    Finset.card_univ, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, ← measureReal_def]
  simp

theorem depth_integral_mul (hd : 0 < d) (hind : iIndepFun weight μ)
    (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (k : ℕ) (l : List (Fin d)) (hl : l.length = k)
    {h : (LongI d k → ℝ) → ℝ} (hh : Measurable h) :
    ∫ ω, h (fun p => weight (appendL (List.ofFn p.1) p.2) ω) * ∑ e ∈ pathF l, weight e ω ∂μ =
      (∫ ω, h (fun p => weight (appendL (List.ofFn p.1) p.2) ω) ∂μ) * ((d : ℝ) * (k : ℝ)) := by
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  let a : (ShortE d k → ℝ) → ℝ := fun f =>
    ∑ e ∈ (pathF l).attach, f ⟨e.val, (pathF_length l e.val e.property).trans hl.le⟩
  have ha : Measurable a := Finset.measurable_sum _ fun e _ => measurable_pi_apply _
  have hA : ∀ ω, a (fun e => weight e.val ω) = ∑ e ∈ pathF l, weight e ω := fun ω =>
    Finset.sum_attach (pathF l) (fun e => weight e ω)
  have hW : Measurable (fun ω (p : LongI d k) => weight (appendL (List.ofFn p.1) p.2) ω) :=
    measurable_pi_lambda _ fun p => hm _
  have hL : Measurable (fun ω (e : ShortE d k) => weight e.val ω) :=
    measurable_pi_lambda _ fun e => hm _
  have hI := (depth_indep hind hm k).symm.comp hh ha
  have hmul := hI.integral_mul_eq_mul_integral (hh.comp hW).aestronglyMeasurable
    (ha.comp hL).aestronglyMeasurable
  have hmean : ∫ ω, ∑ e ∈ pathF l, weight e ω ∂μ = (d : ℝ) * (k : ℝ) := by
    rw [integral_finsetSum _ (fun e _ => weight_integrable hmap hd e)]
    simp only [weight_mean hmap hd, Finset.sum_const, pathF_card, hl, nsmul_eq_mul]
    ring
  have e1 : (fun ω => h (fun p => weight (appendL (List.ofFn p.1) p.2) ω) *
      ∑ e ∈ pathF l, weight e ω) =
      (h ∘ fun ω (p : LongI d k) => weight (appendL (List.ofFn p.1) p.2) ω) *
        (a ∘ fun ω (e : ShortE d k) => weight e.val ω) := by
    funext ω
    exact congrArg (fun z => h (fun p => weight (appendL (List.ofFn p.1) p.2) ω) * z) (hA ω).symm
  have e2 : (a ∘ fun ω (e : ShortE d k) => weight e.val ω) =
      fun ω => ∑ e ∈ pathF l, weight e ω := funext hA
  rw [e1, hmul, e2, hmean]
  rfl

end Depth
section Main

variable {d : ℕ} (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {weight : Edge d → Ω → ℝ}
  (hind : iIndepFun weight μ)
  (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))

omit [IsProbabilityMeasure μ] in
include hmap in
theorem minAverage_measurable (n : ℕ) : Measurable (minAverage weight n) :=
  measurable_minAverage_of (fun e => (hmap e).1) n

omit [IsProbabilityMeasure μ] in
include hmap in
theorem minAverage_nonneg_ae (n : ℕ) : 0 ≤ᵐ[μ] minAverage weight n := by
  filter_upwards [weight_nonneg_ae hmap] with ω hω
  exact mA_nonneg n hω

include hd hmap in
theorem minAverage_integrable (n : ℕ) : Integrable (minAverage weight n) μ := by
  have hd0 : 0 < d := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : minAverage weight 0 = fun _ => 0 := by
      funext ω
      exact mA_zero _
    rw [h0]
    exact integrable_const 0
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hg : Integrable (fun ω => (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω) / (n : ℝ)) μ :=
      (integrable_finsetSum _ fun k _ => weight_integrable hmap hd0 _).div_const _
    refine hg.mono' (minAverage_measurable hmap n).aestronglyMeasurable ?_
    filter_upwards [minAverage_nonneg_ae hmap n] with ω hω
    rw [Real.norm_of_nonneg hω, le_div_iff₀ hn', mul_comm]
    exact mul_mA_le_ray hd0 n _

omit [IsProbabilityMeasure μ] in
include hd hmap in
theorem second_moment_le (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun ω => (minAverage weight n ω) ^ 2) μ ∧
      (∫ ω, (minAverage weight n ω) ^ 2 ∂μ) ≤ 2 * (d : ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : Integrable
      (fun ω => (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω ^ 2) / (n : ℝ)) μ :=
    (integrable_finsetSum _ fun k _ => (weight_sq hmap hd0 _).1).div_const _
  have hbound : ∀ᵐ ω ∂μ, minAverage weight n ω ^ 2 ≤
      (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω ^ 2) / (n : ℝ) := by
    filter_upwards [minAverage_nonneg_ae hmap n] with ω hω
    have h1 : (n : ℝ) * minAverage weight n ω ≤ ∑ k ∈ Finset.range n, weight (rayE hd0 k) ω :=
      mul_mA_le_ray hd0 n (fun e => weight e ω)
    have h2 : (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω) ^ 2 ≤
        (n : ℝ) * ∑ k ∈ Finset.range n, weight (rayE hd0 k) ω ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
        (f := fun k => weight (rayE hd0 k) ω)
      simpa using this
    have h3 : ((n : ℝ) * minAverage weight n ω) ^ 2 ≤
        (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hn'.le hω) h1 2
    rw [le_div_iff₀ hn']
    refine le_of_mul_le_mul_left ?_ hn'
    nlinarith
  refine ⟨hg.mono' ((minAverage_measurable hmap n).pow_const 2).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [hbound] with ω h
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  · calc ∫ ω, (minAverage weight n ω) ^ 2 ∂μ
        ≤ ∫ ω, (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω ^ 2) / (n : ℝ) ∂μ :=
          integral_mono_ae (hg.mono' ((minAverage_measurable hmap n).pow_const 2).aestronglyMeasurable
            (by filter_upwards [hbound] with ω h; rwa [Real.norm_of_nonneg (sq_nonneg _)]))
            hg hbound
      _ = 2 * (d : ℝ) ^ 2 := by
          rw [integral_div, integral_finsetSum _ (fun k _ => (weight_sq hmap hd0 _).1)]
          simp only [(weight_sq hmap hd0 _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
      _ ≤ 2 * (d : ℝ) ^ 2 := le_rfl


include hd hmap in
theorem integral_minAverage_le (n : ℕ) (hn : 1 ≤ n) :
    (∫ ω, minAverage weight n ω ∂μ) ≤ (d : ℝ) := by
  have hd0 : 0 < d := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : Integrable (fun ω => (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω) / (n : ℝ)) μ :=
    (integrable_finsetSum _ fun k _ => weight_integrable hmap hd0 _).div_const _
  calc ∫ ω, minAverage weight n ω ∂μ
      ≤ ∫ ω, (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω) / (n : ℝ) ∂μ :=
        integral_mono_ae (minAverage_integrable hd hmap n) hg (Eventually.of_forall fun ω => by
          change minAverage weight n ω ≤ (∑ k ∈ Finset.range n, weight (rayE hd0 k) ω) / (n : ℝ)
          rw [le_div_iff₀ hn', mul_comm]
          exact mul_mA_le_ray hd0 n _)
    _ = (d : ℝ) := by
        rw [integral_div, integral_finsetSum _ (fun k _ => weight_integrable hmap hd0 _)]
        simp only [weight_mean hmap hd0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

include hd hind hmap in
theorem lower_tail_pos (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) :
    0 < μ.real (minAverage weight n ⁻¹' Iic x) := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : (⋂ j ∈ Finset.range n, weight (rayE hd0 j) ⁻¹' Iic x) ⊆
      minAverage weight n ⁻¹' Iic x := by
    intro ω hω
    simp only [mem_iInter, mem_preimage, mem_Iic, Finset.mem_range] at hω ⊢
    have h1 := mul_mA_le_ray hd0 n (fun e => weight e ω)
    have h2 : ∑ k ∈ Finset.range n, weight (rayE hd0 k) ω ≤ ∑ _k ∈ Finset.range n, x :=
      Finset.sum_le_sum fun k hk => hω k (Finset.mem_range.1 hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    rw [minAverage_eq_mA]
    exact le_of_mul_le_mul_left (h1.trans h2) hn'
  have hpr : μ (⋂ j ∈ Finset.range n, weight (rayE hd0 j) ⁻¹' Iic x) =
      ∏ j ∈ Finset.range n, μ (weight (rayE hd0 j) ⁻¹' Iic x) :=
    (hind.precomp (rayE_injective hd0)).measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun _ => Iic x) (fun _ _ => measurableSet_Iic)
  have hpos : 0 < μ.real (⋂ j ∈ Finset.range n, weight (rayE hd0 j) ⁻¹' Iic x) := by
    rw [measureReal_def, hpr, ENNReal.toReal_prod]
    refine Finset.prod_pos fun j _ => ?_
    rw [← measureReal_def, weight_cdf hmap hd0 _ hx.le]
    have : Real.exp (-x / (d : ℝ)) < Real.exp 0 :=
      Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith) hd')
    rw [Real.exp_zero] at this
    linarith
  exact hpos.trans_le (measureReal_mono hsub)

include hd hind hmap in
theorem lower_tail_supermult (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (x y u : ℝ)
    (_hx : 0 < x) (_hy : 0 < y) (hu : 0 < u) :
    (1 - Real.exp (-u / (d : ℝ))) ^ 2 * μ.real (minAverage weight m ⁻¹' Iic x) *
        μ.real (minAverage weight k ⁻¹' Iic y) ≤
      μ.real (minAverage weight (m + k + 2) ⁻¹'
        Iic (((m : ℝ) * x + (k : ℝ) * y + 2 * u) / ((m + k + 2 : ℕ) : ℝ))) := by
  have hd0 : 0 < d := by omega
  have hmk : (0 : ℝ) < ((m + k + 2 : ℕ) : ℝ) := by positivity
  have hwm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let c : Bool → Fin d := fun b => cond b i1 i0
  let N : Bool → ℕ := fun b => cond b k m
  let thr : Bool ⊕ Bool → ℝ := Sum.elim (fun _ => u) (fun b => cond b y x)
  have hc : Function.Injective c := by
    intro a b h
    cases a <;> cases b <;> simp_all [c]
  let E : Bool ⊕ Bool → Set Ω := fun j =>
    (bpsi N j ∘ fun ω (e : BI d j) => weight (bg c ⟨j, e⟩) ω) ⁻¹' Iic (thr j)
  have hpr : μ (⋂ j ∈ (Finset.univ : Finset (Bool ⊕ Bool)), E j) = ∏ j, μ (E j) :=
    ((iIndepFun_blocks hind hwm (bg c) (bg_injective hc)).comp (bpsi N)
      (measurable_bpsi N)).measure_inter_preimage_eq_mul Finset.univ
      (sets := fun j => Iic (thr j)) (fun _ _ => measurableSet_Iic)
  rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_bool] at hpr
  have hpr' : μ (⋂ j ∈ (Finset.univ : Finset (Bool ⊕ Bool)), E j) =
      μ (weight (rootE i1) ⁻¹' Iic u) * μ (weight (rootE i0) ⁻¹' Iic u) *
        (μ (minAverage (fun e => weight (consE i1 e)) k ⁻¹' Iic y) *
          μ (minAverage (fun e => weight (consE i0 e)) m ⁻¹' Iic x)) := hpr
  have hreal : μ.real (⋂ j ∈ (Finset.univ : Finset (Bool ⊕ Bool)), E j) =
      (1 - Real.exp (-u / (d : ℝ))) ^ 2 * μ.real (minAverage weight m ⁻¹' Iic x) *
        μ.real (minAverage weight k ⁻¹' Iic y) := by
    rw [measureReal_def, hpr', (identDistrib_shift hind hmap i1 k).measure_mem_eq measurableSet_Iic,
      (identDistrib_shift hind hmap i0 m).measure_mem_eq measurableSet_Iic,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, ← measureReal_def, ← measureReal_def,
      weight_cdf hmap hd0 _ hu.le, weight_cdf hmap hd0 _ hu.le]
    ring
  rw [← hreal]
  refine measureReal_mono ?_
  intro ω hω
  have h1 : weight (rootE i0) ω ≤ u := mem_iInter₂.1 hω (Sum.inl false) (Finset.mem_univ _)
  have h2 : weight (rootE i1) ω ≤ u := mem_iInter₂.1 hω (Sum.inl true) (Finset.mem_univ _)
  have h3 : mA m (fun e => weight (consE i0 e) ω) ≤ x :=
    mem_iInter₂.1 hω (Sum.inr false) (Finset.mem_univ _)
  have h4 : mA k (fun e => weight (consE i1 e) ω) ≤ y :=
    mem_iInter₂.1 hω (Sum.inr true) (Finset.mem_univ _)
  have h5 := mA_two_step hd0 m k hi (fun e => weight e ω)
  have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) m)
  have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) k)
  rw [mem_preimage, mem_Iic, minAverage_eq_mA, le_div_iff₀ hmk, mul_comm]
  linarith

include hd hind hmap in
theorem lower_tail_chernoff_upper (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) :
    μ.real (minAverage weight n ⁻¹' Iic x) ≤ 2 * (4 * Real.exp 1 * x) ^ n := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : minAverage weight n ⁻¹' Iic x ⊆
      ⋃ T ∈ fam d n, {ω | ∑ e ∈ T, weight e ω ≤ (T.card : ℝ) * x} := by
    intro ω hω
    rw [mem_preimage, mem_Iic, minAverage_eq_mA] at hω
    obtain ⟨T, hc, hR, hT⟩ := exists_mul_mA_eq (fam_nonempty hd0 n) (fun e => weight e ω)
    have hT' : (n : ℝ) * mA n (fun e => weight e ω) = ∑ e ∈ T, weight e ω := hT
    refine mem_iUnion₂.2 ⟨T, mem_fam.2 ⟨hc, hR⟩, ?_⟩
    rw [mem_ofPred_eq, hc, ← hT']
    exact mul_le_mul_of_nonneg_left hω hn'.le
  calc μ.real (minAverage weight n ⁻¹' Iic x)
      ≤ μ.real (⋃ T ∈ fam d n, {ω | ∑ e ∈ T, weight e ω ≤ (T.card : ℝ) * x}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ T ∈ fam d n, μ.real {ω | ∑ e ∈ T, weight e ω ≤ (T.card : ℝ) * x} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ fam d n, (Real.exp 1 * x / (d : ℝ)) ^ n :=
        Finset.sum_le_sum fun T hT =>
          (chernoff_tree hind hmap hd0 T hx).trans_eq (by rw [(mem_fam.1 hT).1])
    _ = ((fam d n).card : ℝ) * (Real.exp 1 * x / (d : ℝ)) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (4 * (d : ℝ)) ^ n * (Real.exp 1 * x / (d : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_right (card_fam_le hd0 n) (by positivity)
    _ = 2 * (4 * Real.exp 1 * x) ^ n := by
        rw [mul_assoc, ← mul_pow]
        congr 2
        field_simp

include hd hind hmap in
theorem mean_le_depth_search (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x)
    (t : ℝ) (ht : 0 < t) :
    (∫ ω, minAverage weight (k + n) ω ∂μ) ≤
      ((d : ℝ) * (k : ℝ) + (n : ℝ) * x) / ((k + n : ℕ) : ℝ) +
        (1 - μ.real (minAverage weight n ⁻¹' Iic x)) ^ (d ^ k) / (2 * t) + t * (d : ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  have hK : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by
    have h0 : 0 < k + n := by omega
    exact_mod_cast h0
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let v0 : Fin k → Fin d := fun _ => ⟨0, hd0⟩
  let W : Ω → (LongI d k → ℝ) := fun ω p => weight (appendL (List.ofFn p.1) p.2) ω
  have hW : Measurable W := measurable_pi_lambda _ fun p => hm _
  let yc : (Fin k → Fin d) → (LongI d k → ℝ) → ℝ := fun v w => mA n (fun e => w (v, e))
  have hyc : ∀ v, Measurable (yc v) := fun v =>
    (measurable_mA n).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)
  obtain ⟨τ, hτm, hτ1, hτ2⟩ := exists_selector yc hyc x v0
  let ind : (Fin k → Fin d) → (LongI d k → ℝ) → ℝ := fun v w => if τ w = v then 1 else 0
  have hindm : ∀ v, Measurable (ind v) := fun v =>
    Measurable.ite (hτm v) measurable_const measurable_const
  have hind1 : ∀ v w, ‖ind v w‖ ≤ 1 := fun v w => by
    simp only [ind]
    split_ifs <;> simp
  let A : (Fin k → Fin d) → Ω → ℝ := fun v ω => ∑ e ∈ pathF (List.ofFn v), weight e ω
  have hAm : ∀ v, Measurable (A v) := fun v => Finset.measurable_sum _ fun e _ => hm e
  have hAi : ∀ v, Integrable (A v) μ := fun v =>
    integrable_finsetSum _ fun e _ => weight_integrable hmap hd0 e
  let miss : Set Ω := {ω | ∀ v : Fin k → Fin d,
    x < minAverage (fun e => weight (appendL (List.ofFn v) e)) n ω}
  have hmissm : MeasurableSet miss := by
    have hset : miss = ⋂ v : Fin k → Fin d,
        {ω | x < minAverage (fun e => weight (appendL (List.ofFn v) e)) n ω} := by
      ext ω
      simp [miss]
    rw [hset]
    exact MeasurableSet.iInter fun v =>
      measurableSet_lt measurable_const (measurable_minAverage_of (fun e => hm _) n)
  have hI0 : ∀ v, Integrable (fun ω => ind v (W ω)) μ := fun v =>
    (integrable_const (1 : ℝ)).mono' ((hindm v).comp hW).aestronglyMeasurable
      (Eventually.of_forall fun ω => hind1 v (W ω))
  have hI1 : ∀ v, Integrable (fun ω => ind v (W ω) * A v ω) μ := fun v =>
    (hAi v).norm.mono' (((hindm v).comp hW).mul (hAm v)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hind1 v (W ω)))
  have hI2 : Integrable (miss.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hmissm
  have hsm := second_moment_le hd (weight := fun e => weight (appendL (List.ofFn v0) e))
    (fun e => hmap _) n hn
  have hI3 : Integrable (fun ω => (yc v0 (W ω)) ^ 2) μ := hsm.1
  have hE3 : ∫ ω, (yc v0 (W ω)) ^ 2 ∂μ ≤ 2 * (d : ℝ) ^ 2 := hsm.2
  have hE2 : ∫ ω, miss.indicator (1 : Ω → ℝ) ω ∂μ =
      (1 - μ.real (minAverage weight n ⁻¹' Iic x)) ^ (d ^ k) := by
    rw [integral_indicator_one hmissm]
    exact depth_miss hind hmap k n x
  have hE1 : ∫ ω, ∑ v, ind v (W ω) * A v ω ∂μ = (d : ℝ) * (k : ℝ) := by
    rw [integral_finsetSum _ (fun v _ => hI1 v)]
    have h1 : ∀ v : Fin k → Fin d, ∫ ω, ind v (W ω) * A v ω ∂μ =
        (∫ ω, ind v (W ω) ∂μ) * ((d : ℝ) * (k : ℝ)) := fun v =>
      depth_integral_mul hd0 hind hmap k (List.ofFn v) List.length_ofFn (hindm v)
    rw [Finset.sum_congr rfl (fun v _ => h1 v), ← Finset.sum_mul,
      ← integral_finsetSum _ (fun v _ => hI0 v)]
    have h2 : ∀ ω, ∑ v, ind v (W ω) = 1 := fun ω => by simp [ind]
    simp [h2]
  have hpt : ∀ᵐ ω ∂μ, minAverage weight (k + n) ω ≤
      1 / ((k + n : ℕ) : ℝ) * (∑ v, ind v (W ω) * A v ω) + (n : ℝ) * x / ((k + n : ℕ) : ℝ) +
        1 / (2 * t) * miss.indicator (1 : Ω → ℝ) ω + t / 2 * (yc v0 (W ω)) ^ 2 := by
    filter_upwards [weight_nonneg_ae hmap] with ω hω
    have hsum : ∑ v, ind v (W ω) * A v ω = A (τ (W ω)) ω := by simp [ind]
    have hdep := mA_depth hd0 n (List.ofFn (τ (W ω))) (fun e => weight e ω)
    rw [List.length_ofFn] at hdep
    have hdep' : ((k + n : ℕ) : ℝ) * minAverage weight (k + n) ω ≤
        A (τ (W ω)) ω + (n : ℝ) * yc (τ (W ω)) (W ω) := hdep
    have hY : ∀ v, yc v (W ω) = minAverage (fun e => weight (appendL (List.ofFn v) e)) n ω :=
      fun v => rfl
    have hY0 : 0 ≤ yc v0 (W ω) := mA_nonneg n fun e => hω _
    rw [hsum]
    by_cases hex : ∃ v, yc v (W ω) ≤ x
    · have h1 := hτ1 _ hex
      have hnm : ω ∉ miss := fun hmiss => by
        have h0 := hmiss (τ (W ω))
        rw [← hY] at h0
        exact absurd h1 (not_le.2 h0)
      rw [Set.indicator_of_notMem hnm]
      have h2 : minAverage weight (k + n) ω ≤
          (A (τ (W ω)) ω + (n : ℝ) * x) / ((k + n : ℕ) : ℝ) := by
        rw [le_div_iff₀ hK, mul_comm]
        have h0 := mul_le_mul_of_nonneg_left h1 hn0
        linarith
      have h3 : 0 ≤ t / 2 * (yc v0 (W ω)) ^ 2 := by positivity
      have h4 : (A (τ (W ω)) ω + (n : ℝ) * x) / ((k + n : ℕ) : ℝ) =
          1 / ((k + n : ℕ) : ℝ) * A (τ (W ω)) ω + (n : ℝ) * x / ((k + n : ℕ) : ℝ) := by ring
      linarith
    · have hτ := hτ2 _ hex
      have hmiss : ω ∈ miss := fun v => by
        rw [← hY]
        by_contra hv
        exact hex ⟨v, not_lt.1 hv⟩
      rw [Set.indicator_of_mem hmiss, hτ]
      rw [hτ] at hdep'
      have h2 : minAverage weight (k + n) ω ≤
          (A v0 ω + (n : ℝ) * yc v0 (W ω)) / ((k + n : ℕ) : ℝ) := by
        rw [le_div_iff₀ hK, mul_comm]
        exact hdep'
      have h3 : (n : ℝ) * (yc v0 (W ω) - x) / ((k + n : ℕ) : ℝ) ≤ yc v0 (W ω) := by
        rw [div_le_iff₀ hK]
        push_cast
        nlinarith [mul_nonneg hk0 hY0, mul_nonneg hn0 hx.le]
      have h4 : yc v0 (W ω) ≤ 1 / (2 * t) + t / 2 * (yc v0 (W ω)) ^ 2 := by
        have h5 : 1 / (2 * t) + t / 2 * (yc v0 (W ω)) ^ 2 - yc v0 (W ω) =
            (1 - t * yc v0 (W ω)) ^ 2 / (2 * t) := by
          field_simp
          ring
        have h6 : 0 ≤ (1 - t * yc v0 (W ω)) ^ 2 / (2 * t) := by positivity
        linarith
      have h5 : (A v0 ω + (n : ℝ) * yc v0 (W ω)) / ((k + n : ℕ) : ℝ) =
          1 / ((k + n : ℕ) : ℝ) * A v0 ω + (n : ℝ) * x / ((k + n : ℕ) : ℝ) +
            (n : ℝ) * (yc v0 (W ω) - x) / ((k + n : ℕ) : ℝ) := by ring
      simp only [Pi.one_apply]
      linarith
  have hJ1 : Integrable (fun ω => 1 / ((k + n : ℕ) : ℝ) * (∑ v, ind v (W ω) * A v ω)) μ :=
    (integrable_finsetSum _ fun v _ => hI1 v).const_mul _
  have hJ0 : Integrable (fun _ : Ω => (n : ℝ) * x / ((k + n : ℕ) : ℝ)) μ := integrable_const _
  have hJ2 : Integrable (fun ω => 1 / (2 * t) * miss.indicator (1 : Ω → ℝ) ω) μ :=
    hI2.const_mul _
  have hJ3 : Integrable (fun ω => t / 2 * (yc v0 (W ω)) ^ 2) μ := hI3.const_mul _
  have hJ01 : Integrable (fun ω => 1 / ((k + n : ℕ) : ℝ) * (∑ v, ind v (W ω) * A v ω) +
      (n : ℝ) * x / ((k + n : ℕ) : ℝ)) μ := hJ1.add hJ0
  have hJ012 : Integrable (fun ω => 1 / ((k + n : ℕ) : ℝ) * (∑ v, ind v (W ω) * A v ω) +
      (n : ℝ) * x / ((k + n : ℕ) : ℝ) + 1 / (2 * t) * miss.indicator (1 : Ω → ℝ) ω) μ :=
    hJ01.add hJ2
  have hJall : Integrable (fun ω => 1 / ((k + n : ℕ) : ℝ) * (∑ v, ind v (W ω) * A v ω) +
      (n : ℝ) * x / ((k + n : ℕ) : ℝ) + 1 / (2 * t) * miss.indicator (1 : Ω → ℝ) ω +
      t / 2 * (yc v0 (W ω)) ^ 2) μ := hJ012.add hJ3
  calc ∫ ω, minAverage weight (k + n) ω ∂μ
      ≤ ∫ ω, (1 / ((k + n : ℕ) : ℝ) * (∑ v, ind v (W ω) * A v ω) +
          (n : ℝ) * x / ((k + n : ℕ) : ℝ) +
          1 / (2 * t) * miss.indicator (1 : Ω → ℝ) ω + t / 2 * (yc v0 (W ω)) ^ 2) ∂μ :=
        integral_mono_ae (minAverage_integrable hd hmap (k + n)) hJall hpt
    _ = 1 / ((k + n : ℕ) : ℝ) * ((d : ℝ) * (k : ℝ)) + (n : ℝ) * x / ((k + n : ℕ) : ℝ) +
          1 / (2 * t) * (1 - μ.real (minAverage weight n ⁻¹' Iic x)) ^ (d ^ k) +
          t / 2 * ∫ ω, (yc v0 (W ω)) ^ 2 ∂μ := by
        rw [integral_add hJ012 hJ3, integral_add hJ01 hJ2, integral_add hJ1 hJ0, integral_const_mul, integral_const_mul, integral_const_mul,
          hE1, hE2]
        simp
    _ ≤ ((d : ℝ) * (k : ℝ) + (n : ℝ) * x) / ((k + n : ℕ) : ℝ) +
        (1 - μ.real (minAverage weight n ⁻¹' Iic x)) ^ (d ^ k) / (2 * t) + t * (d : ℝ) ^ 2 := by
        have h1 : t / 2 * ∫ ω, (yc v0 (W ω)) ^ 2 ∂μ ≤ t / 2 * (2 * (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hE3 (by positivity)
        have h2 : 1 / ((k + n : ℕ) : ℝ) * ((d : ℝ) * (k : ℝ)) + (n : ℝ) * x / ((k + n : ℕ) : ℝ) =
            ((d : ℝ) * (k : ℝ) + (n : ℝ) * x) / ((k + n : ℕ) : ℝ) := by ring
        have h3 : 1 / (2 * t) * (1 - μ.real (minAverage weight n ⁻¹' Iic x)) ^ (d ^ k) =
            (1 - μ.real (minAverage weight n ⁻¹' Iic x)) ^ (d ^ k) / (2 * t) := by ring
        linarith

end Main

end TeamClaudeLowerTree

namespace TeamCodexLowerLDP

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

private theorem vanishing (a : ℝ) :
    Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem tail_fekete (f : ℕ → ℝ) (hf : ∀ n ≥ 3, 0 ≤ f n)
    (hadd : ∀ m ≥ 3, ∀ n ≥ 3, f (m + n) ≤ f m + f n) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 l) := by
  let S := (fun n : ℕ => f n / (n : ℝ)) '' Ici 3
  have hS : S.Nonempty := ⟨_, 3, mem_Ici.mpr le_rfl, rfl⟩
  have hb : BddBelow S := ⟨0, by
    rintro _ ⟨n, hn, rfl⟩
    exact div_nonneg (hf n hn) (Nat.cast_nonneg n)⟩
  refine ⟨sInf S, tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact ha.trans_le (csInf_le hb ⟨n, hn, rfl⟩)
  obtain ⟨_, ⟨q, hq, rfl⟩, hqb⟩ := exists_lt_of_csInf_lt hS hb'
  change 3 ≤ q at hq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine .atTop_of_arithmetic (by omega : q ≠ 0) fun r _ => ?_
  let s := 3 * q + r
  have hs : 3 ≤ s := by dsimp [s]; omega
  have iter (k : ℕ) : f (k * q + s) ≤ (k : ℝ) * f q + f s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_succ, Nat.add_right_comm, Nat.add_comm _ q]
      calc
        _ ≤ f q + f (k * q + s) := hadd q hq _ (by omega)
        _ ≤ _ := by linarith
  have lim : Tendsto (fun k : ℕ => ((k : ℝ) * f q + f s) / (k * q + s))
      atTop (𝓝 (f q / q)) := by
    have H := ((tendsto_const_nhds (x := f q)).add (vanishing (f s))).div
      (tendsto_const_nhds.add (vanishing (s : ℝ))) (by simpa using hq'.ne' :
        (q : ℝ) + 0 ≠ 0)
    simp only [add_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    change (f q + f s / k) / (q + s / k) = _
    field_simp
  obtain ⟨K, hK⟩ := eventually_atTop.1 (lim.eventually_lt_const hqb)
  refine eventually_atTop.2 ⟨K + 3, fun j hj => ?_⟩
  let k := j - 3
  have hj' : j = k + 3 := by dsimp [k]; omega
  have he : q * j + r = k * q + s := by rw [hj']; dsimp [s]; ring
  rw [he]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (iter k) (by positivity)) ?_
  simpa only [Nat.cast_add, Nat.cast_mul] using hK k (by dsimp [k]; omega)

private theorem rate_exists (g : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hg : ∀ n ≥ 1, 0 ≤ g n)
    (hadd : ∀ m k, 1 ≤ m → 1 ≤ k → g (m + k + 2) ≤ g m + g k + D) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => g n / n) atTop (𝓝 l) := by
  let f (r : ℕ) := g (r - 2) + D
  obtain ⟨l, hl⟩ := tail_fekete f (fun n hn => add_nonneg (hg _ (by omega)) hD) (by
    intro m hm k hk
    have H := hadd (m - 2) (k - 2) (by omega) (by omega)
    rw [show m - 2 + (k - 2) + 2 = m + k - 2 by omega] at H
    dsimp [f]
    linarith)
  refine ⟨l, ?_⟩
  have H := (tendsto_add_atTop_iff_nat 2).2 hl
  have R : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (vanishing 2)
  have T := (H.mul R).sub (vanishing D)
  simp only [mul_one, sub_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [f, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat]
  have hn' : 0 < (n : ℝ) := by positivity
  field_simp
  ring

private theorem rate_convex (g : ℕ → ℝ → ℝ) (D L : ℝ → ℝ)
    (hlim : ∀ x > 0, Tendsto (fun n : ℕ => g n x / n) atTop (𝓝 (L x)))
    (hmix : ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → ∀ x y u z : ℝ, 0 < x → 0 < y → 0 < u →
      (m : ℝ) * x + k * y + 2 * u ≤ ((m + k + 2 : ℕ) : ℝ) * z →
      g (m + k + 2) z ≤ g m x + g k y + D u) :
    ConvexOn ℝ (Ioi 0) L := by
  refine convexOn_iff_forall_pos.2 ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  let z := a * x + b * y
  have hz : 0 < z := by dsimp [z]; positivity
  let m (n : ℕ) := ⌊a * (n : ℝ)⌋₊
  let k (n : ℕ) := ⌊b * (n : ℝ)⌋₊
  let s (n : ℕ) := m n + k n + 2
  have mt : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have kt : Tendsto k atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  have st : Tendsto s atTop atTop := tendsto_atTop_mono (fun n => by dsimp [s]; omega) mt
  have mr : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have kr : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop
  have sr : Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 1) := by
    simpa only [s, Nat.cast_add, Nat.cast_ofNat, add_div, hab, add_zero] using
      (mr.add kr).add (vanishing 2)
  have H (v : ℕ → ℕ) (u w : ℝ) (hu : 0 < u) (vt : Tendsto v atTop atTop)
      (vr : Tendsto (fun n : ℕ => (v n : ℝ) / n) atTop (𝓝 w)) :
      Tendsto (fun n : ℕ => g (v n) u / n) atTop (𝓝 (w * L u)) := by
    apply (vr.mul ((hlim u hu).comp vt)).congr'
    filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
    have hv : (v n : ℝ) ≠ 0 := by positivity
    change (v n : ℝ) / n * (g (v n) u / v n) = _
    field_simp
  have lhs := H s z 1 hz st sr
  have rhs := ((H m x a hx mt mr).add (H k y b hy kt kr)).add (vanishing (D (z / 2)))
  rw [one_mul] at lhs
  rw [add_zero] at rhs
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [mt.eventually (eventually_ge_atTop 1), kt.eventually (eventually_ge_atTop 1)]
    with n hm hk
  have hm' : (m n : ℝ) ≤ a * n := Nat.floor_le (by positivity)
  have hk' : (k n : ℝ) ≤ b * n := Nat.floor_le (by positivity)
  have hs : n < m n + k n + 2 := by
    have A := Nat.lt_floor_add_one (a * (n : ℝ))
    have B := Nat.lt_floor_add_one (b * (n : ℝ))
    change a * n < (m n : ℝ) + 1 at A
    change b * n < (k n : ℝ) + 1 at B
    exact_mod_cast (show (n : ℝ) < (m n : ℝ) + k n + 2 by nlinarith [congrArg (· * (n : ℝ)) hab])
  have hs' : (n : ℝ) + 1 ≤ ((m n + k n + 2 : ℕ) : ℝ) := by exact_mod_cast hs
  have mix := hmix _ _ hm hk x y (z / 2) z hx hy (by positivity) (by
    calc
      _ ≤ a * n * x + b * n * y + 2 * (z / 2) := by gcongr
      _ = ((n : ℝ) + 1) * z := by dsimp [z]; ring
      _ ≤ _ := by gcongr)
  simpa only [add_div] using div_le_div_of_nonneg_right mix (Nat.cast_nonneg (α := ℝ) n)

private theorem depth_barrier {d : ℕ} (hd : 2 ≤ d) (p E : ℕ → ℝ) (x c : ℝ)
    (hx : 0 < x) (hxc : x < c) (hp : ∀ n, p n ≤ 1)
    (hlow : ∀ v < c, ∀ᶠ n in atTop, v < E n)
    (hdepth : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ t > 0,
      E (k + n) ≤ ((d : ℝ) * k + n * x) / ((k + n : ℕ) : ℝ) +
        (1 - p n) ^ (d ^ k) / (2 * t) + t * (d : ℝ) ^ 2)
    (hsub : ∀ b > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ p n) :
    False := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hdpos : 0 < (d : ℝ) := by linarith
  let e := (c - x) / 4
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((d : ℝ) / e)
  have hm : 0 < (M : ℝ) := (div_pos hdpos he).trans hM
  have hMn : 0 < M := by exact_mod_cast hm
  let t := e / (d : ℝ) ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t * (d : ℝ) ^ 2 = e := by dsimp [t]; field_simp
  have hfrac : ((d : ℝ) + M * x) / (1 + M) < x + e := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [(div_lt_iff₀ he).1 hM]
  let b := Real.log (d : ℝ) / (2 * M)
  have hlog := Real.log_pos hd'
  have hb : 0 < b := by dsimp [b]; positivity
  have heq : (M : ℝ) * b = Real.log d / 2 := by dsimp [b]; field_simp
  have mt : Tendsto (fun n : ℕ => M * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hMn) tendsto_id
  have st : Tendsto (fun n : ℕ => n + M * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have grow : Tendsto (fun n : ℕ => (d : ℝ) ^ n * p (M * n)) atTop atTop := by
    have H : Tendsto (fun n : ℕ => Real.exp ((Real.log d / 2) * n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    apply tendsto_atTop_mono' atTop _ H
    filter_upwards [mt.eventually (hsub b hb)] with n hn
    calc
      _ = Real.exp ((n : ℝ) * Real.log d) * Real.exp (-((M * n : ℕ) : ℝ) * b) := by
        rw [← Real.exp_add, Nat.cast_mul]
        congr 1
        nlinarith [congrArg (· * (n : ℝ)) heq]
      _ ≤ _ := by rw [Real.exp_nat_mul, Real.exp_log hdpos]; gcongr
  have small := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).eventually_lt_const
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) he)
  have low := st.eventually (hlow (x + 3 * e) (by dsimp [e]; linarith))
  obtain ⟨n, hn, hs, hl⟩ := ((eventually_ge_atTop 1).and (small.and low)).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpower : (1 - p (M * n)) ^ (d ^ n) ≤ Real.exp (-((d : ℝ) ^ n * p (M * n))) := by
    calc
      _ ≤ (Real.exp (-p (M * n))) ^ (d ^ n) := by
        apply pow_le_pow_left₀ (sub_nonneg.2 (hp _))
        linarith [Real.add_one_le_exp (-p (M * n))]
      _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_pow, mul_neg]
  have hrem : (1 - p (M * n)) ^ (d ^ n) / (2 * t) < e := by
    apply (div_lt_iff₀ (by positivity)).2
    exact (hpower.trans_lt hs).trans_eq (mul_comm _ _)
  have bound := hdepth n (M * n) hn (Nat.mul_pos hMn hn) t ht
  have hrat : ((d : ℝ) * n + ((M * n : ℕ) : ℝ) * x) / ((n + M * n : ℕ) : ℝ) =
      ((d : ℝ) + M * x) / (1 + M) := by
    push_cast
    field_simp
  rw [hrat, ht'] at bound
  change x + 3 * e < E (n + M * n) at hl
  linarith

theorem lower_ldp_profile
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hmeas : ∀ n, Measurable (X n))
    (hnonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (hint : ∀ n, Integrable (X n) μ)
    (hmean_le : ∀ n, 1 ≤ n → (∫ ω, X n ω ∂μ) ≤ (d : ℝ))
    (hpos : ∀ n, 1 ≤ n → ∀ x > 0, 0 < μ.real (X n ⁻¹' Iic x))
    (hchernoff : ∀ n, 1 ≤ n → ∀ x > 0, μ.real (X n ⁻¹' Iic x) ≤ 2 * (4 * Real.exp 1 * x) ^ n)
    (hsuper : ∀ m k, 1 ≤ m → 1 ≤ k → ∀ x y u, 0 < x → 0 < y → 0 < u →
      (1 - Real.exp (-u / (d : ℝ))) ^ 2 *
        μ.real (X m ⁻¹' Iic x) * μ.real (X k ⁻¹' Iic y) ≤
      μ.real (X (m + k + 2) ⁻¹' Iic (((m : ℝ) * x + (k : ℝ) * y + 2 * u) / ((m + k + 2 : ℕ) : ℝ))))
    (hdepth : ∀ k n, 1 ≤ k → 1 ≤ n → ∀ x > 0, ∀ t > 0,
      (∫ ω, X (k + n) ω ∂μ) ≤
        ((d : ℝ) * (k : ℝ) + (n : ℝ) * x) / ((k + n : ℕ) : ℝ) +
        (1 - μ.real (X n ⁻¹' Iic x)) ^ (d ^ k) / (2 * t) +
        t * (d : ℝ) ^ 2) :
    let c := liminf (fun n => ∫ ω, X n ω ∂μ) atTop
    0 < c ∧ ∃ L : ℝ → ℝ, StrictAntiOn L (Ioc 0 c) ∧ L c = 0 ∧
      (∀ r > 0, ∃ x ∈ Ioo 0 c, L x = r) ∧
      ∀ x ∈ Ioo 0 c,
        (∀ a < L x, ∀ᶠ n : ℕ in atTop, μ.real (X n ⁻¹' Iic x) ≤ Real.exp (-(n : ℝ) * a)) ∧
        (∀ b > L x, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ μ.real (X n ⁻¹' Iic x)) := by
  classical
  let E (n : ℕ) := ∫ ω, X n ω ∂μ
  let c := liminf E atTop
  let p (n : ℕ) (x : ℝ) := μ.real (X n ⁻¹' Iic x)
  let g (n : ℕ) (x : ℝ) := -Real.log (p n x)
  let K (u : ℝ) := (1 - Real.exp (-u / (d : ℝ))) ^ 2
  let D (u : ℝ) := -Real.log (K u)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ppos : ∀ n ≥ 1, ∀ x > 0, 0 < p n x := hpos
  have pone (n : ℕ) (x : ℝ) : p n x ≤ 1 := measureReal_le_one
  have pmono (n : ℕ) : Monotone (p n) := fun _ _ h =>
    measureReal_mono (preimage_mono (Iic_subset_Iic.mpr h))
  have gpos (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) : 0 ≤ g n x :=
    neg_nonneg.2 (Real.log_nonpos (ppos n hn x hx).le (pone n x))
  have Kbase (u : ℝ) (hu : 0 < u) : 0 < 1 - Real.exp (-u / (d : ℝ)) := by
    apply sub_pos.2
    exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hu) hdpos)
  have Kpos (u : ℝ) (hu : 0 < u) : 0 < K u := pow_pos (Kbase u hu) _
  have Dpos (u : ℝ) (hu : 0 < u) : 0 ≤ D u := by
    apply neg_nonneg.2 (Real.log_nonpos (Kpos u hu).le _)
    dsimp [K]
    exact pow_le_one₀ (Kbase u hu).le (by linarith [Real.exp_pos (-u / (d : ℝ))])
  have mix (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (x y u z : ℝ)
      (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
      (h : (m : ℝ) * x + k * y + 2 * u ≤ ((m + k + 2 : ℕ) : ℝ) * z) :
      g (m + k + 2) z ≤ g m x + g k y + D u := by
    have H := hsuper m k hm hk x y u hx hy hu
    have P : K u * p m x * p k y ≤ p (m + k + 2) z :=
      H.trans (pmono _ ((div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm z] using h)))
    have A := Kpos u hu
    have B := ppos m hm x hx
    have C := ppos k hk y hy
    have T := Real.log_le_log (mul_pos (mul_pos A B) C) P
    rw [Real.log_mul (mul_pos A B).ne' C.ne', Real.log_mul A.ne' B.ne'] at T
    dsimp only [g, D]
    linarith
  let L (x : ℝ) := liminf (fun n : ℕ => g n x / n) atTop
  have lim (x : ℝ) (hx : 0 < x) : Tendsto (fun n : ℕ => g n x / n) atTop (𝓝 (L x)) := by
    obtain ⟨l, hl⟩ := rate_exists (fun n => g n x) (D x) (Dpos x hx)
      (fun n hn => gpos n hn x hx) (fun m k hm hk =>
        mix m k hm hk x x x x hx hx hx (by push_cast; linarith))
    simpa only [L, hl.liminf_eq] using hl
  have Lpos (x : ℝ) (hx : 0 < x) : 0 ≤ L x := by
    apply ge_of_tendsto (lim x hx)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (gpos n hn x hx) (Nat.cast_nonneg n)
  have cv := rate_convex g D L lim mix
  have cont : ContinuousOn L (Ioi 0) := cv.continuousOn isOpen_Ioi
  have tail (x : ℝ) (hx : 0 < x) :
      (∀ a < L x, ∀ᶠ n : ℕ in atTop, p n x ≤ Real.exp (-(n : ℝ) * a)) ∧
      (∀ b > L x, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ p n x) := by
    constructor
    · intro a ha
      filter_upwards [(lim x hx).eventually_const_lt ha, eventually_ge_atTop 1] with n h hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      apply (Real.log_le_iff_le_exp (ppos n hn x hx)).1
      have T := (lt_div_iff₀ hn').1 h
      dsimp [g] at T
      linarith
    · intro b hb
      filter_upwards [(lim x hx).eventually_lt_const hb, eventually_ge_atTop 1] with n h hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      apply (Real.le_log_iff_exp_le (ppos n hn x hx)).1
      have T := (div_lt_iff₀ hn').1 h
      dsimp [g] at T
      linarith
  have elow : atTop.IsBoundedUnder (· ≥ ·) E :=
    ⟨0, show ∀ᶠ n in atTop, 0 ≤ E n from .of_forall fun n => integral_nonneg_of_ae (hnonneg n)⟩
  have ehigh : atTop.IsCoboundedUnder (· ≥ ·) E :=
    isCoboundedUnder_ge_of_eventually_le _ ((eventually_ge_atTop 1).mono hmean_le)
  have mark (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : x * (1 - p n x) ≤ E n := by
    rw [← probReal_compl_eq_one_sub ((hmeas n) measurableSet_Iic)]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hx).trans
      (mul_meas_ge_le_integral_of_nonneg (hnonneg n) (hint n) x)
    intro ω h
    exact le_of_lt (lt_of_not_ge (show ¬ X n ω ≤ x from h))
  let x₀ := 1 / (16 * Real.exp 1)
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hc : 0 < c := by
    apply (half_pos hx₀).trans_le
    apply le_liminf_of_le ehigh
    filter_upwards [eventually_ge_atTop 1] with n hn
    have H := hchernoff n hn x₀ hx₀
    change p n x₀ ≤ _ at H
    rw [show 4 * Real.exp 1 * x₀ = 1 / 4 by dsimp [x₀]; field_simp; norm_num] at H
    have B : (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have P : p n x₀ ≤ 1 / 2 := by linarith
    nlinarith [mark n x₀ hx₀.le, mul_nonneg hx₀.le (sub_nonneg.2 P)]
  have zero_above (x : ℝ) (hcx : c < x) : L x = 0 := by
    have hx := hc.trans hcx
    let m := (c + x) / 2
    have hcm : c < m := by dsimp [m]; linarith
    have hmx : m < x := by dsimp [m]; linarith
    have hfreq := frequently_lt_of_liminf_lt ehigh hcm
    have hδ : 0 < (x - m) / x := div_pos (sub_pos.2 hmx) hx
    refine le_antisymm (le_of_tendsto_of_tendsto_of_frequently (lim x hx)
      (vanishing (-Real.log ((x - m) / x))) ?_) (Lpos x hx)
    apply hfreq.mono
    intro n hn
    have H : (x - m) / x ≤ p n x := by
      apply (div_le_iff₀ hx).2
      nlinarith [mark n x hx.le]
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hδ H)) (Nat.cast_nonneg n)
  have zero_c : L c = 0 := by
    have H : Tendsto L (𝓝[>] c) (𝓝 (L c)) :=
      ((cont.continuousAt (isOpen_Ioi.mem_nhds hc)).tendsto).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      fun x hx => (zero_above x hx).symm))
  have below (x : ℝ) (hx : x ∈ Ioo 0 c) : 0 < L x := by
    by_contra! h
    have hz := le_antisymm h (Lpos x hx.1)
    exact depth_barrier hd (fun n => p n x) E x c hx.1 hx.2 (fun n => pone n x)
      (fun _ hv => eventually_lt_of_lt_liminf hv elow)
      (fun k n hk hn => hdepth k n hk hn x hx.1)
      (by simpa only [hz] using (tail x hx.1).2)
  refine ⟨hc, L, ?_, zero_c, ?_, fun x hx => tail x hx.1⟩
  · intro x hx y hy hxy
    have hxc : x < c := hxy.trans_le hy.2
    have hp := below x ⟨hx.1, hxc⟩
    let b := (y - x) / (c - x)
    have hb : 0 < b := div_pos (sub_pos.2 hxy) (sub_pos.2 hxc)
    have hb' : b ≤ 1 := (div_le_one (sub_pos.2 hxc)).2 (by linarith [hy.2])
    have he : (1 - b) * x + b * c = y := by dsimp [b]; field_simp [sub_ne_zero.mpr hxc.ne']; ring
    have H := cv.2 hx.1 hc (sub_nonneg.2 hb') hb.le (sub_add_cancel 1 b)
    simp only [smul_eq_mul, he, zero_c, mul_zero, add_zero] at H
    nlinarith [mul_pos hb hp]
  · intro r hr
    let a := min (c / 2) (Real.exp (-(r + 1)) / (4 * Real.exp 1))
    have ha : 0 < a := lt_min (half_pos hc) (by positivity)
    have hac : a < c := (min_le_left _ _).trans_lt (half_lt_self hc)
    have ha' : 4 * Real.exp 1 * a ≤ Real.exp (-(r + 1)) := by
      rw [mul_comm _ a, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have bound : -Real.log (4 * Real.exp 1 * a) ≤ L a := by
      have H := (vanishing (-Real.log 2)).sub (tendsto_const_nhds (x := Real.log (4 * Real.exp 1 * a)))
      rw [zero_sub] at H
      apply le_of_tendsto_of_tendsto H (lim a ha)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have T := Real.log_le_log (ppos n hn a ha) (hchernoff n hn a ha)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at T
      change -Real.log 2 / n - Real.log (4 * Real.exp 1 * a) ≤ -Real.log (p n a) / n
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      apply (le_div_iff₀ hn').2
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
      linarith
    have hrL : r ≤ L a := by
      have H := Real.log_le_log (by positivity : 0 < 4 * Real.exp 1 * a) ha'
      rw [Real.log_exp] at H
      linarith
    obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc' hac.le
      (cont.mono (fun x hx => ha.trans_le hx.1)) (show r ∈ Icc (L c) (L a) from ⟨zero_c ▸ hr.le, hrL⟩)
    refine ⟨x, ⟨ha.trans_le hx.1, lt_of_le_of_ne hx.2 ?_⟩, hxr⟩
    rintro rfl
    linarith

end TeamCodexLowerLDP

theorem OMA.solution : OMA.R_mo_225299_R1.H1 := by
  intro d hd Ω _ μ _ weight hind hmap
  exact TeamCodexLowerLDP.lower_ldp_profile hd (OMA.S_mo_225299.minAverage weight)
    (fun n => TeamClaudeLowerTree.minAverage_measurable hmap n)
    (fun n => TeamClaudeLowerTree.minAverage_nonneg_ae hmap n)
    (fun n => TeamClaudeLowerTree.minAverage_integrable hd hmap n)
    (fun n hn => TeamClaudeLowerTree.integral_minAverage_le hd hmap n hn)
    (fun n hn x hx => TeamClaudeLowerTree.lower_tail_pos hd hind hmap n hn x hx)
    (fun n hn x hx => TeamClaudeLowerTree.lower_tail_chernoff_upper hd hind hmap n hn x hx)
    (fun m k hm hk x y u hx hy hu => TeamClaudeLowerTree.lower_tail_supermult hd hind hmap m k hm hk x y u hx hy hu)
    (fun k n hk hn x hx t ht => TeamClaudeLowerTree.mean_le_depth_search hd hind hmap k n hk hn x hx t ht)
