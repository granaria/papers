import OMAReductions.R_mo_225299_R1

namespace TeamClaudeTree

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

theorem mA_shift (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 ≤ h)
    (y y' : Edge d → ℝ) (hy : ∀ e, y' e = y e + if e.val.length = 1 then h else 0) :
    (n : ℝ) * mA n y + h ≤ (n : ℝ) * mA n y' := by
  obtain ⟨T, hc, hR, hT⟩ := exists_mul_mA_eq (fam_nonempty hd n) y'
  have hne : T.Nonempty := by
    rw [← Finset.card_pos, hc]
    omega
  obtain ⟨e, he⟩ := hne
  obtain ⟨i, hi⟩ := rooted_exists_root hR he
  have h1 := mul_mA_le y hc hR
  have h2 : h ≤ ∑ e ∈ T, (if e.val.length = 1 then h else 0) := by
    have := Finset.single_le_sum (f := fun e : Edge d => if e.val.length = 1 then h else 0)
      (fun e _ => by positivity) hi
    simpa [rootE] using this
  rw [hT]
  simp only [hy, Finset.sum_add_distrib]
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

theorem identDistrib_shift (hind : iIndepFun weight μ)
    (hmap : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (i : Fin d) (n : ℕ) :
    IdentDistrib (minAverage (fun e => weight (consE i e)) n) (minAverage weight n) μ μ := by
  have hm' : ∀ e, Measurable (weight (consE i e)) := fun e => (hmap _).1
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  refine ⟨(measurable_minAverage_of hm' n).aemeasurable,
    (measurable_minAverage_of hm n).aemeasurable, ?_⟩
  have e1 : minAverage (fun e => weight (consE i e)) n =
      mA n ∘ (fun ω e => weight (consE i e) ω) := rfl
  have e2 : minAverage weight n = mA n ∘ (fun ω e => weight e ω) := rfl
  rw [e1, e2, ← Measure.map_map (measurable_mA n) (measurable_family hm'),
    ← Measure.map_map (measurable_mA n) (measurable_family hm),
    map_family_eq (hind.precomp (consE_injective i)) (fun e => hmap _), map_family_eq hind hmap]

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
noncomputable def bphi {J : Type} (N : J → ℕ) (t : ℝ) : ∀ k : J ⊕ J, (BI d k → ℝ) → ℝ
  | Sum.inl _ => fun x => Real.exp (t * x ())
  | Sum.inr j => fun x => Real.exp (t * ((N j : ℝ) * mA (N j) x))

theorem measurable_bphi {J : Type} (N : J → ℕ) (t : ℝ) (k : J ⊕ J) :
    Measurable (bphi (d := d) N t k) := by
  cases k with
  | inl j =>
    change Measurable (fun x : Unit → ℝ => Real.exp (t * x ()))
    fun_prop
  | inr j =>
    change Measurable (fun x : Edge d → ℝ => Real.exp (t * ((N j : ℝ) * mA (N j) x)))
    exact Real.measurable_exp.comp (((measurable_mA _).const_mul _).const_mul _)

theorem iIndepFun_bY (hind : iIndepFun weight μ) (hm : ∀ e, Measurable (weight e))
    {J : Type} {c : J → Fin d} (hc : Function.Injective c) (N : J → ℕ) (t : ℝ) :
    iIndepFun (fun (k : J ⊕ J) =>
      bphi (d := d) N t k ∘ (fun ω (j : BI d k) => weight (bg c ⟨k, j⟩) ω)) μ :=
  (iIndepFun_blocks hind hm (bg c) (bg_injective hc)).comp (bphi N t) (measurable_bphi N t)

theorem measurable_bY (hm : ∀ e, Measurable (weight e))
    {J : Type} (c : J → Fin d) (N : J → ℕ) (t : ℝ) (k : J ⊕ J) :
    Measurable (bphi (d := d) N t k ∘ (fun ω (j : BI d k) => weight (bg c ⟨k, j⟩) ω)) :=
  (measurable_bphi N t k).comp (measurable_pi_lambda _ fun _ => hm _)

theorem blocks_integral (hind : iIndepFun weight μ) (hm : ∀ e, Measurable (weight e))
    {J : Type} [Fintype J] {c : J → Fin d} (hc : Function.Injective c) (N : J → ℕ) (t : ℝ) :
    ∫ ω, (∏ j, Real.exp (t * weight (rootE (c j)) ω)) *
        (∏ j, Real.exp (t * ((N j : ℝ) *
          minAverage (fun e => weight (consE (c j) e)) (N j) ω))) ∂μ =
      (∏ j, ∫ ω, Real.exp (t * weight (rootE (c j)) ω) ∂μ) *
        ∏ j, ∫ ω, Real.exp (t * ((N j : ℝ) *
          minAverage (fun e => weight (consE (c j) e)) (N j) ω)) ∂μ := by
  have h := (iIndepFun_bY hind hm hc N t).integral_fun_prod_eq_prod_integral
    (fun k => (measurable_bY hm c N t k).aestronglyMeasurable)
  simp only [Fintype.prod_sum_type] at h
  exact h

theorem blocks_integrable (hind : iIndepFun weight μ) (hm : ∀ e, Measurable (weight e))
    {J : Type} [Fintype J] {c : J → Fin d} (hc : Function.Injective c) (N : J → ℕ) (t : ℝ)
    (hA : ∀ j, Integrable (fun ω => Real.exp (t * weight (rootE (c j)) ω)) μ)
    (hB : ∀ j, Integrable (fun ω => Real.exp (t * ((N j : ℝ) *
      minAverage (fun e => weight (consE (c j) e)) (N j) ω))) μ) :
    Integrable (fun ω => (∏ j, Real.exp (t * weight (rootE (c j)) ω)) *
        (∏ j, Real.exp (t * ((N j : ℝ) *
          minAverage (fun e => weight (consE (c j) e)) (N j) ω)))) μ := by
  have h := integrable_prod_of_iIndepFun (iIndepFun_bY hind hm hc N t)
    (measurable_bY hm c N t) (fun k => by
      cases k with
      | inl j => exact hA j
      | inr j => exact hB j) Finset.univ
  simp only [Fintype.prod_sum_type] at h
  exact h

theorem exp_step_le (hd : 0 < d) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (y : Edge d → ℝ) :
    Real.exp (s * (((n + 1 : ℕ) : ℝ) * mA (n + 1) y)) ≤
      (∏ j : Fin d, Real.exp (s / (d : ℝ) * y (rootE j))) *
        ∏ j : Fin d, Real.exp (s / (d : ℝ) * ((n : ℝ) * mA n (fun e => y (consE j e)))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  have hsum : (d : ℝ) * (((n + 1 : ℕ) : ℝ) * mA (n + 1) y) ≤
      ∑ j : Fin d, (y (rootE j) + (n : ℝ) * mA n (fun e => y (consE j e))) := by
    calc (d : ℝ) * (((n + 1 : ℕ) : ℝ) * mA (n + 1) y)
        = ∑ _j : Fin d, (((n + 1 : ℕ) : ℝ) * mA (n + 1) y) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => mA_step hd n j y
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  have he : s * (((n + 1 : ℕ) : ℝ) * mA (n + 1) y) =
      s / (d : ℝ) * ((d : ℝ) * (((n + 1 : ℕ) : ℝ) * mA (n + 1) y)) := by
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg hs0 hd'.le)

theorem exp_int_aux (hd : 0 < d) : ∀ (n : ℕ) (weight : Edge d → Ω → ℝ), iIndepFun weight μ →
    (∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) →
    ∀ s : ℝ, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * minAverage weight n ω))) μ := by
  intro n
  induction n with
  | zero =>
    intro weight _ _ s _ _
    simp
  | succ n ih =>
    intro weight hind hmap s hs0 hs1
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have ht0 : 0 ≤ s / (d : ℝ) := div_nonneg hs0 hd'.le
    have ht1 : s / (d : ℝ) < 1 / (d : ℝ) := div_lt_div_of_pos_right hs1 hd'
    have ht1' : s / (d : ℝ) < 1 := (div_le_self hs0 hd1).trans_lt hs1
    have hA : ∀ j : Fin d, Integrable
        (fun ω => Real.exp (s / (d : ℝ) * weight (rootE (id j)) ω)) μ :=
      fun j => (weight_exp hmap hd _ ht1).1
    have hB : ∀ j : Fin d, Integrable (fun ω => Real.exp (s / (d : ℝ) *
        ((n : ℝ) * minAverage (fun e => weight (consE (id j) e)) n ω))) μ :=
      fun j => ih _ (hind.precomp (consE_injective j)) (fun e => hmap _) _ ht0 ht1'
    have hprod := blocks_integrable hind (fun e => (hmap e).1) (c := id)
      Function.injective_id (fun _ => n) (s / (d : ℝ)) hA hB
    have hmeas : Measurable (fun ω => Real.exp (s * (((n + 1 : ℕ) : ℝ) *
        minAverage weight (n + 1) ω))) :=
      Real.measurable_exp.comp
        (((measurable_minAverage_of (fun e => (hmap e).1) (n + 1)).const_mul _).const_mul _)
    refine hprod.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_step_le hd n hs0 (fun e => weight e ω)

end Blocks

/-! ### Shifting the root edges -/

section Shift

theorem map_add_expMeasure {r : ℝ} (h : ℝ) (hh : 0 ≤ h) :
    Measure.map (fun x => x + h) (expMeasure r) =
      ENNReal.ofReal (Real.exp (r * h)) • (expMeasure r).restrict (Ici h) := by
  ext B hB
  have hB' : MeasurableSet ((fun x : ℝ => x + h) ⁻¹' B) := measurable_add_const h hB
  rw [Measure.map_apply (measurable_add_const h) hB, Measure.smul_apply,
    Measure.restrict_apply hB, expMeasure_eq, withDensity_apply _ hB',
    withDensity_apply _ (hB.inter measurableSet_Ici), ← lintegral_indicator hB',
    ← lintegral_indicator (hB.inter measurableSet_Ici), smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans ?_ (lintegral_add_right_eq_self (μ := volume)
    (fun y => ENNReal.ofReal (Real.exp (r * h)) * (B ∩ Ici h).indicator (exponentialPDF r) y) h)
  refine lintegral_congr fun x => ?_
  by_cases hx : x + h ∈ B
  · have h1 : x ∈ (fun x : ℝ => x + h) ⁻¹' B := hx
    rw [Set.indicator_of_mem h1]
    rcases lt_or_ge x 0 with hx0 | hx0
    · have h2 : x + h ∉ B ∩ Ici h := by
        rintro ⟨-, h3⟩
        rw [mem_Ici] at h3
        linarith
      rw [exponentialPDF_of_neg hx0, Set.indicator_of_notMem h2, mul_zero]
    · have h2 : x + h ∈ B ∩ Ici h := ⟨hx, by rw [mem_Ici]; linarith⟩
      rw [Set.indicator_of_mem h2, exponentialPDF_of_nonneg hx0,
        exponentialPDF_of_nonneg (by linarith), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
  · have h1 : x ∉ (fun x : ℝ => x + h) ⁻¹' B := hx
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun hc => hx hc.1), mul_zero]

theorem pi_smul_restrict {ι : Type} [Fintype ι] (ν : Measure ℝ) [IsFiniteMeasure ν]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (S : Set ℝ) :
    Measure.pi (fun _ : ι => c • ν.restrict S) =
      c ^ Fintype.card ι • (Measure.pi (fun _ : ι => ν)).restrict (Set.pi univ fun _ => S) := by
  have hfin : IsFiniteMeasure (c • ν.restrict S) := Measure.smul_finite _ hc
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    ← Set.pi_inter_distrib, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, Measure.restrict_apply (hs _), smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

variable {d : ℕ}

/-- The non-root edges. -/
abbrev NR (d : ℕ) := {e : Edge d // e.val.length ≠ 1}

/-- Combine weights on the root edges and on the other edges. -/
noncomputable def comb (x : Fin d → ℝ) (z : NR d → ℝ) : Edge d → ℝ :=
  fun e => if h : e.val.length = 1 then x (e.val.head e.property) else z ⟨e, h⟩

theorem measurable_comb :
    Measurable (fun p : (Fin d → ℝ) × (NR d → ℝ) => comb p.1 p.2) := by
  refine measurable_pi_lambda _ fun e => ?_
  unfold comb
  by_cases h : e.val.length = 1
  · simp only [dif_pos h]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [dif_neg h]
    exact (measurable_pi_apply _).comp measurable_snd

theorem comb_family {Ω : Type} (weight : Edge d → Ω → ℝ) (ω : Ω) :
    comb (fun i => weight (rootE i) ω) (fun e : NR d => weight e.val ω) =
      fun e => weight e ω := by
  funext e
  obtain ⟨l, hl⟩ := e
  by_cases h : l.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
    simp [comb, rootE]
  · simp [comb, h]

theorem comb_shift (x : Fin d → ℝ) (z : NR d → ℝ) (h : ℝ) (e : Edge d) :
    comb (fun i => x i + h) z e = comb x z e + if e.val.length = 1 then h else 0 := by
  unfold comb
  split_ifs <;> simp

/-- Index types for the root block and the non-root block. -/
def RI (d : ℕ) : Bool → Type
  | true => Fin d
  | false => NR d

/-- The embedding of the two blocks. -/
def rg : (Σ b, RI d b) → Edge d
  | ⟨true, i⟩ => rootE i
  | ⟨false, e⟩ => (e : NR d).val

theorem rg_injective : Function.Injective (rg (d := d)) := by
  rintro ⟨b1 | b1, x1⟩ ⟨b2 | b2, x2⟩ h
  · have hx : (x1 : NR d) = x2 := Subtype.ext h
    rw [show x1 = x2 from hx]
  · exfalso
    have h' : ((x1 : NR d).val : Edge d) = rootE x2 := h
    exact (x1 : NR d).property (by rw [h']; rfl)
  · exfalso
    have h' : rootE x1 = ((x2 : NR d).val : Edge d) := h
    exact (x2 : NR d).property (by rw [← h']; rfl)
  · have hx : (x1 : Fin d) = x2 := rootE_injective h
    rw [show x1 = x2 from hx]

theorem slice_bound (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) (u h : ℝ) (hh : 0 ≤ h)
    (z : NR d → ℝ) :
    ENNReal.ofReal (Real.exp (-h)) *
        (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ)))
          {x | u ≤ (n : ℝ) * mA n (comb x z)} ≤
      (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ)))
          {x | u + h ≤ (n : ℝ) * mA n (comb x z)} := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hprob : IsProbabilityMeasure (expMeasure (1 / (d : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hσ : Measurable (fun (x : Fin d → ℝ) (i : Fin d) => x i + h) := by
    fun_prop
  have hmeas : Measurable (fun x : Fin d → ℝ => (n : ℝ) * mA n (comb x z)) :=
    ((measurable_mA n).comp
      (measurable_comb.comp (Measurable.prodMk measurable_id measurable_const))).const_mul _
  have hB : MeasurableSet {x : Fin d → ℝ | u + h ≤ (n : ℝ) * mA n (comb x z)} :=
    measurableSet_le measurable_const hmeas
  have hsub : {x : Fin d → ℝ | u ≤ (n : ℝ) * mA n (comb x z)} ⊆
      (fun (x : Fin d → ℝ) (i : Fin d) => x i + h) ⁻¹'
        {x : Fin d → ℝ | u + h ≤ (n : ℝ) * mA n (comb x z)} := by
    intro x hx
    have h1 := mA_shift hd hn hh (comb x z) (comb (fun i => x i + h) z) (comb_shift x z h)
    have hx' : u ≤ (n : ℝ) * mA n (comb x z) := hx
    change u + h ≤ (n : ℝ) * mA n (comb (fun i => x i + h) z)
    linarith
  have hmapσ : (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ))).map
      (fun (x : Fin d → ℝ) (i : Fin d) => x i + h) =
      ENNReal.ofReal (Real.exp h) •
        (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ))).restrict
          (Set.pi univ fun _ => Ici h) := by
    have h1 : (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ))).map
        (fun (x : Fin d → ℝ) (i : Fin d) => x i + h) =
        Measure.pi (fun _ : Fin d => (expMeasure (1 / (d : ℝ))).map (fun x => x + h)) :=
      Measure.pi_map_pi (fun _ => (measurable_add_const h).aemeasurable)
    have h2 : (fun _ : Fin d => (expMeasure (1 / (d : ℝ))).map (fun x => x + h)) =
        fun _ => ENNReal.ofReal (Real.exp (1 / (d : ℝ) * h)) •
          (expMeasure (1 / (d : ℝ))).restrict (Ici h) :=
      funext fun _ => map_add_expMeasure h hh
    rw [h1, h2, pi_smul_restrict _ ENNReal.ofReal_ne_top (Ici h), Fintype.card_fin,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 3
    field_simp
  calc ENNReal.ofReal (Real.exp (-h)) *
        (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ)))
          {x | u ≤ (n : ℝ) * mA n (comb x z)}
      ≤ ENNReal.ofReal (Real.exp (-h)) *
        (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ)))
          ((fun (x : Fin d → ℝ) (i : Fin d) => x i + h) ⁻¹'
            {x : Fin d → ℝ | u + h ≤ (n : ℝ) * mA n (comb x z)}) :=
        mul_le_mul_right (measure_mono hsub) _
    _ = ENNReal.ofReal (Real.exp (-h)) * (ENNReal.ofReal (Real.exp h) *
        (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ)))
          ({x : Fin d → ℝ | u + h ≤ (n : ℝ) * mA n (comb x z)} ∩
            Set.pi univ fun _ => Ici h)) := by
        rw [← Measure.map_apply hσ hB, hmapσ, Measure.smul_apply, Measure.restrict_apply hB,
          smul_eq_mul]
    _ = (Measure.pi fun _ : Fin d => expMeasure (1 / (d : ℝ)))
          ({x : Fin d → ℝ | u + h ≤ (n : ℝ) * mA n (comb x z)} ∩
            Set.pi univ fun _ => Ici h) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
    _ ≤ _ := measure_mono inter_subset_left

end Shift

/-! ### The public theorems -/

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

include hd hind hmap in
theorem exp_mul_minWeight_integrable (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Integrable (fun ω => Real.exp (s * ((n : ℝ) * minAverage weight n ω))) μ :=
  exp_int_aux (by omega) n weight hind hmap s hs0 hs1

include hd hind hmap in
theorem mgf_step_bound (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * minAverage weight (n + 1) ω)) ∂μ) ≤
      (1 - s)⁻¹ ^ d *
        (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * minAverage weight n ω)) ∂μ) ^ d := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have ht0 : 0 ≤ s / (d : ℝ) := div_nonneg hs0.le hd'.le
  have ht1 : s / (d : ℝ) < 1 / (d : ℝ) := div_lt_div_of_pos_right hs1 hd'
  have ht1' : s / (d : ℝ) < 1 := (div_le_self hs0.le hd1).trans_lt hs1
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  have hA : ∀ j : Fin d, Integrable
      (fun ω => Real.exp (s / (d : ℝ) * weight (rootE (id j)) ω)) μ :=
    fun j => (weight_exp hmap hd0 _ ht1).1
  have hB : ∀ j : Fin d, Integrable (fun ω => Real.exp (s / (d : ℝ) *
      ((n : ℝ) * minAverage (fun e => weight (consE (id j) e)) n ω))) μ :=
    fun j => exp_int_aux hd0 n _ (hind.precomp (consE_injective j)) (fun e => hmap _) _ ht0 ht1'
  have hprod := blocks_integrable hind hm (c := id)
    Function.injective_id (fun _ => n) (s / (d : ℝ)) hA hB
  have hAe : ∀ j : Fin d, ∫ ω, Real.exp (s / (d : ℝ) * weight (rootE (id j)) ω) ∂μ =
      (1 - s)⁻¹ := fun j => by
    rw [(weight_exp hmap hd0 _ ht1).2, mul_div_cancel₀ _ hd'.ne']
  have hBe : ∀ j : Fin d, ∫ ω, Real.exp (s / (d : ℝ) *
      ((n : ℝ) * minAverage (fun e => weight (consE (id j) e)) n ω)) ∂μ =
      ∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * minAverage weight n ω)) ∂μ := fun j =>
    ((identDistrib_shift hind hmap j n).comp
      (u := fun x => Real.exp (s / (d : ℝ) * ((n : ℝ) * x))) (by fun_prop)).integral_eq
  calc (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * minAverage weight (n + 1) ω)) ∂μ)
      ≤ ∫ ω, (∏ j : Fin d, Real.exp (s / (d : ℝ) * weight (rootE (id j)) ω)) *
          (∏ j : Fin d, Real.exp (s / (d : ℝ) *
            ((n : ℝ) * minAverage (fun e => weight (consE (id j) e)) n ω))) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le) hprod
          (Eventually.of_forall fun ω => exp_step_le hd0 n hs0.le (fun e => weight e ω))
    _ = (∏ j : Fin d, ∫ ω, Real.exp (s / (d : ℝ) * weight (rootE (id j)) ω) ∂μ) *
          ∏ j : Fin d, ∫ ω, Real.exp (s / (d : ℝ) *
            ((n : ℝ) * minAverage (fun e => weight (consE (id j) e)) n ω)) ∂μ :=
        blocks_integral hind hm (c := id) Function.injective_id (fun _ => n) (s / (d : ℝ))
    _ = (1 - s)⁻¹ ^ d *
          (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * minAverage weight n ω)) ∂μ) ^ d := by
        simp only [hAe, hBe, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

include hd hind hmap in
theorem mgf_subadd (m k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / (d : ℝ)) :
    (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * minAverage weight (m + k + 2) ω)) ∂μ) ≤
      (1 - (d : ℝ) * t)⁻¹ ^ 2 *
        (∫ ω, Real.exp (t * ((m : ℝ) * minAverage weight m ω)) ∂μ) *
        (∫ ω, Real.exp (t * ((k : ℝ) * minAverage weight k ω)) ∂μ) := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have ht1' : t < 1 := lt_of_lt_of_le ht1 (by rw [div_le_iff₀ hd']; linarith)
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let c : Bool → Fin d := fun b => if b then i1 else i0
  let N : Bool → ℕ := fun b => if b then k else m
  have hc : Function.Injective c := by
    intro a b h
    cases a <;> cases b <;> simp_all [c]
  have hA : ∀ j : Bool, Integrable (fun ω => Real.exp (t * weight (rootE (c j)) ω)) μ :=
    fun j => (weight_exp hmap hd0 _ ht1).1
  have hB : ∀ j : Bool, Integrable (fun ω => Real.exp (t *
      ((N j : ℝ) * minAverage (fun e => weight (consE (c j) e)) (N j) ω))) μ :=
    fun j => exp_int_aux hd0 (N j) _ (hind.precomp (consE_injective (c j)))
      (fun e => hmap _) _ ht0 ht1'
  have hprod := blocks_integrable hind hm hc N t hA hB
  have hAe : ∀ j : Bool, ∫ ω, Real.exp (t * weight (rootE (c j)) ω) ∂μ =
      (1 - (d : ℝ) * t)⁻¹ := fun j => (weight_exp hmap hd0 _ ht1).2
  have hBe : ∀ j : Bool, ∫ ω, Real.exp (t *
      ((N j : ℝ) * minAverage (fun e => weight (consE (c j) e)) (N j) ω)) ∂μ =
      ∫ ω, Real.exp (t * ((N j : ℝ) * minAverage weight (N j) ω)) ∂μ := fun j =>
    ((identDistrib_shift hind hmap (c j) (N j)).comp
      (u := fun x => Real.exp (t * ((N j : ℝ) * x))) (by fun_prop)).integral_eq
  have hbound : ∀ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * minAverage weight (m + k + 2) ω)) ≤
      (∏ j : Bool, Real.exp (t * weight (rootE (c j)) ω)) *
        (∏ j : Bool, Real.exp (t * ((N j : ℝ) *
          minAverage (fun e => weight (consE (c j) e)) (N j) ω))) := by
    intro ω
    have h2 := mA_two_step hd0 m k hi (fun e => weight e ω)
    have h3 := mul_le_mul_of_nonneg_left h2 ht0
    rw [Fintype.prod_bool, Fintype.prod_bool, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    simp only [c, N, if_true, Bool.false_eq_true, if_false]
    simp only [minAverage_eq_mA]
    linarith
  calc (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * minAverage weight (m + k + 2) ω)) ∂μ)
      ≤ ∫ ω, (∏ j : Bool, Real.exp (t * weight (rootE (c j)) ω)) *
        (∏ j : Bool, Real.exp (t * ((N j : ℝ) *
          minAverage (fun e => weight (consE (c j) e)) (N j) ω))) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le) hprod
          (Eventually.of_forall hbound)
    _ = (∏ j : Bool, ∫ ω, Real.exp (t * weight (rootE (c j)) ω) ∂μ) *
          ∏ j : Bool, ∫ ω, Real.exp (t * ((N j : ℝ) *
            minAverage (fun e => weight (consE (c j) e)) (N j) ω)) ∂μ :=
        blocks_integral hind hm hc N t
    _ = (1 - (d : ℝ) * t)⁻¹ ^ 2 *
        (∫ ω, Real.exp (t * ((m : ℝ) * minAverage weight m ω)) ∂μ) *
        (∫ ω, Real.exp (t * ((k : ℝ) * minAverage weight k ω)) ∂μ) := by
        simp only [hAe, hBe, Fintype.prod_bool]
        simp only [N, if_true, Bool.false_eq_true, if_false]
        ring

include hd hind hmap in
theorem prob_root_shift (n : ℕ) (hn : 1 ≤ n) (u h : ℝ) (hh : 0 ≤ h) :
    Real.exp (-h) * μ.real {ω | u ≤ (n : ℝ) * minAverage weight n ω} ≤
      μ.real {ω | u + h ≤ (n : ℝ) * minAverage weight n ω} := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hm : ∀ e, Measurable (weight e) := fun e => (hmap e).1
  have hprob : IsProbabilityMeasure (expMeasure (1 / (d : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let R : Ω → (Fin d → ℝ) := fun ω i => weight (rootE i) ω
  let Z : Ω → (NR d → ℝ) := fun ω e => weight e.val ω
  have hR : Measurable R := measurable_pi_lambda _ fun i => hm _
  have hZ : Measurable Z := measurable_pi_lambda _ fun e => hm _
  have hRZ : IndepFun R Z μ :=
    (iIndepFun_blocks hind hm rg rg_injective).indepFun (i := true) (j := false) (by simp)
  have hprobZ : IsProbabilityMeasure (μ.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hmapR : μ.map R = Measure.pi (fun _ : Fin d => expMeasure (1 / (d : ℝ))) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map
      (f := fun (i : Fin d) => weight (rootE i)) (μ := μ) (fun i => (hm _).aemeasurable)).1
      (hind.precomp rootE_injective)
    rw [show μ.map R = Measure.pi (fun i : Fin d => μ.map (weight (rootE i))) from h1]
    congr 1
    funext i
    exact (hmap _).2
  have hjoint : μ.map (fun ω => (R ω, Z ω)) =
      (Measure.pi (fun _ : Fin d => expMeasure (1 / (d : ℝ)))).prod (μ.map Z) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hZ.aemeasurable).1 hRZ, hmapR]
  have hG : Measurable (fun p : (Fin d → ℝ) × (NR d → ℝ) => (n : ℝ) * mA n (comb p.1 p.2)) :=
    ((measurable_mA n).comp measurable_comb).const_mul _
  have hGω : ∀ ω, (n : ℝ) * mA n (comb (R ω) (Z ω)) = (n : ℝ) * minAverage weight n ω := by
    intro ω
    simp only [R, Z]
    rw [comb_family]
    rfl
  have hset : ∀ v : ℝ, MeasurableSet
      {p : (Fin d → ℝ) × (NR d → ℝ) | v ≤ (n : ℝ) * mA n (comb p.1 p.2)} :=
    fun v => measurableSet_le measurable_const hG
  have key : ∀ v : ℝ, μ {ω | v ≤ (n : ℝ) * minAverage weight n ω} =
      ((Measure.pi (fun _ : Fin d => expMeasure (1 / (d : ℝ)))).prod (μ.map Z))
        {p | v ≤ (n : ℝ) * mA n (comb p.1 p.2)} := by
    intro v
    rw [← hjoint, Measure.map_apply (hR.prodMk hZ) (hset v)]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, hGω]
  have hE : ENNReal.ofReal (Real.exp (-h)) * μ {ω | u ≤ (n : ℝ) * minAverage weight n ω} ≤
      μ {ω | u + h ≤ (n : ℝ) * minAverage weight n ω} := by
    rw [key u, key (u + h), Measure.prod_apply_symm (hset u),
      Measure.prod_apply_symm (hset (u + h)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun z => slice_bound hd0 hn u h hh z
  have hfin := ENNReal.toReal_mono (measure_ne_top μ _) hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hfin
  exact hfin

end Main

end TeamClaudeTree

namespace TeamCodexLDP

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

section Core

variable {d : ℕ} (hd : 2 ≤ d)
  {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  (X : ℕ → Ω → ℝ)

private noncomputable def Z (n : ℕ) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (s * ((n : ℝ) * X n ω)) ∂μ

private noncomputable def K (n : ℕ) (s : ℝ) : ℝ :=
  Real.log (Z (μ := μ) X n s)

private lemma one_le_Z
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 ≤ Z (μ := μ) X n s := by
  have h1 : (fun _ : Ω => (1 : ℝ)) ≤ᵐ[μ] fun ω => Real.exp (s * ((n : ℝ) * X n ω)) := by
    filter_upwards [hnonneg n] with ω hω
    have hmul : 0 ≤ s * ((n : ℝ) * X n ω) := mul_nonneg hs0 (mul_nonneg (Nat.cast_nonneg n) hω)
    exact Real.one_le_exp hmul
  have hint1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hle := integral_mono_ae hint1 (hexp_int n hs0 hs1) h1
  simpa [Z] using hle

private lemma Z_pos
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < Z (μ := μ) X n s :=
  lt_of_lt_of_le zero_lt_one (one_le_Z X hnonneg hexp_int n hs0 hs1)

private lemma K_nonneg
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ K (μ := μ) X n s :=
  Real.log_nonneg (one_le_Z X hnonneg hexp_int n hs0 hs1)

omit [IsProbabilityMeasure μ] in
private lemma integral_X_nonneg
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n) (n : ℕ) :
    0 ≤ ∫ ω, X n ω ∂μ :=
  integral_nonneg_of_ae (hnonneg n)

private lemma integral_X_le
    (hint : ∀ n : ℕ, Integrable (X n) μ)
    (hmom2 : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω => (X n ω) ^ 2) μ ∧ (∫ ω, (X n ω) ^ 2 ∂μ) ≤ 2 * (d : ℝ) ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, X n ω ∂μ ≤ 2 * (d : ℝ) ^ 2 + 1 := by
  have hpt : ∀ ω, X n ω ≤ (X n ω) ^ 2 + 1 := fun ω => by nlinarith [sq_nonneg (X n ω - 1)]
  have h1 : Integrable (fun ω => (X n ω) ^ 2 + 1) μ := (hmom2 n hn).1.add (integrable_const 1)
  have hle := integral_mono (hint n) h1 hpt
  rw [integral_add (hmom2 n hn).1 (integrable_const 1)] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  linarith [(hmom2 n hn).2]

private lemma K_subadd_step
    (hd : 2 ≤ d)
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hsub : ∀ (m k : ℕ) {t : ℝ}, 0 ≤ t → t < 1 / (d : ℝ) →
      (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * X (m + k + 2) ω)) ∂μ) ≤
        (1 - (d : ℝ) * t)⁻¹ ^ 2 *
          (∫ ω, Real.exp (t * ((m : ℝ) * X m ω)) ∂μ) *
          (∫ ω, Real.exp (t * ((k : ℝ) * X k ω)) ∂μ))
    (m k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / (d : ℝ)) :
    K (μ := μ) X (m + k + 2) t ≤
      2 * Real.log ((1 - (d : ℝ) * t)⁻¹) + K (μ := μ) X m t + K (μ := μ) X k t := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have ht_lt1 : t < 1 := lt_of_lt_of_le ht1 (div_le_one_of_le₀ hdge1 hdpos.le)
  have hdt : (d : ℝ) * t < 1 := by
    have := (lt_div_iff₀ hdpos).mp ht1
    linarith
  have hinv_pos : 0 < (1 - (d : ℝ) * t)⁻¹ := inv_pos.mpr (by linarith)
  have hZm : 0 < Z (μ := μ) X m t := Z_pos X hnonneg hexp_int m ht0 ht_lt1
  have hZk : 0 < Z (μ := μ) X k t := Z_pos X hnonneg hexp_int k ht0 ht_lt1
  have hZmk : 0 < Z (μ := μ) X (m + k + 2) t := Z_pos X hnonneg hexp_int (m + k + 2) ht0 ht_lt1
  have hle' : Z (μ := μ) X (m + k + 2) t ≤
      (1 - (d : ℝ) * t)⁻¹ ^ 2 * Z (μ := μ) X m t * Z (μ := μ) X k t := hsub m k ht0 ht1
  have hle := Real.log_le_log hZmk hle'
  rw [Real.log_mul (by positivity) hZk.ne', Real.log_mul (by positivity) hZm.ne',
    Real.log_pow] at hle
  simpa [K, add_assoc] using hle

private lemma K_div_eventually_le_of_sub
    (hd : 2 ≤ d)
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hsub : ∀ (m k : ℕ) {t : ℝ}, 0 ≤ t → t < 1 / (d : ℝ) →
      (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * X (m + k + 2) ω)) ∂μ) ≤
        (1 - (d : ℝ) * t)⁻¹ ^ 2 *
          (∫ ω, Real.exp (t * ((m : ℝ) * X m ω)) ∂μ) *
          (∫ ω, Real.exp (t * ((k : ℝ) * X k ω)) ∂μ))
    (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / (d : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      K (μ := μ) X n t / (n : ℝ) ≤
        (K (μ := μ) X m t + 2 * Real.log ((1 - (d : ℝ) * t)⁻¹)) / ((m + 2 : ℕ) : ℝ) + ε := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have ht_lt1 : t < 1 := lt_of_lt_of_le ht1 (div_le_one_of_le₀ hdge1 hdpos.le)
  have hdt : (d : ℝ) * t < 1 := by
    have := (lt_div_iff₀ hdpos).mp ht1
    linarith
  set B : ℝ := K (μ := μ) X m t + 2 * Real.log ((1 - (d : ℝ) * t)⁻¹)
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ K (μ := μ) X m t := K_nonneg X hnonneg hexp_int m ht0 ht_lt1
    have h2 : 1 ≤ (1 - (d : ℝ) * t)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by nlinarith)
    have h3 : 0 ≤ Real.log ((1 - (d : ℝ) * t)⁻¹) := Real.log_nonneg h2
    linarith
  have hind : ∀ q r : ℕ, K (μ := μ) X (q * (m + 2) + r) t ≤ (q : ℝ) * B + K (μ := μ) X r t := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have hidx : (q + 1) * (m + 2) + r = m + (q * (m + 2) + r) + 2 := by ring
      rw [hidx]
      have h1 := K_subadd_step X hd hnonneg hexp_int hsub m (q * (m + 2) + r) ht0 ht1
      have h2 := ih r
      push_cast
      linarith
  set Rmax : ℝ := (Finset.range (m + 2)).sup'
    (Finset.nonempty_range_iff.mpr (by omega)) (fun r => K (μ := μ) X r t)
  have hRmax_nonneg : 0 ≤ Rmax := by
    have h0 : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    exact le_trans (K_nonneg X hnonneg hexp_int 0 ht0 ht_lt1)
      (Finset.le_sup' (f := fun r => K (μ := μ) X r t) h0)
  obtain ⟨N, hN⟩ := exists_nat_gt (Rmax / ε)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm2pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  set q := n / (m + 2)
  set r := n % (m + 2)
  have hdiv : q * (m + 2) + r = n := by
    dsimp [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod n (m + 2)
  have hrlt : r < m + 2 := Nat.mod_lt n (by omega)
  have hKr : K (μ := μ) X r t ≤ Rmax :=
    Finset.le_sup' (f := fun r => K (μ := μ) X r t) (Finset.mem_range.mpr hrlt)
  have hKn : K (μ := μ) X n t ≤ (q : ℝ) * B + Rmax := by
    rw [← hdiv]
    linarith [hind q r]
  have hqle : (q : ℝ) ≤ (n : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hm2pos]
    have hnat : q * (m + 2) ≤ n := by omega
    exact_mod_cast hnat
  have hKn2 : K (μ := μ) X n t ≤ ((n : ℝ) / ((m + 2 : ℕ) : ℝ)) * B + Rmax := by
    have := mul_le_mul_of_nonneg_right hqle hB0
    linarith
  have hRdiv : Rmax / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hnpos]
    have hN' : Rmax / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    have := (div_lt_iff₀ hε).mp hN'
    linarith
  rw [div_le_iff₀ hnpos]
  have h1 : (((n : ℝ) / ((m + 2 : ℕ) : ℝ)) * B) = (B / ((m + 2 : ℕ) : ℝ)) * (n : ℝ) := by ring
  have h2 : Rmax ≤ ε * (n : ℝ) := (div_le_iff₀ hnpos).mp hRdiv
  nlinarith

private lemma K_step_log
    (hd : 2 ≤ d)
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hstep : ∀ (n : ℕ) {s : ℝ}, 0 < s → s < 1 →
      (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * X (n + 1) ω)) ∂μ) ≤
        (1 - s)⁻¹ ^ d * (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * X n ω)) ∂μ) ^ d)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    K (μ := μ) X (n + 1) s ≤
      (d : ℝ) * Real.log ((1 - s)⁻¹) + (d : ℝ) * K (μ := μ) X n (s / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsd0 : 0 ≤ s / (d : ℝ) := div_nonneg hs0.le hdpos.le
  have hsd1 : s / (d : ℝ) < 1 := lt_of_le_of_lt (div_le_self hs0.le hdge1) hs1
  have hinv_pos : 0 < (1 - s)⁻¹ := inv_pos.mpr (by linarith)
  have hZn : 0 < Z (μ := μ) X n (s / (d : ℝ)) := Z_pos X hnonneg hexp_int n hsd0 hsd1
  have hZn1 : 0 < Z (μ := μ) X (n + 1) s := Z_pos X hnonneg hexp_int (n + 1) hs0.le hs1
  have hle := Real.log_le_log hZn1 (hstep n hs0 hs1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hle
  simpa [K, Z] using hle

private lemma K_div_step_one
    (hd : 2 ≤ d)
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hstep : ∀ (n : ℕ) {s : ℝ}, 0 < s → s < 1 →
      (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * X (n + 1) ω)) ∂μ) ≤
        (1 - s)⁻¹ ^ d * (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * X n ω)) ∂μ) ^ d)
    {s U ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hU : 0 ≤ U) (hε : 0 < ε)
    (hev : ∀ᶠ n : ℕ in atTop, K (μ := μ) X n (s / (d : ℝ)) / (n : ℝ) ≤ U) :
    ∀ᶠ n : ℕ in atTop, K (μ := μ) X n s / (n : ℝ) ≤ (d : ℝ) * U + ε := by
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N₀, hN₀⟩ := hev
  set C : ℝ := (d : ℝ) * Real.log ((1 - s)⁻¹)
  have hC0 : 0 ≤ C := by
    have h1 : 1 ≤ (1 - s)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    have h2 : 0 ≤ Real.log ((1 - s)⁻¹) := Real.log_nonneg h1
    positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / ε)
  refine ⟨max (N₀ + 1) (max N₁ 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnN0 : N₀ + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hkN0 : N₀ ≤ k := by omega
  have hstep' := K_step_log X hd hnonneg hexp_int hstep k hs0 hs1
  have hk_bound : K (μ := μ) X k (s / (d : ℝ)) ≤ U * (k : ℝ) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hdge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have hsd0 : 0 ≤ s / (d : ℝ) := div_nonneg hs0.le hdpos.le
      have hsd1 : s / (d : ℝ) < 1 := lt_of_le_of_lt (div_le_self hs0.le hdge1) hs1
      have hZ0 : Z (μ := μ) X 0 (s / (d : ℝ)) = 1 := by simp [Z]
      simp [K, hZ0]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
      exact (div_le_iff₀ hkpos).mp (hN₀ k hkN0)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hCle : C ≤ ε * ((k + 1 : ℕ) : ℝ) := by
    have h1 : C / ε < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hnN1)
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hdpos : (0 : ℝ) ≤ (d : ℝ) := by positivity
  rw [div_le_iff₀ hk1pos]
  have hmul1 : (d : ℝ) * K (μ := μ) X k (s / (d : ℝ)) ≤ (d : ℝ) * (U * (k : ℝ)) :=
    mul_le_mul_of_nonneg_left hk_bound hdpos
  have hmul2 : (d : ℝ) * (U * (k : ℝ)) ≤ (d : ℝ) * (U * ((k + 1 : ℕ) : ℝ)) := by
    have hdu : 0 ≤ (d : ℝ) * U := mul_nonneg hdpos hU
    nlinarith
  linarith

private lemma K_div_step_iter
    (hd : 2 ≤ d)
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hstep : ∀ (n : ℕ) {s : ℝ}, 0 < s → s < 1 →
      (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * X (n + 1) ω)) ∂μ) ≤
        (1 - s)⁻¹ ^ d * (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * X n ω)) ∂μ) ^ d)
    (j : ℕ) :
    ∀ {s U ε : ℝ}, 0 < s → s < 1 → 0 ≤ U → 0 < ε →
      (∀ᶠ n : ℕ in atTop, K (μ := μ) X n (s / (d : ℝ) ^ j) / (n : ℝ) ≤ U) →
      ∀ᶠ n : ℕ in atTop, K (μ := μ) X n s / (n : ℝ) ≤ (d : ℝ) ^ j * U + ε := by
  induction j with
  | zero =>
    intro s U ε _ _ _ hε hev
    filter_upwards [hev] with n hn
    simp only [pow_zero, div_one, one_mul] at hn ⊢
    linarith
  | succ j ih =>
    intro s U ε hs0 hs1 hU hε hev
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hsd0 : 0 < s / (d : ℝ) := div_pos hs0 hdpos
    have hsd1 : s / (d : ℝ) < 1 := lt_of_le_of_lt (div_le_self hs0.le hdge1) hs1
    have hdiv_eq : (s / (d : ℝ)) / (d : ℝ) ^ j = s / (d : ℝ) ^ (j + 1) := by
      rw [div_div, pow_succ']
    have hev' : ∀ᶠ n : ℕ in atTop, K (μ := μ) X n ((s / (d : ℝ)) / (d : ℝ) ^ j) / (n : ℝ) ≤ U := by
      simpa [hdiv_eq] using hev
    have hmid := ih hsd0 hsd1 hU (show 0 < ε / (2 * (d : ℝ)) by positivity) hev'
    have hU' : 0 ≤ (d : ℝ) ^ j * U + ε / (2 * (d : ℝ)) := by positivity
    have hfin := K_div_step_one X hd hnonneg hexp_int hstep hs0 hs1 hU' (half_pos hε) hmid
    filter_upwards [hfin] with n hn
    have hcalc : (d : ℝ) * ((d : ℝ) ^ j * U + ε / (2 * (d : ℝ))) + ε / 2 =
        (d : ℝ) ^ (j + 1) * U + ε := by
      rw [pow_succ']
      field_simp [hdpos.ne']
      ring
    linarith

private lemma exp_sub_one_le_mul_exp {u : ℝ} :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  have h2 : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma mul_exp_quarter_le {y : ℝ} :
    y * Real.exp ((1 / 4 : ℝ) * y) ≤ 4 * Real.exp ((1 / 2 : ℝ) * y) := by
  have h1 : (1 / 4 : ℝ) * y ≤ Real.exp ((1 / 4 : ℝ) * y) := by
    linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * y)]
  have h2 : ((1 / 4 : ℝ) * y) * Real.exp ((1 / 4 : ℝ) * y) ≤
      Real.exp ((1 / 4 : ℝ) * y) * Real.exp ((1 / 4 : ℝ) * y) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  have hhalf : (1 / 4 : ℝ) * y + (1 / 4 : ℝ) * y = (1 / 2 : ℝ) * y := by ring
  rw [hhalf] at h2
  linarith

private lemma K_div_t_eventually_le
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      K (μ := μ) X m t / t ≤ (m : ℝ) * (∫ ω, X m ω ∂μ) + δ := by
  let M : Ω → ℝ := fun ω => (m : ℝ) * X m ω
  have hM_nonneg : 0 ≤ᵐ[μ] M := by
    filter_upwards [hnonneg m] with ω hω
    exact mul_nonneg (Nat.cast_nonneg m) hω
  let F : ℝ → Ω → ℝ := fun t ω => (Real.exp (t * M ω) - 1) / t
  let bound : Ω → ℝ := fun ω => 4 * Real.exp ((1 / 2 : ℝ) * M ω)
  have hbound_int : Integrable bound μ :=
    (hexp_int m (by norm_num) (by norm_num)).const_mul 4
  have hF_meas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards [self_mem_nhdsWithin] with t _
    exact (((measurable_const.mul (measurable_const.mul (hmeas m))).exp.sub
      measurable_const).div_const t).aestronglyMeasurable
  have hF_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂μ, ‖F t ω‖ ≤ bound ω := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [hmem] with t ht
    filter_upwards [hM_nonneg] with ω hω
    have ht0 : 0 < t := ht.1
    have ht4 : t < 1 / 4 := ht.2
    have hF0 : 0 ≤ F t ω := by
      apply div_nonneg _ ht0.le
      have : 1 ≤ Real.exp (t * M ω) := Real.one_le_exp (mul_nonneg ht0.le hω)
      linarith
    rw [Real.norm_of_nonneg hF0]
    have h1 : Real.exp (t * M ω) - 1 ≤ (t * M ω) * Real.exp (t * M ω) :=
      exp_sub_one_le_mul_exp
    have h2 : F t ω ≤ M ω * Real.exp (t * M ω) := by
      dsimp [F]
      rw [div_le_iff₀ ht0]
      linarith
    have h3 : M ω * Real.exp (t * M ω) ≤ M ω * Real.exp ((1 / 4 : ℝ) * M ω) := by
      apply mul_le_mul_of_nonneg_left _ hω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht4.le hω)
    exact le_trans h2 (le_trans h3 mul_exp_quarter_le)
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun t => F t ω) (𝓝[>] (0 : ℝ)) (𝓝 (M ω)) := by
    filter_upwards with ω
    have hd0 : HasDerivAt (fun t : ℝ => Real.exp (t * M ω)) (M ω) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * M ω) (M ω) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (M ω)
      have h2 := h1.exp
      simpa using h2
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd0
    have hmono := hslope.mono_left (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ne_of_gt ht))
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [F, smul_eq_mul, div_eq_inv_mul]
  have htend : Tendsto (fun t => ∫ ω, F t ω ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, M ω ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
      hbound_int hF_lim
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∫ ω, F t ω ∂μ < (∫ ω, M ω ∂μ) + δ :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (0 : ℝ) < t → ∫ ω, F t ω ∂μ < (∫ ω, M ω ∂μ) + δ :=
    eventually_nhdsWithin_iff.mp hev
  obtain ⟨t₀, ht₀, hball⟩ := Metric.eventually_nhds_iff.mp hev'
  refine ⟨min t₀ (1 / 2), lt_min ht₀ (by norm_num), fun t ht0 htlt => ?_⟩
  have ht_lt_t0 : t < t₀ := lt_of_lt_of_le htlt (min_le_left _ _)
  have ht_lt1 : t < 1 := lt_of_lt_of_le htlt (le_trans (min_le_right _ _) (by norm_num))
  have hdist : dist t (0 : ℝ) < t₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact ht_lt_t0
  have hlt := hball hdist ht0
  have hZpos := Z_pos X hnonneg hexp_int m ht0.le ht_lt1
  have hlog : K (μ := μ) X m t ≤ Z (μ := μ) X m t - 1 := Real.log_le_sub_one_of_pos hZpos
  have hZsub : Z (μ := μ) X m t - 1 = ∫ ω, (Real.exp (t * M ω) - 1) ∂μ := by
    rw [integral_sub (hexp_int m ht0.le ht_lt1) (integrable_const 1)]
    simp [Z]
  have hFint : ∫ ω, F t ω ∂μ = (Z (μ := μ) X m t - 1) / t := by
    rw [hZsub, ← integral_div]
  have hMint : ∫ ω, M ω ∂μ = (m : ℝ) * ∫ ω, X m ω ∂μ := integral_const_mul _ _
  have hdiv_le : K (μ := μ) X m t / t ≤ (Z (μ := μ) X m t - 1) / t :=
    div_le_div_of_nonneg_right hlog ht0.le
  linarith

private lemma K_div_eventually_le_s_mul_c
    (hd : 2 ≤ d)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hint : ∀ n : ℕ, Integrable (X n) μ)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hstep : ∀ (n : ℕ) {s : ℝ}, 0 < s → s < 1 →
      (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * X (n + 1) ω)) ∂μ) ≤
        (1 - s)⁻¹ ^ d * (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * X n ω)) ∂μ) ^ d)
    (hsub : ∀ (m k : ℕ) {t : ℝ}, 0 ≤ t → t < 1 / (d : ℝ) →
      (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * X (m + k + 2) ω)) ∂μ) ≤
        (1 - (d : ℝ) * t)⁻¹ ^ 2 *
          (∫ ω, Real.exp (t * ((m : ℝ) * X m ω)) ∂μ) *
          (∫ ω, Real.exp (t * ((k : ℝ) * X k ω)) ∂μ))
    (hmom2 : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω => (X n ω) ^ 2) μ ∧ (∫ ω, (X n ω) ^ 2 ∂μ) ≤ 2 * (d : ℝ) ^ 2)
    {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      K (μ := μ) X n s / (n : ℝ) ≤
        s * (liminf (fun n => ∫ ω, X n ω ∂μ) atTop + ε) := by
  set c : ℝ := liminf (fun n => ∫ ω, X n ω ∂μ) atTop
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun n => ∫ ω, X n ω ∂μ) := by
    refine ⟨2 * (d : ℝ) ^ 2 + 1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨n, hn1, hna⟩ := ((eventually_ge_atTop 1).and ha).exists
    exact le_trans hna (integral_X_le X hint hmom2 hn1)
  have hfreq : ∃ᶠ m : ℕ in atTop, ∫ ω, X m ω ∂μ < c + ε / 4 :=
    Filter.frequently_lt_of_liminf_lt hcob (by linarith : c < c + ε / 4)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * (d : ℝ) + 1) / (ε / 4))
  have hfreq2 : ∃ m : ℕ, M₀ ≤ m ∧ 1 ≤ m ∧ ∫ ω, X m ω ∂μ < c + ε / 4 := by
    have h := hfreq.and_eventually (eventually_ge_atTop (max M₀ 1))
    obtain ⟨m, hm1, hm2⟩ := h.exists
    exact ⟨m, le_trans (le_max_left _ _) hm2, le_trans (le_max_right _ _) hm2, hm1⟩
  obtain ⟨m, hmM0, hm1, hXm_lt⟩ := hfreq2
  have hm2pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hXm_nonneg : 0 ≤ ∫ ω, X m ω ∂μ := integral_X_nonneg X hnonneg m
  have h2d_small : (2 * (d : ℝ) + 1) / ((m + 2 : ℕ) : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hm2pos]
    have h1 : (2 * (d : ℝ) + 1) / (ε / 4) < ((m + 2 : ℕ) : ℝ) := by
      have h2 : (M₀ : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ ≤ m + 2)
      exact lt_of_lt_of_le hM₀ h2
    have h3 := (div_lt_iff₀ (show 0 < ε / 4 by positivity)).mp h1
    linarith
  obtain ⟨t₀, ht₀, hKt⟩ := K_div_t_eventually_le X hmeas hnonneg hexp_int m
    (show 0 < (1 : ℝ) / 2 by norm_num)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hpow_tend : Tendsto (fun j : ℕ => s / (d : ℝ) ^ j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (d : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hd_gt1
    simpa using tendsto_const_nhds.div_atTop h1
  set tcap : ℝ := min t₀ (min (1 / (2 * (d : ℝ))) (1 / (4 * (d : ℝ) ^ 2 + 2 * (d : ℝ))))
  have htcap_pos : 0 < tcap := by positivity
  have hj_ev : ∀ᶠ j : ℕ in atTop, s / (d : ℝ) ^ j < tcap :=
    hpow_tend.eventually (gt_mem_nhds htcap_pos)
  obtain ⟨j, hjlt⟩ := hj_ev.exists
  set t : ℝ := s / (d : ℝ) ^ j
  have ht_pos : 0 < t := by positivity
  have ht_lt_t0 : t < t₀ := lt_of_lt_of_le hjlt (min_le_left _ _)
  have ht_lt_half : t < 1 / (2 * (d : ℝ)) :=
    lt_of_lt_of_le hjlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_lt_d : t < 1 / (d : ℝ) := by
    have : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hdpos]
      linarith
    exact lt_trans ht_lt_half this
  have hdt_half : (d : ℝ) * t < 1 / 2 := by
    have := (lt_div_iff₀ (show 0 < 2 * (d : ℝ) by positivity)).mp ht_lt_half
    linarith
  have hlog_inv : 2 * Real.log ((1 - (d : ℝ) * t)⁻¹) / t ≤ 2 * (d : ℝ) + 1 / 2 := by
    have h1dt : 0 < 1 - (d : ℝ) * t := by linarith
    have hinv_pos : 0 < (1 - (d : ℝ) * t)⁻¹ := inv_pos.mpr h1dt
    have hlog1 : Real.log ((1 - (d : ℝ) * t)⁻¹) ≤ (1 - (d : ℝ) * t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hinv_pos
    have hsub1 : (1 - (d : ℝ) * t)⁻¹ - 1 = (d : ℝ) * t / (1 - (d : ℝ) * t) := by
      field_simp [h1dt.ne']
      ring
    have h2 : 2 * Real.log ((1 - (d : ℝ) * t)⁻¹) / t ≤ 2 * (d : ℝ) / (1 - (d : ℝ) * t) := by
      rw [div_le_iff₀ ht_pos]
      have hmul : 2 * Real.log ((1 - (d : ℝ) * t)⁻¹) ≤ 2 * ((d : ℝ) * t / (1 - (d : ℝ) * t)) := by
        linarith [hlog1, hsub1]
      have heq : 2 * (d : ℝ) / (1 - (d : ℝ) * t) * t = 2 * ((d : ℝ) * t / (1 - (d : ℝ) * t)) := by
        ring
      linarith
    have ht_small : t < 1 / (4 * (d : ℝ) ^ 2 + 2 * (d : ℝ)) :=
      lt_of_lt_of_le hjlt (le_trans (min_le_right _ _) (min_le_right _ _))
    have h3 : 2 * (d : ℝ) / (1 - (d : ℝ) * t) ≤ 2 * (d : ℝ) + 1 / 2 := by
      rw [div_le_iff₀ h1dt]
      have h4 := (lt_div_iff₀ (show 0 < 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) by positivity)).mp ht_small
      nlinarith
    exact le_trans h2 h3
  have hKm_bound : K (μ := μ) X m t / t ≤ (m : ℝ) * (∫ ω, X m ω ∂μ) + 1 / 2 :=
    hKt t ht_pos ht_lt_t0
  set U : ℝ := (K (μ := μ) X m t + 2 * Real.log ((1 - (d : ℝ) * t)⁻¹)) / ((m + 2 : ℕ) : ℝ) +
      t * (ε / 4)
  have hU_nonneg : 0 ≤ U := by
    have h1 : 0 ≤ K (μ := μ) X m t :=
      K_nonneg X hnonneg hexp_int m ht_pos.le (lt_of_lt_of_le ht_lt_d (by
        have hdge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        exact div_le_one_of_le₀ hdge1 hdpos.le))
    have h2 : 1 ≤ (1 - (d : ℝ) * t)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by nlinarith)
    have h3 : 0 ≤ Real.log ((1 - (d : ℝ) * t)⁻¹) := Real.log_nonneg h2
    positivity
  have hsub_ev := K_div_eventually_le_of_sub X hd hnonneg hexp_int hsub m ht_pos.le ht_lt_d
    (show 0 < t * (ε / 4) by positivity)
  have hiter := K_div_step_iter X hd hnonneg hexp_int hstep j hs0 hs1 hU_nonneg
    (show 0 < s * (ε / 4) by positivity) hsub_ev
  filter_upwards [hiter] with n hn
  have hdt_eq : (d : ℝ) ^ j * t = s := by
    dsimp [t]
    field_simp [(pow_pos hdpos j).ne']
  have hU_le : (d : ℝ) ^ j * U ≤ s * (c + 3 * ε / 4) := by
    have hB_div_t : (K (μ := μ) X m t + 2 * Real.log ((1 - (d : ℝ) * t)⁻¹)) / t ≤
        (m : ℝ) * (∫ ω, X m ω ∂μ) + (2 * (d : ℝ) + 1) := by
      rw [add_div]
      linarith
    have hB_le : (K (μ := μ) X m t + 2 * Real.log ((1 - (d : ℝ) * t)⁻¹)) / ((m + 2 : ℕ) : ℝ) ≤
        t * (((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * (∫ ω, X m ω ∂μ) +
          (2 * (d : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) := by
      have h1 := (div_le_iff₀ ht_pos).mp hB_div_t
      rw [div_le_iff₀ hm2pos]
      have h2 : t * ((m : ℝ) / ((m + 2 : ℕ) : ℝ) * (∫ ω, X m ω ∂μ) +
          (2 * (d : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) * ((m + 2 : ℕ) : ℝ) =
          t * ((m : ℝ) * (∫ ω, X m ω ∂μ) + (2 * (d : ℝ) + 1)) := by
        field_simp [hm2pos.ne']
      linarith
    have hm_frac : (m : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hm2pos]
      push_cast; linarith
    have hterm1 : ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * (∫ ω, X m ω ∂μ) ≤ ∫ ω, X m ω ∂μ :=
      mul_le_of_le_one_left hXm_nonneg hm_frac
    have hB_le2 : (K (μ := μ) X m t + 2 * Real.log ((1 - (d : ℝ) * t)⁻¹)) / ((m + 2 : ℕ) : ℝ) ≤
        t * (c + ε / 2) := by
      have : ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * (∫ ω, X m ω ∂μ) +
          (2 * (d : ℝ) + 1) / ((m + 2 : ℕ) : ℝ) ≤ c + ε / 2 := by linarith
      exact le_trans hB_le (mul_le_mul_of_nonneg_left this ht_pos.le)
    have hU_le_t : U ≤ t * (c + 3 * ε / 4) := by
      dsimp [U]
      linarith
    calc (d : ℝ) ^ j * U ≤ (d : ℝ) ^ j * (t * (c + 3 * ε / 4)) :=
          mul_le_mul_of_nonneg_left hU_le_t (by positivity)
      _ = ((d : ℝ) ^ j * t) * (c + 3 * ε / 4) := by ring
      _ = s * (c + 3 * ε / 4) := by rw [hdt_eq]
  linarith

private lemma upper_tail_bound
    (hd : 2 ≤ d)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hint : ∀ n : ℕ, Integrable (X n) μ)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hstep : ∀ (n : ℕ) {s : ℝ}, 0 < s → s < 1 →
      (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * X (n + 1) ω)) ∂μ) ≤
        (1 - s)⁻¹ ^ d * (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * X n ω)) ∂μ) ^ d)
    (hsub : ∀ (m k : ℕ) {t : ℝ}, 0 ≤ t → t < 1 / (d : ℝ) →
      (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * X (m + k + 2) ω)) ∂μ) ≤
        (1 - (d : ℝ) * t)⁻¹ ^ 2 *
          (∫ ω, Real.exp (t * ((m : ℝ) * X m ω)) ∂μ) *
          (∫ ω, Real.exp (t * ((k : ℝ) * X k ω)) ∂μ))
    (hmom2 : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω => (X n ω) ^ 2) μ ∧ (∫ ω, (X n ω) ^ 2 ∂μ) ≤ 2 * (d : ℝ) ^ 2)
    {x a : ℝ} (_hx : liminf (fun n => ∫ ω, X n ω ∂μ) atTop < x)
    (ha : a < x - liminf (fun n => ∫ ω, X n ω ∂μ) atTop) :
    ∀ᶠ n : ℕ in atTop, μ.real (X n ⁻¹' Ici x) ≤ Real.exp (-(n : ℝ) * a) := by
  by_cases ha0 : a ≤ 0
  · filter_upwards with n
    have hle1 : μ.real (X n ⁻¹' Ici x) ≤ 1 := measureReal_le_one
    have hexp1 : 1 ≤ Real.exp (-(n : ℝ) * a) :=
      Real.one_le_exp (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact le_trans hle1 hexp1
  have ha0' : 0 < a := lt_of_not_ge ha0
  set c : ℝ := liminf (fun n => ∫ ω, X n ω ∂μ) atTop
  set ε : ℝ := (x - c - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set Δ : ℝ := x - c - ε
  have hΔ : 0 < Δ := by dsimp [Δ, ε]; linarith
  have haΔ : a < Δ := by dsimp [Δ, ε]; linarith
  set r : ℝ := a / Δ
  have hr0 : 0 ≤ r := div_nonneg ha0'.le hΔ.le
  have hr1 : r < 1 := (div_lt_one hΔ).mpr haΔ
  set s : ℝ := (r + 1) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hsa : a ≤ s * Δ := by
    have h2 : a ≤ r * Δ := (div_le_iff₀ hΔ).mp le_rfl
    have h3 : r ≤ s := by dsimp [s]; linarith
    nlinarith
  have hev := K_div_eventually_le_s_mul_c X hd hmeas hnonneg hint hexp_int hstep hsub hmom2
    hs0 hs1 hε
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK : K (μ := μ) X n s ≤ (n : ℝ) * (s * (c + ε)) := by
    have := (div_le_iff₀ hnpos).mp hn
    linarith
  have hmarkov : Real.exp (s * ((n : ℝ) * x)) * μ.real (X n ⁻¹' Ici x) ≤ Z (μ := μ) X n s := by
    have hset : MeasurableSet (X n ⁻¹' Ici x) := measurableSet_Ici.preimage (hmeas n)
    have hle : (X n ⁻¹' Ici x).indicator (fun _ : Ω => Real.exp (s * ((n : ℝ) * x))) ≤
        fun ω => Real.exp (s * ((n : ℝ) * X n ω)) := by
      intro ω
      by_cases hω : ω ∈ X n ⁻¹' Ici x
      · rw [Set.indicator_of_mem hω]
        have hxle : x ≤ X n ω := hω
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxle hnpos.le) hs0.le)
      · rw [Set.indicator_of_notMem hω]
        exact (Real.exp_pos _).le
    have hint_ind : Integrable
        ((X n ⁻¹' Ici x).indicator (fun _ : Ω => Real.exp (s * ((n : ℝ) * x)))) μ :=
      (integrable_const _).indicator hset
    have hmono := integral_mono hint_ind (hexp_int n hs0.le hs1) hle
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hZpos := Z_pos X hnonneg hexp_int n hs0.le hs1
  have hZeq : Z (μ := μ) X n s = Real.exp (K (μ := μ) X n s) := (Real.exp_log hZpos).symm
  rw [hZeq] at hmarkov
  have hprob : μ.real (X n ⁻¹' Ici x) ≤ Real.exp (K (μ := μ) X n s - s * ((n : ℝ) * x)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov
  refine le_trans hprob (Real.exp_le_exp.mpr ?_)
  have hexp_bound : K (μ := μ) X n s - s * ((n : ℝ) * x) ≤ -(n : ℝ) * (s * Δ) := by
    dsimp [Δ]
    nlinarith
  nlinarith

private lemma prob_ge_c_sub_eps
    (hd : 2 ≤ d)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hint : ∀ n : ℕ, Integrable (X n) μ)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hstep : ∀ (n : ℕ) {s : ℝ}, 0 < s → s < 1 →
      (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * X (n + 1) ω)) ∂μ) ≤
        (1 - s)⁻¹ ^ d * (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * X n ω)) ∂μ) ^ d)
    (hsub : ∀ (m k : ℕ) {t : ℝ}, 0 ≤ t → t < 1 / (d : ℝ) →
      (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * X (m + k + 2) ω)) ∂μ) ≤
        (1 - (d : ℝ) * t)⁻¹ ^ 2 *
          (∫ ω, Real.exp (t * ((m : ℝ) * X m ω)) ∂μ) *
          (∫ ω, Real.exp (t * ((k : ℝ) * X k ω)) ∂μ))
    (hmom2 : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω => (X n ω) ^ 2) μ ∧ (∫ ω, (X n ω) ^ 2 ∂μ) ≤ 2 * (d : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ μ.real {ω | liminf (fun k => ∫ ω', X k ω' ∂μ) atTop - ε ≤ X n ω} := by
  set c : ℝ := liminf (fun k => ∫ ω', X k ω' ∂μ) atTop
  by_cases hc : c - ε ≤ 0
  · filter_upwards with n
    have hfull : μ {ω | c - ε ≤ X n ω} = 1 := by
      have hae : ∀ᵐ ω ∂μ, ω ∈ {ω | c - ε ≤ X n ω} := by
        filter_upwards [hnonneg n] with ω hω
        exact le_trans hc hω
      rw [← measure_univ (μ := μ)]
      exact measure_congr (ae_eq_univ.mpr hae)
    rw [Measure.real, hfull]
    norm_num
  · push Not at hc
    set η : ℝ := ε / 8
    have hη : 0 < η := by positivity
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    set δ : ℝ := ε / (16 * (d : ℝ) ^ 2)
    have hδ : 0 < δ := by positivity
    have htail := upper_tail_bound X hd hmeas hnonneg hint hexp_int hstep hsub hmom2
      (show c < c + η by linarith) (show η / 2 < (c + η) - c by linarith)
    have hexp_tend : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * (η / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -(n : ℝ) * (η / 2)) atTop atBot := by
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (η / 2)) atTop atTop :=
          Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
        exact (tendsto_neg_atTop_atBot.comp h2).congr (fun n => by simp [neg_mul])
      exact Real.tendsto_exp_atBot.comp h1
    have htail_small : ∀ᶠ n : ℕ in atTop,
        (1 / (4 * δ)) * μ.real (X n ⁻¹' Ici (c + η)) ≤ ε / 8 := by
      have h1 : ∀ᶠ n : ℕ in atTop,
          Real.exp (-(n : ℝ) * (η / 2)) < (ε / 8) * (4 * δ) :=
        hexp_tend.eventually (gt_mem_nhds (by positivity))
      filter_upwards [htail, h1] with n hn1 hn2
      have h3 : μ.real (X n ⁻¹' Ici (c + η)) ≤ (ε / 8) * (4 * δ) := le_trans hn1 hn2.le
      calc (1 / (4 * δ)) * μ.real (X n ⁻¹' Ici (c + η))
          ≤ (1 / (4 * δ)) * ((ε / 8) * (4 * δ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ε / 8 := by field_simp [hδ.ne']
    have hbd : IsBoundedUnder (· ≥ ·) atTop (fun n => ∫ ω, X n ω ∂μ) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall (integral_X_nonneg X hnonneg))⟩
    have hlim_ev : ∀ᶠ n : ℕ in atTop, c - ε / 8 < ∫ ω, X n ω ∂μ :=
      Filter.eventually_lt_of_lt_liminf (by linarith : c - ε / 8 < c) hbd
    filter_upwards [hlim_ev, htail_small, eventually_ge_atTop 1] with n hEn hts hn1
    set A : Set Ω := {ω | c - ε ≤ X n ω}
    set B : Set Ω := X n ⁻¹' Ici (c + η)
    have hAm : MeasurableSet A := measurableSet_Ici.preimage (hmeas n)
    have hBm : MeasurableSet B := measurableSet_Ici.preimage (hmeas n)
    let f0 : Ω → ℝ := fun _ => c - ε
    let f1 : Ω → ℝ := fun ω => (ε + η) * A.indicator (fun _ => (1 : ℝ)) ω
    let f2 : Ω → ℝ := fun ω => δ * (X n ω) ^ 2
    let f3 : Ω → ℝ := fun ω => (1 / (4 * δ)) * B.indicator (fun _ => (1 : ℝ)) ω
    have hpt : X n ≤ᵐ[μ] fun ω => ((f0 ω + f1 ω) + f2 ω) + f3 ω := by
      filter_upwards [hnonneg n] with ω hω
      dsimp only [f0, f1, f2, f3]
      have hsq : 0 ≤ (2 * δ * X n ω - 1) ^ 2 / (4 * δ) := by positivity
      have hamgm : X n ω ≤ δ * (X n ω) ^ 2 + 1 / (4 * δ) := by
        have hid : δ * (X n ω) ^ 2 + 1 / (4 * δ) - X n ω =
            (2 * δ * X n ω - 1) ^ 2 / (4 * δ) := by
          field_simp [hδ.ne']
          ring
        linarith
      have hI1 : 0 ≤ A.indicator (fun _ : Ω => (1 : ℝ)) ω :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω
      have hI2 : 0 ≤ B.indicator (fun _ : Ω => (1 : ℝ)) ω :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω
      by_cases h1 : c - ε ≤ X n ω
      · by_cases h2 : c + η ≤ X n ω
        · have hBmem : ω ∈ B := h2
          rw [Set.indicator_of_mem hBmem]
          have : 0 ≤ (ε + η) * A.indicator (fun _ => (1 : ℝ)) ω := by positivity
          linarith
        · have hAmem : ω ∈ A := h1
          rw [Set.indicator_of_mem hAmem]
          have : 0 ≤ δ * (X n ω) ^ 2 := by positivity
          have : 0 ≤ (1 / (4 * δ)) * B.indicator (fun _ => (1 : ℝ)) ω := by positivity
          linarith
      · have : 0 ≤ (ε + η) * A.indicator (fun _ => (1 : ℝ)) ω := by positivity
        have : 0 ≤ δ * (X n ω) ^ 2 := by positivity
        have : 0 ≤ (1 / (4 * δ)) * B.indicator (fun _ => (1 : ℝ)) ω := by positivity
        linarith
    have hint0 : Integrable f0 μ := integrable_const (c - ε)
    have hint1 : Integrable f1 μ :=
      ((integrable_const (1 : ℝ)).indicator hAm).const_mul (ε + η)
    have hint2 : Integrable f2 μ := (hmom2 n hn1).1.const_mul δ
    have hint3 : Integrable f3 μ :=
      ((integrable_const (1 : ℝ)).indicator hBm).const_mul (1 / (4 * δ))
    have hint_rhs : Integrable (fun ω => ((f0 ω + f1 ω) + f2 ω) + f3 ω) μ :=
      ((hint0.add hint1).add hint2).add hint3
    have hmono := integral_mono_ae (hint n) hint_rhs hpt
    have hI0 : ∫ ω, f0 ω ∂μ = c - ε := by
      simp [f0]
    have hI1 : ∫ ω, f1 ω ∂μ = (ε + η) * μ.real A := by
      dsimp only [f1]
      rw [integral_const_mul, integral_indicator_const _ hAm, smul_eq_mul, mul_one]
    have hI2 : ∫ ω, f2 ω ∂μ = δ * ∫ ω, (X n ω) ^ 2 ∂μ :=
      integral_const_mul δ (fun ω => (X n ω) ^ 2)
    have hI3 : ∫ ω, f3 ω ∂μ = (1 / (4 * δ)) * μ.real B := by
      dsimp only [f3]
      rw [integral_const_mul, integral_indicator_const _ hBm, smul_eq_mul, mul_one]
    have hint01 : Integrable (fun ω => f0 ω + f1 ω) μ := hint0.add hint1
    have hint012 : Integrable (fun ω => f0 ω + f1 ω + f2 ω) μ := hint01.add hint2
    have hsplit : ∫ ω, (((f0 ω + f1 ω) + f2 ω) + f3 ω) ∂μ =
        (∫ ω, f0 ω ∂μ) + (∫ ω, f1 ω ∂μ) + (∫ ω, f2 ω ∂μ) + (∫ ω, f3 ω ∂μ) := by
      rw [integral_add hint012 hint3, integral_add hint01 hint2, integral_add hint0 hint1]
    rw [hsplit, hI0, hI1, hI2, hI3] at hmono
    have hsq_bound : δ * (∫ ω, (X n ω) ^ 2 ∂μ) ≤ ε / 8 := by
      calc δ * (∫ ω, (X n ω) ^ 2 ∂μ) ≤ δ * (2 * (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hmom2 n hn1).2 hδ.le
        _ = ε / 8 := by dsimp [δ]; field_simp [hdpos.ne']; ring
    have hcomb : (5 / 8 : ℝ) * ε ≤ (9 / 8 : ℝ) * ε * μ.real A := by
      dsimp [η] at hmono
      linarith
    nlinarith

theorem ldp_upper_tail
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hnonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] X n)
    (hint : ∀ n : ℕ, Integrable (X n) μ)
    (hexp_int : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s < 1 →
      Integrable (fun ω => Real.exp (s * ((n : ℝ) * X n ω))) μ)
    (hstep : ∀ (n : ℕ) {s : ℝ}, 0 < s → s < 1 →
      (∫ ω, Real.exp (s * (((n + 1 : ℕ) : ℝ) * X (n + 1) ω)) ∂μ) ≤
        (1 - s)⁻¹ ^ d * (∫ ω, Real.exp ((s / (d : ℝ)) * ((n : ℝ) * X n ω)) ∂μ) ^ d)
    (hsub : ∀ (m k : ℕ) {t : ℝ}, 0 ≤ t → t < 1 / (d : ℝ) →
      (∫ ω, Real.exp (t * (((m + k + 2 : ℕ) : ℝ) * X (m + k + 2) ω)) ∂μ) ≤
        (1 - (d : ℝ) * t)⁻¹ ^ 2 *
          (∫ ω, Real.exp (t * ((m : ℝ) * X m ω)) ∂μ) *
          (∫ ω, Real.exp (t * ((k : ℝ) * X k ω)) ∂μ))
    (hmom2 : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω => (X n ω) ^ 2) μ ∧ (∫ ω, (X n ω) ^ 2 ∂μ) ≤ 2 * (d : ℝ) ^ 2)
    (hshift : ∀ (n : ℕ), 1 ≤ n → ∀ (u h : ℝ), 0 ≤ h →
      Real.exp (-h) * μ.real {ω | u ≤ (n : ℝ) * X n ω} ≤
        μ.real {ω | u + h ≤ (n : ℝ) * X n ω}) :
    let c := liminf (fun n => ∫ ω, X n ω ∂μ) atTop
    ∀ x > c,
      (∀ a < x - c, ∀ᶠ n : ℕ in atTop, μ.real (X n ⁻¹' Ici x) ≤ Real.exp (-(n : ℝ) * a)) ∧
      (∀ b > x - c, ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * b) ≤ μ.real (X n ⁻¹' Ici x)) := by
  intro c x hx
  refine ⟨fun a ha => upper_tail_bound X hd hmeas hnonneg hint hexp_int hstep hsub hmom2 hx ha,
    fun b hb => ?_⟩
  set ε : ℝ := (b - (x - c)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hprob := prob_ge_c_sub_eps X hd hmeas hnonneg hint hexp_int hstep hsub hmom2 hε
  have hexp_half : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * ε) ≤ (1 / 2 : ℝ) := by
    have h1 : Tendsto (fun n : ℕ => -(n : ℝ) * ε) atTop atBot := by
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) * ε) atTop atTop :=
        Tendsto.atTop_mul_const hε tendsto_natCast_atTop_atTop
      exact (tendsto_neg_atTop_atBot.comp h2).congr (fun n => by simp [neg_mul])
    exact ((Real.tendsto_exp_atBot.comp h1).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono (fun _ h => h.le)
  filter_upwards [hprob, hexp_half, eventually_ge_atTop 1] with n hn_prob hn_exp hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set u : ℝ := (n : ℝ) * (c - ε)
  set h : ℝ := (n : ℝ) * (x - c + ε)
  have hh : 0 ≤ h := by
    have : 0 < x - c + ε := by linarith
    positivity
  have hset1 : {ω | u ≤ (n : ℝ) * X n ω} = {ω | c - ε ≤ X n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, u]
    exact mul_le_mul_iff_right₀ hnpos
  have hset2 : {ω | u + h ≤ (n : ℝ) * X n ω} = X n ⁻¹' Ici x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, u, h]
    have hsum : (n : ℝ) * (c - ε) + (n : ℝ) * (x - c + ε) = (n : ℝ) * x := by ring
    rw [hsum]
    exact mul_le_mul_iff_right₀ hnpos
  have hsh := hshift n hn1 u h hh
  rw [hset1, hset2] at hsh
  have hb_eq : -(n : ℝ) * b = -h + (-(n : ℝ) * ε) := by
    dsimp [h, ε]
    ring
  calc Real.exp (-(n : ℝ) * b)
      = Real.exp (-h) * Real.exp (-(n : ℝ) * ε) := by rw [hb_eq, Real.exp_add]
    _ ≤ Real.exp (-h) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hn_exp (Real.exp_pos _).le
    _ ≤ Real.exp (-h) * μ.real {ω | c - ε ≤ X n ω} :=
        mul_le_mul_of_nonneg_left hn_prob (Real.exp_pos _).le
    _ ≤ μ.real (X n ⁻¹' Ici x) := hsh

end Core

end TeamCodexLDP

theorem OMA.solution : OMA.R_mo_225299_R1.H2 := by
  intro d hd Ω _ μ _ weight hind hmap
  exact TeamCodexLDP.ldp_upper_tail hd (OMA.S_mo_225299.minAverage weight)
    (fun n => TeamClaudeTree.minAverage_measurable hmap n)
    (fun n => TeamClaudeTree.minAverage_nonneg_ae hmap n)
    (fun n => TeamClaudeTree.minAverage_integrable hd hmap n)
    (fun n _ hs0 hs1 => TeamClaudeTree.exp_mul_minWeight_integrable hd hind hmap n hs0 hs1)
    (fun n _ hs0 hs1 => TeamClaudeTree.mgf_step_bound hd hind hmap n hs0 hs1)
    (fun m k _ ht0 ht1 => TeamClaudeTree.mgf_subadd hd hind hmap m k ht0 ht1)
    (fun n hn => TeamClaudeTree.second_moment_le hd hmap n hn)
    (fun n hn u h hh => TeamClaudeTree.prob_root_shift hd hind hmap n hn u h hh)
