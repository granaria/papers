import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H1.R1.H1
-- Credit: @granaria

namespace WeakBSDH1Proof

open Filter Topology Complex Polynomial WeierstrassCurve ArithmeticFunction IsDedekindDomain
  NumberField Ideal

private lemma residueField_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = absNorm p.asIdeal := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
    (IsLocalRing.residue (p.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (p.adicCompletionIntegers K))
  have hker : RingHom.ker φ = p.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, RingHom.comp_apply, φ]
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact not_not
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hmem_nhds : {z : p.adicCompletion K | Valued.v (z - x.1) < 1} ∈ 𝓝 x.1 :=
      Valued.mem_nhds.mpr ⟨1, fun z hz ↦ by
        change Valued.v (z - x.1) < 1
        exact Valued.v.restrict_lt_one_iff.mp hz⟩
    obtain ⟨z, hz_ball, ⟨k, rfl⟩⟩ :=
      mem_closure_iff_nhds.mp (p.denseRange_algebraMap (K := K) x.1) _ hmem_nhds
    have hnorm_lt : Valued.v (algebraMap K (p.adicCompletion K) k - x.1) < 1 := hz_ball
    have hval_k : p.valuation K k ≤ 1 := by
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := p) k]
      change Valued.v (algebraMap K (p.adicCompletion K) k) ≤ 1
      have hadd : algebraMap K (p.adicCompletion K) k =
          (algebraMap K (p.adicCompletion K) k - x.1) + x.1 := by ring
      rw [hadd]
      exact (Valuation.map_add_le_max' _ _ _).trans
        (max_le hnorm_lt.le ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K p).mp x.2))
    obtain ⟨n, d, hnd⟩ := p.exists_primeCompl_mul_eq_of_integer k hval_k
    have hd_not_mem : d.1 ∉ p.asIdeal := d.2
    have hsup : Ideal.span {d.1} ⊔ p.asIdeal = ⊤ := by
      by_contra hne
      have heq := p.isMaximal.eq_of_le hne le_sup_right
      have hmem : d.1 ∈ Ideal.span {d.1} ⊔ p.asIdeal :=
        (le_sup_left : Ideal.span {d.1} ≤ Ideal.span {d.1} ⊔ p.asIdeal)
          (Ideal.subset_span (Set.mem_singleton d.1))
      rw [← heq] at hmem
      exact hd_not_mem hmem
    have h1mem : (1 : 𝓞 K) ∈ Ideal.span {d.1} ⊔ p.asIdeal := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨u, hu, m, hm, hum⟩ := h1mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    use n * c
    have hdiff_lt : Valued.v
        (algebraMap (𝓞 K) (p.adicCompletion K) (n * c) - x.1) < 1 := by
      have hsplit : algebraMap (𝓞 K) (p.adicCompletion K) (n * c) - x.1 =
          (algebraMap (𝓞 K) (p.adicCompletion K) (n * c) - algebraMap K (p.adicCompletion K) k) +
          (algebraMap K (p.adicCompletion K) k - x.1) := by ring
      rw [hsplit]
      refine (Valuation.map_add_le_max' _ _ _).trans_lt (max_lt ?_ hnorm_lt)
      have heq_alg : algebraMap (𝓞 K) (p.adicCompletion K) (n * c) -
          algebraMap K (p.adicCompletion K) k =
          -(algebraMap K (p.adicCompletion K) k * algebraMap (𝓞 K) (p.adicCompletion K) m) := by
        have h1 : algebraMap K (p.adicCompletion K) k *
            algebraMap (𝓞 K) (p.adicCompletion K) d.1 =
            algebraMap (𝓞 K) (p.adicCompletion K) n := by
          have := congrArg (algebraMap K (p.adicCompletion K)) hnd
          simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using this
        have h2 : algebraMap (𝓞 K) (p.adicCompletion K) (d.1 * c) +
            algebraMap (𝓞 K) (p.adicCompletion K) m = 1 := by
          rw [← map_add, hum, map_one]
        rw [map_mul, ← h1, mul_assoc, ← map_mul]
        linear_combination algebraMap K (p.adicCompletion K) k * h2
      have hvk : Valued.v (algebraMap K (p.adicCompletion K) k) = p.valuation K k :=
        p.valuedAdicCompletion_eq_valuation' k
      have hvm : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) m) = p.intValuation m := by
        rw [IsScalarTower.algebraMap_apply (𝓞 K) K]
        exact (p.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 K) K m)).trans
          (p.valuation_of_algebraMap m)
      change Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) (n * c) -
          algebraMap K (p.adicCompletion K) k) < 1
      rw [heq_alg, Valuation.map_neg, map_mul, hvk, hvm]
      have hm_lt : p.intValuation m < 1 := (p.intValuation_lt_one_iff_mem m).mpr hm
      exact (mul_le_of_le_one_left zero_le hval_k).trans_lt hm_lt
    have hmem_max : algebraMap (𝓞 K) (p.adicCompletionIntegers K) (n * c) - x ∈
        IsLocalRing.maximalIdeal (p.adicCompletionIntegers K) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact ne_of_lt hdiff_lt
    have hzero : IsLocalRing.residue (p.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (p.adicCompletionIntegers K) (n * c) - x) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hmem_max
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  let e : (𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [← Nat.card_congr e.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma point_card_le {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) :
    Nat.card W.Point ≤ Nat.card F ^ 2 + 1 := by
  let f : W.Point → Option (F × F)
    | .zero => none
    | .some x y _ => some (x, y)
  have hf : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype W.Point := Fintype.ofInjective f hf
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc
    Fintype.card W.Point ≤ Fintype.card (Option (F × F)) := Fintype.card_le_of_injective f hf
    _ = Fintype.card F ^ 2 + 1 := by simp [sq]

private lemma localPolynomial_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_mul_eq_one {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  apply PowerSeries.mul_invOfUnit
  rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  rfl

private lemma localPowerSeries_constantCoeff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  have h := congrArg PowerSeries.constantCoeff (localPowerSeries_mul_eq_one (R := R) W)
  rw [map_mul, map_one, Polynomial.constantCoeff_coe, localPolynomial_coeff_zero, one_mul] at h
  exact h

private lemma inv_quadratic_coeff_bound {a q : ℤ} {g : PowerSeries ℤ}
    (hq : 2 ≤ q) (ha : |a| ≤ q ^ 2)
    (hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    ∀ k : ℕ, |g.coeff k| ≤ (q ^ 3) ^ k := by
  have hrec : ∀ n : ℕ, g.coeff n - (if n = 0 then 0 else a * g.coeff (n - 1)) +
      (if n < 2 then 0 else q * g.coeff (n - 2)) = if n = 0 then 1 else 0 := by
    intro n
    have h := congrArg (PowerSeries.coeff n) hmul
    rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_one] at h
    have h1 : PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X * g) =
        if n = 0 then 0 else a * g.coeff (n - 1) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      cases n with
      | zero => simp
      | succ m => simp [PowerSeries.coeff_succ_X_mul]
    have h2 : PowerSeries.coeff n (PowerSeries.C q * PowerSeries.X ^ 2 * g) =
        if n < 2 then 0 else q * g.coeff (n - 2) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, sq, mul_assoc]
      match n with
      | 0 => simp
      | 1 => simp [PowerSeries.coeff_succ_X_mul]
      | m + 2 => simp [PowerSeries.coeff_succ_X_mul]
    rw [h1, h2] at h
    exact h
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    have h0 := hrec 0
    simp only [↓reduceIte, sub_zero, show (0 : ℕ) < 2 by omega, add_zero] at h0
    rw [h0, pow_zero]
    norm_num
  | one =>
    have h0 := hrec 0
    have h1 := hrec 1
    simp only [↓reduceIte, sub_zero, show (0 : ℕ) < 2 by omega, add_zero] at h0
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, show (1 : ℕ) < 2 by omega, add_zero, h0,
      mul_one] at h1
    have hg1 : g.coeff 1 = a := by linarith
    rw [hg1, pow_one]
    have : q ^ 2 ≤ q ^ 3 := by nlinarith
    exact ha.trans this
  | more m hm0 hm1 =>
    have hm2 := hrec (m + 2)
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel_right, show ¬(m + 2 < 2) by omega] at hm2
    have hstep : g.coeff (m + 2) = a * g.coeff (m + 1) - q * g.coeff m := by
      have : m + 2 - 1 = m + 1 := by omega
      rw [this] at hm2
      linarith
    rw [hstep]
    have hq0 : 0 ≤ q := by omega
    have hq3_pos : (0 : ℤ) ≤ (q ^ 3) ^ m := by positivity
    have hq5 : q ≤ q ^ 5 := le_self_pow₀ (by omega) (by decide)
    have hq6 : q ^ 5 + q ≤ q ^ 6 := by
      have h2 : 2 * q ^ 5 ≤ q * q ^ 5 := mul_le_mul_of_nonneg_right hq (by positivity)
      rw [pow_succ']
      linarith
    calc
      |a * g.coeff (m + 1) - q * g.coeff m|
          ≤ |a * g.coeff (m + 1)| + |q * g.coeff m| := abs_sub _ _
      _ = |a| * |g.coeff (m + 1)| + |q| * |g.coeff m| := by rw [abs_mul, abs_mul]
      _ ≤ q ^ 2 * (q ^ 3) ^ (m + 1) + q * (q ^ 3) ^ m := by
          rw [abs_of_nonneg hq0]
          gcongr
      _ = (q ^ 5 + q) * (q ^ 3) ^ m := by ring
      _ ≤ q ^ 6 * (q ^ 3) ^ m := mul_le_mul_of_nonneg_right hq6 hq3_pos
      _ = (q ^ 3) ^ (m + 2) := by ring

private lemma localPowerSeries_coeff_bound {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∀ k : ℕ, |(W.localPowerSeries R).coeff k| ≤ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 3) ^ k := by
  classical
  have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq2 : (2 : ℤ) ≤ q := by omega
  have hmul := localPowerSeries_mul_eq_one (R := R) W
  set W' := W.minimal R
  set a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
  have hpoly : W.localPolynomial R =
      if W'.HasGoodReduction R then 1 - C a * X + C (q : ℤ) * X ^ 2
      else if W'.HasSplitMultiplicativeReduction R then 1 - X
      else if W'.HasMultiplicativeReduction R then 1 + X
      else 1 := rfl
  rw [hpoly] at hmul
  split_ifs at hmul with h1 h2 h3
  · have hpt : Nat.card (W'.reduction R).toAffine.Point ≤ q ^ 2 + 1 := point_card_le _
    have hptZ : (Nat.card (W'.reduction R).toAffine.Point : ℤ) ≤ (q : ℤ) ^ 2 + 1 := by
      exact_mod_cast hpt
    have ha : |a| ≤ (q : ℤ) ^ 2 := by
      rw [abs_le]
      have hcard0 : (0 : ℤ) ≤ (Nat.card (W'.reduction R).toAffine.Point : ℤ) := Nat.cast_nonneg _
      constructor <;> nlinarith
    have hcoe : ((1 - C a * X + C (q : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C (q : ℤ) * PowerSeries.X ^ 2 := by
      simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    rw [hcoe] at hmul
    exact inv_quadratic_coeff_bound hq2 ha hmul
  · intro k
    have hrec : ∀ n : ℕ, (W.localPowerSeries R).coeff n = 1 := by
      intro n
      induction n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        exact localPowerSeries_constantCoeff W
      | succ m ih =>
        have h := congrArg (PowerSeries.coeff (m + 1)) hmul
        simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul,
          map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte] at h
        linarith
    rw [hrec k, abs_one]
    exact one_le_pow₀ (one_le_pow₀ (by omega))
  · intro k
    have hrec : ∀ n : ℕ, |(W.localPowerSeries R).coeff n| = 1 := by
      intro n
      induction n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, localPowerSeries_constantCoeff W, abs_one]
      | succ m ih =>
        have h := congrArg (PowerSeries.coeff (m + 1)) hmul
        simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, add_mul, one_mul,
          map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte] at h
        have : (W.localPowerSeries R).coeff (m + 1) = -(W.localPowerSeries R).coeff m := by linarith
        rw [this, abs_neg, ih]
    rw [hrec k]
    exact one_le_pow₀ (one_le_pow₀ (by omega))
  · simp only [Polynomial.coe_one, one_mul] at hmul
    intro k
    rw [hmul, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp only [abs_zero]; positivity

private lemma northcott_absNorm_heightOneSpectrum {K : Type*} [Field K] [NumberField K] :
    Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦ absNorm p.asIdeal) := by
  refine ⟨fun B ↦ ?_⟩
  have hfin : {I : Ideal (𝓞 K) | absNorm I ≤ B}.Finite :=
    Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) B
  exact hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn

private lemma ncard_biUnion_finset_of_disjoint {α β : Type*} [DecidableEq α]
    (s : Finset α) (T : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint T)
    (hfin : ∀ a ∈ s, (T a).Finite) :
    (⋃ a ∈ s, T a).ncard = ∑ a ∈ s, (T a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hset : (⋃ b ∈ insert a s, T b) = T a ∪ ⋃ b ∈ s, T b := by
      ext x
      simp
    rw [hset]
    have hdisj_s : (s : Set α).PairwiseDisjoint T :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    have hfin_s : ∀ b ∈ s, (T b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    have hfin_u : (⋃ b ∈ s, T b).Finite := s.finite_toSet.biUnion hfin_s
    have hdisj_au : Disjoint (T a) (⋃ b ∈ s, T b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    rw [Set.ncard_union_eq hdisj_au (hfin a (Finset.mem_insert_self a s)) hfin_u,
      ih hdisj_s hfin_s]

private lemma card_smooth_ideals_le {K : Type*} [Field K] [NumberField K]
    (s : Finset (HeightOneSpectrum (𝓞 K))) :
    let ζ (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℕ :=
      ArithmeticFunction.ofPowerSeries (absNorm p.asIdeal) (PowerSeries.mk fun _ ↦ (1 : ℕ))
    ∀ m : ℕ, m ≠ 0 →
      (∏ p ∈ s, ζ p) m ≤
        ({I : Ideal (𝓞 K) | absNorm I = m ∧ ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ s}).ncard := by
  classical
  intro ζ
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty]
    by_cases h1 : m = 1
    · subst h1
      simp only [ArithmeticFunction.one_apply, ↓reduceIte]
      have hmem : (⊤ : Ideal (𝓞 K)) ∈
          {I : Ideal (𝓞 K) | absNorm I = 1 ∧ ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ (∅ : Finset _)} := by
        refine ⟨Ideal.absNorm_top, fun p hp ↦ ?_⟩
        exact absurd (top_le_iff.mp (Ideal.le_of_dvd hp)) p.isPrime.ne_top
      have hfin : ({I : Ideal (𝓞 K) | absNorm I = 1 ∧
          ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ (∅ : Finset _)}).Finite :=
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) 1).subset fun _ h ↦ h.1
      exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨⊤, hmem⟩)
    · rw [ArithmeticFunction.one_apply_ne h1]
      exact Nat.zero_le _
  | @insert p s hp ih =>
    intro m hm
    rw [Finset.prod_insert hp, ArithmeticFunction.mul_apply]
    let S_new := {I : Ideal (𝓞 K) | absNorm I = m ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r.asIdeal ∣ I → r ∈ insert p s}
    have hfin_new : S_new.Finite :=
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) m).subset fun _ h ↦ h.1
    let T (d : ℕ × ℕ) : Set (Ideal (𝓞 K)) :=
      if hd : d ∈ m.divisorsAntidiagonal ∧ ∃ k : ℕ, absNorm p.asIdeal ^ k = d.1 then
        let k := hd.2.choose
        (fun I : Ideal (𝓞 K) ↦ p.asIdeal ^ k * I) ''
          {I : Ideal (𝓞 K) | absNorm I = d.2 ∧ ∀ r : HeightOneSpectrum (𝓞 K), r.asIdeal ∣ I → r ∈ s}
      else ∅
    have hqp : 1 < absNorm p.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm p
    have hterm : ∀ d ∈ m.divisorsAntidiagonal,
        ζ p d.1 * (∏ r ∈ s, ζ r) d.2 ≤ (T d).ncard := by
      intro d hd
      by_cases hex : ∃ k : ℕ, absNorm p.asIdeal ^ k = d.1
      · have hk_spec : absNorm p.asIdeal ^ hex.choose = d.1 := hex.choose_spec
        have hζp : ζ p d.1 = 1 := by
          rw [← hk_spec, ArithmeticFunction.ofPowerSeries_apply_pow hqp, PowerSeries.coeff_mk]
        rw [hζp, one_mul]
        have hd2 : d.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hd).1 |> fun hmul ↦
          right_ne_zero_of_mul (hmul.symm ▸ hm)
        have hih := ih d.2 hd2
        have hTd : T d = (fun I : Ideal (𝓞 K) ↦ p.asIdeal ^ hex.choose * I) ''
            {I : Ideal (𝓞 K) | absNorm I = d.2 ∧ ∀ r : HeightOneSpectrum (𝓞 K), r.asIdeal ∣ I → r ∈ s} := by
          simp only [T, hd, hex, and_self, ↓reduceDIte]
        rw [hTd]
        have hinj : Function.Injective (fun I : Ideal (𝓞 K) ↦ p.asIdeal ^ hex.choose * I) := by
          intro I₁ I₂ h
          exact mul_left_cancel₀ (pow_ne_zero _ p.ne_bot) h
        rw [Set.ncard_image_of_injective _ hinj]
        exact hih
      · have hζp : ζ p d.1 = 0 := by
          rw [ArithmeticFunction.ofPowerSeries_apply hqp, Function.extend_apply' _ _ _ hex, Pi.zero_apply]
        rw [hζp, zero_mul]
        exact Nat.zero_le _
    have hsub : ∀ d ∈ m.divisorsAntidiagonal, T d ⊆ S_new := by
      intro d hd I hI
      by_cases hex : ∃ k : ℕ, absNorm p.asIdeal ^ k = d.1
      · simp only [T, hd, hex, and_self, ↓reduceDIte, Set.mem_image] at hI
        obtain ⟨J, ⟨hJnorm, hJsmooth⟩, rfl⟩ := hI
        set k := hex.choose
        have hk : absNorm p.asIdeal ^ k = d.1 := hex.choose_spec
        refine ⟨?_, ?_⟩
        · rw [map_mul, map_pow, hk, hJnorm, (Nat.mem_divisorsAntidiagonal.mp hd).1]
        · intro r hr
          rcases (Ideal.prime_of_isPrime r.ne_bot r.isPrime).dvd_or_dvd hr with h1 | h2
          · have hpr : r.asIdeal ∣ p.asIdeal :=
              (Ideal.prime_of_isPrime r.ne_bot r.isPrime).dvd_of_dvd_pow h1
            have heq : r = p := HeightOneSpectrum.ext
              (p.isMaximal.eq_of_le r.isPrime.ne_top (Ideal.le_of_dvd hpr)).symm
            rw [heq]
            exact Finset.mem_insert_self p s
          · exact Finset.mem_insert_of_mem (hJsmooth r h2)
      · simp [T, hex] at hI
    have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint T := by
      intro d₁ hd₁ d₂ hd₂ hne
      change Disjoint (T d₁) (T d₂)
      rw [Set.disjoint_left]
      intro I hI₁ hI₂
      by_cases hex₁ : ∃ k : ℕ, absNorm p.asIdeal ^ k = d₁.1
      · by_cases hex₂ : ∃ k : ℕ, absNorm p.asIdeal ^ k = d₂.1
        · simp only [T, Finset.mem_coe.mp hd₁, hex₁, and_self, ↓reduceDIte, Set.mem_image] at hI₁
          simp only [T, Finset.mem_coe.mp hd₂, hex₂, and_self, ↓reduceDIte, Set.mem_image] at hI₂
          obtain ⟨J₁, ⟨hJ₁n, hJ₁s⟩, hEq₁⟩ := hI₁
          obtain ⟨J₂, ⟨hJ₂n, hJ₂s⟩, hEq₂⟩ := hI₂
          set k₁ := hex₁.choose
          set k₂ := hex₂.choose
          have hk₁ : absNorm p.asIdeal ^ k₁ = d₁.1 := hex₁.choose_spec
          have hk₂ : absNorm p.asIdeal ^ k₂ = d₂.1 := hex₂.choose_spec
          have hEq : p.asIdeal ^ k₁ * J₁ = p.asIdeal ^ k₂ * J₂ := hEq₁.trans hEq₂.symm
          have hnot₁ : ¬ p.asIdeal ∣ J₁ := fun hdvd ↦ hp (hJ₁s p hdvd)
          have hnot₂ : ¬ p.asIdeal ∣ J₂ := fun hdvd ↦ hp (hJ₂s p hdvd)
          have hk_eq : k₁ = k₂ := by
            by_contra hk_ne
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
              have hEq' : p.asIdeal ^ k₁ * J₁ = p.asIdeal ^ k₁ * (p.asIdeal ^ (t + 1) * J₂) := by
                rw [hEq, ht, Nat.add_assoc, pow_add, mul_assoc]
              have hcancel := mul_left_cancel₀ (pow_ne_zero k₁ p.ne_bot) hEq'
              exact hnot₁ ⟨p.asIdeal ^ t * J₂, by rw [hcancel, pow_succ', mul_assoc]⟩
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hgt
              have hEq' : p.asIdeal ^ k₂ * (p.asIdeal ^ (t + 1) * J₁) = p.asIdeal ^ k₂ * J₂ := by
                rw [← mul_assoc, ← pow_add, ← Nat.add_assoc, ← ht, hEq]
              have hcancel := mul_left_cancel₀ (pow_ne_zero k₂ p.ne_bot) hEq'
              exact hnot₂ ⟨p.asIdeal ^ t * J₁, by rw [← hcancel, pow_succ', mul_assoc]⟩
          have hd1_eq : d₁.1 = d₂.1 := by rw [← hk₁, ← hk₂, hk_eq]
          have hd1_ne : d₁.1 ≠ 0 := by rw [← hk₁]; positivity
          have hd2_eq : d₁.2 = d₂.2 := by
            have h1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_coe.mp hd₁)).1
            have h2 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_coe.mp hd₂)).1
            rw [hd1_eq] at h1
            exact mul_left_cancel₀ (hd1_eq ▸ hd1_ne) (h1.trans h2.symm)
          exact hne (Prod.ext hd1_eq hd2_eq)
        · simp [T, hex₂] at hI₂
      · simp [T, hex₁] at hI₁
    calc
      ∑ d ∈ m.divisorsAntidiagonal, ζ p d.1 * (∏ r ∈ s, ζ r) d.2
          ≤ ∑ d ∈ m.divisorsAntidiagonal, (T d).ncard := Finset.sum_le_sum hterm
      _ = (⋃ d ∈ m.divisorsAntidiagonal, T d).ncard :=
          (ncard_biUnion_finset_of_disjoint m.divisorsAntidiagonal T hdisj
            (fun d hd ↦ hfin_new.subset (hsub d hd))).symm
      _ ≤ S_new.ncard := Set.ncard_le_ncard (Set.iUnion₂_subset hsub) hfin_new

private lemma LFunction_apply_one {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) :
    E.LFunction 1 = 1 := by
  let q (p : HeightOneSpectrum (𝓞 K)) := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))
  have hq : q = fun p : HeightOneSpectrum (𝓞 K) ↦ absNorm p.asIdeal :=
    funext fun p ↦ residueField_card_eq_absNorm p
  have : Northcott q := hq ▸ northcott_absNorm_heightOneSpectrum
  have hconst : ∀ p : HeightOneSpectrum (𝓞 K),
      ((E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)).constantCoeff = 1 :=
    fun p ↦ localPowerSeries_constantCoeff _
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q
    (fun p ↦ (E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K))
    hconst 1
  obtain ⟨s, hs⟩ := hev.exists
  change (∏ p ∈ s, (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)) 1 =
      E.LFunction 1 at hs
  rw [← hs]
  clear hs hev
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
      Finset.sum_singleton, ih, mul_one]
    exact (ArithmeticFunction.ofPowerSeries_apply_one _ _).trans (hconst p)

private lemma LFunction_abs_le {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) :
    ∀ n : ℕ, n ≠ 0 →
      |E.LFunction n| ≤ (n : ℤ) ^ 3 * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℤ) := by
  classical
  let q (p : HeightOneSpectrum (𝓞 K)) := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))
  have hq : ∀ p, q p = absNorm p.asIdeal := residueField_card_eq_absNorm
  have : Northcott q := (funext hq) ▸ northcott_absNorm_heightOneSpectrum
  let f (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
    (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  let ζ (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℕ :=
    ArithmeticFunction.ofPowerSeries (absNorm p.asIdeal) (PowerSeries.mk fun _ ↦ (1 : ℕ))
  have hconst : ∀ p : HeightOneSpectrum (𝓞 K),
      ((E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)).constantCoeff = 1 :=
    fun p ↦ localPowerSeries_constantCoeff _
  have hpoint : ∀ p : HeightOneSpectrum (𝓞 K), ∀ m : ℕ,
      |f p m| ≤ (m : ℤ) ^ 3 * (ζ p m : ℤ) := by
    intro p m
    have hqp : 1 < absNorm p.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm p
    have hqp' : 1 < q p := (hq p).symm ▸ hqp
    by_cases hex : ∃ k : ℕ, absNorm p.asIdeal ^ k = m
    · obtain ⟨k, rfl⟩ := hex
      have hζm : ζ p (absNorm p.asIdeal ^ k) = 1 := by
        rw [ArithmeticFunction.ofPowerSeries_apply_pow hqp, PowerSeries.coeff_mk]
      have hfm : f p (absNorm p.asIdeal ^ k) =
          ((E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)).coeff k := by
        change ArithmeticFunction.ofPowerSeries (q p) _ (absNorm p.asIdeal ^ k) = _
        rw [← hq p, ArithmeticFunction.ofPowerSeries_apply_pow hqp']
      rw [hfm, hζm, Nat.cast_one, mul_one]
      have hb := localPowerSeries_coeff_bound (E.baseChange (p.adicCompletion K)) hqp' k
      rw [residueField_card_eq_absNorm p] at hb
      simpa only [Nat.cast_pow, ← pow_mul, mul_comm 3 k] using hb
    · have hfm : f p m = 0 := by
        change ArithmeticFunction.ofPowerSeries (q p) _ m = 0
        rw [ArithmeticFunction.ofPowerSeries_apply hqp', Function.extend_apply', Pi.zero_apply]
        simpa only [hq p] using hex
      rw [hfm, abs_zero]
      positivity
  have hprod : ∀ s : Finset (HeightOneSpectrum (𝓞 K)), ∀ m : ℕ,
      |(∏ p ∈ s, f p) m| ≤ (m : ℤ) ^ 3 * ((∏ p ∈ s, ζ p) m : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty, Finset.prod_empty]
      by_cases h1 : m = 1
      · subst h1; simp
      · simp [ArithmeticFunction.one_apply_ne h1]
    | @insert p s hp ih =>
      intro m
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ArithmeticFunction.mul_apply,
        ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.mul_sum]
      calc
        |∑ d ∈ m.divisorsAntidiagonal, f p d.1 * (∏ r ∈ s, f r) d.2|
            ≤ ∑ d ∈ m.divisorsAntidiagonal, |f p d.1 * (∏ r ∈ s, f r) d.2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ d ∈ m.divisorsAntidiagonal, |f p d.1| * |(∏ r ∈ s, f r) d.2| := by
              simp_rw [abs_mul]
        _ ≤ ∑ d ∈ m.divisorsAntidiagonal,
              ((d.1 : ℤ) ^ 3 * (ζ p d.1 : ℤ)) * ((d.2 : ℤ) ^ 3 * ((∏ r ∈ s, ζ r) d.2 : ℤ)) := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              gcongr
              · exact hpoint p d.1
              · exact ih d.2
        _ = ∑ d ∈ m.divisorsAntidiagonal, (m : ℤ) ^ 3 * (ζ p d.1 * (∏ r ∈ s, ζ r) d.2 : ℕ) := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              have hdm : (d.1 : ℤ) * (d.2 : ℤ) = (m : ℤ) := by
                exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1
              push_cast
              calc
                (d.1 : ℤ) ^ 3 * (ζ p d.1 : ℤ) * ((d.2 : ℤ) ^ 3 * ((∏ r ∈ s, ζ r) d.2 : ℤ))
                    = ((d.1 : ℤ) * (d.2 : ℤ)) ^ 3 * ((ζ p d.1 : ℤ) * ((∏ r ∈ s, ζ r) d.2 : ℤ)) := by ring
                _ = (m : ℤ) ^ 3 * ((ζ p d.1 : ℤ) * ((∏ r ∈ s, ζ r) d.2 : ℤ)) := by rw [hdm]
  intro n hn
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q
    (fun p ↦ (E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K))
    hconst n
  obtain ⟨s, hs⟩ := hev.exists
  change (∏ p ∈ s, f p) n = E.LFunction n at hs
  rw [← hs]
  refine (hprod s n).trans ?_
  have hle1 := card_smooth_ideals_le s n hn
  have hle2 : ({I : Ideal (𝓞 K) | absNorm I = n ∧
      ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ s}).ncard ≤
      ({I : Ideal (𝓞 K) | absNorm I = n}).ncard :=
    Set.ncard_le_ncard (fun _ h ↦ h.1) (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n)
  have hle : (∏ p ∈ s, ζ p) n ≤ Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
    hle1.trans hle2
  gcongr

private lemma card_ideals_absNorm_eq_le_linear (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) ≤ C * n := by
  have ht := NumberField.Ideal.tendsto_norm_le_div_atTop K
  set L : ℝ := (2 ^ NumberField.InfinitePlace.nrRealPlaces K *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      NumberField.Units.regulator K * NumberField.classNumber K) /
      (NumberField.Units.torsionOrder K * Real.sqrt |NumberField.discr K|)
  have hev : ∀ᶠ s : ℝ in atTop,
      (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ s} : ℝ) / s < L + 1 :=
    ht.eventually (gt_mem_nhds (lt_add_one L))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  set N : ℕ := max 1 (Nat.ceil M)
  let B : ℝ := Finset.sup' (Finset.Icc 1 N) (by simp [N])
    (fun k ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ))
  refine ⟨max (L + 1) B, fun n hn ↦ ?_⟩
  by_cases hle : n ≤ N
  · have hmem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, hle⟩
    have h1 : (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) ≤ B :=
      Finset.le_sup' (fun k ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) hmem
    have h1' : (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) ≤ max (L + 1) B :=
      h1.trans (le_max_right _ _)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hB0 : 0 ≤ max (L + 1) B := by
      refine le_trans ?_ (le_max_right _ _)
      exact le_trans (Nat.cast_nonneg _)
        (Finset.le_sup' (fun k ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) hmem)
    nlinarith
  · have hMle : M ≤ (n : ℝ) := by
      have : Nat.ceil M ≤ n := (le_max_right 1 (Nat.ceil M)).trans (le_of_not_ge hle)
      exact (Nat.le_ceil M).trans (by exact_mod_cast this)
    have hdiv := hM n hMle
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hsub : Nat.card {I : Ideal (𝓞 K) // absNorm I = n} ≤
        Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ (n : ℝ)} := by
      have : Finite {I : Ideal (𝓞 K) // absNorm I ≤ n} :=
        (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).to_subtype
      have : Finite {I : Ideal (𝓞 K) // absNorm I ≤ (n : ℝ)} :=
        Finite.of_injective
          (f := fun x : {I : Ideal (𝓞 K) // absNorm I ≤ (n : ℝ)} ↦
            (⟨x.1, by exact_mod_cast x.2⟩ : {I : Ideal (𝓞 K) // absNorm I ≤ n}))
          (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
      refine Nat.card_le_card_of_injective
        (f := fun x : {I : Ideal (𝓞 K) // absNorm I = n} ↦
          (⟨x.1, by exact_mod_cast x.2.le⟩ : {I : Ideal (𝓞 K) // absNorm I ≤ (n : ℝ)})) ?_
      intro a b h
      exact Subtype.ext (by simpa using congrArg Subtype.val h)
    have hlt : (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ (n : ℝ)} : ℝ) < (L + 1) * n :=
      (div_lt_iff₀ hnpos).mp hdiv
    have hsubR : (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) ≤
        (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ (n : ℝ)} : ℝ) := by exact_mod_cast hsub
    exact (hsubR.trans hlt.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnpos.le)

theorem main_proof :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1.H1 := by
  intro K _ _ _ E _ L hL htop
  obtain ⟨C, hC⟩ := card_ideals_absNorm_eq_le_linear K
  let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have hf_bound : ∃ C' : ℝ, ∀ n ≠ 0, ‖f n‖ ≤ C' * (n : ℝ) ^ (4 : ℝ) := by
    refine ⟨C, fun n hn ↦ ?_⟩
    have h1 := LFunction_abs_le E n hn
    have h2 := hC n hn
    have hnorm : ‖f n‖ = (|E.LFunction n| : ℝ) := by
      simp only [f, Complex.norm_intCast]
    rw [hnorm]
    have h1R : (|E.LFunction n| : ℝ) ≤
        (n : ℝ) ^ 3 * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := by
      exact_mod_cast h1
    calc
      (|E.LFunction n| : ℝ)
          ≤ (n : ℝ) ^ 3 * (C * (n : ℝ)) := h1R.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C * (n : ℝ) ^ (4 : ℕ) := by ring
      _ = C * (n : ℝ) ^ (4 : ℝ) := by norm_cast
  have habs : LSeries.abscissaOfAbsConv f < ⊤ :=
    (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hf_bound).trans_lt
      (by rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, ← EReal.coe_add]; exact EReal.coe_lt_top _)
  have htend : Tendsto (fun x : ℝ ↦ LSeries f x) atTop (𝓝 1) := by
    have h0 := LSeries.tendsto_cpow_mul_atTop (f := f) (n := 0) (fun m hm ↦ by
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst this
      simp [f]) habs
    have hf1 : f 1 = 1 := by
      simp [f, LFunction_apply_one]
    rw [zero_add, hf1] at h0
    simpa only [Nat.cast_zero, zero_add, Complex.one_cpow, one_mul] using h0
  have hne : ∀ᶠ x : ℝ in atTop, LSeries f x ≠ 0 :=
    htend.eventually (isOpen_ne.mem_nhds one_ne_zero)
  rw [Filter.eventually_atTop] at hne
  obtain ⟨R, hR⟩ := hne
  let z : ℂ := ((max R 2 : ℝ) : ℂ)
  have htop_z : meromorphicOrderAt L z = ⊤ := by
    by_contra hz
    exact (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨z, hz⟩ 1) htop
  have hzero_z : L =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp htop_z
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hzero_z
  obtain ⟨ε, hε, hε_zero⟩ := hzero_z
  let x : ℝ := max R 2 + ε / 2
  have hx_ne : (x : ℂ) ≠ z := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, x, z] at hre
    linarith
  have hx_dist : dist (x : ℂ) z < ε := by
    rw [Complex.dist_eq]
    have : (x : ℂ) - z = ((ε / 2 : ℝ) : ℂ) := by
      simp only [x, z, Complex.ofReal_add]
      ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hLx_zero : L x = 0 := hε_zero hx_dist hx_ne
  have hLx_eq : L x = LSeries f x := by
    have hre : 3 / 2 < (x : ℂ).re := by
      simp only [Complex.ofReal_re, x]
      have : (2 : ℝ) ≤ max R 2 := le_max_right R 2
      linarith
    exact hL.2 x hre
  have hLx_ne : LSeries f x ≠ 0 := hR x (by
    dsimp only [x]
    have : R ≤ max R 2 := le_max_left R 2
    linarith)
  exact hLx_ne (hLx_eq.symm.trans hLx_zero)

end WeakBSDH1Proof

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1.H1 :=
  WeakBSDH1Proof.main_proof
