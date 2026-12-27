-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Localization
public import HubbardSurface.Sec3Few

/-! Energy bounds extracted from HubbardSurface.Sec5Main of the preceding surface energy paper. -/
@[expose] public section

noncomputable section

namespace HubbardSurface.Sec5Main

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardCoexistence.Phys (Conf)
open HubbardSurface.Sec1 HubbardSurface.Sec3 HubbardSurface.Sec4 HubbardSurface.Sec5
open HubbardSurface.Sec6 HubbardSurface.CellMeas
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal
private lemma rpow_subadditive_sum_pos {ι : Type*} (s : Finset ι) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ θ ≤ ∑ i ∈ s, (f i) ^ θ := by
  by_cases hsum0 : ∑ i ∈ s, f i = 0
  · rw [hsum0, Real.zero_rpow hθ0.ne']
    exact Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) θ
  · have hSpos : 0 < ∑ i ∈ s, f i :=
      lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hsum0)
    have h1 : ∑ i ∈ s, f i / (∑ j ∈ s, f j) ≤ ∑ i ∈ s, (f i / (∑ j ∈ s, f j)) ^ θ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hfi_nn : 0 ≤ f i / (∑ j ∈ s, f j) := div_nonneg (hf i hi) hSpos.le
      have hfi_le1 : f i / (∑ j ∈ s, f j) ≤ 1 := by
        rw [div_le_one hSpos]
        exact Finset.single_le_sum hf hi
      have h := Real.rpow_le_rpow_of_exponent_ge' hfi_nn hfi_le1 hθ0.le hθ1
      rwa [Real.rpow_one] at h
    have hsum1 : ∑ i ∈ s, f i / (∑ j ∈ s, f j) = 1 := by
      rw [← Finset.sum_div, div_self hSpos.ne']
    rw [hsum1] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hSpos.le θ)
    rw [one_mul, Finset.sum_mul] at hmul
    refine hmul.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    rw [Real.div_rpow (hf i hi) hSpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSpos θ).ne']

/-! ## Proposition 4.2 (`prop:box`) instantiated with Proposition 3.1 (`Sec3Few`) -/

theorem proposition_4_2 (d : Dim) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M ζ : ℝ), 1 ≤ M → 0 < ζ → ζ < 1 →
        ∃ R₀ : ℝ, 0 < R₀ ∧
          ∀ (U : ℝ), 0 < U → R₀ ≤ polaronR d U →
            let q := ⌈M * polaronR d U⌉₊
            ∀ (Q : Box d.toNat), (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
              ∀ n : ℕ, 1 ≤ n → n ≤ Q.sites.card →
                kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
                  polaronR d U ^ 2 *
                    (boxEnergy Q (exchangeJ U) n +
                      exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) := by
  obtain ⟨c₂, hc₂, hfew⟩ := Sec3.proposition_3_1 d
  exact ⟨c₂, hc₂, Sec4.proposition_4_2_of_few d c₂ hc₂ hfew⟩

/-! ## Helper: `boxEnergy Q J n ≤ stateExpect (boxHamiltonian Q J n) σ` -/

private lemma boxEnergy_le_stateExpect {d : ℕ} (Q : Box d) (J : ℝ) (n : ℕ)
    (σ : Module.End ℂ (Fock (↥Q.sites × Fin 2)))
    (hpos : σ.IsPositive) (htr : LinearMap.trace ℂ _ σ = 1)
    (hsupp : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Q.sites.card - n)) :
    boxEnergy Q J n ≤ stateExpect (boxHamiltonian Q J n) σ := by
  obtain ⟨k, w, ψ, hw, hw1, hψ, hdec⟩ := CellMeas.density_spectral_decomp hpos htr hsupp
  rw [hdec, CellMeas.stateExpect_sum_real_smul]
  have hbdd : BddBelow {r : ℝ | ∃ φ : Fock (↥Q.sites × Fin 2),
      φ ∈ projectedSpace ↥Q.sites ⊓ electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) ∧
      ‖φ‖ = 1 ∧ r = (⟪φ, boxHamiltonian Q J n φ⟫_ℂ).re} := by
    refine ⟨-‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖, ?_⟩
    rintro r ⟨φ, _, hφ1, rfl⟩
    have h1 : |(⟪φ, boxHamiltonian Q J n φ⟫_ℂ).re| ≤
        ‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖ := by
      calc |(⟪φ, boxHamiltonian Q J n φ⟫_ℂ).re|
          ≤ ‖⟪φ, boxHamiltonian Q J n φ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖boxHamiltonian Q J n φ‖ := norm_inner_le_norm _ _
        _ ≤ ‖φ‖ * (‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left
              ((LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)).le_opNorm φ) (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap (boxHamiltonian Q J n)‖ := by rw [hφ1]; ring
    exact neg_le_of_abs_le h1
  calc boxEnergy Q J n = (∑ i, w i) * boxEnergy Q J n := by rw [hw1, one_mul]
    _ = ∑ i, w i * boxEnergy Q J n := Finset.sum_mul _ _ _
    _ ≤ ∑ i, w i * stateExpect (boxHamiltonian Q J n) (HubbardCoexistence.Phys.pureOp (ψ i)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        rw [CellMeas.stateExpect_pureOp]
        exact csInf_le hbdd ⟨ψ i, (hψ i).2, (hψ i).1, rfl⟩

/-! ## Helper: `R^2 * J * q^{d-1}` and `R^2 / (w * q)` bounds -/

private lemma polaronR_sq_mul_J_eq (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ 2 * exchangeJ U = (polaronR d U ^ d.toNat)⁻¹ := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hR : 0 < polaronR d U := polaronR_pos d hU
  have hd2 : d.toReal + 2 ≠ 0 := by have := dim_toReal_pos d; linarith
  have hJ_eq : exchangeJ U = polaronR d U ^ (-(d.toReal + 2)) := by
    unfold polaronR
    rw [← Real.rpow_mul hJ.le]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by field_simp [hd2]
    rw [hexp, Real.rpow_one]
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  rw [hJ_eq, ← Real.rpow_natCast (polaronR d U) 2, ← Real.rpow_add hR]
  have hexp2 : ((2 : ℕ) : ℝ) + -(d.toReal + 2) = -(d.toNat : ℝ) := by rw [hnat]; push_cast; ring
  rw [hexp2, Real.rpow_neg hR.le, Real.rpow_natCast]

private lemma U_eq_four_polaronR_pow (d : Dim) {U : ℝ} (hU : 0 < U) :
    U = 4 * polaronR d U ^ (d.toReal + 2) := by
  unfold polaronR exchangeJ
  rw [← Real.rpow_mul (div_nonneg (by norm_num) hU.le)]
  have hd2 : d.toReal + 2 ≠ 0 := by have := dim_toReal_pos d; linarith
  have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by field_simp [hd2]
  rw [hexp, Real.rpow_neg_one, inv_div]; field_simp

private lemma polaronR_sq_mul_J_mul_q_pow_le (d : Dim) {U M : ℝ} (hU : 0 < U)
    (hM : 1 ≤ M) (hR1 : 1 ≤ polaronR d U) :
    polaronR d U ^ 2 * exchangeJ U * (⌈M * polaronR d U⌉₊ : ℝ) ^ (d.toNat - 1) ≤
      (2 * M) ^ (d.toNat - 1) / polaronR d U := by
  have hR_pos : 0 < polaronR d U := lt_of_lt_of_le zero_lt_one hR1
  have hq_le : (⌈M * polaronR d U⌉₊ : ℝ) ≤ 2 * M * polaronR d U := by
    have h1 : (⌈M * polaronR d U⌉₊ : ℝ) < M * polaronR d U + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  rw [polaronR_sq_mul_J_eq d hU]
  have hpow : (⌈M * polaronR d U⌉₊ : ℝ) ^ (d.toNat - 1) ≤ (2 * M * polaronR d U) ^ (d.toNat - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le _
  have hRsplit : polaronR d U ^ d.toNat = polaronR d U ^ (d.toNat - 1) * polaronR d U := by
    cases d <;> simp [Dim.toNat, pow_succ]
  calc (polaronR d U ^ d.toNat)⁻¹ * (⌈M * polaronR d U⌉₊ : ℝ) ^ (d.toNat - 1)
      ≤ (polaronR d U ^ d.toNat)⁻¹ * (2 * M * polaronR d U) ^ (d.toNat - 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * M) ^ (d.toNat - 1) / polaronR d U := by
        rw [mul_pow, hRsplit]; field_simp [hR_pos.ne']

/-! ## Equation (5.x / `eq:sumboxes`): Localization + Box Lower Bound Master Inequality -/

/-- Master box-sum inequality (`eq:sumboxes`) combining Proposition 5.1 (at `t = w`) with
Proposition 4.2 on an arbitrary projected `h`-hole state `ρ`, for any `M ≥ 1`, `0 < ζ_box < 1`,
`q = ⌈M R⌉₊`, and `1 ≤ w ≤ q`. -/
lemma localized_sum_boxes_lower (d : Dim) :
    ∃ (c₂ C_loc : ℝ), 0 < c₂ ∧ 0 < C_loc ∧
      ∀ (M ζ_box : ℝ), 1 ≤ M → 0 < ζ_box → ζ_box < 1 →
        ∃ R₀ : ℝ, 1 ≤ R₀ ∧
          ∀ (L h w : ℕ) [NeZero L] (U : ℝ)
            (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
            IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
            let R := polaronR d U
            let q := ⌈M * R⌉₊
            1 ≤ w → w ≤ q → 2 * q < L →
            1 ≤ h → h ≤ torusSites d L →
            ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
            LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            ∃ (K_box M_loc : ℕ)
              (p_loc : Fin M_loc → ℝ)
              (n_box : Fin M_loc → Fin K_box → ℕ),
              (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
              (∀ α, ∑ b, n_box α b ≤ h) ∧
              (∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) ≤
                C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ)) ∧
              (∀ H : ℝ,
                expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρ ≤
                  ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
                    ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ))) ∧
              (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                  (kappaConst d * (n_box α b : ℝ) +
                    c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) -
                (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R +
                  C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ))) * (h : ℝ) ≤
                R ^ 2 * stateDopingY d L U h ρ) := by
  obtain ⟨c₂, hc₂, hprop42⟩ := proposition_4_2 d
  obtain ⟨C_loc, hCloc, hprop51⟩ := proposition_5_1_core d
  refine ⟨c₂, C_loc, hc₂, hCloc, fun M ζ_box hM hζ0 hζ1 => ?_⟩
  obtain ⟨R₁, hR₁, hbox⟩ := hprop42 M ζ_box hM hζ0 hζ1
  refine ⟨max 1 R₁, le_max_left _ _, ?_⟩
  intro L h w _ U ρ hL hU hR_ge R q hw hwq h2q hh1 hhN hpos htr hsupp
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR_ge
  have hRR₁ : R₁ ≤ R := (le_max_right _ _).trans hR_ge
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  obtain ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, hQ, hp0, hp1, hnsum, hnQ, hσ, hdrop, hiso, henergy, _⟩ :=
    hprop51 L q w w h U hL hU hw le_rfl hwq h2q hh1 hhN ρ hpos htr hsupp
  refine ⟨K_box, M_loc, p_loc, n_box, hp0, hp1, hnsum, hdrop, hiso, ?_⟩
  have hmul_en := mul_le_mul_of_nonneg_left henergy (sq_nonneg R)
  have hterm : ∀ α : Fin M_loc,
      ∑ b with 1 ≤ n_box α b,
        (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) -
        (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) ≤
      R ^ 2 * ∑ b with 1 ≤ n_box α b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
    intro α
    rw [Finset.mul_sum]
    have hpt : ∀ b ∈ Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b),
        (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal) -
          ζ_box * (n_box α b : ℝ) -
          C_loc * ((2 * M) ^ (d.toNat - 1) / R)) ≤
        R ^ 2 * (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
      intro b hb
      have hnb1 : 1 ≤ n_box α b := (Finset.mem_filter.mp hb).2
      have h42 := hbox U hU hRR₁ (Q b) (hQ b) (n_box α b) hnb1 (hnQ α b)
      have hEn_le := boxEnergy_le_stateExpect (Q b) (exchangeJ U) (n_box α b) (σ_box α b)
        (hσ α b hnb1).1 (hσ α b hnb1).2.1 (hσ α b hnb1).2.2
      have hbdry := polaronR_sq_mul_J_mul_q_pow_le d hU hM hR1
      have h1 : R ^ 2 * (boxEnergy (Q b) (exchangeJ U) (n_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ)) ≤
          R ^ 2 * (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
      have h2 : R ^ 2 * (C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
          C_loc * ((2 * M) ^ (d.toNat - 1) / R) := by
        have heq : R ^ 2 * (C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) =
            C_loc * (R ^ 2 * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hbdry hCloc.le
      linarith
    have hsum_pt := Finset.sum_le_sum hpt
    have hcard_occ : ((Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card : ℝ) ≤ (h : ℝ) := by
      have hnat : (Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card ≤ h := by
        calc (Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card
            = ∑ _b ∈ Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b), 1 := by simp
          _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b), n_box α b :=
              Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
          _ ≤ ∑ b : Fin K_box, n_box α b := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ h := hnsum α
      exact_mod_cast hnat
    have hnsum_le : (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) ≤ (h : ℝ) := by
      have hnat : ∑ b with 1 ≤ n_box α b, n_box α b ≤ h :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hnsum α)
      exact_mod_cast hnat
    have hsplit : ∑ b with 1 ≤ n_box α b,
        (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal) -
          ζ_box * (n_box α b : ℝ) - C_loc * ((2 * M) ^ (d.toNat - 1) / R)) =
      (∑ b with 1 ≤ n_box α b,
          (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal))) -
        ζ_box * (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) -
        C_loc * ((2 * M) ^ (d.toNat - 1) / R) *
          ((Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card : ℝ) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit] at hsum_pt
    have h3 : ζ_box * (∑ b with 1 ≤ n_box α b, (n_box α b : ℝ)) ≤ ζ_box * (h : ℝ) :=
      mul_le_mul_of_nonneg_left hnsum_le hζ0.le
    have h4 : C_loc * ((2 * M) ^ (d.toNat - 1) / R) *
        ((Finset.univ.filter (fun b : Fin K_box => 1 ≤ n_box α b)).card : ℝ) ≤
        C_loc * ((2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_occ (by positivity)
    linarith only [hsum_pt, h3, h4,
      show (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) =
        ζ_box * (h : ℝ) + C_loc * ((2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) by ring]
  have havg := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hterm α) (hp0 α)
  have havg_lhs : ∑ α, p_loc α * (∑ b with 1 ≤ n_box α b,
      (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) -
      (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ)) =
    (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
      (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal))) -
      (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have hrhs_eq : ∑ α, p_loc α * (R ^ 2 * ∑ b with 1 ≤ n_box α b,
      (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
        exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
        C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) =
      R ^ 2 * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
      (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
        exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
        C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
  rw [havg_lhs, hrhs_eq] at havg
  have hgrad_eq : R ^ 2 * (C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ))) =
      C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) * (h : ℝ) := by ring
  linarith only [havg, hmul_en, hgrad_eq,
    show R ^ 2 * ((∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) -
      C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ))) =
      R ^ 2 * (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) -
      R ^ 2 * (C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ))) by ring,
    show (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R +
      C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ))) * (h : ℝ) =
      (ζ_box + C_loc * (2 * M) ^ (d.toNat - 1) / R) * (h : ℝ) +
      C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) * (h : ℝ) by ring]

/-! ## Lower bound (1.2), Theorem 1.1, and Corollaries 1.2, 1.3, 1.6 -/

set_option maxHeartbeats 800000 in
/-- **Lower bound (1.2)** for both `X_h` and `Y_h`, for all `1 ≤ h ≤ N`. -/
theorem energy_lower_bound (d : Dim) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          ∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
            ∀ Z : ℝ, Z = torusX d L U h ∨ Z = torusY d L U h →
              kappaConst d * (h : ℝ) + c₀ * (h : ℝ) ^ (1 - 1 / d.toReal) - ζ * (h : ℝ) ≤
                polaronR d U ^ 2 * Z := by
  obtain ⟨c₂, C_loc, hc₂, hCloc, hboxes⟩ := localized_sum_boxes_lower d
  obtain ⟨U_cmp, C_cmp, hUcmp, hCcmp, hcmp⟩ := HubbardCoexistence.theorem_1_2_uniform_comparison d
  have hκ_pos := kappaConst_pos d
  have hd_ge2 : (2 : ℝ) ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd_pos := dim_toReal_pos d
  have hθ0 : 0 < 1 - 1 / d.toReal := by rw [sub_pos, div_lt_one hd_pos]; linarith
  have hθ1 : 1 - 1 / d.toReal ≤ 1 := by linarith [div_nonneg zero_le_one hd_pos.le]
  refine ⟨c₂, hc₂, fun ζ hζ => ?_⟩
  let ζ' : ℝ := min ζ (1 / 2)
  have hζ'0 : 0 < ζ' := lt_min hζ (by norm_num)
  have hζ'1 : ζ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hζ'_le : ζ' ≤ ζ := min_le_left _ _
  -- Choose `M ≥ 1` so `(κ_d + c₂) * 2 C_loc M^{-1/2} + C_loc M^{-3/2} ≤ ζ' / 4`
  let K_M : ℝ := 2 * (kappaConst d + c₂) * C_loc + C_loc
  have hKM_pos : 0 < K_M := by positivity
  let M : ℝ := max 4 ((4 * K_M / ζ') ^ 2)
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by linarith
  have hM_sqrt : 4 * K_M / ζ' ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact le_max_right _ _
  obtain ⟨R₁, hR₁, hbox_M⟩ := hboxes M (ζ' / 4) hM1 (by positivity) (by linarith)
  -- Choose `R_min` large enough for `R₁`, `R ≥ 2`, `C_loc (2M)^{d-1} / R ≤ ζ'/8`,
  -- `w ≤ q` (from `M^{1/2} R + 1 ≤ M R`), and `C_cmp R^{-2/(d+1)} ≤ ζ'/4`
  let R_min : ℝ := max R₁ (max 4 (max (8 * C_loc * (2 * M) ^ (d.toNat - 1) / ζ')
    ((4 * C_cmp / ζ') ^ ((d.toReal + 1) / 2) + 1)))
  have hRmin_pos : 0 < R_min := by positivity
  let U_ζ : ℝ := max U_cmp (4 * R_min ^ (d.toReal + 2))
  let C_ζ : ℝ := 4 * M + 2
  refine ⟨U_ζ, C_ζ, by positivity, by positivity, fun L _ U hL hU hLR h hh1 hhN Z hZ => ?_⟩
  have hU_cmp : U_cmp ≤ U := (le_max_left _ _).trans hU
  have hU_pos : 0 < U := lt_of_lt_of_le hUcmp hU_cmp
  set R := polaronR d U
  have hR_pos : 0 < R := polaronR_pos d hU_pos
  have hR_ge : R_min ≤ R := by
    have h1 : 4 * R_min ^ (d.toReal + 2) ≤ U := (le_max_right _ _).trans hU
    rw [U_eq_four_polaronR_pow d hU_pos] at h1
    have hpow : R_min ^ (d.toReal + 2) ≤ R ^ (d.toReal + 2) := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ (1 : ℝ) / (d.toReal + 2))
    rw [← Real.rpow_mul hRmin_pos.le, ← Real.rpow_mul hR_pos.le] at h2
    have hexp : (d.toReal + 2) * ((1 : ℝ) / (d.toReal + 2)) = 1 := by
      field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
    rwa [hexp, Real.rpow_one, Real.rpow_one] at h2
  have hR_R1 : R₁ ≤ R := (le_max_left _ _).trans hR_ge
  have hR_4 : 4 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
  have hR_bdry : 8 * C_loc * (2 * M) ^ (d.toNat - 1) / ζ' ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
  have hR_cmp : (4 * C_cmp / ζ') ^ ((d.toReal + 1) / 2) ≤ R := by
    have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
    linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  -- First prove the lower bound for `Y_h` with `3 * ζ' / 4`!
  have hY_lb : kappaConst d * (h : ℝ) + c₂ * (h : ℝ) ^ (1 - 1 / d.toReal) - (3 * ζ' / 4) * (h : ℝ) ≤
      R ^ 2 * torusY d L U h := by
    let q : ℕ := ⌈M * R⌉₊
    let w : ℕ := ⌈Real.sqrt M * R⌉₊
    have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hwq : w ≤ q := by
      refine Nat.ceil_mono ?_
      have hsq : Real.sqrt M ≤ M := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_right hsq hR_pos.le
    have h2qL : 2 * q < L := by
      have hq_lt : (q : ℝ) < M * R + 1 := Nat.ceil_lt_add_one (by positivity)
      have : (2 * q : ℝ) < (L : ℝ) := by dsimp only [C_ζ] at hLR; nlinarith
      exact_mod_cast this
    -- Pick a near-ground state `ρ` with `stateDopingY ρ ≤ torusY + (ζ'/8) h / R^2`
    have hδ : 0 < (ζ' / 8) * (h : ℝ) / R ^ 2 := by positivity
    obtain ⟨ρ, hpos, htr, hsupp, hρY⟩ :=
      CellMeas.exists_near_ground_pure d L h U ((ζ' / 8) * (h : ℝ) / R ^ 2) hhN hδ
    obtain ⟨K_box, M_loc, p_loc, n_box, hp0, hp1, hnsum, hdrop, _, hsum_lb⟩ :=
      hbox_M L h w U ρ hL hU_pos hR_R1 hw1 hwq h2qL hh1 hhN hpos htr hsupp
    -- Concavity: `∑_{n ≥ 1} n^{1 - 1/d} ≥ (∑ n)^{1 - 1/d} ≥ (∑ n) * h^{-1/d}`
    have hsurf_alpha : ∀ α : Fin M_loc,
        (∑ b, (n_box α b : ℝ)) * (h : ℝ) ^ (-(1 / d.toReal)) ≤
          ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal) := by
      intro α
      set S_α : ℝ := ∑ b, (n_box α b : ℝ)
      have hS_nn : 0 ≤ S_α := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hS_le : S_α ≤ (h : ℝ) := by dsimp only [S_α]; exact_mod_cast hnsum α
      have hS_eq : ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) = S_α := by
        dsimp only [S_α]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
        have h0 : n_box α b = 0 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega
        simp [h0]
      have h1 : S_α ^ (1 - 1 / d.toReal) ≤
          ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) ^ (1 - 1 / d.toReal) := by
        rw [← hS_eq]
        exact rpow_subadditive_sum_pos _ hθ0 hθ1 _ (fun _ _ => Nat.cast_nonneg _)
      have h2 : S_α * (h : ℝ) ^ (-(1 / d.toReal)) ≤ S_α ^ (1 - 1 / d.toReal) := by
        by_cases hS0 : S_α = 0
        · rw [hS0, zero_mul, Real.zero_rpow hθ0.ne']
        · have hSpos : 0 < S_α := lt_of_le_of_ne hS_nn (Ne.symm hS0)
          have hpow : (h : ℝ) ^ (-(1 / d.toReal)) ≤ S_α ^ (-(1 / d.toReal)) := by
            rw [Real.rpow_neg hh_pos.le, Real.rpow_neg hSpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hSpos _)
              (Real.rpow_le_rpow hSpos.le hS_le (by positivity))
          calc S_α * (h : ℝ) ^ (-(1 / d.toReal))
              ≤ S_α * S_α ^ (-(1 / d.toReal)) := mul_le_mul_of_nonneg_left hpow hSpos.le
            _ = S_α ^ (1 : ℝ) * S_α ^ (-(1 / d.toReal)) := by rw [Real.rpow_one]
            _ = S_α ^ (1 - 1 / d.toReal) := by rw [← Real.rpow_add hSpos, sub_eq_add_neg]
      exact h2.trans h1
    have hsum_all_eq : ∀ α, ∑ b with 1 ≤ n_box α b, (n_box α b : ℝ) = ∑ b, (n_box α b : ℝ) := by
      intro α; refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
      have : n_box α b = 0 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega
      simp [this]
    -- Combine with `E(h - S) ≤ C_loc (w/q) h ≤ 2 C_loc M^{-1/2} h`
    have hw_div_q : (w : ℝ) / (q : ℝ) ≤ 2 / Real.sqrt M := by
      have hw_lt : (w : ℝ) < Real.sqrt M * R + 1 := Nat.ceil_lt_add_one (by positivity)
      have hq_ge : M * R ≤ (q : ℝ) := Nat.le_ceil _
      have hsqM : 1 ≤ Real.sqrt M := by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith only [hM4]
      have hw_le2 : (w : ℝ) ≤ 2 * Real.sqrt M * R := by nlinarith only [hw_lt, hsqM, hR_4]
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
      rw [div_le_div_iff₀ hq_pos (Real.sqrt_pos.mpr (by positivity))]
      have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by positivity)
      nlinarith only [hw_le2, hq_ge, hsq, hsqM, hR_4]
    have hR2_div_wq : R ^ 2 / ((w : ℝ) * (q : ℝ)) ≤ 1 / (M * Real.sqrt M) := by
      have hw_ge : Real.sqrt M * R ≤ (w : ℝ) := Nat.le_ceil _
      have hq_ge : M * R ≤ (q : ℝ) := Nat.le_ceil _
      have hprod : M * Real.sqrt M * R ^ 2 ≤ (w : ℝ) * (q : ℝ) := by
        have := mul_le_mul hw_ge hq_ge (by positivity) (by positivity)
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hM_err : (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) +
        C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) ≤ ζ' / 4 := by
      have hinv1 : 1 / (M * Real.sqrt M) ≤ 1 / Real.sqrt M := by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
        nlinarith only [hM1, Real.sqrt_pos.mpr (show 0 < M by positivity)]
      have hle : (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) ≤ K_M / Real.sqrt M := by
        have h1 : (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) ≤
            (kappaConst d + c₂) * (C_loc * (2 / Real.sqrt M)) := by gcongr
        have h2 : C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) ≤ C_loc * (1 / Real.sqrt M) :=
          mul_le_mul_of_nonneg_left (hR2_div_wq.trans hinv1) hCloc.le
        have hkm : (kappaConst d + c₂) * (C_loc * (2 / Real.sqrt M)) + C_loc * (1 / Real.sqrt M) =
            K_M / Real.sqrt M := by dsimp only [K_M]; ring
        linarith only [h1, h2, hkm]
      have hK_le : K_M / Real.sqrt M ≤ ζ' / 4 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have := (div_le_iff₀ hζ'0).mp hM_sqrt
        linarith only [this]
      exact hle.trans hK_le
    have hbdry_err : C_loc * (2 * M) ^ (d.toNat - 1) / R ≤ ζ' / 8 := by
      rw [div_le_iff₀ hR_pos]
      have := (div_le_iff₀ hζ'0).mp hR_bdry
      linarith only [this]
    have hneg_le1 : (h : ℝ) ^ (-(1 / d.toReal)) ≤ 1 := by
      rw [Real.rpow_neg hh_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hh1) (by positivity))
    have hh_rpow : (h : ℝ) * (h : ℝ) ^ (-(1 / d.toReal)) = (h : ℝ) ^ (1 - 1 / d.toReal) := by
      conv_lhs => left; rw [← Real.rpow_one (h : ℝ)]
      rw [← Real.rpow_add hh_pos, sub_eq_add_neg]
    -- Lower bound the averaged sum
    have havg_ge : kappaConst d * (h : ℝ) + c₂ * (h : ℝ) ^ (1 - 1 / d.toReal) -
        (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) * (h : ℝ) ≤
        ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) := by
      have hpt : ∀ α : Fin M_loc,
          (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) * (∑ b, (n_box α b : ℝ)) ≤
          ∑ b with 1 ≤ n_box α b,
            (kappaConst d * (n_box α b : ℝ) + c₂ * (n_box α b : ℝ) ^ (1 - 1 / d.toReal)) := by
        intro α
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_all_eq α]
        have h1 := mul_le_mul_of_nonneg_left (hsurf_alpha α) hc₂.le
        linarith
      have hsum1 := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt α) (hp0 α)
      have hES : (h : ℝ) - C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ) ≤
          ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
        have hdiff : ∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
            (h : ℝ) - ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
        linarith
      have hcoeff_nn : 0 ≤ kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal)) := by positivity
      have hcoeff_le : kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal)) ≤ kappaConst d + c₂ := by
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hES hcoeff_nn
      have hrew_l : ∑ α, p_loc α * ((kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) *
          ∑ b, (n_box α b : ℝ)) =
          (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) *
            ∑ α, p_loc α * ∑ b, (n_box α b : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
      rw [hrew_l] at hsum1
      have h3 : (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) *
          (C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ)) ≤
          (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) * (h : ℝ) := by
        have hnn : 0 ≤ C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ) := by positivity
        nlinarith
      have h4 : (kappaConst d + c₂ * (h : ℝ) ^ (-(1 / d.toReal))) * (h : ℝ) =
          kappaConst d * (h : ℝ) + c₂ * (h : ℝ) ^ (1 - 1 / d.toReal) := by
        rw [add_mul, mul_assoc, mul_comm ((h : ℝ) ^ _), hh_rpow]
      linarith
    have hρY_scaled : R ^ 2 * stateDopingY d L U h ρ ≤ R ^ 2 * torusY d L U h + (ζ' / 8) * (h : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hρY (sq_nonneg R)
      have h2 : R ^ 2 * ((ζ' / 8) * (h : ℝ) / R ^ 2) = (ζ' / 8) * (h : ℝ) := by
        field_simp [hR_pos.ne']
      linarith
    have hR2wq_eq : C_loc * R ^ 2 / ((w : ℝ) * (q : ℝ)) = C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) := by ring
    rw [hR2wq_eq] at hsum_lb
    have hcomb : (ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
        C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) +
        (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ)))) * (h : ℝ) ≤
        (5 / 8 : ℝ) * ζ' * (h : ℝ) := by
      have h1 : ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) +
          (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) ≤ (5 / 8 : ℝ) * ζ' := by
        linarith only [hM_err, hbdry_err]
      exact mul_le_mul_of_nonneg_right h1 hh_pos.le
    linarith only [havg_ge, hsum_lb, hρY_scaled, hcomb,
      show (ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ))) +
          (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ)))) * (h : ℝ) =
        (ζ' / 4 + C_loc * (2 * M) ^ (d.toNat - 1) / R +
          C_loc * (R ^ 2 / ((w : ℝ) * (q : ℝ)))) * (h : ℝ) +
        (kappaConst d + c₂) * (C_loc * ((w : ℝ) / (q : ℝ))) * (h : ℝ) by ring]
  rcases hZ with rfl | rfl
  · -- `Z = torusX`: use `hcmp` (`|X_h - Y_h| ≤ C_cmp h U^{-2/(d+1)}`)
    have hXY := hcmp L U h hL hU_cmp hh1 hhN
    have hXge : torusY d L U h - C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ torusX d L U h := by
      linarith only [(abs_le.mp hXY).1]
    have hRU : R ^ 2 * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ R ^ (-(2 : ℝ) / (d.toReal + 1)) := by
      rw [U_eq_four_polaronR_pow d hU_pos,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le]
      have h4le : (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ 1 := by
        rw [show -(2 : ℝ) / (d.toReal + 1) = -(2 / (d.toReal + 1)) by ring, Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
      have hexp : 2 + (d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1)) = -(2 : ℝ) / (d.toReal + 1) := by
        field_simp [(show d.toReal + 1 ≠ 0 by linarith)]; ring
      calc R ^ 2 * ((4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * R ^ ((d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1))))
          = (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * (R ^ (2 : ℝ) * R ^ ((d.toReal + 2) * (-(2 : ℝ) / (d.toReal + 1)))) := by
            rw [Real.rpow_two]; ring
        _ = (4 : ℝ) ^ (-(2 : ℝ) / (d.toReal + 1)) * R ^ (-(2 : ℝ) / (d.toReal + 1)) := by
            rw [← Real.rpow_add hR_pos, hexp]
        _ ≤ 1 * R ^ (-(2 : ℝ) / (d.toReal + 1)) :=
            mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg hR_pos.le _)
        _ = R ^ (-(2 : ℝ) / (d.toReal + 1)) := one_mul _
    have hCcmp_err : C_cmp * R ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ ζ' / 4 := by
      have hpow := Real.rpow_le_rpow (by positivity) hR_cmp (by positivity : 0 ≤ (2 : ℝ) / (d.toReal + 1))
      rw [← Real.rpow_mul (by positivity)] at hpow
      have hexp : (d.toReal + 1) / 2 * (2 / (d.toReal + 1)) = 1 := by
        field_simp [(show d.toReal + 1 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one] at hpow
      rw [show -(2 : ℝ) / (d.toReal + 1) = -(2 / (d.toReal + 1)) by ring, Real.rpow_neg hR_pos.le]
      have hinv : (R ^ (2 / (d.toReal + 1)))⁻¹ ≤ (4 * C_cmp / ζ')⁻¹ := inv_anti₀ (by positivity) hpow
      calc C_cmp * (R ^ (2 / (d.toReal + 1)))⁻¹
          ≤ C_cmp * (4 * C_cmp / ζ')⁻¹ := mul_le_mul_of_nonneg_left hinv hCcmp.le
        _ = ζ' / 4 := by field_simp [hCcmp.ne', hζ'0.ne']
    have hmul := mul_le_mul_of_nonneg_left hXge (sq_nonneg R)
    have herr : R ^ 2 * (C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1))) ≤ (ζ' / 4) * (h : ℝ) := by
      calc R ^ 2 * (C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)))
          = C_cmp * (R ^ 2 * U ^ (-(2 : ℝ) / (d.toReal + 1))) * (h : ℝ) := by ring
        _ ≤ C_cmp * R ^ (-(2 : ℝ) / (d.toReal + 1)) * (h : ℝ) := by gcongr
        _ ≤ (ζ' / 4) * (h : ℝ) := mul_le_mul_of_nonneg_right hCcmp_err hh_pos.le
    nlinarith
  · -- `Z = torusY`
    nlinarith

/-- **Theorem 1.1 (Volume and surface bounds for `X_h` and `Y_h`).** -/
theorem theorem_1_1_proved (d : Dim) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          (∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
            ∀ Z : ℝ, Z = torusX d L U h ∨ Z = torusY d L U h →
              kappaConst d * (h : ℝ) + c₀ * (h : ℝ) ^ (1 - 1 / d.toReal) - ζ * (h : ℝ) ≤
                polaronR d U ^ 2 * Z) ∧
          (∀ h : ℕ, 1 ≤ h →
            (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
              polaronR d U ^ 2 * torusX d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) ∧
              polaronR d U ^ 2 * torusY d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal)) := by
  obtain ⟨c₀, hc₀, hlo⟩ := energy_lower_bound d
  obtain ⟨C₁, hC₁, hup⟩ := Sec6.energy_upper_bound d
  let C₀ : ℝ := max C₁ (c₀ + 1)
  refine ⟨c₀, C₀, hc₀, lt_of_lt_of_le (by linarith) (le_max_right _ _), fun ζ hζ => ?_⟩
  obtain ⟨U₁, C_ζ₁, hU₁, hC_ζ₁, hlo'⟩ := hlo ζ hζ
  obtain ⟨U₂, C_ζ₂, hU₂, hC_ζ₂, hup'⟩ := hup ζ hζ
  refine ⟨max U₁ U₂, max C_ζ₁ C_ζ₂, lt_max_of_lt_left hU₁, lt_max_of_lt_left hC_ζ₁,
    fun L _ U hL hU hLR => ?_⟩
  have hU_pos : 0 < U := lt_of_lt_of_le (lt_max_of_lt_left hU₁) hU
  have hR_nn : 0 ≤ polaronR d U := (polaronR_pos d hU_pos).le
  have hLR₁ : C_ζ₁ * polaronR d U ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nn).trans hLR
  have hLR₂ : C_ζ₂ * polaronR d U ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nn).trans hLR
  refine ⟨hlo' L U hL ((le_max_left _ _).trans hU) hLR₁, fun h hh1 hhlt => ?_⟩
  obtain ⟨hX, hY⟩ := hup' L U hL ((le_max_right _ _).trans hU) hLR₂ h hh1 hhlt
  have hC1_le : C₁ ≤ C₀ := le_max_left _ _
  have hr_nn : 0 ≤ (h : ℝ) ^ (1 - 1 / d.toReal) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨by nlinarith, by nlinarith⟩


end HubbardSurface.Sec5Main
