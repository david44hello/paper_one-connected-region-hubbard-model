-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.BoxScales
public import HubbardRegion.BoxCosts
public import HubbardRegion.LargeLower
public import HubbardSurface.Localization

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

variable {d : Dim} {j : ℕ}

/-- Uniform localization, retaining both the one-box cost and the isolation
count. The integers q and w can be chosen before the state is specified. -/
theorem localization_of_box_lower (hj : 1 ≤ j) (hbox : ∀ n, 1 ≤ n → BoxLower d n) :
    LocalizationEstimate d j := by
  intro δ hd
  obtain ⟨C, hc, hloc⟩ := Sec5Main.proposition_5_1_core d
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  let ε := δ / (4 * j)
  have he : 0 < ε := by unfold ε; positivity
  have he' : 2 * ε * j ≤ δ / 2 := by
    unfold ε
    field_simp
    linarith
  obtain ⟨M, hm, hM⟩ := Boxes.parameters (C := C) (j := j) hd
  obtain ⟨B, hb, hu⟩ := Boxes.uniform hm he hbox j
  let A := C * (M+1) ^ (d.toNat-1) / ε
  let B' := max 1 (max B (max A (4*(M+1))))
  have hm' : 0 < M := by linarith
  refine ⟨2 * (M+1), B', by positivity, by unfold B'; positivity, ?_⟩
  intro s hs hl ρ hρ
  have hR := s.R_pos d
  have h₁ : 1 ≤ s.R d := (le_max_left _ _).trans hs
  have h₂ : B ≤ s.R d := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hAB : max A (4 * (M+1)) ≤ B' :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h₃ : A ≤ s.R d := (le_max_left _ _).trans (hAB.trans hs)
  have h₄ : 4 * (M+1) * s.R d ≤ (s.L : ℝ) :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hAB) hR.le).trans hl
  let q := ⌈M * s.R d⌉₊
  let w := ⌈s.R d⌉₊
  obtain ⟨hw, hwq, hqL, hqu, hmass, hgrad⟩ := Boxes.choose_cut h₁ hm hc hd hM h₄
  obtain ⟨hn, hp, htr, hsupp⟩ := hρ
  obtain ⟨r, m, Q, p, n, σ, hside, hp₀, hp₁, hcnt, hfit, hσ, hlost, hiso, henergy, _⟩ :=
    hloc s.L q w w j s.U s.valid s.positive hw le_rfl hwq hqL hj hn ρ hp htr hsupp
  refine ⟨r, m, p, n, 2*q, hp₀, hp₁, hcnt, ?_, hlost.trans hmass, hiso j, ?_⟩
  · push_cast
    change 2 * (q : ℝ) ≤ _
    change (q : ℝ) ≤ (M+1)*s.R d at hqu
    linarith
  let E := fun a b =>
    stateExpect (boxHamiltonian (Q b) (exchangeJ s.U) (n a b)) (σ a b) +
      exchangeDensity d.toNat * exchangeJ s.U * ((Q b).sites.card : ℝ) -
      C * exchangeJ s.U * (q : ℝ) ^ (d.toNat - 1)
  refine Boxes.average p n hp₀ hp₁ hcnt (s.R d) ε δ
    (stateDopingY d s.L s.U j ρ) (C * j / ((w : ℝ) * q)) he he' E ?_ hgrad henergy
  intro a b hnb
  obtain ⟨hσp, hσt, hσs⟩ := hσ a b hnb
  have hcost : boxEnergy (Q b) (exchangeJ s.U) (n a b) ≤
      stateExpect (boxHamiltonian (Q b) (exchangeJ s.U) (n a b)) (σ a b) :=
    ground_le_expect _ _ _ hσp hσt hσs
  have hnj : n a b ≤ j := (Finset.single_le_sum (f := n a)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (hcnt a)
  have hlow := hu s h₂ (Q b) (hside b) _ hnb hnj (hfit a b)
  have hbd := Boxes.boundary (d := d) (s := s) (M := M) (q := q) hc he hqu h₃
  unfold E
  linarith [mul_le_mul_of_nonneg_left hcost (sq_nonneg (s.R d))]

theorem large_energy_lower (hj : 1 ≤ j) (hs : StrictBinding d)
    (hbox : ∀ n, 1 ≤ n → BoxLower d n) : ProjectedLower (whole d) j atTop :=
  lower_large_of_boxes hj hs (localization_of_box_lower hj hbox)

theorem cluster_of_variational_steps (hj : 1 ≤ j) (hs : StrictBinding d)
    (hbox : ∀ n, 1 ≤ n → BoxLower d n)
    (ha : SmoothApprox (whole d) j) (ht : TrialUpper (whole d) j atTop) : Clustering d j :=
  clustering_of_boxes hj hs
    (limit_from_bounds one_pos (eventually_ge_atTop 1) hj ha ht (large_energy_lower hj hs hbox))
    (localization_of_box_lower hj hbox)

end HubbardRegion
