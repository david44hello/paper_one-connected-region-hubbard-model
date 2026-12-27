-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import HubbardSurface.Sec5Localize
public import HubbardSurface.Sec4Boxes
public import HubbardSurface.CellMeas
public import HubbardSurface.Sec6Upper
public import HubbardSurface.Sec1Constants
public import HubbardCoexistence.Paper.Statements

/-! Mixed-state box localization. Extracted from Sec5Main of the preceding
surface energy paper, omitting unrelated results and unused imports. -/


@[expose] public section

noncomputable section

namespace HubbardSurface.Sec5Main

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardCoexistence.Phys (Conf)
open HubbardSurface.Sec1 HubbardSurface.Sec4 HubbardSurface.Sec5
open HubbardSurface.Sec6 HubbardSurface.CellMeas
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

/-! ## Helper lemmas for convex combinations and mixed-state linearity -/

private lemma holeSetProb_props {V : Type*} [Fintype V] [DecidableEq V]
    {h : ℕ} {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace V ⊓
      electronSector (V × Fin 2) (Fintype.card V - h))
    (hhN : h ≤ Fintype.card V) :
    (∀ X : Finset V, 0 ≤ holeSetProb ρ X) ∧
    (∑ X : Finset V, holeSetProb ρ X = 1) ∧
    (∀ X : Finset V, holeSetProb ρ X ≠ 0 → X.card = h) := by
  have hnn : ∀ X : Finset V, 0 ≤ holeSetProb ρ X := fun X =>
    Finset.sum_nonneg fun S _ => by
      split_ifs; exacts [basisProb_nonneg hpos S, le_rfl]
  have hsum : ∑ X : Finset V, holeSetProb ρ X = 1 := by
    unfold holeSetProb
    rw [Finset.sum_comm]
    have h1 : ∀ S : Finset (V × Fin 2),
        (∑ X : Finset V,
          if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
          then basisProb ρ S else 0) = basisProb ρ S := fun S => by
      rw [Finset.sum_eq_single (emptySites S)]
      · simp [emptySites]
      · intro X _ hX; exact ite_eq_right (Ne.symm hX)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    exact sum_basisProb_eq_one htr
  have hcard : ∀ X : Finset V, holeSetProb ρ X ≠ 0 → X.card = h := by
    intro X hne
    by_contra hX
    apply hne
    unfold holeSetProb
    refine Finset.sum_eq_zero fun S _ => ?_
    split_ifs with hS
    · have hS_eq : emptySites S = X := hS
      by_cases hgood : NoDouble S ∧ S.card = Fintype.card V - h
      · have hdisj : Disjoint (emptySites S) (S.image Prod.fst) := by
          rw [Finset.disjoint_left]
          intro x hx himg
          rcases Finset.mem_image.mp himg with ⟨⟨y, σ⟩, hmem, rfl⟩
          have hxe := (Finset.mem_filter.mp hx).2
          fin_cases σ
          · exact hxe.1 hmem
          · exact hxe.2 hmem
        have hunion : emptySites S ∪ S.image Prod.fst = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_univ, iff_true, emptySites, Finset.mem_filter,
            Finset.mem_image, Prod.exists, true_and]
          by_cases h0 : (x, (0 : Fin 2)) ∈ S
          · exact Or.inr ⟨x, 0, h0, rfl⟩
          · by_cases h1 : (x, (1 : Fin 2)) ∈ S
            · exact Or.inr ⟨x, 1, h1, rfl⟩
            · exact Or.inl ⟨h0, h1⟩
        have hinj : Set.InjOn Prod.fst (S : Set (V × Fin 2)) := by
          rintro ⟨x₁, σ₁⟩ h₁ ⟨x₂, σ₂⟩ h₂ (hxeq : x₁ = x₂)
          subst hxeq
          fin_cases σ₁ <;> fin_cases σ₂
          · rfl
          · exact absurd ⟨h₁, h₂⟩ (hgood.1 x₁)
          · exact absurd ⟨h₂, h₁⟩ (hgood.1 x₁)
          · rfl
        have htot : (emptySites S).card + S.card = Fintype.card V := by
          rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_univ]
        rw [hS_eq, hgood.2] at htot
        omega
      · unfold basisProb
        have hmem := hsupp ⟨EuclideanSpace.single S (1 : ℂ), rfl⟩
        have hval : (ρ (EuclideanSpace.single S (1 : ℂ))) S = 0 := by
          by_cases hnd : NoDouble S
          · have hsc : S.card ≠ Fintype.card V - h := fun hc => hgood ⟨hnd, hc⟩
            exact hmem.2 S hsc
          · exact hmem.1 S hnd
        have hinner : ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ = 0 := by
          rw [EuclideanSpace.inner_single_left, map_one, one_mul, hval]
        rw [hinner, Complex.zero_re]
    · rfl
  exact ⟨hnn, hsum, hcard⟩

private lemma basisProb_sum_real_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : α → ℝ) (ρ : α → Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (∑ a : α, (p a : ℂ) • ρ a) S = ∑ a : α, p a * basisProb (ρ a) S := by
  unfold basisProb
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma expectedIsolatedHoles_sum_real_smul {d L : ℕ} [NeZero L] {α : Type*} [Fintype α]
    (r H : ℝ) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock (Site d L × Fin 2))) :
    expectedIsolatedHoles r H (∑ a : α, (p a : ℂ) • ρ a) =
      ∑ a : α, p a * expectedIsolatedHoles r H (ρ a) := by
  unfold expectedIsolatedHoles
  simp_rw [basisProb_sum_real_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

private lemma stateDopingY_sum_real_smul (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp1 : ∑ a : α, p a = 1)
    (ρ : α → Module.End ℂ (Fock (Site d.toNat L × Fin 2))) :
    stateDopingY d L U h (∑ a : α, (p a : ℂ) • ρ a) =
      ∑ a : α, p a * stateDopingY d L U h (ρ a) := by
  unfold stateDopingY
  rw [CellMeas.stateExpect_sum_real_smul]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp1, one_mul]

private lemma typicalHoleSpinNorm_sum_real_smul (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (h : ℕ)
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (ρ : α → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ∀ a, (ρ a).IsPositive) (hp0 : ∀ a, 0 ≤ p a) :
    typicalHoleSpinNorm d L R ℓ h (∑ a : α, (p a : ℂ) • ρ a) =
      ∑ a : α, p a * typicalHoleSpinNorm d L R ℓ h (ρ a) := by
  have hρ_pos : (∑ a : α, (p a : ℂ) • ρ a).IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun a _ => by rw [(hpos a).isSymmetric x y]
    · intro x
      change 0 ≤ (⟪(∑ a : α, (p a : ℂ) • ρ a) x, x⟫_ℂ).re
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_smul_left,
        Complex.conj_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hp0 a) ((hpos a).re_inner_nonneg_left x)
  have hrewrite : ∀ (σ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
      σ.IsPositive →
      typicalHoleSpinNorm d L R ℓ h σ =
        ∑ X : Finset (Site d.toNat L), (h : ℝ)⁻¹ * ∑ x₀ ∈ X,
          stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X) σ /
            ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2 := by
    intro σ hσ
    unfold typicalHoleSpinNorm
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← mul_assoc, mul_comm (holeSetProb σ X), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [← mul_div_assoc, holeSetProb_mul_condBoxSpinSq_eq σ hσ X (typicalWindowBox d L R ℓ x₀)]
  rw [hrewrite _ hρ_pos]
  simp_rw [hrewrite _ (hpos _)]
  trans ∑ X : Finset (Site d.toNat L), ∑ a : α,
      p a * ((h : ℝ)⁻¹ * ∑ x₀ ∈ X,
        stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X) (ρ a) /
          ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2)
  · refine Finset.sum_congr rfl fun X _ => ?_
    have hexp_sum : ∀ x₀ ∈ X,
        stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X)
          (∑ a : α, (p a : ℂ) • ρ a) =
        ∑ a : α, p a * stateExpect (holeSetProj X * boxSpinSq (typicalWindowBox d L R ℓ x₀) * holeSetProj X) (ρ a) :=
      fun _ _ => by rw [CellMeas.stateExpect_sum_real_smul]
    rw [Finset.sum_congr rfl fun x₀ hx₀ => by rw [hexp_sum x₀ hx₀, Finset.sum_div]]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

/-! ## Mixed-State Proposition 5.1 (`prop:localize`) -/

set_option maxHeartbeats 800000 in
/-- Full mixed-state box localization (Proposition 5.1, general `w ≤ t ≤ q`), supporting both
`t = w` (lower bound & Corollary 1.4) and `t = w + ⌈ℓ R⌉₊` (Theorem 1.5). -/
theorem proposition_5_1_core (d : Dim) :
    ∃ C_loc : ℝ, 0 < C_loc ∧
      ∀ (L q w t h : ℕ) [NeZero L] (U : ℝ),
        IsEvenTorusSize L → (hU : 0 < U) →
        1 ≤ w → w ≤ t → t ≤ q → 2 * q < L →
        (hh1 : 1 ≤ h) → (hhN : h ≤ torusSites d L) →
        ∀ (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
          (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
            electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)),
        ∃ (K_box M_loc : ℕ)
          (Q : Fin K_box → Box d.toNat)
          (p_loc : Fin M_loc → ℝ)
          (n_box : Fin M_loc → Fin K_box → ℕ)
          (σ_box : Fin M_loc → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2))),
          (∀ b j, q ≤ (Q b).side j ∧ (Q b).side j ≤ 2 * q) ∧
          (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
          (∀ α, ∑ b, n_box α b ≤ h) ∧
          (∀ α b, n_box α b ≤ (Q b).sites.card) ∧
          (∀ α b, 1 ≤ n_box α b →
            (σ_box α b).IsPositive ∧ LinearMap.trace ℂ _ (σ_box α b) = 1 ∧
              LinearMap.range (σ_box α b) ≤ projectedSpace ↥(Q b).sites ⊓
                electronSector (↥(Q b).sites × Fin 2) ((Q b).sites.card - n_box α b)) ∧
          (∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) ≤
            C_loc * ((w : ℝ) / (q : ℝ)) * (h : ℝ)) ∧
          (∀ H : ℝ,
            expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρ ≤
              ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
                ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ))) ∧
          ((∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
                exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
                C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1))) -
            C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ)) ≤
            stateDopingY d L U h ρ) ∧
          (∀ (ℓ : ℝ), 0 < ℓ → w + ⌈ℓ * polaronR d U⌉₊ ≤ t →
            let R := polaronR d U
            (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
              C_loc * ((t : ℝ) / (q : ℝ)) * (h : ℝ)) ∧
            (∀ (Φ : PointConfig d.toNat ℓ → ℝ), Continuous Φ → (∀ ζ, |Φ ζ| ≤ 1) →
              |(∫ ζ, Φ ζ ∂(typicalHoleProcessLaw d L R ℓ (polaronR_pos d hU) h hh1 hhN
                  ρ hpos htr hsupp : Measure (PointConfig d.toNat ℓ))) -
                (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                  (n_box α b : ℝ) *
                    boxTypicalHoleAvg (Q b) R ℓ (polaronR_pos d hU) (n_box α b) Φ (σ_box α b)| ≤
                C_loc * ((t : ℝ) / (q : ℝ))) ∧
            |typicalHoleSpinNorm d L R ℓ h ρ -
                (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                  (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b)| ≤
              C_loc * ((t : ℝ) / (q : ℝ))) := by
  obtain ⟨C_ex, hCex_pos, hpure⟩ := proposition_5_1_pure d
  let C_loc : ℝ := max C_ex (max (36 * (d.toNat : ℝ)) (12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2))
  have hCloc_pos : 0 < C_loc := lt_of_lt_of_le hCex_pos (le_max_left _ _)
  refine ⟨C_loc, hCloc_pos, ?_⟩
  intro L q w t h _ U hL hU hw hwt htq h2q hh1 hhN ρ hpos htr hsupp
  have hq : 1 ≤ q := le_trans hw (le_trans hwt htq)
  have hd : 0 < d.toNat := by cases d <;> decide
  have hcard_Site : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsupp' : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (Fintype.card (Site d.toNat L) - h) := by
    rwa [hcard_Site]
  obtain ⟨hpX_nn, hpX_sum, hpX_supp⟩ := holeSetProb_props hpos htr hsupp' (hcard_Site ▸ hhN)
  obtain ⟨s, hs_drop, hs_grad, hs_wall⟩ :=
    exists_good_shift hd hw hwt htq h2q hh1 (holeSetProb ρ) hpX_nn hpX_sum hpX_supp
  -- Spectral decomposition of `ρ = ∑ a, p a • pureOp (ψ a)`
  obtain ⟨k, p_a, ψ_a, hpa0, hpa1, hψa, hρeq⟩ :=
    CellMeas.density_spectral_decomp hpos htr hsupp
  let B := Fin d.toNat → Fin (L / q)
  let K_box := Fintype.card B
  let eB : B ≃ Fin K_box := Fintype.equivFin B
  let Q : Fin K_box → Box d.toNat := fun b => shiftedBox L q hq h2q s (eB.symm b)
  -- Apply `proposition_5_1_pure` at the SAME shift `s` to each eigenvector `ψ_a a`
  have hstep : ∀ a : Fin k,
      let ρa := HubbardCoexistence.Phys.pureOp (ψ_a a)
      ∃ (M_pure : ℕ)
        (p_loc : Fin M_pure → ℝ)
        (n_box : Fin M_pure → Fin K_box → ℕ)
        (σ_box : Fin M_pure → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2))),
        (∀ α, 0 ≤ p_loc α) ∧ (∑ α, p_loc α = 1) ∧
        (∀ α, ∑ b, n_box α b ≤ h) ∧
        (∀ α b, n_box α b ≤ (Q b).sites.card) ∧
        (∀ α b, 1 ≤ n_box α b →
          (σ_box α b).IsPositive ∧ LinearMap.trace ℂ _ (σ_box α b) = 1 ∧
            LinearMap.range (σ_box α b) ≤ projectedSpace ↥(Q b).sites ⊓
              electronSector (↥(Q b).sites × Fin 2) ((Q b).sites.card - n_box α b)) ∧
        (∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
          ∑ X : Finset (Site d.toNat L), holeSetProb ρa X * ∑ x ∈ X, cutEta' q w s x ^ 2) ∧
        (∀ H : ℝ,
          expectedIsolatedHoles ((2 * q : ℕ) : ℝ) H ρa ≤
            ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
              ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ))) ∧
        (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
              exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
              C_ex * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
          stateDopingY d L U h ρa +
            (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
              ∑ x ∈ X, ∑ y : Site d.toNat L,
                if (torusGraph d.toNat L).Adj x y then
                  ((cutEta q w s x - cutEta q w s y) ^ 2 +
                    (cutEta' q w s x - cutEta' q w s y) ^ 2)
                else 0) ∧
        (∀ (ℓ : ℝ), 0 < ℓ → w + ⌈ℓ * polaronR d U⌉₊ ≤ t →
          let R := polaronR d U
          let hR := polaronR_pos d hU
          (∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
              (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) ≤
            ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
          (∀ (Φ : PointConfig d.toNat ℓ → ℝ), (∀ ζ, |Φ ζ| ≤ 1) →
            |(h : ℝ)⁻¹ * (∑ S : Conf (Site d.toNat L), basisProb ρa S *
                ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) -
              (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b)| ≤
              2 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
                ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) ∧
          (|typicalHoleSpinNorm d L R ℓ h ρa -
              (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
                (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b)| ≤
            6 * (h : ℝ)⁻¹ * ∑ X : Finset (Site d.toNat L), holeSetProb ρa X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ))) :=
    fun a => hpure L q w t h U hL hU hw hwt htq h2q hh1 hhN s (ψ_a a)
      (Submodule.mem_inf.mp (hψa a).2).1 (Submodule.mem_inf.mp (hψa a).2).2 (hψa a).1
  choose M_a p_loc_a n_box_a σ_box_a hspec using hstep
  let ι := Σ a : Fin k, Fin (M_a a)
  let M_loc := Fintype.card ι
  let e : Fin M_loc ≃ ι := (Fintype.equivFin ι).symm
  let p_loc : Fin M_loc → ℝ := fun α => p_a (e α).1 * p_loc_a (e α).1 (e α).2
  let n_box : Fin M_loc → Fin K_box → ℕ := fun α b => n_box_a (e α).1 (e α).2 b
  let σ_box : Fin M_loc → ∀ b, Module.End ℂ (Fock (↥(Q b).sites × Fin 2)) :=
    fun α b => σ_box_a (e α).1 (e α).2 b
  have hsum_e : ∀ f : (a : Fin k) → Fin (M_a a) → ℝ,
      ∑ α : Fin M_loc, f (e α).1 (e α).2 = ∑ a : Fin k, ∑ β : Fin (M_a a), f a β := by
    intro f; rw [Equiv.sum_comp e (fun z : ι => f z.1 z.2), Fintype.sum_sigma]
  have hlin_hole : ∀ g : Finset (Site d.toNat L) → ℝ,
      ∑ a : Fin k, p_a a * ∑ X, holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X * g X =
      ∑ X, holeSetProb ρ X * g X := by
    intro g
    rw [hρeq]
    simp_rw [CellMeas.holeSetProb_sum_real_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => by ring
  refine ⟨K_box, M_loc, Q, p_loc, n_box, σ_box, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Box side bounds `[q, 2q]`
    intro b j
    exact intervalSide_bounds hq h2q (eB.symm b j).2
  · -- `0 ≤ p_loc α`
    intro α; exact mul_nonneg (hpa0 _) ((hspec _).1 _)
  · -- `∑ α, p_loc α = 1`
    have h1 := hsum_e (fun a β => p_a a * p_loc_a a β)
    dsimp only [p_loc]
    rw [h1]
    have h1a : ∀ a : Fin k, ∑ β : Fin (M_a a), p_loc_a a β = 1 := fun a => (hspec a).2.1
    simp_rw [← Finset.mul_sum, h1a, mul_one]
    exact hpa1
  · -- `∑ b, n_box α b ≤ h`
    intro α; exact (hspec (e α).1).2.2.1 (e α).2
  · -- `n_box α b ≤ (Q b).sites.card`
    intro α b; exact (hspec (e α).1).2.2.2.1 (e α).2 b
  · -- State validity
    intro α b hnb; exact (hspec (e α).1).2.2.2.2.1 (e α).2 b hnb
  · -- Dropped holes bound
    have hrew : ∑ α, p_loc α * ((h : ℝ) - ∑ b, (n_box α b : ℝ)) =
        ∑ a, p_a a * ∑ β, p_loc_a a β * ((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) := by
      have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)))
      dsimp only [p_loc, n_box]
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hrew]
    have hdrop_a : ∀ a : Fin k,
        ∑ β, p_loc_a a β * ((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) =
        ∑ X : Finset (Site d.toNat L), holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
          ∑ x ∈ X, cutEta' q w s x ^ 2 := fun a => (hspec a).2.2.2.2.2.1
    simp_rw [hdrop_a]
    rw [hlin_hole]
    refine hs_drop.trans ?_
    have hC1 : 6 * (d.toNat : ℝ) ≤ C_loc :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d.toNat])
        ((le_max_left _ _).trans (le_max_right _ _))
    gcongr
  · -- Isolated holes bound
    intro H
    rw [hρeq, expectedIsolatedHoles_sum_real_smul]
    have hrew : ∑ α, p_loc α * (((h : ℝ) - ∑ b, (n_box α b : ℝ)) +
          ∑ b with (n_box α b : ℝ) < H, (n_box α b : ℝ)) =
        ∑ a, p_a a * ∑ β, p_loc_a a β * (((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) +
          ∑ b with (n_box_a a β b : ℝ) < H, (n_box_a a β b : ℝ)) := by
      have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * (((h : ℝ) - ∑ b, (n_box_a a β b : ℝ)) +
          ∑ b with (n_box_a a β b : ℝ) < H, (n_box_a a β b : ℝ)))
      change ∑ α, (p_a (e α).1 * p_loc_a (e α).1 (e α).2) * _ = _
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hrew]
    exact Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.2.2.1 H) (hpa0 a)
  · -- Energy lower bound
    have hJ_nn : 0 ≤ exchangeJ U := by unfold exchangeJ; positivity
    have hCex_le : C_ex ≤ C_loc := le_max_left _ _
    have hCgrad_le : 12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2 ≤ C_loc :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hrew : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box α b)) (σ_box α b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
        ∑ a, p_a a * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box_a a β b)) (σ_box_a a β b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            C_ex * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
      have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
        (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box_a a β b)) (σ_box_a a β b) +
          exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
          C_loc * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)))
      change ∑ α, (p_a (e α).1 * p_loc_a (e α).1 (e α).2) * _ ≤ _
      rw [h1]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun β _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => by gcongr) ((hspec a).1 β)) (hpa0 a)
    have hsum_le : ∑ a, p_a a * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
          (stateExpect (boxHamiltonian (Q b) (exchangeJ U) (n_box_a a β b)) (σ_box_a a β b) +
            exchangeDensity d.toNat * exchangeJ U * ((Q b).sites.card : ℝ) -
            C_ex * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
        stateDopingY d L U h ρ +
          (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
            ∑ x ∈ X, ∑ y : Site d.toNat L,
              if (torusGraph d.toNat L).Adj x y then
                ((cutEta q w s x - cutEta q w s y) ^ 2 +
                  (cutEta' q w s x - cutEta' q w s y) ^ 2)
              else 0 := by
      calc _ ≤ ∑ a, p_a a * (stateDopingY d L U h (HubbardCoexistence.Phys.pureOp (ψ_a a)) +
              (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L),
                holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
                ∑ x ∈ X, ∑ y : Site d.toNat L,
                  if (torusGraph d.toNat L).Adj x y then
                    ((cutEta q w s x - cutEta q w s y) ^ 2 +
                      (cutEta' q w s x - cutEta' q w s y) ^ 2)
                  else 0) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.2.1 (hpa0 a)
        _ = stateDopingY d L U h ρ +
              (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
                ∑ x ∈ X, ∑ y : Site d.toNat L,
                  if (torusGraph d.toNat L).Adj x y then
                    ((cutEta q w s x - cutEta q w s y) ^ 2 +
                      (cutEta' q w s x - cutEta' q w s y) ^ 2)
                  else 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [hρeq, stateDopingY_sum_real_smul d L U h p_a hpa1]
            · rw [← hlin_hole, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
    have hgrad_err : (1 / 2 : ℝ) * ∑ X : Finset (Site d.toNat L), holeSetProb ρ X *
          ∑ x ∈ X, ∑ y : Site d.toNat L,
            (if (torusGraph d.toNat L).Adj x y then
              ((cutEta q w s x - cutEta q w s y) ^ 2 +
                (cutEta' q w s x - cutEta' q w s y) ^ 2)
            else 0) ≤ C_loc * (h : ℝ) / ((w : ℝ) * (q : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hs_grad (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h2 : (1 / 2 : ℝ) * (24 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2 *
          ((h : ℝ) / ((w : ℝ) * (q : ℝ)))) =
          (12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2) * ((h : ℝ) / ((w : ℝ) * (q : ℝ))) := by ring
      have h3 : (12 * (Real.pi / 2) ^ 2 * (d.toNat : ℝ) ^ 2) * ((h : ℝ) / ((w : ℝ) * (q : ℝ))) ≤
          C_loc * ((h : ℝ) / ((w : ℝ) * (q : ℝ))) := by gcongr
      rw [mul_div_assoc]
      linarith only [h1, h2, h3]
    linarith only [hrew, hsum_le, hgrad_err]
  · -- Window observables for any `ℓ > 0` with `w + ⌈ℓ R⌉₊ ≤ t`
    intro ℓ hℓ hwtℓ R
    have hR := polaronR_pos d hU
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hC36 : 36 * (d.toNat : ℝ) ≤ C_loc := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · -- Boundary hole fraction
      have hrew : ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box α b) (σ_box α b) =
          ∑ a, p_a a * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
            (n_box_a a β b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b) := by
        have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
          (n_box_a a β b : ℝ) * boxBoundaryHoleFrac (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b))
        dsimp only [p_loc, n_box, σ_box]
        rw [h1]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      rw [hrew]
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.2.2.2.2 ℓ hℓ hwtℓ).1 (hpa0 a)
      rw [hlin_hole (fun X => ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ))] at h1
      refine h1.trans (hs_wall.trans ?_)
      have hC6 : 6 * (d.toNat : ℝ) ≤ C_loc := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d.toNat]) hC36
      gcongr
    · -- Typical hole process observable
      intro Φ hΦc hΦ1
      rw [integral_typicalHoleProcessLaw hR hh1 hhN ρ hpos htr hsupp Φ hΦc hΦ1]
      have htor_lin : (h : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L), basisProb ρ S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S) =
          ∑ a, p_a a * ((h : ℝ)⁻¹ * ∑ S : Conf (Site d.toNat L),
            basisProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) S *
            ∑ x₀ ∈ emptySites S, Φ (otherWindowHoleConfig d L R ℓ hR x₀ S)) := by
        rw [hρeq]
        simp_rw [basisProb_sum_real_smul, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      have hbox_lin : (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box α b) Φ (σ_box α b) =
          ∑ a, p_a a * ((h : ℝ)⁻¹ * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
            (n_box_a a β b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box_a a β b) Φ (σ_box_a a β b)) := by
        have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
          (n_box_a a β b : ℝ) * boxTypicalHoleAvg (Q b) R ℓ hR (n_box_a a β b) Φ (σ_box_a a β b))
        dsimp only [p_loc, n_box, σ_box]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [htor_lin, hbox_lin, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |p_a a * _ - p_a a * _|
          = ∑ a, p_a a * |_ - _| := Finset.sum_congr rfl fun a _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hpa0 a)]
        _ ≤ ∑ a, p_a a * (2 * (h : ℝ)⁻¹ * ∑ X, holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (((hspec a).2.2.2.2.2.2.2.2 ℓ hℓ hwtℓ).2.1 Φ hΦ1) (hpa0 a)
        _ = 2 * (h : ℝ)⁻¹ * ∑ X, holeSetProb ρ X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
            rw [← hlin_hole (fun X => ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ 2 * (h : ℝ)⁻¹ * (6 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hs_wall (by positivity)
        _ = 12 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) := by field_simp [hh_pos.ne']; ring
        _ ≤ C_loc * ((t : ℝ) / (q : ℝ)) := by
            have hC12 : 12 * (d.toNat : ℝ) ≤ C_loc :=
              le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d.toNat]) hC36
            gcongr
    · -- Typical hole spin norm
      have htor_lin : typicalHoleSpinNorm d L R ℓ h ρ =
          ∑ a, p_a a * typicalHoleSpinNorm d L R ℓ h (HubbardCoexistence.Phys.pureOp (ψ_a a)) := by
        rw [hρeq]
        exact typicalHoleSpinNorm_sum_real_smul d L R ℓ h p_a
          (fun a => HubbardCoexistence.Phys.pureOp (ψ_a a))
          (fun a => CellMeas.pureOp_isPositive (ψ_a a)) hpa0
      have hbox_lin : (h : ℝ)⁻¹ * ∑ α, p_loc α * ∑ b with 1 ≤ n_box α b,
            (n_box α b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box α b) (σ_box α b) =
          ∑ a, p_a a * ((h : ℝ)⁻¹ * ∑ β, p_loc_a a β * ∑ b with 1 ≤ n_box_a a β b,
            (n_box_a a β b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b)) := by
        have h1 := hsum_e (fun a β => (p_a a * p_loc_a a β) * ∑ b with 1 ≤ n_box_a a β b,
          (n_box_a a β b : ℝ) * boxTypicalSpinAvg (Q b) R ℓ (n_box_a a β b) (σ_box_a a β b))
        dsimp only [p_loc, n_box, σ_box]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [htor_lin, hbox_lin, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |p_a a * _ - p_a a * _|
          = ∑ a, p_a a * |_ - _| := Finset.sum_congr rfl fun a _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hpa0 a)]
        _ ≤ ∑ a, p_a a * (6 * (h : ℝ)⁻¹ * ∑ X, holeSetProb (HubbardCoexistence.Phys.pureOp (ψ_a a)) X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (((hspec a).2.2.2.2.2.2.2.2 ℓ hℓ hwtℓ).2.2) (hpa0 a)
        _ = 6 * (h : ℝ)⁻¹ * ∑ X, holeSetProb ρ X *
              ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ) := by
            rw [← hlin_hole (fun X => ((X.filter fun x => wallDist (q := q) s x < t).card : ℝ)),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ 6 * (h : ℝ)⁻¹ * (6 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hs_wall (by positivity)
        _ = 36 * (d.toNat : ℝ) * ((t : ℝ) / (q : ℝ)) := by field_simp [hh_pos.ne']; ring
        _ ≤ C_loc * ((t : ℝ) / (q : ℝ)) := by gcongr

end HubbardSurface.Sec5Main
