-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Bundle

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

variable {η : X → ℝ} {dη : Fin d.toNat → X → ℝ}

variable {y : Fin N → Space d} {t₀ : Fin N → ℝ}

namespace Bundle
variable (B : Bundle D y t₀ K)

def bill (G : Field d X j) (i : Fin N) (x : X) :=
  (gradientSq (d := d) (B.di i) x + gradientSq (d := d) (B.dout i) x) * density G x

lemma bill_nonneg (G : Field d X j) (i : Fin N) (x : X) : 0 ≤ B.bill G i x :=
  mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (density_nonneg _ _)

lemma bill_int (ha : Atlas D R) (hg : SobolevTuple D G) (i : Fin N) :
    Integrable (B.bill G i) D.vol := by
  unfold bill
  simp_rw [add_mul]
  exact ((B.pair i).left.smooth.int ha hg).add ((B.pair i).right.smooth.int ha hg)

lemma away (G : Field d X j) (i : Fin N) {x : X} (hx : x ∉ localBall D (y i) (t₀ i+1)) :
    fixedK G (B.piece G i) x = 0 ∧ B.bill G i x = 0 ∧ density (B.piece G i) x = 0 := by
  obtain ⟨hl,hl'⟩ := (B.pair i).left.outer x hx
  obtain ⟨_,hr⟩ := (B.pair i).right.outer x hx
  simp [fixedK,piece,weighted,Q,hl,hl',hr,project,density,bill,gradientSq]

lemma split_density (G : Field d X j) (x : X) :
    density G x - density (B.rest G) x = ∑ i, density (B.piece G i) x := by
  by_cases h : ∃ i, x ∈ localBall D (y i) (t₀ i+1)
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun k _ hk => (B.away G k (Set.disjoint_left.mp (B.separate (Ne.symm hk)) hi)).2.2)]
    rw [scaled_density (G := B.rest G) (F := G) (c := B.weight x) (fun _ => rfl),
      scaled_density (G := B.piece G i) (F := G) (c := B.inner i x) (fun _ => rfl),
      (B.at_piece hi).1]
    linarith only [congrArg (fun t => t*density G x) ((B.pair i).partition x)]
  have hn := not_exists.mp h
  simp_rw [fun i => (B.away G i (hn i)).2.2]
  simp [rest,weighted,(B.outside hn).1,density]

lemma split_kinetic (ha : Atlas D R) {x : X} (hx : x ∈ phase G) (hr : ∃ w, LineAt G x w) :
    fixedK G (B.rest G) x + (∑ i, fixedK G (B.piece G i) x) =
      kineticDensity G x + ∑ i, B.bill G i x := by
  by_cases h : ∃ i, x ∈ localBall D (y i) (t₀ i+1)
  · obtain ⟨i,hi⟩ := h
    have hn (k) (hk : k ≠ i) := B.away G k (Set.disjoint_left.mp (B.separate (Ne.symm hk)) hi)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => (hn k hk).1),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => (hn k hk).2.1),add_comm]
    have ht := pair_formula (χ := B.inner i) (dχ := B.di i) (η := B.weight) (dη := B.diff)
      hx hr (by rw [(B.at_piece hi).1]; exact (B.pair i).partition x) (fun k => by
        rw [(B.at_piece hi).1,(B.at_piece hi).2,(B.pair i).derivative ha]
        ring)
    have he : gradientSq (d := d) B.diff x = gradientSq (d := d) (B.dout i) x := by
      simp [gradientSq,(B.at_piece hi).2]
    rwa [he] at ht
  have hn := not_exists.mp h
  simp_rw [fun i => (B.away G i (hn i)).1,fun i => (B.away G i (hn i)).2.1]
  simp [fixedK,rest,weighted,(B.outside hn).1,(B.outside hn).2,kineticDensity,Q]

lemma kinetic_le (ha : Atlas D R) (hg : Admissible D G) :
    kinetic D (B.rest G) + ∑ i, kinetic D (B.piece G i) ≤
      kinetic D G + ∑ i, ∫ x, B.bill G i x ∂D.vol := by
  have hR := B.rest_h1 ha hg.1
  have hP := B.piece_h1 ha hg.1
  refine le_trans (add_le_add (weighted_bound hg.1 hR)
    (Finset.sum_le_sum fun i _ => weighted_bound hg.1 (hP i))) ?_
  have hf (i) := (fixedK_integrable hg.1 (hP i)).integrableOn (s := phase G)
  have hs := (fixedK_integrable hg.1 hR).integrableOn (s := phase G)
  change (∫ x in phase G, fixedK G (B.rest G) x ∂D.vol) +
    (∑ i, ∫ x in phase G, fixedK G (B.piece G i) x ∂D.vol) ≤ _
  rw [← integral_finsetSum _ (fun i _ => hf i),← integral_add hs
    (integrable_finsetSum _ (fun i _ => hf i))]
  have he : (fun x => fixedK G (B.rest G) x + ∑ i, fixedK G (B.piece G i) x) =ᵐ[D.vol.restrict (phase G)]
      (fun x => kineticDensity G x + ∑ i, B.bill G i x) := by
    filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable hg.1),ae_restrict_of_ae hg.2.2]
      with x hx hr
    exact B.split_kinetic ha hx hr
  have hi (i) := (B.bill_int ha hg.1 i).integrableOn (s := phase G)
  rw [integral_congr_ae he,integral_add (integrable_cost hg.1).integrableOn
    (integrable_finsetSum _ (fun i _ => hi i)), integral_finsetSum _ (fun i _ => hi i)]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => setIntegral_le_integral
    (B.bill_int ha hg.1 i) (Eventually.of_forall (B.bill_nonneg G i)))

end Bundle

end Size

end HubbardRegion
