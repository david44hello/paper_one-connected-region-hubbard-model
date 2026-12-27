-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Grid

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : Lattice d} {F : ℝ → X → X → E} {f : X → E}

def Consistent (D : Geometry d X) (w : Lattice d) (F : ℝ → X → X → E) (f : X → E) : Prop :=
  ∀ {r : ℕ → ℝ} {x : ℕ → Space d} {y : Space d}, Tendsto r atTop atTop →
    Tendsto x atTop (𝓝 y) →
    Tendsto (fun n => F (r n) (D.cover (x n))
      (D.cover (x n + (r n)⁻¹ • vec w))) atTop (𝓝 (f (D.cover y)))

lemma Consistent.bound (h : Consistent D w F f) {W : Set (Space d)} (hc : IsCompact W) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∀ x ∈ W, ‖F r (D.cover x) (D.cover (x + r⁻¹ • vec w))‖ ≤ C := by
  by_contra! hn
  have hbad (n : ℕ) : ∃ r : ℝ, n ≤ r ∧ ∃ x ∈ W,
      (n:ℝ) < ‖F r (D.cover x) (D.cover (x + r⁻¹ • vec w))‖ := by
    obtain ⟨r,⟨x,hx,he⟩,hr⟩ := ((hn n).and_eventually (eventually_ge_atTop (n:ℝ))).exists
    exact ⟨r,hr,x,hx,he⟩
  choose r hr x hx he using hbad
  have ht := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨y,_,a,ha,hy⟩ := hc.tendsto_subseq hx
  have hl := (h (ht.comp ha.tendsto_atTop) hy).norm
  obtain ⟨C,hC⟩ := hl.bddAbove_range
  obtain ⟨n,hn'⟩ := ((tendsto_natCast_atTop_atTop.comp ha.tendsto_atTop).eventually
    (eventually_ge_atTop C)).exists
  exact (he (a n)).not_ge ((hC ⟨n,rfl⟩).trans hn')

namespace Grid
variable (g : Grid D O K t k)

def pair (g : Grid D O K t k) (w : Lattice d) (F : ℝ → X → X → E) (n : ℕ) (z : Sites d (t n)) :=
  F (k n) (g.point n z) (g.point n (step (t n) w z))

def average (g : Grid D O K t k) (w : Lattice d) (F : ℝ → X → X → E) (n : ℕ) :=
  ((k n)^d.toNat)⁻¹ • ∑ z, g.pair w F n z

theorem quadrature (hO : MeasurableSet O) (hV : D.vol O ≠ ⊤)
    (h : Consistent D w F f) (hoff : ∀ r x y, x ∉ K → y ∉ K → F r x y = 0) :
    IntegrableOn f O D.vol ∧ Tendsto (g.average w F) atTop (𝓝 (∫ x in O, f x ∂D.vol)) := by
  let μ := D.vol.restrict O
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hV.lt_top⟩
  let u (n : ℕ) (x : X) := g.pair w F n (g.loc n x)
  have hm (n) : AEStronglyMeasurable (u n) μ := (g.integral hV n _).1.aestronglyMeasurable
  have hl : ∀ x ∈ O, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
    intro x hx
    have ht := h g.large (g.limit x hx)
    rw [g.right x hx] at ht
    refine ht.congr' ?_
    filter_upwards [g.at_zero,g.chart w] with n h0 h1
    simp only [u,pair,h0 x hx,h1 x hx]
  have ha := (ae_restrict_mem (μ := D.vol) hO).mono hl
  obtain ⟨W,hW,hw⟩ := g.bounded
  obtain ⟨C,hC⟩ := h.bound hW
  have hb : ∀ᶠ n in atTop, ∀ x ∈ O, ‖u n x‖ ≤ C := by
    filter_upwards [hw,g.at_zero,g.chart w,g.large.eventually hC] with n hn h0 h1 hc
    intro x hx
    simp only [u,pair,h0 x hx,h1 x hx]
    exact hc _ (hn x hx)
  have hi : Integrable (fun _ : X => C) μ := integrable_const _
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ha)
    ((ae_restrict_mem hO).mono fun x hx =>
      le_of_tendsto (hl x hx).norm (hb.mono fun _ he => he x hx)),?_⟩
  have hd := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hm) (hb.mono fun _ he => (ae_restrict_mem hO).mono he) hi ha
  refine hd.congr' ?_
  filter_upwards [g.inside,g.cell w] with n h0 h1
  rw [average,Finset.smul_sum,(g.integral hV n (g.pair w F n)).2]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : g.pair w F n z = 0
  · simp [hz]
  have he : μ {x | g.loc n x = z} = ENNReal.ofReal (((k n)^d.toNat)⁻¹) := by
    by_cases hy : g.point n z ∈ K
    · exact h0 z hy
    exact h1 z (Classical.byContradiction fun hn => hz (hoff _ _ _ hy hn))
  have hp := g.pos n
  rw [Measure.real,show (D.vol.restrict O) _ = _ from he,ENNReal.toReal_ofReal (by positivity)]

end Grid

end Trial

end HubbardRegion
