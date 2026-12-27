-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.SurfacePieces
public import HubbardRegion.Pieces.ShellBump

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

def cutFactor (d : Dim) (K V c c' C : ℝ) :=
  max (Bundle.shellCost d K V + exchangeDensity d.toNat) (C*(1+V^2)) / gain d c c'

lemma cutFactor_pos (d : Dim) (K V C : ℝ) (hc : 0 < c) (hv : 0 < c') :
    0 < cutFactor d K V c c' C :=
  div_pos (lt_max_of_lt_left (add_pos_of_nonneg_of_pos
    (by unfold Bundle.shellCost; positivity) (exchangeDensity_pos d))) (gain_pos d hc hv)

lemma combine_cost {g Q P T L S X : ℝ}
    (hg : 0 < g) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (h : g * X ≤ (Q+P)*S + L*T) :
    X ≤ max (Q+P) L / g * S + max (Q+P) L / g * T := by
  apply le_of_mul_le_mul_left _ hg
  rw [mul_add,← mul_assoc,← mul_assoc g (max _ _ / _),mul_div_cancel₀ _ hg.ne']
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))

theorem Bundle.estimate [NeZero j] (B : Bundle D y t₀ K)
    (hb : Bounds d c C) (ha : Atlas D R) (hi : Refill D j) (hg : Minimizes D G)
    (hv : ∀ᵐ x ∂D.vol, magnitude G x ≤ V) (hc : 0 < c')
    (hu : ∀ i, c' ≤ phaseVolume D G (y i) (t₀ i)) :
    let core := fun i => phaseVolume D G (y i) (t₀ i)
    let total := fun i => phaseVolume D G (y i) (t₀ i+1)
    let A := cutFactor d K V c c' C
    ∑ i, core i ^ exponent d ≤ A * (∑ i, (total i - core i)) +
      A * (1 + ∑ i, total i)^exponent d := by
  intro core total A
  have h₁ := B.refill_cost hb ha hi hg hv
  have h₂ := B.sum_surface hb ha hg.1 hc hu
  have h₃ := B.kinetic_le ha hg.1.1
  have h₄ := mul_le_mul_of_nonneg_left (B.residual_volume ha hg.1) (exchangeDensity_pos d).le
  have h₅ := Finset.sum_le_sum (s := Finset.univ) fun i _ => B.shell_error ha hg.1 hv i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h₅
  have hm : 0 ≤ ∑ i, total i := Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  refine combine_cost (gain_pos d hb.pos hc)
    (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (mass_le hg.1 _ (by linarith)))
    (by positivity) ?_
  unfold energy at h₁
  simp only [measureReal_def] at h₄
  dsimp only [core,total]
  rw [Finset.sum_sub_distrib]
  linarith only [h₁,h₂,h₃,h₄,h₅]

def ShellCut (d : Dim) (K : ℝ) :=
  ∀ p : Space d, ∀ t : ℝ, 0 ≤ t →
    ∃ φ, InteriorTest (Metric.ball p (t+1)) φ ∧ (∀ x, φ x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ Metric.ball p t, φ x = 1) ∧
      ∀ x k, ‖fderiv ℝ φ x (axis (d := d) k)‖ ≤ K

lemma shell_cut (d : Dim) : ∃ K, 0 < K ∧ ShellCut d K := by
  obtain ⟨K,hK,h⟩ := Pieces.shell_bump d
  refine ⟨K,hK,fun p t ht => ?_⟩
  obtain ⟨φ,hs,hc,ho,hr,hi,hg⟩ := h p t ht
  exact ⟨φ,⟨hs,hc,ho⟩,hr,hi,hg⟩

theorem pieces_of_refill [NeZero j] (hb : Bounds d c C) (hk : ShellCut d K)
    (hi : Refill D j) (hg : Minimizes D G)
    (hv : ∀ᵐ x ∂D.vol, magnitude G x ≤ V) (hc : 0 < c')
    {ok : ℝ → Prop} (ha : ∀ r, ok r → Atlas D r) :
    Pieces D G ok c' 1 (cutFactor d (Real.pi/2*K) V c c' C) := by
  intro n y t ht hd core total m hu _
  by_cases hn : Nonempty (Fin n)
  · have hh (i : Fin n) := ha _ (ht i).2
    have ex (i : Fin n) : ∃ χ dχ η dη, PairCut D (y i) (t i+1) (t i) (Real.pi/2*K) χ dχ η dη := by
      obtain ⟨φ,hφ,h₀,h₁,hl⟩ := hk (y i) _ (ht i).1
      exact pair_cut (hh i) le_rfl (by linarith) hφ h₀ h₁ hl
    choose χ dχ η dη he using ex
    exact Bundle.estimate ⟨χ,dχ,η,dη,he,hd⟩ hb (hh hn.some) hi hg hv hc hu
  have he : IsEmpty (Fin n) := not_nonempty_iff.mp hn
  simpa [m] using (cutFactor_pos d (Real.pi/2*K) V C hb.pos hc).le

end Size

end HubbardRegion
