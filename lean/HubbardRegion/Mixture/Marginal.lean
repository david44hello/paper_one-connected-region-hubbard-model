-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Testing
public import HubbardRegion.Pieces.MeshApprox
public import HubbardRegion.Pieces.PointSupport
public import HubbardRegion.Pieces.WeakSymmetry

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
open Discrete Pieces
attribute [local instance] points_borel law_borel
variable {d : Dim} {j : ℕ} {l : Period} {s : Sample} {t : ℕ → Sample}
  {P : Law d l j} {K : Kernel (Sites d s)}

def probe (j : ℕ) (g : C(Torus d l,ℝ)) : C(Points d l j,ℝ) :=
  ⟨fun x => ∑ i, g (x i), by fun_prop⟩

def marginal (l : Period) (K : Kernel (Sites d s)) (g : C(Torus d l,ℝ)) :=
  ∑ z ∈ K.sites, (K.Γ z z).trace.re * g (embed (d := d) (s := s) l z)

def pdf (l : Period) (K : Kernel (Sites d s)) :=
  dens d K (s.L/l.val) (plocate d l s.L)

def Marginal (K : Kernel (Sites d s)) (P : Law d l j) :=
  symmetricLaw P ∧ particleCount K ≤ j ∧
    ∀ g, |testMean (probe j g) P - marginal l K g| ≤ ‖g‖ * (j - particleCount K)

lemma pdf_integrable (l : Period) (hk : AdmissibleKernel K) :
    Integrable (pdf (s := s) (d := d) l K) (periodic d l).vol :=
  (memLp_one_iff_integrable.mp ((mesh_periodic d l s.L).mem (diag_off hk) 1)).const_mul
    (((s.L:ℝ)/l.val)^d.toNat)

lemma marginal_estimate (hk : AdmissibleKernel K) (g : C(Torus d l,ℝ))
    {ε : ℝ} (he : ∀ x, |g (embed (s := s) (d := d) l (plocate d l s.L x)) - g x| ≤ ε) :
    |marginal l K g - ∫ x, pdf (s := s) (d := d) l K x * g x ∂(periodic d l).vol| ≤
      ε * particleCount K := by
  let h := mesh_periodic d l s.L
  let u := pdf (s := s) (d := d) l K
  let G := fun z => g (embed (s := s) (d := d) l z)
  let F := fun x => G (plocate d l s.L x)
  let D := (periodic d l).vol
  have hs : Off K.sites (fun z => (K.Γ z z).trace.re * G z) := by
    intro z hz
    exact mul_eq_zero_of_left (diag_off hk z hz) _
  have hi : Integrable u D := pdf_integrable l hk
  have hi' : Integrable (fun x => u x * F x) D := by
    simpa only [u,F,pdf,dens,mul_assoc] using
      (memLp_one_iff_integrable.mp (h.mem hs 1)).const_mul (((s.L:ℝ)/l.val)^d.toNat)
  have hj := hi.mul_bdd g.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => g.norm_coe_le_norm x)
  have hu : marginal l K g = ∫ x, u x * F x ∂D := by
    simpa only [marginal,u,G,F,D,pdf,dens,smul_eq_mul,mul_assoc] using (h.scaled_integral hs).symm
  obtain ⟨_,_,_,hr⟩ := resolve hk
  have hn (x) : 0 ≤ u x := mul_nonneg (pow_nonneg h.pos.le _) (hr.nn _)
  have hm : (∫ x, u x ∂D) = particleCount K := h.mass hk
  rw [hu,← integral_sub hi' hj,← hm,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul ε)
  filter_upwards with x
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn x),mul_comm]
  exact mul_le_mul_of_nonneg_right (he x) (hn x)


variable {K' : ∀ n, Kernel (Sites d (t n))} {P' : ℕ → Law d l j} {ρ : Torus d l → ℝ}

lemma pairing_limit (h : Tendsto (fun n => (t n).L) atTop atTop)
    (hk : ∀ n, AdmissibleKernel (K' n)) (hm : ∀ n, particleCount (K' n) ≤ j)
    (hl : Tendsto (fun n => eLpNorm (pdf (d := d) (s := t n) l (K' n) - ρ) 1
      (periodic d l).vol) atTop (𝓝 0)) (g : C(Torus d l,ℝ)) :
    Tendsto (fun n => marginal (s := t n) l (K' n) g) atTop
      (𝓝 (∫ x, ρ x * g x ∂(periodic d l).vol)) := by
  have ht := integrate_test (fun n => pdf_integrable (d := d) (s := t n) l (hk n)) hl g
  apply ht.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/((j:ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [mesh_approx (d := d) t h g δ hδ] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  refine (marginal_estimate (s := t n) (hk n) g hn).trans_lt ?_
  have hp : δ * ((j:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  exact (mul_lt_mul_of_pos_left ((hm n).trans_lt (lt_add_one _)) hδ).trans_eq hp

theorem intensity_limit (h : Tendsto (fun n => (t n).L) atTop atTop)
    (hk : ∀ n, AdmissibleKernel (K' n))
    (hm : ∀ n, Marginal (s := t n) (K' n) (P' n))
    (hc : Tendsto (fun n => particleCount (K' n)) atTop (𝓝 (j:ℝ)))
    (hl : Tendsto (fun n => eLpNorm (pdf (d := d) (s := t n) l (K' n) - ρ) 1
      (periodic d l).vol) atTop (𝓝 0))
    (hr : Integrable ρ (periodic d l).vol) (hn : ∀ x, 0 ≤ ρ x) (hp : Tendsto P' atTop (𝓝 P)) :
    intensity P = (periodic d l).vol.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  apply intensity_by_tests P ρ hr hn
  intro g
  have he := (hc.const_sub (j:ℝ)).const_mul ‖g‖
  rw [sub_self,mul_zero] at he
  have hi := pairing_limit h hk (fun n => (hm n).2.1) hl g
  have ht := ((test_cont (probe j g)).tendsto _).comp hp
  have hz : Tendsto (fun n => testMean (probe j g) (P' n) -
      marginal (s := t n) l (K' n) g) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hm n).2.2 g) he
  exact sub_eq_zero.mp (tendsto_nhds_unique (ht.sub hi) hz)

end Mixture
end HubbardRegion
