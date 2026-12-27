-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Sites
public import HubbardRegion.Trial.Circle

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

open Discrete Trial

def ratio (d : Dim) (l : Period) (s : Sample) := (rate l s / s.R d)^d.toNat

lemma ratio_limit {t : ℕ → Sample} (ht : Scaling d t (𝓝 l.val)) :
    Tendsto (fun n => ratio d l (t n)) atTop (𝓝 1) := by
  have hf : Tendsto (fun m => rate l (t m) / (t m).R d) atTop (𝓝 1) := by
    simp_rw [rate,div_right_comm _ l.val]
    simpa only [div_self l.property.ne',Sample.ratio] using ht.2.div_const l.val
  simpa only [ratio,one_pow] using hf.pow d.toNat

def approximate (s : Sample) (g : C(Torus d l,ℝ)) (x : Torus d l) :=
  ratio d l s * val s g (plocate d l s.L x)

lemma approximate_int (s : Sample) (g : C(Torus d l,ℝ)) :
    Integrable (approximate s g) (periodic d l).vol := by
  have ho : Off Finset.univ (val s g) := fun z hz => (hz (Finset.mem_univ _)).elim
  exact (memLp_one_iff_integrable.mp ((mesh_periodic d l s.L).mem ho 1)).const_mul _

lemma observe_integral (s : Sample) (g : C(Torus d l,ℝ)) (K : Kernel (Sites d s)) :
    observe s g K.sites =
      exchangeDensity d.toNat * ∫ x in (sitesRegion (s := s) (d := d) l K)ᶜ,
        approximate s g x ∂(periodic d l).vol := by
  have h := mesh_periodic d l s.L
  have hu : MeasurableSet (sitesRegion (d := d) (s := s) l K)ᶜ := (h.occupied_meas K).compl
  rw [← integral_indicator hu]
  let f := fun z => outside z K.sites (val s g z)
  have he : (sitesRegion (d := d) (s := s) l K)ᶜ.indicator (approximate s g) =
      fun x => ratio d l s * f (plocate d l s.L x) := by
    funext x
    by_cases hx : plocate d l s.L x ∈ K.sites <;>
      simp [sitesRegion,occupied,Set.indicator,f,approximate,outside,hx]
  have ho : Off Finset.univ f := fun z hz => (hz (Finset.mem_univ _)).elim
  rw [he,integral_const_mul,h.integral ho,smul_eq_mul,ratio,rate,div_pow _ (s.R d)]
  have hr := s.R_pos d
  have hp := l.property
  have hL := NeZero.pos s.L
  change exchangeDensity d.toNat * (∑ z, f z) / _ = _
  field_simp

lemma observe_bound (s : Sample) (g : C(Torus d l,ℝ)) (Y : Finset (Sites d s)) :
    |observe s g Y| ≤ exchangeDensity d.toNat * ‖g‖ * s.ratio d ^ d.toNat := by
  have hp := exchange_pos d
  have hr := s.R_pos d
  have hb : |∑ z, outside z Y (val s g z)| ≤ (torusSites d s.L:ℝ) * ‖g‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← site_count,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    unfold outside
    split
    · simpa using norm_nonneg g
    exact g.norm_coe_le_norm _
  rw [observe,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (pow_pos hr _)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp.le) (by positivity)).trans_eq ?_
  rw [Sample.ratio,div_pow,torusSites,Nat.cast_pow]
  ring

end Joint

end HubbardRegion
