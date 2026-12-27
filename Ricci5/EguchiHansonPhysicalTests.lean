import Ricci5.EguchiHansonMaterialScale
import Ricci5.EguchiHansonRadialMoments

/-! Actual fiber tests on a sequence of caps. The Jacobian ratio and
the modes are allowed to depend on all the material coordinates. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

variable {h1 : (0:ℝ)<1}

structure PhysicalTests (h1 : (0:ℝ)<1) where
  b : ℕ → ℝ
  R : ℕ → ℝ
  J : ℕ → OpenChart → ℝ
  Z : ℕ → Fin 3 → OpenChart → Columns
  D : ℝ
  Q : ℝ
  radius : ∀ n, 0<b n
  expanding : Tendsto (fun n => R n/b n) atTop atTop
  density_const : 0≤D
  mode_const : 0≤Q
  density_meas : ∀ n, AEStronglyMeasurable (J n) (chartVol h1)
  mode_meas : ∀ n i, AEStronglyMeasurable (Z n i) (chartVol h1)
  density_bound : ∀ n, ∀ᵐ x ∂chartVol h1, |J n x|≤D
  mode_bound : ∀ n i, ∀ᵐ x ∂chartVol h1, ‖Z n i x‖≤Q*(b n/distanceR (b n) x)^4
  density_limit : ∀ᵐ x ∂chartVol h1, Tendsto (fun n => J n x) atTop (𝓝 1)
  mode_limit : ∀ i, ∀ᵐ x ∂chartVol h1, Tendsto (fun n => Z n i x) atTop (𝓝 (modeField 1 i x))

namespace PhysicalTests

def test (p : PhysicalTests h1) (n : ℕ) (i : Fin 3) (x : OpenChart) :=
  (momentCut (p.b n) (p.R n) x*p.J n x) • p.Z n i x

theorem measurable (p : PhysicalTests h1) (n i) :
    AEStronglyMeasurable (p.test n i) (chartVol h1) :=
  ((cut_meas (p.b n) (p.R n)).aestronglyMeasurable.mul (p.density_meas n)).smul (p.mode_meas n i)

theorem mode_size_bound (p : PhysicalTests h1) (n i) :
    ∀ᵐ x ∂chartVol h1, ‖p.Z n i x‖≤p.Q/(distanceR 1 x)^4 := by
  filter_upwards [p.mode_bound n i] with x h
  apply h.trans_eq
  have e : p.b n/distanceR (p.b n) x=1/distanceR 1 x := by
    rw [distance_scale]
    have v := p.radius n
    field_simp
  rw [e,div_pow,one_pow,←mul_div_assoc,mul_one]

theorem test_bound (p : PhysicalTests h1) (n i) :
    ∀ᵐ x ∂chartVol h1, ‖p.test n i x‖≤(p.D*p.Q)/(distanceR 1 x)^4 := by
  filter_upwards [p.mode_size_bound n i,p.density_bound n] with x m d
  have cut := cut_range (p.radius n) (p.R n) x
  have v := (mul_le_of_le_one_left (abs_nonneg (p.J n x)) cut.2).trans d
  rw [test,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg cut.1,mul_div_assoc]
  exact mul_le_mul v m (norm_nonneg _) p.density_const

theorem test_limit (p : PhysicalTests h1) (i) :
    ∀ᵐ x ∂chartVol h1, Tendsto (fun n => p.test n i x) atTop (𝓝 (modeField 1 i x)) := by
  filter_upwards [p.mode_limit i,p.density_limit] with x m d
  have h : Tendsto (fun n => momentCut (p.b n) (p.R n) x) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((cut_eventually p.radius p.expanding x).mono fun _ e => e.symm)
  simpa only [one_mul,one_smul] using! (h.mul d).smul m

end PhysicalTests

end Ricci5.EguchiHanson.Link
