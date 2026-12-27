import Ricci5.EguchiHansonOpenTraces
import Ricci5.EguchiHansonBoltIntegrability

/-! A single periodic C¹ lift in the coordinate s=√(r−a) suffices
for both the boundary cancellation and flux integrability. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

open Ricci5.Kummer.Radial
variable {V : VField} {Z : ℕ → VField} {H : Field}

def NormalFlux.cut (f : NormalFlux a V) (hf : ∀ n x, Z n x=cut2 n (x 0) • V x) (n : ℕ) : NormalFlux a (Z n) where
  lift := cutLift a n f.lift
  diff := cutLift_diff a n f.diff
  represents := cutLift_agrees hf n f.represents
  phi s hs t ht q hq := congrArg (fun v : Space4 => cut2 n (normalR a s) • v) (f.phi s hs t ht q hq)
  psi s hs t ht p hp := congrArg (fun v : Space4 => cut2 n (normalR a s) • v) (f.psi s hs t ht p hp)

theorem NormalFlux.box_of_cut (f : NormalFlux a V) (hf : ∀ n x, Z n x=cut2 n (x 0) • V x) (ha : 0<a) (n : ℕ) :
    BoxTrace a (boxFlux a (Z n)) := by
  let g := f.cut hf n
  let A := fromNormal a g.lift
  have eq (y : EulerShell) (m : y∈regularBox a) : Z n (coords y)=A (coords y) :=
    g.represents _ m
  have far (z) (hz : z∈OpenAngles) : ∀ᶠ r in atTop, A (coords (r,z)) 0=0 := by
    filter_upwards [eventually_gt_atTop a,eventually_ge_atTop (2*(n+1:ℝ))] with r hr he
    have v : cut2 n r=0 := by
      rw [cut2,Ricci5.Kummer.Radial.cutoff_outer ((le_div_iff₀ (by positivity)).mpr he)]
      norm_num
    rw [←eq (r,z) ⟨hr,hz⟩,hf,show coords (r,z) 0=r from rfl,v,zero_smul]
    rfl
  have tr : EulerTraces a A :=
    ⟨g.raw.near,far,g.raw.polar,g.raw.phi,g.raw.psi⟩
  refine (angle_traces ha tr).congr ?_
  intro i y m
  unfold boxFlux densitized
  rw [eq _ m]

theorem NormalFlux.box (f : NormalFlux a (rawFlux a H)) (ha : 0<a) (n : ℕ) :
    BoxTrace a (boxFlux a (testFlux a H n)) :=
  f.box_of_cut (test_flux_value a H) ha n

theorem NormalFlux.int (f : NormalFlux a (rawFlux a H)) (ha : 0<a)
    (h : ∀ y∈regularBox a, C2 H (coords y)) (n : ℕ) (p : Fin 4) :
    IntegrableOn (boxGrad a (testFlux a H n) p) (regularBox a) :=
  cut_grad_mem ha (test_flux_value a H) (fun j y m => testFlux_diff ha m (h y m) j)
    f.represents f.diff n p

end Ricci5.EguchiHanson.AngularForms.FrameJet
