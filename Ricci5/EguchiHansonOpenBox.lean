import Ricci5.EguchiHansonBoxIntegration

/-! A divergence theorem for the open Euler box. The radial density
has a zero trace at both ends. Only matching traces are required
for the other three fluxes. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

abbrev Polar := Ioo (0:ℝ) Real.pi
abbrev Az := Ioo (0:ℝ) (2*Real.pi)
abbrev OpenAngles := Polar ×ˢ Az ×ˢ Az
abbrev BoxField := Fin 4 → EulerShell → ℝ

structure BoxTrace (a : ℝ) (F : BoxField) : Prop where
  bolt : ∀ z∈OpenAngles, Tendsto (fun r => F 0 (r,z)) (𝓝[>] a) (𝓝 0)
  far : ∀ z∈OpenAngles, Tendsto (fun r => F 0 (r,z)) atTop (𝓝 0)
  pole : ∀ r∈Ioi a, ∀ p∈Az, ∀ q∈Az, Balanced Real.pi (fun t => F 1 (r,t,p,q))
  phi : ∀ r∈Ioi a, ∀ t∈Polar, ∀ q∈Az, Balanced (2*Real.pi) (fun p => F 2 (r,t,p,q))
  psi : ∀ r∈Ioi a, ∀ t∈Polar, ∀ p∈Az, Balanced (2*Real.pi) (fun q => F 3 (r,t,p,q))

structure BoxDeriv (a : ℝ) (F D : BoxField) : Prop where
  radial : ∀ y∈regularBox a, HasDerivAt (fun r => F 0 (r,y.2)) (D 0 y) y.1
  theta : ∀ y∈regularBox a, HasDerivAt (fun t => F 1 (y.1,t,y.2.2)) (D 1 y) y.2.1
  phi : ∀ y∈regularBox a, HasDerivAt (fun p => F 2 (y.1,y.2.1,p,y.2.2.2)) (D 2 y) y.2.2.1
  psi : ∀ y∈regularBox a, HasDerivAt (fun q => F 3 (y.1,y.2.1,y.2.2.1,q)) (D 3 y) y.2.2.2

theorem open_stokes {a : ℝ} {F D : BoxField}
    (t : BoxTrace a F) (d : BoxDeriv a F D)
    (i : ∀ k, IntegrableOn (D k) (regularBox a)) :
    (∫ y in regularBox a, ∑ k, D k y)=0 := by
  have p := Real.pi_pos
  have q : 0<2*Real.pi := by positivity
  rw [integral_finset_sum _ (fun k _ => i k)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have m := (isOpen_Ioo (a:=(0:ℝ)) (b:=2*Real.pi)).measurableSet
  have n := (isOpen_Ioo (a:=(0:ℝ)) (b:=Real.pi)).measurableSet
  fin_cases k
  · refine first_axis (n.prod (m.prod m)) (i 0) fun z hz iz => ?_
    exact radial_line (t.bolt z hz) (t.far z hz) (fun r hr => d.radial (r,z) ⟨hr,hz⟩) iz
  · refine other_axes measurableSet_Ioi (i 1) fun r hr ir => ?_
    refine first_axis (m.prod m) ir fun z hz iz => ?_
    exact angular_line p (t.pole r hr z.1 hz.1 z.2 hz.2)
      (fun u hu => d.theta (r,u,z) ⟨hr,hu,hz⟩) iz
  · refine other_axes measurableSet_Ioi (i 2) fun r hr ir => ?_
    refine other_axes n ir fun u hu iu => ?_
    refine first_axis m iu fun z hz iz => ?_
    exact angular_line q (t.phi r hr u hu z hz)
      (fun b hb => d.phi (r,u,b,z) ⟨hr,hu,hb,hz⟩) iz
  · refine other_axes measurableSet_Ioi (i 3) fun r hr ir => ?_
    refine other_axes n ir fun u hu iu => ?_
    refine other_axes m iu fun z hz iz => ?_
    exact angular_line q (t.psi r hr u hu z hz)
      (fun b hb => d.psi (r,u,z,b) ⟨hr,hu,hz,hb⟩) iz

end Ricci5.EguchiHanson.AngularForms.FrameJet
