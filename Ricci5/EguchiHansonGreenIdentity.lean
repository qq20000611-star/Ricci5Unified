import Ricci5.EguchiHansonFrameFlux
import Ricci5.EguchiHansonFrameWeitzenbock
import Ricci5.EguchiHansonParallelLichnerowicz

/-! Local energy identity for a genuine left-form component. The
formula holds before choosing a cutoff or integrating. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

variable {P H : Field} {f : Space4 → ℝ}

theorem green (ha : 0<a) (hx : x∈chart a) (p : FD P x) (hp : LeftForm (P x))
    (h : C2 H x) (hs : ∀ᶠ y in 𝓝 x, LeftForm (H y)) :
    contract (P x) (tensorLichnerowicz a H x)+4*(delta a P x ⬝ᵥ delta a H x)=
      4*divergence a (flux P (delta a H)) x := by
  rw [flux_divergence ha hx p h,left_weitzenbock ha hx h hs hp]
  ring

theorem FD_scale (d : DifferentiableAt ℝ f x) (h : FD H x) :
    FD (fun y => f y • H y) x := fun k l => d.mul (h k l)

theorem nabla_scale (a : ℝ) (d : DifferentiableAt ℝ f x) (h : FD H x) (i : Fin 4) :
    frameNabla a (fun y => f y • H y) i x=dir a i f x • H x+f x • frameNabla a H i x := by
  have u (k l) : dir a i (fun y => (f y • H y) k l) x=
      dir a i f x*H x k l+f x*dir a i (fun y => H y k l) x := dir_mul a i d (h k l)
  funext k l
  simp only [frameNabla,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,dir] at *
  rw [u]
  ring

def radialSymbol (a : ℝ) (H : Field) (x : Space4) : Space4 :=
  fun k => (radialLength a (x 0))⁻¹*H x k 0

theorem delta_radial (ha : 0<a) (hx : x∈chart a) {g : ℝ → ℝ} {v : ℝ}
    (d : HasDerivAt g v (x 0)) (h : FD H x) :
    delta a (fun y => g (y 0) • H y) x=
      g (x 0) • delta a H x+v • radialSymbol a H x := by
  have dc := d.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Fin 4 => ℝ) 0 x)
  have df : DifferentiableAt ℝ (fun y : Space4 => g (y 0)) x := dc.differentiableAt
  have dx (i : Fin 4) : dir a i (fun y : Space4 => g (y 0)) x=
      v*((radialLength a (x 0))⁻¹*(Pi.single i (1:ℝ) : Space4) 0) := by
    unfold dir
    have r := congrArg (fun D : Space4 →L[ℝ] ℝ => D (frameDirection a x i)) dc.fderiv
    simp only [Function.comp_def] at r
    refine r.trans ?_
    simp [frameDirection_radial ha hx]
  funext k
  simp only [delta,nabla_scale a df h,dx,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,radialSymbol]
  simp [Pi.single_apply,ite_mul]
  <;> ring

theorem radial_green (ha : 0<a) (hx : x∈chart a) {g : ℝ → ℝ} {v : ℝ}
    (d : HasDerivAt g v (x 0)) (h : C2 H x) (hs : ∀ᶠ y in 𝓝 x, LeftForm (H y)) :
    contract (g (x 0) • H x) (tensorLichnerowicz a H x)+
      4*((g (x 0) • delta a H x+v • radialSymbol a H x) ⬝ᵥ delta a H x)=
      4*divergence a (flux (fun y => g (y 0) • H y) (delta a H)) x := by
  have df : DifferentiableAt ℝ (fun y : Space4 => g (y 0)) x :=
    (d.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Fin 4 => ℝ) 0 x)).differentiableAt
  rw [←delta_radial ha hx d (FD_of_C2 h)]
  exact green ha hx (FD_scale df (FD_of_C2 h)) (hs.self_of_nhds.scale _) h hs

end Ricci5.EguchiHanson.AngularForms.FrameJet
