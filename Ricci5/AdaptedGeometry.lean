import Ricci5.AffineSectional
import Ricci5.PlaneFrame
import Ricci5.SectionalNorm
import Ricci5.SliceStrain
import Ricci5.EguchiHansonChart

/-! Match the physical four-dimensional fibre and its rescaled Euler-angle
sample with the actual ambient coordinate point. The quadratic estimate
on the material metric derivative supplies the extrinsic error. -/

noncomputable section
open Filter Topology Matrix Set
open scoped ContDiff
namespace Ricci5
open EguchiHanson LocalMetric

theorem ChartRicciFlow.regular_spatial_chart {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X]
    {T : ℝ} (g : ChartRicciFlow X T) (c : X) {t : ℝ} (ht : t ∈ Ico 0 T)
    {x : Space5} (hx : x ∈ (chartAt Space5 c).target) : RegularAt (g.metric c t) x := by
  have hn := (chartAt Space5 c).open_target.mem_nhds hx
  refine ⟨Filter.mem_of_superset hn (fun y hy => g.positive c t ht y hy), ?_⟩
  intro i j
  have hc : ContDiffOn ℝ ∞ (fun y : Space5 => (t,y)) (chartAt Space5 c).target :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hs := (g.smooth c i j).comp hc (fun _ hy => ⟨ht,hy⟩)
  exact (hs.contDiffAt hn).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

namespace AdaptedGeometry

private theorem recover_point (x : Space5) : insertSlice (x 0) (tailCov x) = x := by
  ext k
  cases k using Fin.cases <;> rfl

/-- Write the induced metric in physical Euler coordinates, based at
(r,θ,φ,ψ)=(2a,π/2,0,0). The translation allows arbitrary chart origins. -/
def rawFibre (g : Space5 → MetricMatrix) (x : Space5) (a : ℝ) (y : Space4) : Mat4 :=
  induced g (x 0) (fun i => (x i.succ - samplePoint a i) + y i)

theorem sample_intrinsic {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x)
    {a : ℝ} (ha : 0 < a) :
    coordinateSectional (radialPull a (rawFibre g x a)) (samplePoint 1) 0 1 =
      coordinateSectional (induced g (x 0)) (tailCov x) 0 1 := by
  let b := fun i : Fin 4 => x i.succ - samplePoint a i
  have hs (i : Fin 4) : radialFactor a i ≠ 0 := by unfold radialFactor; split_ifs <;> positivity
  have hp : axisMap b (radialFactor a) (samplePoint 1) = tailCov x := by
    funext i
    fin_cases i <;> simp [axisMap, b, radialFactor, samplePoint, tailCov]
    ring
  have hr : RegularAt (induced g (x 0)) (axisMap b (radialFactor a) (samplePoint 1)) := by
    rw [hp]
    exact RegularAt.induced (by rwa [recover_point])
  change coordinateSectional (axisPull b (radialFactor a) (induced g (x 0))) (samplePoint 1) 0 1 = _
  rw [sectional_axisPull hr hs, hp]

structure PlaneComponents where
  uu : ℝ
  vv : ℝ
  uv : ℝ

def components (H B : Mat4) : PlaneComponents :=
  let u := planeFirst H 0
  let v := planeSecond H 0 1
  ⟨formValue B u u, formValue B v v, formValue B u v⟩

def second (g : Space5 → MetricMatrix) (x : Space5) : PlaneComponents :=
  components (tangents (g x)) (secondForm g x)

def strain (g : Space5 → MetricMatrix) (x : Space5) : Mat4 :=
  axialStrain g (x 0) (tailCov x)

def ambientPlane (g : Space5 → MetricMatrix) (x : Space5) : ℝ :=
  coordinateSectional g x (0:Fin 4).succ (1:Fin 4).succ

theorem sampled_gauss {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x) {a : ℝ} (ha : 0 < a) :
    coordinateSectional (radialPull a (rawFibre g x a)) (samplePoint 1) 0 1 =
      ambientPlane g x + (second g x).uu*(second g x).vv-(second g x).uv^2 := by
  have hp : RegularAt g (insertSlice (x 0) (tailCov x)) := by rwa [recover_point]
  have he := gauss_sectional hp (0:Fin 4) 1
  simp only [induced, recover_point] at he
  have hd := frame_determinant (tangents_posDef h.at_point) (secondForm g x) (i := (0:Fin 4)) (j := 1)
    (by decide) (secondForm_symm h 1 0)
  rw [sample_intrinsic h ha, he, ← hd]
  dsimp only [ambientPlane, second, components]
  ring

theorem sampled_norm {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x) :
    |ambientPlane g x| ≤ LocalMetric.riemannNorm g x :=
  abs_sectional_le_riemannNorm h (by decide)

private theorem strain_form {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x) (u v : Space4) :
    formValue (strain g x) u v = (2*lapse (g x))*formValue (secondForm g x) u v := by
  have hp : RegularAt g (insertSlice (x 0) (tailCov x)) := by rwa [recover_point]
  have he : strain g x = (2*lapse (g x)) • secondForm g x := by
    ext i j
    change axialStrain g (x 0) (tailCov x) i j=2*lapse (g x)*secondForm g x i j
    simpa only [recover_point] using (secondForm_strain hp i j).symm
  rw [he]
  exact (congrArg (fun w : Space4 => u ⬝ᵥ w)
    (Matrix.smul_mulVec (2*lapse (g x)) (secondForm g x : Mat4) v)).trans
    (dotProduct_smul _ u _)

/-- A single quadratic estimate on ∂z h − L_β h controls all three
orthonormal second-form components, with the lower bound for the lapse. -/
theorem second_bound_of_strain {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x)
    {a C N : ℝ} (hN : 0 < N) (hlo : N ≤ lapse (g x))
    (hb : ∀ w ∈ coordinatePlane (0 : Fin 4) 1,
      |a*formValue (strain g x) w w| ≤ C*formValue (tangents (g x)) w w) :
    |a*(second g x).uu| ≤ C/(2*N) ∧ |a*(second g x).vv| ≤ C/(2*N) ∧
    |a*(second g x).uv| ≤ C/(2*N) := by
  have hp : RegularAt g (insertSlice (x 0) (tailCov x)) := by rwa [recover_point]
  obtain ⟨hu,hv,huv⟩ := plane_polarization (tangents_posDef h.at_point) (axialStrain_symm hp) hb
    (i := 0) (j := 1) (by decide)
  have bound (u v : Space4) (hh : |a*formValue (strain g x) u v| ≤ C) :
      |a*formValue (secondForm g x) u v| ≤ C/(2*N) := by
    rw [strain_form h, mul_left_comm, abs_mul, abs_of_pos (mul_pos (by norm_num) (lapse_pos h.at_point))] at hh
    apply (le_div_iff₀ (by positivity : 0 < 2*N)).mpr
    calc
      _ ≤ |a*formValue (secondForm g x) u v| * (2*lapse (g x)) := by gcongr
      _ ≤ C := by rwa [mul_comm]
  exact ⟨bound _ _ hu, bound _ _ hv, bound _ _ huv⟩

end AdaptedGeometry
end Ricci5
