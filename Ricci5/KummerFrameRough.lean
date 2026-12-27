import Ricci5.KummerFrameCovariant
import Ricci5.KummerFrameTrace

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Naturality of the rough Laplacian on genuine covectors under an
invertible linear coordinate change, proved on a local germ. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}

theorem nabla (hC : IsUnit C.det) (hg : RegularAt g (act C x))
    {T : MetricField} (d : ∀ a b, DifferentiableAt ℝ (fun z => T z a b) (act C x))
    (i j k : I) :
    nablaTensor (metric C g) (metric C T) x i j k =
      three C (nablaTensor g T (act C x)) i j k := by
  rw [nablaTensor,d_metric d]
  simp only [metric_at]
  erw [pair_tensor hC hg (T (act C x)) i j k,last_pair hC hg (T (act C x)) i j k,three_sub,three_sub]
  rfl

theorem second (hC : IsUnit C.det) (hg : RegularAt g (act C x))
    (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) (act C x)) (i j k : I) :
    nablaTensor (metric C g) (gradOne (metric C g) (form C v)) x i j k =
      three C (nablaTensor g (gradOne g v) (act C x)) i j k := by
  have e : gradOne (metric C g) (form C v) =ᶠ[𝓝 x] metric C (gradOne g v) := by
    have reg : ContinuousAt (act C) x := (act C).continuous.continuousAt
    have hs := eventually_all.mpr fun j => (hv j).eventually (by decide)
    filter_upwards [reg.eventually hg.near,reg.eventually hs] with y hy hd
    exact first hC hy (fun j => (hd j).differentiableAt (by norm_num))
  have p : (fun z => gradOne (metric C g) (form C v) z j k) =ᶠ[𝓝 x]
      fun z => metric C (gradOne g v) z j k := e.mono fun z hz => congrArg (fun M : Square => M j k) hz
  rw [← nabla hC hg (T:=gradOne g v) (grad_diff (b:=v) hg hv)]
  rw [nablaTensor,nablaTensor,partial_germ_eq p,e.eq_of_nhds]

theorem rough (hC : IsUnit C.det) (hg : RegularAt g (act C x))
    (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) (act C x)) :
    roughOne (metric C g) (form C v) x = form C (roughOne g v) x := by
  funext k
  rw [form_at,roughOne]
  simp only [second hC hg hv]
  exact contract_three hC (g (act C x)) (nablaTensor g (gradOne g v) (act C x)) k

theorem frame_rough {B : Square} (hB : IsUnit B.det) (hg : RegularAt g (act B⁻¹ x))
    (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) (act B⁻¹ x)) :
    roughOne (frameMetric B g) (frameForm B v) x = frameForm B (roughOne g v) x := by
  have h : IsUnit B⁻¹.det := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact hB.inv
  exact rough h hg hv

end Ricci5.Kummer.Schauder.SecondOrder.Frame
