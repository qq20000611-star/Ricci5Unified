import Ricci5.MetricMovingError
import Ricci5.KummerRoughFlat
import Ricci5.KummerOpenJets

/-! Local C² approximation of a constant Euclidean metric on the
punctured cover or the exterior lift gives convergence at moving points. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatCone
open Hopf LocalMetric LocalMetric.ShiftedSlice
open ChartCompactness
abbrev Mat := CoordinateMatrix 4
variable {Ω : Set Source} {c : ℝ} {g : ℕ → Source → Mat} {u : ℕ → Source → Source}
  {v : Source → Source} {φ : ℕ → ℕ}

def FlatControl (Ω : Set Source) (c : ℝ) (g : ℕ → Source → Mat) : Prop :=
  ∀ K : Set Source, IsCompact K → K ⊆ Ω → ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ x ∈ K, JetBoundAt x (fun y => g n y - flatMetric c y) (t n)

theorem FlatControl.subseq (h : FlatControl Ω c g) (hm : StrictMono φ) :
    FlatControl Ω c (g ∘ φ) := by
  intro K compact sub
  obtain ⟨t,ht,H⟩ := h K compact sub
  exact ⟨t ∘ φ,ht.comp hm.tendsto_atTop,hm.tendsto_atTop.eventually H⟩

theorem FlatControl.jets (h : FlatControl Ω c g) (ho : IsOpen Ω)
    {x : ℕ → Source} {p : Source} (hp : p∈Ω) (hx : Tendsto x atTop (𝓝 p)) :
    MetricTwoJetLimit atTop x p g (flatMetric c) := by
  obtain ⟨r,hr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  obtain ⟨t,ht,H⟩ := h _ (isCompact_closedBall _ _) inc
  refine MetricTwoJetLimit.of_moving_error (e:=fun n y => g n y - flatMetric c y)
    hx (fun _ _ => contDiff_const) ?_ ?_ ht
  · exact Eventually.of_forall fun n => Eventually.of_forall fun y => by
      change g n y = flatMetric c y + (g n y - flatMetric c y)
      rw [add_comm,sub_add_cancel]
  · filter_upwards [H,hx.eventually (closedBall_mem_nhds p hr)] with n hn near
    exact hn _ near

end Ricci5.Kummer.FlatCone
