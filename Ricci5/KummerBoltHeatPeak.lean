import Ricci5.KummerBoltHeatPenalty

/-! # A penalized space-time maximum contradicts the subheat inequality -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltHeat

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open BoltFrame (encode)
open BoltScalar (roof)
open Spatial (standard)
variable {p : C2} {i : Bool} {V : ALE.Spin} {f : Quantity} {w : Space Space4}
  {s T t l u L η D δ z₀ z : ℝ}

variable [FlatShape]
namespace Subheat
variable (h : Subheat V T f)
include h

theorem no_peak (he : 0 < η) (cut : D+2*δ < η*16)
    (m : t ∈ Ioc s T) (n : z ∈ Ioo l u) (q : fibreSquare p < L)
    (top : ∀ r y w, (r,y,w) ∈ cylinder s T l u L →
      penalize f η D δ T z₀ r y i w ≤ penalize f η D δ T z₀ t z i p) : False := by
  have tm : 0 ≤ deriv (fun r => f r z i p) t + D := by
    have d := (h.time t m.2 z i p).hasDerivAt
    have e : HasDerivAt (fun r => f r z i p + D*(r-T))
        (deriv (fun r => f r z i p) t+D) t := by
      simpa using! d.add (((hasDerivAt_id' t).sub_const T).const_mul D)
    rw [←e.deriv]
    apply FlatHeat.past_derivative m.1 e.differentiableAt
    intro r b
    have v := top r z p ⟨⟨b.1,b.2.trans m.2⟩,⟨n.1.le,n.2.le⟩,q.le⟩
    unfold penalize at v
    linarith
  have mx : IsLocalMax (penalty η δ z₀ (view f t i)) (z,encode p) := by
    have e : roof (encode p) < L := by simpa [roof] using q
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds n),
        (BoltScalar.smooth.continuous.comp continuous_snd).continuousAt.eventually (gt_mem_nhds e)]
      with w j k
    have a := top t w.1 (encode.symm w.2) ⟨⟨m.1.le,m.2⟩,⟨j.1.le,j.2.le⟩,
      (show roof w.2 < L from k).le⟩
    change penalty η δ z₀ (view f t i) w ≤ penalty η δ z₀ (view f t i) (z,encode p)
    simp only [penalty,Pi.add_apply,Pi.smul_apply,view,Function.comp_apply,
      show ∀ w : Space Space4, v w = w.2 from fun _ => rfl,
      roof,smul_eq_mul,encode.symm_apply_apply]
    unfold penalize at a
    linarith only [a]
  linarith only [tm,h.gap m.2 i mx he,h.pde t m.2 z i p,cut]

end Subheat

end Ricci5.BoltHeat
