import Ricci5.KummerB4FluxDerivative

/-! # Continuity of the coefficients in the weak formula -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} [Fintype ι]

variable (a : Frame V ι) (x y : V) {Y : Type*} [TopologicalSpace Y]
    {r : Y → Value V} {d : Y → Rate V}

theorem flux_cont (h : Continuous r) (i : Term ι) :
    Continuous (fun p => (r p).flux a x y i) := by
  match i with
  | none | some none | some (some none) | some (some (some _)) =>
    simp only [Value.flux,Value.metric,Value.conn,Value.drift,Value.lapse]
    fun_prop

theorem lower_cont (h : Continuous r) :
    Continuous (fun p => (r p).lower a x y) := by
  simp only [Value.lower,Value.grad,Value.conn,Value.drift,Value.lapse]
  fun_prop

structure CRate (d : Y → Rate V) : Prop where
  time : ∀ x y, Continuous (fun p => (d p).dt x y)
  conn : ∀ v x y, Continuous (fun p => (d p).dc v x y)
  drift : ∀ v, Continuous (fun p => (d p).dw v)

theorem derivative_cont (h : Continuous r) (k : CRate d) (i : Term ι) :
    Continuous (fun p => (r p).derivative a x y (d p) i) := by
  match i with
  | none => exact k.time _ _
  | some none | some (some none) | some (some (some _)) =>
    have e := k.conn
    have q := k.drift
    simp only [Value.derivative,Value.grad,Value.metric,Value.drift,Value.lapse]
    fun_prop
end Weak

end Ricci5.Kummer.Residual
