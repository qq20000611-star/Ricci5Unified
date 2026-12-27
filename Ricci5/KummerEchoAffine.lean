import Ricci5.KummerEchoReturn

/-! # Decay of the true inserted tensor in a changing bolt chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

variable {s : ℝ} {H : ℕ → E → C2} {q : C2}
    (h : Profile p z.2 H q)
    (a : Tendsto (fun i => R i / mass w σ δ θ z i) p (𝓝 s)) (k : 0 < s)

include m h a k
theorem affine (i₀ : Tip) (d₀ : Bool) (j : J) :
    Decays p T L.p.α (fun i y => (δ i)^2*g i*Reframe.record (R i) i₀ d₀ (feedback w i)
      (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y) (H i y.2) j) z := by
  obtain ⟨v,d,u⟩ := other m a k
  have f := u.prod (location h T L.p.holder)
  have l := action (fun i y => CapWrite.column d₀
    ((R i^2)⁻¹ • spin w σ δ θ i y,flat (H i y.2,0)))
    (fun i y => g i • signal w σ δ θ i₀ i y) (signal_decay m i₀) j
    (fun x => (f.comp (CapWrite.column_smooth _ d d₀ (Spatial.unit x) j)).control)
  obtain ⟨v₀,w₀⟩ := shrinkage a k
  have t := Lens.varying ((m.scale.div a k.ne').pow 2) T L.p.α z
  apply (l.mul t).congr
  filter_upwards [joint_fst.eventually v₀,chart_entry w₀ h T] with y h₀ q₀
  have b := congrFun (Insertion.read fits ((w.index y.1).valid.ready.atTime
    (atTime (σ y.1) (δ y.1) y.2) (Circle.exp (angle (θ y.1) (δ y.1) y.2))) q₀ i₀ d₀
    (CapWrite.shifts (w.index y.1).path (w.index y.1).T patch (w.U y.1)) h₀) j
  change ((R y.1)^2 • Reframe.record _ _ _ (feedback w y.1) _ _ _) j =
    CapWrite.column d₀ ((R y.1^2)⁻¹ • spin w σ δ θ y.1 y.2,flat (H y.1 y.2.2,0))
      (signal w σ δ θ i₀ y.1 y.2) j at b
  rw [map_smul,Pi.smul_apply,smul_eq_mul,←b,Pi.smul_apply,smul_eq_mul]
  have h₁ := Rescaling.positive w σ δ θ z y.1
  rw [Pi.div_apply]
  field_simp

end Ricci5.Echo
