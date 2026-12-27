import Ricci5.KummerEchoAffine

/-! # Vanishing reaction in every core observation -/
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

open BaseMetric (lateral)
theorem bolt (C : ∀ i, Core (w.index i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (j : J) :
    Decays p 1 L.p.α (load w (fun i => .inr (C i)) (feedback w) j) z := by
  obtain ⟨r,m⟩ := Rescaling.core (W₀:=w) C h d
  obtain ⟨i₀,h₁⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun b' n => (C n).b = b')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨d₀,h₂⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun d' n => (C n).d = d')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨o,q,a⟩ := Core.extract p w.small C
  have t : Profile p z.2 (fun i y => (C i).p+shrink L • lateral y)
      (q+shrink L • lateral z.2) := by
    refine .mk (fun u y => u+shrink L • lateral y) a.plane ?_
    unfold lateral Function.uncurry; fun_prop
  have k := (m.scale.div_const (shrink L))
  have v := affine m t (R:=fun i => (C i).mass) (s:=r/shrink L) (by
    apply k.congr'
    filter_upwards with i
    rw [Core.radius]
    have := shrink_pos L
    field_simp) (div_pos m.positive (shrink_pos L)) i₀ d₀ j
  apply v.congr
  filter_upwards [joint_fst.eventually h₁,joint_fst.eventually h₂] with y e₁ e₂
  change _ = (C y.1).radius^2 * (C y.1).read c (feedback w y.1) j y.2
  rw [normed,e₁,e₂,mul_assoc]

end Ricci5.Echo
