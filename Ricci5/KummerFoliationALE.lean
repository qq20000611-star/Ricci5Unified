import Ricci5.KummerFoliationGood

/-! # The ALE families meet all geometric B4 hypotheses from their actual coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

namespace Good
variable (h : Good B V p)
include h

theorem slice_mode :
    spatial (leaf (move (base B) (motion B V)) p.1) p.2 =
      spatial (rawMode (B p.1) (ALE.velocity (B p.1) (deriv B p.1) (V p.1))) p.2 := by
  let v := ALE.velocity (B p.1) (deriv B p.1) (V p.1)
  have e : leaf (move (base B) (motion B V)) p.1 =ᶠ[𝓝 p.2] rawMode (B p.1) v :=
    ((inc p).continuousAt.eventually h.near).mono fun _ l => l.actual_mode
  simp only [spatial,e.self_of_nhds,e.fderiv_eq,e.fderiv.fderiv_eq]
  rfl

theorem model (f : Frame Space4 I) :
    Spatial.Model f (spatial (leaf (base B) p.1) p.2) (inverse B p)
      (spatial (leaf (move (base B) (motion B V)) p.1) p.2) := by
  rw [h.slice_mode]
  exact Spatial.radial_model h.size h.place f _

theorem splitting (f : Frame Space4 I) :
    (drift (motion B V) p).Exact f 1 (inverse B p) (bundleJet (base B) p) := by
  refine Foliation.exact h.metric h.spin ?_ (h.near.mono fun _ e => e.model f)
  exact h.near.mono fun _ l => Spatial.symm (Spatial.definite l.size l.place)

theorem acceleration_eq :
    mat ((drift (motion B V) p).split (bundleJet (base B) p)).Q =
      ALE.changeRate (ALE.strain B V) (ALE.beta (B p.1) (V p.1)) p.1 p.2 := by
  have a := (move_smooth h.metric h.spin).differentiableAt one_ne_zero
  have e : ∀ᶠ z in 𝓝 p, entries (move (base B) (motion B V)) z.1 z.2 =
      ALE.strain B V z.1 z.2 := h.near.mono fun _ l => l.strain
  have t : Tendsto (fun s => (s,p.2)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have u := ALE.change_congr (H:=entries (move (base B) (motion B V))) (W:=ALE.strain B V)
    (V:=leaf (motion B V) p.1) (t:=p.1) (x:=p.2) (t.eventually e) ((inc p).continuousAt.eventually e)
  refine Eq.trans ?_ ((change a (h.spin.differentiableAt (by norm_num))).trans u)
  funext i j
  exact ((drift _ _).split_Q _ _ _).trans (acceleration h.metric h.spin _ _)

end Good

end Ricci5.Foliation
