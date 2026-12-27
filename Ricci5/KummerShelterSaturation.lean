import Ricci5.KummerShelterOuter

/-! # Exact replacement of a diverging twist parameter by a fixed finite one -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

open Twisted
open Ribbon (flow pad push)

open Collar
variable {a : ℝ}

theorem same (h : Band v) (g : Far η v q) (l : Far t v q) :
    forward η =ᶠ[𝓝 (v,q)] forward t ∧ inverse η =ᶠ[𝓝 (v,q)] inverse t := by
  have e := (g.open_at h).and (l.open_at h)
  exact ⟨e.mono fun _ k => (fixed k.1.1 k.1.2).1.trans (fixed k.2.1 k.2.2).1.symm,
    e.mono fun _ k => (fixed k.1.1 k.1.2).2.trans (fixed k.2.1 k.2.2).2.symm⟩

theorem saturated (h : Band v) (g : Far η v q) (l : Far t v q) (b : ℝ) :
    (modelAt η b).metric (v,q) = (modelAt t b).metric (v,q) ∧ pole η b (v,q) = pole t b (v,q) := by
  have d := (same h g l).2
  have m : pad (inverse η) (v,q) = pad (inverse t) (v,q) := Prod.ext rfl d.eq_of_nhds
  constructor
  · apply ContinuousLinearMap.ext; intro i
    apply ContinuousLinearMap.ext; intro j
    change shell _ _ _ _ _ = shell _ _ _ _ _
    rw [apply_shell,apply_shell,←inverse_d h,←inverse_d h,←inverse_d h,←inverse_d h]
    simp only [Ribbon.push,d.fderiv_eq]
    rw [show unwind (v,η) q = unwind (v,t) q from d.eq_of_nhds]
  have e : flatNorm (inverse t (v,q)) = flatNorm q := (stable (p:=(v,t)) h q).1
  have r := (same h (q:=inverse t (v,q)) (η:=η) (t:=t)
    (by rwa [Far,e]) (by rwa [Far,e])).1
  apply ContinuousLinearMap.ext; intro w
  rw [pole_apply,pole_apply,m]
  exact DFunLike.congr_fun r.fderiv_eq _

theorem matches_far (h : Band v) (m : 0 < a) (k : 0 < r) (s : 0 < S)
    (e : flatNorm (r • q) < S) (g : Far η v q) (l : Far (r^2/a) v q) :
    Magnify.Matches r (a^2) (modelAt η ((a/r)^2)) (actual S) v q := by
  have j := matches_full h m k s e
  have z := (g.open_at h).and (l.open_at h)
  refine ⟨k,?_,?_⟩
  · filter_upwards [z,j.metric] with p d u
    exact (saturated d.1.1 d.1.2 d.2.2 _).1.trans u
  filter_upwards [z,j.lift] with p d u
  intro w
  exact (congrArg (fun f : Spin →L[ℝ] C2 => r • f w)
    (saturated d.1.1 d.1.2 d.2.2 _).2).trans (u w)

end Ricci5.Shelter
