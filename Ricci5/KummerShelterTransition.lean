import Ricci5.KummerShelterShell

/-! # Coordinate invariance for the twisted shell at every parameter including zero -/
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

theorem velocity_d (h : Band v) (η b : ℝ) (q : C2) (w : Spin) :
    fderiv ℝ (inverse η) (v,q) (flow (modelAt η b) (v,q) w) =
      (base b).lift (pad (inverse η) (v,q)) w := by
  let j := (v,unwind (v,η) q)
  have a : inverse η ∘ pad (forward η) =ᶠ[𝓝 j] Prod.snd :=
    (continuousAt_fst.tendsto.eventually h.nearby).mono fun _ l =>
      (Twisted.inverse (p:=(_,η)) l _).1
  have e : pad (forward η) j = (v,q) := Prod.ext rfl (Twisted.inverse (p:=(v,η)) h q).2
  have g := ((regular_at h η (unwind (v,η) q)).2.differentiableAt (by simp)).hasFDerivAt
  have m := (ContinuousLinearMap.fst ℝ Spin C2).hasFDerivAt.prodMk g
  have l : DifferentiableAt ℝ (inverse η) (pad (forward η) j) := by
    rw [e]; exact (regular_at h η q).1.differentiableAt (by simp)
  have s := l.hasFDerivAt.comp j m
  have t := a.fderiv_eq (𝕜:=ℝ)
  have r := s.fderiv
  rw [e] at r
  rw [r,fderiv_snd] at t
  exact DFunLike.congr_fun t (flow (base b) j w)

theorem covered (h : Band v) (η b : ℝ) (q : C2) :
    Ribbon.Covers (modelAt η b) (base b) (inverse η) (v,q) := by
  have d : ∀ᶠ z : Pair in 𝓝 (v,q), Band z.1 := continuousAt_fst.tendsto.eventually h.nearby
  refine ⟨(regular_at h η q).1,?_, d.mono fun z l => velocity_d l _ _ _⟩
  filter_upwards [d] with z l
  intro i j
  rcases z with ⟨w,x⟩
  rw [inverse_d l,inverse_d l]
  rfl

end Ricci5.Shelter
