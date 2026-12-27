import Ricci5.KummerStillClosed

/-! # Transfer of cancellations under a fixed transverse map -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : Sheet W} {κ : Type*} [Fintype κ] {d : Frame (Space W) κ} {ψ : Spin × X → W}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
theorem chain {f : X → W} (m : DifferentiableAt ℝ f x) (b : Spin) (v : Spin × X) :
    fderiv ℝ (fun q : Spin × X => f q.2) (b,x) v = fderiv ℝ f x v.2 :=
  DFunLike.congr_fun (m.hasFDerivAt.comp (b,x)
    (ContinuousLinearMap.snd ℝ Spin X).hasFDerivAt).fderiv v

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
theorem rigid {f : X → W} (m : ContDiffAt ℝ ∞ f x)
    (h : ∀ᶠ p in 𝓝 (b,x), ∀ y z, H.metric p y z =
      G.metric (p.1,f p.2) (fderiv ℝ f p.2 y) (fderiv ℝ f p.2 z))
    (k : ∀ᶠ p in 𝓝 (b,x), ∀ w, fderiv ℝ f p.2 (H.lift p w) = G.lift (p.1,f p.2) w) :
    Ribbon.Covers H G (fun z => f z.2) (b,x) := by
  have u : ∀ᶠ z : Spin × X in 𝓝 (b,x), DifferentiableAt ℝ f z.2 :=
    continuousAt_snd.tendsto.eventually ((m.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp) |>.mono fun _ r =>
      r.differentiableAt (by simp))
  refine ⟨m.comp _ contDiffAt_snd,?_,?_⟩
  · filter_upwards [u,h] with z l r
    intro y w
    simp only [Ribbon.push, chain l]
    exact r y w
  filter_upwards [u,k] with z l r
  intro v
  rw [chain l]
  exact r v

end Ricci5.Still
