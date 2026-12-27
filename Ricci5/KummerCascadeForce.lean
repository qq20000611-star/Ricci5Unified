import Ricci5.KummerCascadeProjection

/-! # Continuity at every interior point of the open phase strip -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cascade

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open WaveFront (left right Matches late)
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {B δ s C : ℝ} {n : ℕ} {e : 0 ≤ c+1}
open Kummer.Terminal
variable {N : Box L c l M B → Tensor} {j₀ : Box L c l M B} {u : Point} {b : Tip}

theorem diffusion (L : Setup) (c l M B : ℝ) (i : Fin 3) (u : Point) :
    Continuous (fun j : Box L c l M B => Assembly.diffusion L.slab 0 u (L.field l (phase j)) i) := by
  have h (s : Slot) : Continuous (fun j : Box L c l M B => L.field l (phase j) i s u) :=
    continuous_const.add ((continuous_apply u).comp
      ((continuous_apply s).comp ((continuous_apply i).comp phase_cont)))
  exact ((h .t).sub (continuous_const.mul (h .zz))).sub (continuous_const.mul (h .z))

theorem Source.correction_cont (d : Source L c l M B N) (q : Prepared L l) (r : B ≤ L.width)
    (m : t ∈ Ico 0 (duration L)) (b : Tip) (y : Circle) :
    Continuous (fun j => correction L l (phase j) (state j) (N j) b t y) := by
  refine continuous_iff_ultrafilter.mpr ?_
  intro j p h
  obtain ⟨a,w,g⟩ := q.stage m.2
  have k : t ∈ Icc 0 a.T := ⟨m.1,g.le⟩
  have v : Ward.Available p.toFilter a c M (state (B:=B)) := Eventually.of_forall fun i =>
    Pond.expanded i.property.1 w
  have e : Tendsto (phase (B:=B)) p.toFilter (𝓝 (phase j)) := (phase_cont.tendsto j).mono_left h
  have u : ∀ᶠ i in p.toFilter, phase i ∈ L.ball l := Eventually.of_forall (ball r)
  have f := MomentFlow.feedback_limit q (ball r j) m e u
    (MomentFlow.tracks v ((state_cont.tendsto j).mono_left h)) k b y
  have l := MomentFlow.pick_limit q (ball r j) k e u (d.limit t m j p h)
    (d.regular j _ w) (Eventually.of_forall fun i => d.regular i _ w) b y
  exact l.add f

theorem Source.force_cont (d : Source L c l M B N) (q : Prepared L l) (r : B ≤ L.width)
    (i : Fin 3) (u : Point) (m : u ∈ L.domain) :
    Continuous (fun j => force N j i u) :=
  (diffusion L c l M B i u).add ((continuous_apply i).comp
    (d.correction_cont q r (start m) 0 (Circle.exp u.2)))

end Ricci5.Cascade
