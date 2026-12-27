import Ricci5.KummerOrbitMetricVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure JetSize (n : ℕ) (f : C2 → E) (D : ℝ) : Prop where
  smooth : ∀ x ∈ modeBall, ContDiffAt ℝ n f x
  bound : ∀ l : List C2, Short l → l.length ≤ n → LipSize (jetList l f) D

def tangentLift (v : C2) (f : C2 → E) (x : C2) := (f x,along v f x)

def tangentAction (Φ : E → F) (p : E × E) := fderiv ℝ Φ p.1 p.2

theorem action_smooth {Φ : E → F} {x : E × E} (h : ContDiffAt ℝ ∞ Φ x.1) :
    ContDiffAt ℝ ∞ (tangentAction Φ) x :=
  ((h.fderiv_right (m:=∞) (by simp)).comp x contDiffAt_fst).clm_apply contDiffAt_snd

theorem along_finite {f : C2 → E} {n : ℕ} {x : C2} (h : ContDiffAt ℝ (↑(n+1)) f x)
    (v : C2) : ContDiffAt ℝ n (along v f) x :=
  (h.fderiv_right (m:=n) (by simp)).clm_apply contDiffAt_const

theorem jet_prod_finite {f : C2 → E} {g : C2 → F} {n : ℕ} {x : C2}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (l : List C2) (hl : l.length ≤ n) :
    jetList l (fun y => (f y,g y)) x = (jetList l f x,jetList l g x) := by
  induction n generalizing f g l with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero (by omega : l.length = 0);rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons v l =>
      have e : along v (fun y => (f y,g y)) =ᶠ[𝓝 x] fun y => (along v f y,along v g y) := by
        filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y a b
        have d := ((a.differentiableAt (by simp)).hasFDerivAt.prodMk
          (b.differentiableAt (by simp)).hasFDerivAt).fderiv
        exact DFunLike.congr_fun d v
      exact (jet_germ l e).self_of_nhds.trans
        (ih (along_finite hf v) (along_finite hg v) l (by simpa using hl))

variable {n : ℕ} {D : ℝ} {f g : C2 → E}

theorem JetSize.lift (h : JetSize (n+1) f D) {v : C2} (hv : ‖v‖ ≤ 1) :
    JetSize n (tangentLift v f) D := by
  have sm x hx : ContDiffAt ℝ n f x := (h.smooth x hx).of_le (by simp)
  refine ⟨fun x hx => (sm x hx).prodMk (along_finite (h.smooth x hx) v),?_⟩
  intro l hs hl
  have e x hx : jetList l (tangentLift v f) x = (jetList l f x,jetList (v::l) f x) :=
    jet_prod_finite (sm x hx) (along_finite (h.smooth x hx) v) l hl
  have a := h.bound l hs (by omega)
  have b := h.bound _ (hs.cons hv) (by simpa using hl)
  intro x hx
  rw [e x hx]
  refine ⟨max_le (a x hx).1 (b x hx).1,?_⟩
  intro y hy
  rw [e y hy]
  exact max_le ((a x hx).2 y hy) ((b x hx).2 y hy)

theorem JetSize.congr (h : JetSize n f D) (e : EqOn f g modeBall) : JetSize n g D := by
  have eq x (hx : x ∈ modeBall) : f =ᶠ[𝓝 x] g := e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  refine ⟨fun x hx => (h.smooth x hx).congr_of_eventuallyEq (eq x hx).symm,?_⟩
  intro l hs hl x hx
  rw [←(jet_germ l (eq x hx)).self_of_nhds]
  refine ⟨(h.bound l hs hl x hx).1,?_⟩
  intro y hy
  rw [←(jet_germ l (eq y hy)).self_of_nhds]
  exact (h.bound l hs hl x hx).2 y hy

theorem JetSize.lift_sub {C : ℝ} (h : JetSize (n+1) f C)
    (k : JetSize (n+1) (g-f) D) {v : C2} (hv : ‖v‖ ≤ 1) :
    JetSize n (tangentLift v g - tangentLift v f) D := by
  apply (k.lift hv).congr
  intro x hx
  have df := (h.smooth x hx).differentiableAt (by simp)
  have dg : DifferentiableAt ℝ g x := by
    simpa using ((k.smooth x hx).differentiableAt (by simp)).add df
  simp only [tangentLift,along,fderiv_sub dg df,Pi.sub_apply,_root_.sub_apply,Prod.mk_sub_mk]

end Ricci5.Kummer.Forms.IndependentMarking
