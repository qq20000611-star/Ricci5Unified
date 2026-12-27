import Ricci5.KummerOuterPlane

/-! # Linearity and frequency-wise backward evolution of a finite terminal sum -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

theorem along_pd (a : ContDiff ℝ ∞ F) (i : Dir) : Along i F (pd i F) :=
  fun z => by simpa only [line_zero] using! pd_diff a i z 0

theorem add_pd (a : ContDiff ℝ ∞ F) (b : ContDiff ℝ ∞ G) (i : Dir) :
    pd i (fun z => F z + G z) = fun z => pd i F z + pd i G z :=
  funext fun z => pd_eq (a.add b) ((along_pd a i z).add (along_pd b i z))

theorem scale_pd (a : ContDiff ℝ ∞ F) (c : ℝ) (i : Dir) :
    pd i (fun z => c * F z) = fun z => c * pd i F z :=
  funext fun z => pd_eq (contDiff_const.mul a) ((along_pd a i z).const_mul c)

theorem Wave.add (p : Wave S F) (q : Wave S G) : Wave S fun z => F z + G z := by
  refine ⟨p.smooth.add q.smooth,fun v h z => by rw [p.period _ h,q.period _ h],?_⟩
  intro z
  simp only [add_pd p.smooth q.smooth,add_pd (smooth_pd p.smooth _) (smooth_pd q.smooth _),
    p.heat,q.heat,Finset.sum_add_distrib]

theorem Wave.scale (p : Wave S F) (c : ℝ) : Wave S fun z => c * F z := by
  refine ⟨contDiff_const.mul p.smooth,fun v h z => by rw [p.period _ h],?_⟩
  intro z
  simp only [scale_pd p.smooth,scale_pd (smooth_pd p.smooth _),p.heat,Finset.mul_sum]

theorem Wave.sum {I : Type*} {f : I → Field} (p : ∀ i, Wave S (f i)) (d : Finset I) :
    Wave S fun z => ∑ i ∈ d, f i z := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    have h : Frequency S 0 := fun _ _ => ⟨0,by simp⟩
    simpa using (h.plane 0 0).scale 0
  | insert i d j a => simpa only [Finset.sum_insert j] using (p i).add a

theorem FiniteTrig.evolve (p : FiniteTrig S f) (T : ℝ) :
    ∃ F, Wave S F ∧ ∀ x, F (T,x) = f x := by
  induction p with
  | wave h a => exact ⟨_,h.plane T a,fun x => by simp [plane]⟩
  | add _ _ h k =>
    obtain ⟨F,r,j⟩ := h
    obtain ⟨G,b,d⟩ := k
    exact ⟨_,r.add b,fun x => by rw [j,d]⟩
  | scale c _ h =>
    obtain ⟨F,r,j⟩ := h
    exact ⟨_,r.scale c,fun x => by rw [j]⟩

end Ricci5.Outer
