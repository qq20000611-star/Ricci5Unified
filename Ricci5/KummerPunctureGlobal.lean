import Ricci5.KummerPunctureExterior

/-! # Recovering the limiting drive and killing it by the tip bound -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

open A6.Time
variable {A : E ≃L[ℝ] E} {L : Cover} {l₀ r₀ : ℝ}

def VanishesAt (p : Ultrafilter I) (A : E ≃L[ℝ] E) (a T c M : ℝ) (f : I → Field) :=
  ∀ᶠ x in 𝓝 (event A a), Outer.off x ≠ 0 → ∀ᶠ t in 𝓝[<] T,
    ∀ᶠ i in p, |f i (t,x)| ≤ M * (Real.sqrt (T-t) + ‖x-event A a‖)^(c+1) / ‖Outer.off x‖

theorem Exterior.tip (k : Fraction α) (j : Exterior p α T L f)
    (e : Aligned A) (t : 0 < T) (b : VanishesAt p A a T c M f) :
    TipLimit A a T c M (limit p f) := by
  have r : ∀ᶠ x in 𝓝 (event A a), ‖normalPart x‖ < L.ι := by
    have q : Continuous (fun x => ‖Outer.off x‖) := by fun_prop
    simp_rw [←off_norm]
    exact q.continuousAt.eventually (gt_mem_nhds (by simpa [aligned_event e] using L.injective))
  filter_upwards [b,r] with x m h
  intro u
  have v : 0 < L.radius.ρ x := by rw [L.chart x h.le,←off_norm]; exact norm_pos_iff.mpr u
  filter_upwards [m u,Ioo_mem_nhdsLT t] with y d a
  exact le_of_tendsto ((j.bound (y,x) ⟨a,v⟩).converges k).value.abs d

theorem Exterior.early (k : Fraction α) (j : Exterior p α T L f)
    (q : ∀ z ∈ exterior L T, Tendsto (fun i => deficit (f i) z) p (𝓝 (G z))) :
    Early L T (limit p f) G := by
  filter_upwards [eventually_mem_nhdsWithin] with t u
  obtain ⟨M,b⟩ := j.border k u
  refine ⟨M,b,fun z m r h => ?_⟩
  have t : z ∈ exterior L T := ⟨⟨r,m.2.trans_lt u⟩,h⟩
  exact (j.regular k t).forced (tendsto_nhds_unique ((j.bound z t).converges k).residual (q z t))

structure Tuning (L : Cover) (A : E ≃L[ℝ] E) (a T l r c : ℝ) (n : ℕ) : Prop where
  normal : Aligned A
  periods : (L.Λ : Set E) ⊆ Outer.periods A
  pulse : Ramp 0 T l r
  tip : a ∈ Ioo 0 Real.pi
  low : (n:ℝ) < c
  high : c < n+1

theorem Tuning.positive (h : Tuning L A a T l₀ r₀ c n) : 0 < T :=
  h.pulse.lo.trans (h.pulse.gap.trans h.pulse.hi)

end Ricci5.Puncture
