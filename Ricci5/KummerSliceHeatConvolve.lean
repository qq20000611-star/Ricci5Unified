import Ricci5.KummerSliceHeatSolver

/-! # Slicing by an arbitrary finite transverse measure preserves the uniform estimates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

variable {μ : Measure E} [IsFiniteMeasure μ]

def convolve (μ : Measure E) (F : Field) (z : Y) := ∫ x, F (z.1,z.2+x) ∂μ

theorem integrable_shift (k : Fraction α) (p : Bdd (slab T) F M) (q : Osc (slab T) F α M)
    (d : z ∈ slab T) : Integrable (fun x => F (z.1,z.2+x)) μ := by
  have l : Continuous (fun x => F (z.1,z.2+x)) :=
    (q.cont k.pos).comp_continuous (by fun_prop : Continuous (fun x => (z.1,z.2+x))) (fun _ => d)
  exact (integrable_const M).mono' l.aestronglyMeasurable (ae_of_all _ fun x =>
    by rw [Real.norm_eq_abs]; exact p _ d)

theorem Global.convolve (k : Fraction α) (q : Global L α f) (μ : Measure E)
    [IsFiniteMeasure μ] : Global L α (fun i => SliceHeat.convolve μ (f i)) := by
  obtain ⟨M,p,h⟩ := q
  refine ⟨_,mul_nonneg p (measureReal_nonneg (μ:=μ) (s:=univ)),fun a => ⟨?_,?_⟩⟩
  · exact fun z d => (average_bound (μ:=μ) (v:=fun x => f a (z.1,z.2+x))
      fun _ => (h a).1 _ d).trans_eq (by ring)
  intro z b y m r o v
  have u (x : E) : Near (z.1,z.2+x) (y.1,y.2+x) r :=
    ⟨by simpa using! v.space,v.time⟩
  unfold SliceHeat.convolve
  rw [← integral_sub (integrable_shift k (h a).1 (h a).2 m)
    (integrable_shift k (h a).1 (h a).2 b)]
  exact (average_bound (μ:=μ) fun x => (h a).2 (show (z.1,z.2+x) ∈ slab (L.time a) from b) (show (y.1,y.2+x) ∈ slab (L.time a) from m) o (u x)).trans_eq (by ring)

def single (T : ℝ) (m : 0 ≤ T) : Prefixes Unit T :=
  ⟨fun _ => T,fun _ => 1,fun _ => right_mem_Icc.mpr m,fun _ => zero_le_one⟩

theorem uniform_single (m : 0 ≤ T) (q : Local T α F z) :
    Uniform (single T m) α (fun _ => F) z := by
  obtain ⟨D,u,M,h,b,k⟩ := q
  refine ⟨D,u,M,h,fun a => ?_⟩
  simp only [single,mul_one]
  exact ⟨b.restrict inter_subset_left,k.restrict inter_subset_left⟩

end Ricci5.SliceHeat
