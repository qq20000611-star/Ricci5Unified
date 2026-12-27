import Ricci5.KummerPunctureSlab

/-! # Interior joint limits for blow-ups with no fixed initial time -/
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

def localize (f : I → Field) (z : Y) (n : I) := window z (f n)

def Bound (p : Ultrafilter I) (α : ℝ) (f : I → Field) (z : Y) :=
  Envelope p 1 α (localize f z) (mark z)

structure Convergence (p : Ultrafilter I) (f : I → Field) (z : Y) : Prop where
  regular : Regular (limit p f) z
  value : Tendsto (fun n => f n z) p (𝓝 (limit p f z))
  time : Tendsto (fun n => tempo (f n) z) p (𝓝 (tempo (limit p f) z))
  first : ∀ i, Tendsto (fun n => ds i (f n) z) p (𝓝 (ds i (limit p f) z))
  d2 : ∀ i j, Tendsto (fun n => ds i (ds j (f n)) z) p (𝓝 (ds i (ds j (limit p f)) z))

theorem Bound.converges (k : Fraction α) (b : Bound p α f z) : Convergence p f z := by
  have u := Envelope.bound b k
  have a : JetLimit p 1 (localize f z) (window z (limit p f)) (mark z) :=
    u.converges k one_pos (in_slab z)
  refine ⟨undo k (u.regular k one_pos),?_,?_,fun i => ?_,fun i j => ?_⟩
  · simpa only [localize,window,Function.comp_apply,middle] using a.value.point (in_slab z)
  · simpa only [localize,window,←tempo_eq (marked z),slide_rate,Function.comp_apply,middle]
      using a.clock.point (in_slab z)
  · simpa only [localize,window,slide_first,Function.comp_apply,middle]
      using (a.spatial i).point (in_slab z)
  simpa only [localize,window,slide_first,Function.comp_apply,middle]
    using (a.second i j).point (in_slab z)

theorem Convergence.residual (b : Convergence p f z) :
    Tendsto (fun n => deficit (f n) z) p (𝓝 (deficit (limit p f) z)) :=
  b.time.sub (tendsto_finsetSum _ fun i _ => b.d2 i i)

theorem Bound.germ (k : Fraction α) (b : Bound p α f z) :
    Tendsto (Function.uncurry f) ((p : Filter I) ×ˢ 𝓝 z) (𝓝 (limit p f z)) := by
  have q : Converges p 1 (localize f z) (window z (limit p f)) (mark z) :=
    ((Envelope.bound b k).converges k one_pos (in_slab z)).value
  have v : Tendsto (slide (-(bias z))) (𝓝 z) (𝓝[slab 1] (mark z)) := by
    rw [nhdsWithin_eq_nhds.mpr (inside (marked z))]
    have h : slide (-(bias z)) z = mark z := by ext <;> simp [slide,mark,bias]
    rw [←h]; exact (show Continuous (slide (-(bias z))) by unfold slide; fun_prop).continuousAt
  have t := (show Tendsto id (p : Filter I) p from tendsto_id).prodMap v
  simpa only [Function.comp_def,Function.uncurry,window,localize,Prod.map_fst,Prod.map_snd,id_eq,
    back,middle] using! (Filter.Tendsto.comp q t)

end Ricci5.Puncture
