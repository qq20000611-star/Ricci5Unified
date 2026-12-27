import Ricci5.KummerCylinderSecond

/-! # Joint limits through order two, including the time derivative -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {p : Ultrafilter I} {β : ℝ}

structure JetLimit (l : Filter I) (T : ℝ) (f : I → Field) (F : Field) (z : Y) : Prop where
  value : Converges l T f F z
  spatial : ∀ i, Converges l T (fun n => ds i (f n)) (ds i F) z
  second : ∀ i j, Converges l T (fun n => ds i (ds j (f n))) (ds i (ds j F)) z
  clock : Converges l T (fun n => rate T (f n)) (rate T F) z

theorem JetBound.converges (b : JetBound p T α f z) (k : Fraction α) (v : 0 < T)
    (h : z ∈ slab T) : JetLimit p T f (limit p f) z := by
  refine ⟨b.lower.value.converges h one_pos,fun i => ?_,fun i j => ?_,?_⟩
  · exact ((b.lower.first i).converges h k.pos).congr (Eventually.of_forall fun _ => rfl)
      ((b.lower.eq k i).self_of_nhdsWithin h).symm
  · exact (((b.partials j).first i).converges h k.pos).congr (Eventually.of_forall fun _ => rfl)
      ((b.hess_eq k i j).self_of_nhdsWithin h).symm
  exact (b.time.converges h k.pos).congr (Eventually.of_forall fun _ => rfl)
    ((b.clock_eq k v).self_of_nhdsWithin h).symm

theorem JetBound.zero (b : JetBound p T α f z) (k : Fraction α) (v : 0 < T)
    (d : limit p f =ᶠ[𝓝[slab T] z] 0) : RegularDecay p T α f z := by
  have e : ∀ᶠ y in 𝓝[slab T] z, JetLimit p T f (limit p f) y := by
    filter_upwards [b.around,self_mem_nhdsWithin] with y u h using u.converges k v h
  refine ⟨compact_fades ?_,fun i => compact_fades ?_,fun i j => compact_fades ?_,b.lower.value,
    fun i => (b.partials i).value,fun i j => (b.partials j).first i⟩
  · filter_upwards [e,d] with y u a using u.value.congr (Eventually.of_forall fun _ => rfl) a
  · filter_upwards [e,same_diff d i] with y u a
    exact (u.spatial i).congr (Eventually.of_forall fun _ => rfl) (by simpa using a)
  filter_upwards [e,same_diff (same_diff d j) i] with y u a
  exact (u.second i j).congr (Eventually.of_forall fun _ => rfl) (by simpa using a)

end Ricci5.Cylinder
