import Ricci5.KummerAtlasHeatOffset

/-! # The pointwise differential expression in a frame and its invariance -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

variable [Fintype J] {S : Atlas X J T α} {a b : Frame X J}
  {p : ℝ × X} {u v : Section X J}

def At (T : ℝ) (a : Frame X J) (u : Section X J) (p : ℝ × X) :=
  ∀ c, Smooth T (a.view u c) (a.map p)

def Frame.op (a : Frame X J) (T : ℝ) (u : Section X J) (p : ℝ × X) :=
  (a.pick p.2).symm (fun d => a.q.act T (a.view u) d (a.map p))

/-- Equality on overlaps is required only for the local differential
expressions of the linear operator in the two frames. -/
def Coherent (S : Atlas X J T α) :=
  ∀ a ∈ S.frames, ∀ b ∈ S.frames, ∀ p ∈ zone T X, p ∈ a.map.source → p ∈ b.map.source →
    ∀ u, At T a u p → a.op T u p = b.op T u p

omit [Fintype J] in
theorem Frame.view_add (a : Frame X J) (u v : Section X J) :
    a.view (u+v) = a.view u + a.view v := by
  funext d z
  simp [view]

omit [Fintype J] in
@[simp] theorem Frame.view_zero (a : Frame X J) : a.view 0 = 0 := by
  funext d z
  simp [view]

omit [Fintype J] in
theorem At.zero (T : ℝ) (a : Frame X J) (p : ℝ × X) : At T a 0 p := by
  intro c
  rw [Frame.view_zero]
  exact Smooth.const 0

omit [Fintype J] in
theorem At.add (f : At T a u p) (g : At T a v p) : At T a (u+v) p := by
  intro c
  rw [Frame.view_add]
  exact (f c).add (g c)

@[simp] theorem Frame.op_zero (a : Frame X J) (T : ℝ) (p : ℝ × X) : a.op T 0 p = 0 := by
  simp [op,show (fun _ : J => (0:ℝ)) = 0 from rfl]

theorem Frame.op_add (d : 0 < T) (j : p ∈ zone T X) (f : At T a u p) (g : At T a v p) :
    a.op T (u+v) p = a.op T u p + a.op T v p := by
  unfold op
  rw [Frame.view_add,←map_add]
  exact congrArg _ (funext fun c => a.q.act_add f g d (a.time.mpr j) c)

theorem Frame.op_sum {I : Type*} (L : Finset I) (d : 0 < T) (j : p ∈ zone T X)
    {w : I → Section X J} (q : ∀ i, At T a (w i) p) :
    At T a (∑ i ∈ L, w i) p ∧ a.op T (∑ i ∈ L, w i) p = ∑ i ∈ L, a.op T (w i) p := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [At.zero]
  | insert i L h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Frame.op_add d j (q i) ih.1,ih.2]
    exact ⟨(q i).add ih.1,rfl⟩

end Ricci5.AtlasHeat
