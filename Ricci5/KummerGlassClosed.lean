import Ricci5.KummerGlassContinuity

/-! # Closedness of full parabolic bounds, with convergence of the jets -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Glass

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder
variable {T α M N r s : ℝ} {z y : Y} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D D' : Set Y}
  {I : Type*} {p : Ultrafilter I} {f g : I → Field} {l : Filter I}

theorem Window.pass (h : Window T D) (k : Fraction α)
    (a : Tendsto f p (𝓝 F)) (q : ∀ᶠ i in p, Estimate D T α M (f i)) :
    Estimate D T α M F := by
  have b (z : Y) (m : z ∈ D) : Envelope p T α f z := h.controls m q
  have c (z : Y) (m : z ∈ D) (w : Word) (d : degree w ≤ 2) :=
    converges a k h.pos (h.sub m) (b z m) d
  refine ⟨(q.exists.choose_spec).nn,
    fun z m => (regular a k h.pos (b z m)).smooth.self_of_nhdsWithin (h.sub m),?_,?_,?_⟩
  · intro w d z m
    exact le_of_tendsto (c z m w d).abs (q.mono fun _ g => g.bound.sup w d z m)
  · intro w d z m y n r v u
    exact le_of_tendsto ((c y n w d.le).sub (c z m w d.le)).abs
      (q.mono fun _ g => g.bound.top w d m n v u)
  intro w d z m y n r v u e
  exact le_of_tendsto ((c y n w (by omega)).sub (c z m w (by omega))).abs
    (q.mono fun _ g => g.bound.time w d m n v u e)

theorem closed (h : Window T D) (k : Fraction α) :
    IsClosed {F | Estimate D T α M F} :=
  isClosed_iff_ultrafilter.mpr fun _ _ a q =>
    h.pass k (f:=id) (tendsto_id.mono_left a) q

theorem Estimate.second (e : Estimate D T α M F) (h : Window T D)
    (k : Fraction α) (m : z ∈ D) : Second T α F z :=
  regular (p:=pure ()) (f:=fun _ => F) tendsto_const_nhds k h.pos
    (h.controls m (Eventually.of_forall fun _ => e))

theorem continuous {X : Type*} [TopologicalSpace X] {u : X → Field}
    (a : Continuous u) (k : Fraction α) (h : Window T D) (m : z ∈ D)
    (q : ∀ x, Estimate D T α M (u x)) (d : degree w ≤ 2) :
    Continuous (fun x => tower T (u x) w z) :=
  continuous_iff_ultrafilter.mpr fun x _ b => converges ((a.tendsto x).mono_left b) k h.pos
    (h.sub m) (h.controls m (Eventually.of_forall q)) d

end Ricci5.Glass
