import Ricci5.KummerB4RegularNorm

/-! # Quadratic regular forcing in the prescribed sum space -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {J I K : Type*}


namespace RegularGrid
variable {g : RegularGrid J V I K} {h v : J → Jet V} {k : J → ℝ} {r s : J → Sharp V}
    {f : Form V} (a : Frame V ι) (x y : V) (b : Sharp V)

def source (f : Form V) (h : J → Jet V) (k : J → ℝ) (r : J → Sharp V) (j : J) :=
  regularQ a f b (h j) (k j) (r j) x y

theorem smooth_part (e : g.Path h k r f) (p : g.Bounds h k r g.first)
    (q : g.Bounds h k r g.zero) : g.One (g.ε^2) (source a x y b f h k r) := by
  refine ⟨regular_bound a x y f b g.small p.lapse p.close p.field p.inverse,?_⟩
  intro z
  obtain ⟨D,dD,hD⟩ := e.derivative z
  refine ⟨fun j => sourceVariation a x y f b (h j) (D j) (k j) (r j),?_,
    variation_bound a x y f b g.small q.lapse q.close q.field hD q.inverse⟩
  intro j
  have u := regular_derivative a x y f b (R:=r ∘ g.ray j z) (k j) (dD j)
    (Eventually.of_forall (fun t => e.dual (g.ray j z t)))
  simp only [Function.comp_apply,e.ray0] at u
  exact u.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp only [Function.comp_apply,source,e.spatial])

theorem sum_bound (e : g.Path h k r f) (p : g.Bounds h k r g.first)
    (q : g.Bounds h k r g.zero) (l : g.Tail h v k r s f) :
    g.SumBound (source a x y b f v k s) := by
  refine ⟨_,smooth_part a x y b e p q,?_⟩
  exact regular_tail_weight a x y f b (v:=v ∘ g.shell) g.smallShell g.narrow g.weight
    g.pos l.lapse l.close l.field l.tail l.inverse l.full
      (fun i => e.dual _) (fun i => l.dual _)
end RegularGrid

end Ricci5.Kummer.Residual
