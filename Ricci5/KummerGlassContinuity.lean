import Ricci5.KummerGlassWindow

/-! # Pointwise convergence on windows determines every spatial and time derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Glass

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder
variable {T α M N r s : ℝ} {z y : Y} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D D' : Set Y}
  {I : Type*} {p : Ultrafilter I} {f g : I → Field} {l : Filter I}

theorem identified (a : Tendsto f p (𝓝 F)) : limit p f = F :=
  funext fun z => (tendsto_pi_nhds.mp a z).limUnder_eq

theorem regular (a : Tendsto f p (𝓝 F)) (k : Fraction α) (t : 0 < T)
    (b : Envelope p T α f z) : Second T α F z :=
  identified a ▸ (b.bound k).regular k t

theorem converges (a : Tendsto f p (𝓝 F)) (k : Fraction α) (t : 0 < T) (m : z ∈ slab T)
    (b : Envelope p T α f z) (d : degree w ≤ 2) :
    Tendsto (fun n => tower T (f n) w z) p (𝓝 (tower T F w z)) := by
  rw [←identified a]
  have q := b.bound k
  rcases cases₂ d with rfl|⟨i,rfl⟩|rfl|⟨i,j,rfl⟩
  · exact q.lower.value.point m
  · change Tendsto _ _ (𝓝 (ds i (limit p f) z))
    rw [(q.lower.eq k i).self_of_nhdsWithin m]
    exact (q.lower.first i).point m
  · change Tendsto _ _ (𝓝 (rate T (limit p f) z))
    rw [(q.clock k m t).2]
    exact q.time.point m
  change Tendsto _ _ (𝓝 (ds i (ds j (limit p f)) z))
  rw [(q.hess_eq k i j).self_of_nhdsWithin m]
  exact ((q.partials j).first i).point m

theorem Window.controls (h : Window T D) (m : z ∈ D)
    (q : ∀ᶠ i in l, Estimate D T α M (f i)) :
    Envelope l T α f z := by
  refine ⟨_,h.near z m,max 0 M,le_max_left _ _,?_⟩
  exact q.mono fun _ a => ⟨a.smooth,whole_mono a.bound (le_max_right _ _)⟩

end Ricci5.Glass
