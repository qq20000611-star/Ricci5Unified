import Ricci5.KummerImpulseAmplitude

/-! # Pullback of a fixed smooth mode through compactly recentered probes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Impulse

open Kummer Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix
open Weighted Metric Cylinder Upgrade
open Outside (duration duration_pos ρ component)
open Outer (physical angles)
open Reading Panel CapLens Optics
open Kummer.Main (Setup)
open BaseMetric (lateral height)
open Lens (zoom)
variable [FlatShape] {L : Setup} {c : ℝ} {a : Stage L} {n : ℕ} {j : J}
    {e : 0 ≤ c+1} {p : Ultrafilter ℕ} {z y : Y} {b : Bool} {x : E} {T t s r α : ℝ}
    {U : Tensor}

variable {B : ℕ → Stage L} (Q : ∀ i, Probe (B i))
open Kummer.Radial
open Tracking (Track)

def localize (q : Probe a) (y : Y) : Y :=
  (q.shift + q.radius^2*y.1,q.pick + q.radius • y.2)

theorem mode {F : Field} (h : ContDiff ℝ ∞ F) (p : Ultrafilter ℕ) (z : Y) :
    Controlled p 1 L.p.α (fun i y => F (localize (Q i) y)) z := by
  obtain ⟨x,_,d⟩ := ultra_compact (p:=p) (u:=fun i => (Q i).pick)
    (isCompact_closedBall _ _) (Eventually.of_forall fun i => (Q i).compact_pick)
  obtain ⟨r,_,g⟩ := ultra_compact (p:=p) (u:=fun i => (Q i).radius)
    isCompact_Icc (Eventually.of_forall fun i => (Q i).range)
  obtain ⟨t,_,j⟩ := ultra_compact (p:=p) (u:=fun i => (Q i).shift)
    isCompact_Icc (Eventually.of_forall fun i =>
      Icc_subset_Icc_right (B i).bound.le (Q i).bounded)
  have w := (Tracking.const (j.prodMk_nhds (g.prodMk_nhds d)) 1 L.p.α z).prod
    (Tracking.identity (p : Filter ℕ) 1 z L.p.holder)
  have u : ContDiff ℝ ∞ (fun y : (ℝ × ℝ × E) × Y =>
      F (y.1.1+y.1.2.1^2*y.2.1,y.1.2.2+y.1.2.1 • y.2.2)) := by apply h.comp (f:=fun y : (ℝ × ℝ × E) × Y => (y.1.1+y.1.2.1^2*y.2.1,y.1.2.2+y.1.2.1 • y.2.2)); fun_prop
  exact (w.comp (u.contDiffAt.of_le (by simp))).control

omit [FlatShape] in
theorem scalar_zero {f : ℕ → ℝ} (v : Tendsto f p (𝓝 0)) (T α : ℝ) (z : Y) :
    Decays p T α (fun i _ => f i) z := by
  refine ⟨⟨univ,univ_mem,fun ε h => ?_⟩,fun ε h => ⟨univ,univ_mem,?_⟩⟩
  · have r : Tendsto (fun i => |f i|) p (𝓝 0) := by simpa using v.abs
    exact (r.eventually (ge_mem_nhds h)).mono fun _ a _ _ => a
  filter_upwards with n
  intro x _ y _ r d _
  rw [sub_self,abs_zero]
  positivity

end Ricci5.Impulse
