import Ricci5.KummerReadingSubsequence

/-! # Finiteness of the global exterior norm for every regular tensor -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

namespace Probe
variable {q : ℕ → Probe a}

theorem precompact (h : RegularField a.T L.p.α U) (d : 0 ≤ c+1) :
    Precompact L.p.α (fun v : Probe a => (v.reader c).use U) := by
  intro p q b _ z m j
  obtain ⟨t,r,w,x,e⟩ := select p q d
  have f := Outside.second h (e.positive (z:=z) ((mem_closedBall_zero_iff.mp m.2).trans
    (by norm_num))) (e.inside (Weighted.sub _ m)) L.p.holder j
  have k := Lens.zoom_envelope (l:=(p : Filter ℕ)) (f:=fun _ => component U j) (z:=z) L.p.holder one_pos e.gain e.time e.width e.space
    (S:=a.T) (Lens.full (Eventually.of_forall fun i =>
      ⟨(q i).bounded.1,by simpa only [mul_one] using (q i).fits⟩)) (Cylinder.stationary (p : Filter ℕ) f)
  simp only [Reader.use,read_eq]
  exact k

theorem bounded_norm (h : RegularField a.T L.p.α U) (d : 0 ≤ c+1) :
    ∃ M, ∀ v : Probe a, ((v.reader c).use U).Bound L.p.α M :=
  finite L.p.holder (precompact h d)

end Probe

end Ricci5.Reading
