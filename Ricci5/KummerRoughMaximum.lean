import Ricci5.KummerRoughTipBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactness of the whole torus produces a global maximum on
the noncompact regular part via local bounds attained at regular points. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone

variable {f : Torus → ℝ} {δ : ℝ}

theorem HarmonicOff.near_regular (h : HarmonicOff f) {x : Torus} (hx : x∈regularPart) :
    ∃ U∈𝓝 x, UpperCover f U := by
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (regular_open.mem_nhds hx)
  have a : closedBall x (r/2) ⊆ regularPart :=
    (closedBall_subset_ball (half_lt_self hr)).trans k
  obtain ⟨z,hz,m⟩ := (isCompact_closedBall x (r/2)).exists_isMaxOn
    ⟨x,mem_closedBall_self (half_pos hr).le⟩
    (show ContinuousOn f _ from fun _ hy => (h.cont (a hy)).continuousWithinAt)
  exact ⟨_,closedBall_mem_nhds x (half_pos hr),z,a hz,fun _ hy _ => m hy⟩

theorem UpperCover.combine {U W : Set Torus} (h : UpperCover f U) (k : UpperCover f W) :
    UpperCover f (U∪W) := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := k
  rcases le_total (f p) (f q) with e|e
  · refine ⟨q,hq,?_⟩
    rintro y (hy|hy) z
    · exact (a y hy z).trans e
    · exact b y hy z
  · refine ⟨p,hp,?_⟩
    rintro y (hy|hy) z
    · exact a y hy z
    · exact (b y hy z).trans e

theorem HarmonicOff.maximum (h : HarmonicOff f) (hg : TipBound f δ)
    (lo : -2<δ) (hi : δ<0) :
    ∃ z∈regularPart, ∀ y∈regularPart, f y≤f z := by
  suffices a : UpperCover f univ by
    obtain ⟨z,hz,m⟩ := a
    exact ⟨z,hz,fun y => m y (mem_univ _)⟩
  obtain ⟨w,hw⟩ := regular_connected.nonempty
  refine isCompact_univ.induction_on (p:=UpperCover f) ⟨w,hw,by simp⟩ ?_
    (fun {_ _} a b => a.combine b) ?_
  · rintro U W sub ⟨z,hz,m⟩
    exact ⟨z,hz,fun y hy => m y (sub hy)⟩
  · intro x _
    rw [nhdsWithin_univ]
    by_cases hx : x∈range halfPeriod
    · obtain ⟨i,rfl⟩ := hx
      exact h.near_tip hg lo hi i
    exact h.near_regular hx

end Ricci5.Kummer.FlatHodge
