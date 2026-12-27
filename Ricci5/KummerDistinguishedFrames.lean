import Ricci5.KummerExceptionalPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each affine resolution chart is a distinguished manifold chart at
one of the two coordinate poles on its exceptional curve. Consequently
each point has an active distinguished chart for the Kummer metric,
even when its own default torus window lies in the cutoff region. -/
noncomputable section
open Set Function Topology
namespace Ricci5.Kummer
open Hopf CanonicalForm

private theorem pole_cap_unique (b : Tip) (s : Bool) {c : Tip} {j : Bool}
    (hc : exceptionalLine b s 0∈chartSet c j) : c=b ∧ j=s := by
  have h1 := (mem_tipBall_iff c _).mpr (hc.1.trans_le gate_le_quarter)
  rw [exceptionalLine_blowdown] at h1
  have h2 := (mem_tipBall_iff b _).mpr (by rw [radius_tip]; norm_num)
  have eqn : c=b := by by_contra ne; exact disjoint_left.mp (quotient_balls_disjoint ne) h1 h2
  subst c
  have side := hc.2.2
  change 0<1+orient j (if b=b then orient s (fromSlope 0) else 0) 0 at side
  refine ⟨rfl,?_⟩
  cases j <;> cases s <;> first | rfl | norm_num [orient,swapRay,fromSlope] at side

private theorem actual_pole_chart (b : Tip) (s : Bool) (ne : Nonempty (ChartIndex.cap b s).domain) :
    chartAt ComplexPlane (exceptionalLine b s 0)=@ChartIndex.chart _ (.cap b s) ne := by
  let y := exceptionalLine b s 0
  obtain ⟨i,h,e⟩ := atlas_presentation (chart_mem_atlas ComplexPlane y)
  have hy := mem_chart_source ComplexPlane y
  rw [e] at hy
  letI := h
  obtain ⟨p,hp⟩ := i.source_rep hy
  cases i with
  | window t =>
    have reg := window_regular t p
    have id : blowdown (windowParam t p)=baseWindow t p.val := rfl
    rw [←id,show windowParam t p=y from hp,exceptionalLine_blowdown] at reg
    exact (reg ⟨b,rfl⟩).elim
  | cap c j =>
    have mem : y∈chartSet c j := hp ▸ param_mem c j p
    obtain ⟨rfl,rfl⟩ := pole_cap_unique b s mem
    exact e

/-- A point of the surface expressed in a chart from the chosen atlas of
the manifold, with the chart belonging to the active metric patch there. -/
theorem active_distinguished_frame (P : BackgroundScale) (y : Resolved) :
    ∃ (α : Resolved) (F : SurfaceFrame y), chartAt ComplexPlane α=F.chart ∧ y∈F.index.active P.S := by
  by_cases ext : y∈exterior P.S
  · obtain ⟨i,h,e⟩ := atlas_presentation (chart_mem_atlas ComplexPlane y)
    letI := h
    have mem := mem_chart_source ComplexPlane y
    rw [e] at mem
    obtain ⟨p,hp⟩ := i.source_rep mem
    let F : SurfaceFrame y := ⟨i,p,hp⟩
    refine ⟨y,F,e,?_⟩
    change y∈i.active P.S
    cases i with
    | window => exact ext
    | cap => exact mem_univ _
  · obtain ⟨i,p,hp,ha⟩ := active_charts_cover P.fit y
    cases i with
    | window => exact (ext ha).elim
    | cap b s =>
      let F : SurfaceFrame y := ⟨.cap b s,p,hp⟩
      exact ⟨exceptionalLine b s 0,F,actual_pole_chart b s ⟨p⟩,ha⟩

end Ricci5.Kummer
