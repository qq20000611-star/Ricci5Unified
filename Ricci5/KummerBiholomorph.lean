import Ricci5.KummerComplexAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Half-lattice translations act biholomorphically on the complex surface.
In matching charts their representatives are the identity throughout the open
chart target, so the result holds all along the exceptional divisor. -/
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Manifold
namespace Ricci5.Kummer

namespace ChartIndex

def shifted (b : Tip) : ChartIndex → ChartIndex
  | window t => window (halfPeriod b+t)
  | cap c s => cap (b+c) s

theorem shifted_domain (i : ChartIndex) (b : Tip) : (i.shifted b).domain=i.domain := by
  cases i with
  | window t => change windowDomain (halfPeriod b+t)=windowDomain t; simp only [windowDomain,regularRadius_shift]
  | cap => rfl

def shiftInput (i : ChartIndex) (b : Tip) (p : i.domain) : (i.shifted b).domain :=
  ⟨p.val,by rw [i.shifted_domain]; exact p.property⟩

theorem shifted_param (i : ChartIndex) (b : Tip) (p : i.domain) :
    resolvedShift b (i.param p)=(i.shifted b).param (i.shiftInput b p) := by
  cases i with
  | window t => exact shift_windowParam b t p
  | cap c s => exact shift_chartParam b c s p

theorem shift_in_coordinates (i : ChartIndex) (b : Tip) [Nonempty i.domain] [Nonempty (i.shifted b).domain]
    {x : ComplexPlane} (hx : x∈i.chart.target) :
    (i.shifted b).chart (resolvedShift b (i.chart.symm x))=x := by
  let p : i.domain := ⟨x,i.chart_target ▸ hx⟩
  change (i.shifted b).chart (resolvedShift b (i.chart.symm p.val))=p.val
  rw [i.chart_symm_param,i.shifted_param,(i.shifted b).chart_param]
  rfl

theorem analytic_shift_at (i : ChartIndex) (b : Tip) [Nonempty i.domain] (p : i.domain) :
    ContMDiffAt 𝓘(ℂ, ComplexPlane) 𝓘(ℂ, ComplexPlane) ⊤ (resolvedShift b) (i.param p) := by
  let j := i.shifted b
  letI : Nonempty j.domain := ⟨i.shiftInput b p⟩
  have hs : resolvedShift b (i.param p)∈j.chart.source := by
    rw [i.shifted_param]; exact j.param_mem_source _
  apply (contMDiffWithinAt_iff_of_mem_maximalAtlas
    (subset_maximalAtlas (I:=𝓘(ℂ, ComplexPlane)) (n:=⊤) i.mem_atlas)
    (subset_maximalAtlas (I:=𝓘(ℂ, ComplexPlane)) (n:=⊤) j.mem_atlas) (i.param_mem_source p) hs).2
  refine ⟨(continuous_resolvedShift b).continuousWithinAt,?_⟩
  change ContDiffWithinAt ℂ ⊤ (j.chart ∘ resolvedShift b ∘ i.chart.symm) _ (i.chart (i.param p))
  rw [i.chart_param p]
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [i.chart.open_target.mem_nhds (i.chart_target.symm ▸ p.property)] with x hx
  exact i.shift_in_coordinates b hx

end ChartIndex

theorem resolvedShift_analytic (b : Tip) :
    ContMDiff 𝓘(ℂ, ComplexPlane) 𝓘(ℂ, ComplexPlane) ⊤ (resolvedShift b) := by
  intro y
  rcases two_kinds_of_charts y with ⟨t,p,rfl⟩|⟨c,s,p,rfl⟩
  · letI : Nonempty (ChartIndex.window t).domain := ⟨p⟩
    exact (ChartIndex.window t).analytic_shift_at b p
  · letI : Nonempty (ChartIndex.cap c s).domain := ⟨p⟩
    exact (ChartIndex.cap c s).analytic_shift_at b p

def holomorphicTranslation (b : Tip) :
    Diffeomorph 𝓘(ℂ, ComplexPlane) 𝓘(ℂ, ComplexPlane) Resolved Resolved ⊤ where
  toEquiv := (resolvedTranslation b).toEquiv
  contMDiff_toFun := resolvedShift_analytic b
  contMDiff_invFun := resolvedShift_analytic b

theorem holomorphicTranslation_add (a b : Tip) (y : Resolved) :
    holomorphicTranslation (a+b) y=holomorphicTranslation a (holomorphicTranslation b y) :=
  resolvedShift_add a b y

end Ricci5.Kummer
