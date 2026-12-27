import Ricci5.KummerTopologicalAtlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameters for the existing atlas. These lemmas restrict statements about
the total functions underlying partial homeomorphisms to their actual domains. -/
noncomputable section
open Set Function Topology
namespace Ricci5.Kummer

abbrev ComplexPlane := ℂ × ℂ

inductive ChartIndex
  | window (center : Torus)
  | cap (label : Tip) (south : Bool)

namespace ChartIndex

def domain : ChartIndex → Set ComplexPlane
  | .window t => windowDomain t
  | .cap _ _ => affineDomain

theorem domain_open (i : ChartIndex) : IsOpen i.domain := by
  cases i with
  | window t => exact windowDomain_open t
  | cap => exact affineDomain_open

def param : (i : ChartIndex) → i.domain → Resolved
  | .window t => windowParam t
  | .cap b side => chartParam b side

theorem param_embedding (i : ChartIndex) : IsOpenEmbedding i.param := by
  cases i with
  | window t => exact windowParam_embedding t
  | cap b s => exact affineParam_embedding b s

def chart (i : ChartIndex) [Nonempty i.domain] : OpenPartialHomeomorph Resolved ComplexPlane :=
  fromOpenParameter i.domain_open i.param i.param_embedding

variable (i : ChartIndex) [Nonempty i.domain]

theorem param_mem_source (p : i.domain) : i.param p ∈ i.chart.source :=
  parameter_source _ _ _ p

theorem chart_param (p : i.domain) : i.chart (i.param p)=p.val := by
  change ((i.param_embedding.toOpenPartialHomeomorph i.param).symm (i.param p)).val = p.val
  rw [i.param_embedding.toOpenPartialHomeomorph_left_inv]

theorem source_rep {y : Resolved} (hy : y ∈ i.chart.source) : ∃ p : i.domain, i.param p=y := by
  simpa only [OpenPartialHomeomorph.symm_symm,IsOpenEmbedding.toOpenPartialHomeomorph_target,Set.mem_range] using hy.1

theorem chart_target : i.chart.target=i.domain := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp⟩ := i.source_rep (i.chart.map_target hx)
    rw [← i.chart.right_inv hx, ← hp, i.chart_param]
    exact p.property
  · intro hx
    let p : i.domain := ⟨x,hx⟩
    have h := i.chart.map_source (i.param_mem_source p)
    rwa [i.chart_param] at h

theorem chart_symm_param (p : i.domain) : i.chart.symm p.val=i.param p := by
  rw [← i.chart_param p, i.chart.left_inv (i.param_mem_source p)]

theorem mem_atlas : i.chart ∈ atlas ComplexPlane Resolved := by
  cases i with
  | window t => exact Or.inl ⟨t,_,rfl⟩
  | cap b south => exact Or.inr ⟨b,south,_,rfl⟩

end ChartIndex

theorem atlas_presentation {e : OpenPartialHomeomorph Resolved ComplexPlane}
    (he : e ∈ atlas ComplexPlane Resolved) :
    ∃ (i : ChartIndex) (h : Nonempty i.domain), e=@ChartIndex.chart _ i h := by
  rcases (show e∈geometricAtlas from he) with ⟨t,h,rfl⟩|⟨b,s,h,rfl⟩
  · exact ⟨.window t,h,rfl⟩
  · exact ⟨.cap b s,h,rfl⟩

/-- Equal blowdowns determine the point as soon as this common value is regular. -/
theorem eq_of_regular_blowdown {x y : Resolved} (hx : blowdown x ∈ regular)
    (h : blowdown x=blowdown y) : x=y := by
  rw [← lift_regular_inverse x hx Hopf.north,h,lift_regular_inverse y (h ▸ hx)]

end Ricci5.Kummer
