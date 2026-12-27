import Ricci5.KummerMovingDiskBoundary
import Ricci5.KummerRealTangent

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The radius defining the disk is a smooth sublevel on an actual
open subset of the real K3, with nonzero manifold derivative on its face. -/
noncomputable section
open Set Filter Function Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.MovingDisk
open CanonicalForm CapMetric RealGeometry

def capOpen (b : Tip) : TopologicalSpace.Opens Resolved :=
  ⟨chartSet b false ∪ chartSet b true,(chartSet_open b false).union (chartSet_open b true)⟩

def capHeight (b : Tip) (y : Resolved) : ℝ := denominator b (blowdown y)^2

private theorem capOpen_mem {b : Tip} {y : Resolved} :
    y∈capOpen b ↔ ∃ s, y∈chartSet b s := by
  constructor
  · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
  · rintro ⟨s,h⟩; cases s; exact Or.inl h; exact Or.inr h

private theorem cap_height_chart (b : Tip) {y : Resolved} (s : Bool) (hy : y∈chartSet b s) :
    ∃ F : SurfaceFrame y, F.index=.cap b s ∧
      capHeight b=ᶠ[𝓝 y] fibreSquare ∘ F.chart := by
  let p := affineChart b s ⟨y,hy⟩
  have hit : chartParam b s p=y := congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨y,hy⟩)
  let F : SurfaceFrame y := ⟨.cap b s,p,hit⟩
  refine ⟨F,rfl,?_⟩
  let i := ChartIndex.cap b s
  letI : Nonempty i.domain := ⟨p⟩
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with z hz
  obtain ⟨q,hq⟩ := i.source_rep hz
  have den := (cap_radius_data b s q).2
  change i.param q=z at hq
  change denominator b (blowdown (i.param q))=radiusSq q.val at den
  rw [←hq]
  change (denominator b (blowdown (i.param q)))^2=fibreSquare (i.chart (i.param q))
  rw [den,i.chart_param]; exact radiusSq_square _

private theorem cap_height_smooth : ContDiff ℝ (⊤:ℕ∞) fibreSquare :=
  (normSq_smooth.comp contDiff_snd).mul ((weight_smooth.comp contDiff_fst).pow 2)

theorem capHeight_smoothAt (b : Tip) {y : Resolved} (hy : y∈capOpen b) :
    ContMDiffAt realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (capHeight b) y := by
  obtain ⟨s,hs⟩ := capOpen_mem.mp hy
  obtain ⟨F,_,germ⟩ := cap_height_chart b s hs
  have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  exact (cap_height_smooth.contMDiff.contMDiffAt.comp y hc).congr_of_eventuallyEq germ

theorem capHeight_regular (b : Tip) (A : Cut) {y : Resolved} (hy : y∈capOpen b)
    (level : capHeight b y=A.val^2) : mfderiv realModel 𝓘(ℝ,ℝ) (capHeight b) y ≠ 0 := by
  obtain ⟨s,hs⟩ := capOpen_mem.mp hy
  obtain ⟨F,_,germ⟩ := cap_height_chart b s hs
  have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  have hh := germ.mfderiv_eq (I:=realModel) (I':=𝓘(ℝ,ℝ))
  rw [mfderiv_comp y (cap_height_smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hh
  have transv := boundary_fderiv_ne_zero (F.chart y) A (germ.self_of_nhds.symm.trans level)
  intro z
  rw [z] at hh
  apply transv
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,hw⟩ := (realFrame F).surjective v
  have eval := congrArg (fun D : TangentSpace realModel y →L[ℝ] ℝ => D w) hh
  change 0=(fderiv ℝ fibreSquare (F.chart y)) (realFrame F w) at eval
  rw [hw] at eval
  exact eval.symm

theorem disk_iff_capHeight (b : Tip) (A : Cut) (y : Resolved) :
    y∈disk b A ↔ y∈capOpen b ∧ capHeight b y≤A.val^2 := by
  rw [capOpen_mem]
  change ((∃ s,y∈chartSet b s) ∧ _) ↔ ((∃ s,y∈chartSet b s) ∧ _)
  apply and_congr_right
  rintro ⟨s,hs⟩
  let p := affineChart b s ⟨y,hs⟩
  have hit : chartParam b s p=y := congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨y,hs⟩)
  have den := (cap_radius_data b s p).2
  rw [hit] at den
  have dp : 0≤denominator b (blowdown y) := den.symm ▸ radiusSq_nonneg p.val
  change _≤_ ↔ _^2≤_^2
  exact sq_le_sq₀ dp A.property.1.le |>.symm

end Ricci5.Kummer.MovingDisk
