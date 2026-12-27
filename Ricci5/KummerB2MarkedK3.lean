import Ricci5.KummerB2ChangeMetric
import Ricci5.KummerB2GlueSections
import Ricci5.KummerB2Geometry
import Ricci5.KummerConnected

/-! # Physical volume calibration in parameter-independent K3 charts -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Metric (ball)
variable [FlatShape] {Ω ι : Type*} {ref : Metric}
open MeasureTheory
open Schauder.SecondOrder.Change (pullForm)
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩
variable {Λ : Type*} {m : ℕ} {atlas : MetricAtlas Λ ι ref}
  {M : Marking atlas.atlas Ω m} {U : Region Ω m} {a : Ω → ℝ}
  {ρ : Radii a M.s} {P : M.Volumes U ρ Resolved}

/-- Raw volume and a fixed marking. The metric, one-form transition laws,
gluing and independence of distinct point evaluations will all be proved. -/
structure Presentation (P : M.Volumes U ρ Resolved) where
  cover : ∀ w, Cover atlas.R (P.site w)
  fixed : ∀ w p i, atlas.chart (M.idx w p) i = (cover w).chart i
  volume : ∀ w p, p ∈ U.dom w →
    (cover w).Volume (M.raw w p) (P.μ w) (M.jac P.site w p)

namespace Presentation
variable (C : Presentation P)

theorem cov_eq (M : Marking atlas.atlas Ω m) (w p i) (u : Section ref) :
    M.cov w i u = atlas.s (M.idx w p) i • atlas.read (M.idx w p) i u := by
  have s : atlas.s (M.idx w p) i = M.s w i := M.scale w p i
  have e : atlas.read (M.idx w p) i = M.read w i := M.fixed w p i
  rw [s,e]
  rfl

theorem onto (M : Marking atlas.atlas Ω m) (w i x) (hx : x ∈ ball 0 atlas.R) (b : X) :
    ∃ v, M.cov w i v x = b := by
  let l := M.idx w 0
  obtain ⟨v,hv⟩ := atlas.onto l i x hx ((atlas.s l i)⁻¹ • b)
  refine ⟨v,?_⟩
  rw [cov_eq M w 0]
  change atlas.s l i • atlas.read l i v x = _
  rw [hv,smul_inv_smul₀ (atlas.radius l i).ne']

include C

theorem value (w i x) (hx : x ∈ ball 0 atlas.R) (u v : Section ref) :
    M.cov w i u x = M.cov w i v x ↔
      atPoint ref ((C.cover w).chart i x) u = atPoint ref ((C.cover w).chart i x) v := by
  let l := M.idx w 0
  rw [cov_eq M w 0,cov_eq M w 0,← C.fixed w 0]
  change atlas.s l i • atlas.read l i u x = atlas.s l i • atlas.read l i v x ↔ _
  rw [smul_right_inj (atlas.radius l i).ne']
  exact atlas.eq_iff l i x hx u v

theorem separate (w i x) (hx : x ∈ ball 0 atlas.R) (k y) (hy : y ∈ ball 0 atlas.R)
    (d : (C.cover w).chart i x ≠ (C.cover w).chart k y) (b t : X) :
    M.Pair w i x k y b t := by
  obtain ⟨u,hu⟩ := onto M w i x hx b
  obtain ⟨v,hv⟩ := onto M w k y hy t
  obtain ⟨z,hz,he⟩ := pair_extension d u v
  refine ⟨z,?_,?_⟩
  · simp only [Marking.W,Real.rpow_one]
    exact ((C.value w i x hx z u).mpr hz).trans hu
  · simp only [Marking.W,Real.rpow_one]
    exact ((C.value w k y hy z v).mpr he).trans hv

theorem change (w i k x) (hx : x ∈ ball 0 atlas.R)
    (hy : (C.cover w).chart i x ∈ (C.cover w).patch k) (p) :
    let F := (C.cover w).Tr i k
    F x ∈ ball (0:X) atlas.R ∧ ContDiffAt ℝ ∞ F x ∧
      (atlas.chart (M.idx w p) i : X → Resolved) =ᶠ[𝓝 x] (atlas.chart (M.idx w p) k) ∘ F := by
  have t := (C.cover w).switch hx hy
  rw [C.fixed,C.fixed]
  exact ⟨t.self_of_nhds.2.1,t.self_of_nhds.2.2.2,t.mono fun _ e => e.2.2.1.symm⟩

def geometry : Marking.Geometry P where
  cover := C.cover
  metric w i k x hx hy p _ := by
    obtain ⟨d,s,e⟩ := C.change w i k x hx hy p
    have h := atlas.change_metric hx d s e
    have t (j) : atlas.s (M.idx w p) j = M.s w j := M.scale w p j
    simp_rw [t] at h
    exact h
  form w i k x hx hy v := by
    obtain ⟨d,s,e⟩ := C.change w i k x hx hy 0
    rw [cov_eq M w 0,cov_eq M w 0]
    exact atlas.change_form hx d s e v
  volume := C.volume
  onto := onto M
  separate := C.separate

end Presentation

end Ricci5.Kummer.AxialGauge.Intrinsic

