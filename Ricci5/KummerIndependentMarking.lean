import Ricci5.KummerMarkedDefiniteness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Independent scales and frames for the sixteen tips. Only the exterior atlas needs a common cutoff. All exterior potentials are literally the same flat function. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

structure IndependentMarking where
  tip : Tip → Marking
  atlas : BackgroundScale
  covers : ∀ b, (tip b).scale.S ≤ atlas.S

namespace IndependentMarking

def index : ChartIndex → Tip
  | .window _ => 0
  | .cap b _ => b

def field (M : IndependentMarking) (e : ℍ) (i : ChartIndex) :=
  (M.tip (index i)).field e i

theorem active (M : IndependentMarking) (i : ChartIndex) (b : Tip) :
    i.active M.atlas.S ⊆ i.active (M.tip b).scale.S := by
  cases i with
  | cap => exact Subset.rfl
  | window =>
    intro y hy c hc
    exact hy c ⟨hc.1,hc.2.trans (mul_le_mul_of_nonneg_left (M.covers b) (by norm_num))⟩

theorem transform (M : IndependentMarking) {e : ℍ} (h0 : e.re=0) (i j : ChartIndex)
    [Nonempty i.domain] [Nonempty j.domain] (p : i.domain) (u : j.domain)
    (he : i.param p=j.param u)
    (hi : i.param p∈i.active M.atlas.S) (hj : j.param u∈j.active M.atlas.S) (v w : C2) :
    let D := fderiv ℂ (j.chart ∘ i.chart.symm) p.val
    M.field e j u.val (D v) (D w)=M.field e i p.val v w := by
  have common (b : Tip) := (M.tip b).field_transform h0 i j p u he
    (M.active i b hi) (M.active j b hj) v w
  cases i with
  | window => exact common (index j)
  | cap b s =>
    cases j with
    | window => exact common b
    | cap c t =>
      let i := ChartIndex.cap b s
      let j := ChartIndex.cap c t
      have hx : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
      have hy : i.chart.symm p.val∈j.chart.source := by
        rw [i.chart_symm_param p,he]; exact j.param_mem_source u
      obtain ⟨hbc,_,_⟩ := cap_chart_formula b c s t hx hy
      subst c
      exact common b

def form (M : IndependentMarking) (e : ℍ) (y : Resolved) (v w : SurfaceTangent y) : ℝ :=
  let F := M.atlas.frame y
  M.field e F.index F.parameter.val (F.components v) (F.components w)

theorem form_in_frame (M : IndependentMarking) {e : ℍ} (he : e.re=0) {y : Resolved}
    (F : SurfaceFrame y) (hf : y∈F.index.active M.atlas.S) (v w : SurfaceTangent y) :
    M.form e y v w=M.field e F.index F.parameter.val (F.components v) (F.components w) := by
  let G := M.atlas.frame y
  change M.field e G.index G.parameter.val (G.components v) (G.components w)=_
  rw [F.components_change G v,F.components_change G w]
  exact @transform _ M e he F.index G.index ⟨F.parameter⟩ ⟨G.parameter⟩ _ _
    (F.at_point.trans G.at_point.symm) (F.at_point.symm ▸ hf) (G.at_point.symm ▸ M.atlas.frame_active y) _ _

theorem form_agrees (M : IndependentMarking) {e : ℍ} (he : e.re=0) (i : ChartIndex)
    (p : i.domain) (hf : i.param p∈i.active M.atlas.S) (v w : SurfaceTangent (i.param p)) :
    M.form e (i.param p) v w=(M.tip (index i)).form e (i.param p) v w := by
  rw [M.form_in_frame he (i.atParam p) hf,
    (M.tip (index i)).form_in_frame he (i.atParam p) (M.active i _ hf)]
  rfl

theorem smooth_closed (M : IndependentMarking) (e : ℍ) (i : ChartIndex) :
    ContDiff ℝ (⊤ : ℕ∞) (bundled (M.field e i)) ∧ extDeriv (bundled (M.field e i))=0 :=
  (M.tip (index i)).smooth_closed e i

theorem definite (M : IndependentMarking) (i : ChartIndex) (x : C2) :
    ∃ A : C2 ≃L[ℝ] C2, ∀ e : ℍ, e.re=0 → e≠0 → 0<pf (M.field e i x) (A ∘ oriented) :=
  (M.tip (index i)).definite i x

end IndependentMarking

end Ricci5.Kummer.Forms
