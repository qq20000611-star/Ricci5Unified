import Ricci5.KummerSurfaceArea
import Ricci5.KummerHermitianForms
import Ricci5.KummerBackgroundScale

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The explicit global Hermitian background is defined on mathlib tangent
vectors. It is smooth in the stated open cover, positive definite, and
preserved by every half-period translation. -/
noncomputable section
open Set Function
open scoped Manifold
namespace Ricci5.Kummer
open CanonicalForm CapMetric

namespace BackgroundScale

theorem has_adapted_frame (P : BackgroundScale) (y : Resolved) :
    ∃ F : SurfaceFrame y, y∈F.index.active P.S := by
  obtain ⟨i,p,he,h⟩ := active_charts_cover P.fit y
  exact ⟨⟨i,p,he⟩,h⟩

def frame (P : BackgroundScale) (y : Resolved) := (P.has_adapted_frame y).choose

theorem frame_active (P : BackgroundScale) (y : Resolved) : y∈(P.frame y).index.active P.S :=
  (P.has_adapted_frame y).choose_spec

def energy (P : BackgroundScale) (y : Resolved) (v : SurfaceTangent y) : ℝ :=
  let F := P.frame y
  F.index.background P.a P.S F.parameter (F.components v)

theorem energy_in_frame (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y)
    (hf : y∈F.index.active P.S) (v : SurfaceTangent y) :
    P.energy y v=F.index.background P.a P.S F.parameter (F.components v) := by
  let G := P.frame y
  change G.index.background P.a P.S G.parameter (G.components v)=_
  rw [F.components_change G v]
  exact @atlas_background_compatible _ P.a P.S P.hS P.fit F.index G.index ⟨F.parameter⟩ ⟨G.parameter⟩ _ _
    (F.at_point.trans G.at_point.symm) (Eq.mpr (congrArg (fun z => z∈F.index.active P.S) F.at_point) hf)
    (Eq.mpr (congrArg (fun z => z∈G.index.active P.S) G.at_point) (P.frame_active y)) _

def metric (P : BackgroundScale) (y : Resolved) (v w : SurfaceTangent y) : ℂ :=
  ((P.energy y (v+w) : ℂ)-P.energy y (v-w)+
    Complex.I*((P.energy y (v-Complex.I • w):ℂ)-P.energy y (v+Complex.I • w)))/4

theorem metric_in_frame (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y)
    (hf : y∈F.index.active P.S) (v w : SurfaceTangent y) :
    P.metric y v w=(chartFrame P.a P.S F.index F.parameter).pair (F.components v) (F.components w) := by
  let H := chartFrame P.a P.S F.index F.parameter
  have e (u : SurfaceTangent y) : P.energy y u=H.square (F.components u) :=
    (P.energy_in_frame F hf u).trans (chartFrame_square _ _ _ _ _).symm
  unfold metric
  simp only [e,map_add,map_sub,map_smul]
  rw [←H.polarization]
  ring

theorem metric_hermitian (P : BackgroundScale) (y : Resolved) (u v w : SurfaceTangent y) (c : ℂ) :
    P.metric y u (v+w)=P.metric y u v+P.metric y u w ∧
    P.metric y u (c • v)=c*P.metric y u v ∧ star (P.metric y u v)=P.metric y v u := by
  simp only [P.metric_in_frame (P.frame y) (P.frame_active y),map_add,map_smul,
    HermitianCoframe.add_right,HermitianCoframe.smul_right,HermitianCoframe.hermitian,and_self]

theorem metric_diagonal (P : BackgroundScale) (y : Resolved) (v : SurfaceTangent y) :
    P.metric y v v=(P.energy y v : ℂ) := by
  rw [P.metric_in_frame (P.frame y) (P.frame_active y),HermitianCoframe.diagonal,chartFrame_square]
  rfl

theorem metric_positive (P : BackgroundScale) (y : Resolved) {v : SurfaceTangent y} (hv : v≠0) :
    0<(P.metric y v v).re := by
  rw [P.metric_diagonal,Complex.ofReal_re]
  let F := P.frame y
  have hn : F.components v≠0 := fun h => hv (F.components.injective (h.trans (map_zero _).symm))
  exact chart_positive P.ha P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small F.index _ hn

theorem metric_chart_coordinates (P : BackgroundScale) (i : ChartIndex) (p : i.domain)
    (h : i.param p∈i.active P.S) (v w : C2) :
    P.metric (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w)=
      (chartFrame P.a P.S i p).pair v w := by
  rw [P.metric_in_frame (i.atParam p) h]
  simp [ChartIndex.atParam]

/-- The actual tangent pairing in each active coordinate chart is represented
by a single real-smooth function of the base point and both tangent vectors. -/
theorem metric_smooth_coordinates (P : BackgroundScale) (i : ChartIndex) :
    ∃ f : C2 × C2 × C2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ (p : i.domain), i.param p∈i.active P.S →
      ∀ v w, P.metric (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w)=
        f (p.val,v,w) :=
  ⟨_,chart_pair_smooth P.ha P.hS i,P.metric_chart_coordinates i⟩

theorem metric_shift (P : BackgroundScale) (b : Tip) (y : Resolved) (v w : SurfaceTangent y) :
    P.metric (resolvedShift b y) (mfderiv complexModel complexModel (resolvedShift b) y v)
      (mfderiv complexModel complexModel (resolvedShift b) y w)=P.metric y v w := by
  let F := P.frame y
  have hf := P.frame_active y
  have hg : resolvedShift b y∈(F.shift b).index.active P.S := (F.index.active_shift _ _ _).2 hf
  rw [P.metric_in_frame (F.shift b) hg,P.metric_in_frame F hf,F.shifted_components,F.shifted_components]
  have he (i : ChartIndex) (p : C2) : chartFrame P.a P.S (i.shifted b) p=chartFrame P.a P.S i p := by
    cases i <;> rfl
  change (chartFrame P.a P.S (F.index.shifted b) F.parameter.val).pair _ _=_
  rw [he]

end BackgroundScale
end Ricci5.Kummer
