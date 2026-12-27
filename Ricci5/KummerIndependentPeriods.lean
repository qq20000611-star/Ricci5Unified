import Ricci5.KummerIndependentMarking
import Ricci5.KummerPeriodPoles

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Realization of sixteen independent nonzero period vectors by one smooth closed definite triple on the compact resolution. The construction is prior to the nonlinear correction. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

namespace IndependentMarking

def density (M : IndependentMarking) (b : Tip) (side : Bool) (i : Fin 3) (s : ℂ) :=
  let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s
  M.form (component i) (exceptionalLine b side s) (L (1:ℂ)) (L Complex.I)

theorem period (M : IndependentMarking) (b : Tip) (side : Bool) (i : Fin 3) :
    (∫ s : ℂ, M.density b side i s) =
      (star (M.tip b).rotation * component i * (M.tip b).rotation).imI *
        (Real.pi*(M.tip b).scale.a^2) := by
  rw [← bolt_integral (M.tip b).scale _ b side]
  apply integral_congr_ae
  filter_upwards with s
  let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s
  have h := M.form_agrees (e:=component i) (by rfl) (.cap b side) (boltParameter s)
    (mem_univ _) (L (1:ℂ)) (L Complex.I)
  exact h.trans ((M.tip b).form_on_bolt (e:=component i) (by rfl) b side s _ _)

theorem chart_law (M : IndependentMarking) {e : ℍ} (he : e.re=0)
    (i : ChartIndex) (p : i.domain) (hf : i.param p∈i.active M.atlas.S) (v w : C2) :
    M.form e (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w) =
      bundled (M.field e i) p.val ![v,w] := by
  rw [M.form_agrees he i p hf]
  exact (M.tip (index i)).form_in_chart he i p (M.active i _ hf) v w

def Realizes (M : IndependentMarking) (p : Tip → Period) (s : Tip → Bool) : Prop :=
  ∀ b, (M.tip b).rotation = PoleFrame.spin (s b) (p b) ∧
    Real.pi*(M.tip b).scale.a^2 = magnitude (p b) ∧
    (M.tip b).scale.S^4 = (M.tip b).scale.a ∧
    ∀ side i, (∫ z : ℂ, M.density b side i z) = p b i

theorem prescribed_frames : ∃ η : ℝ, 0 < η ∧ ∀ (p : Tip → Period) (s : Tip → Bool),
    (∀ b, p b ∈ PoleFrame.domain (s b)) → (∀ b, magnitude (p b) < η) →
    ∃ M : IndependentMarking, M.Realizes p s := by
  obtain ⟨η,hη,get⟩ := small_period_realization
  refine ⟨η,hη,?_⟩
  intro p s dom small
  have one (b : Tip) : ∃ m : Marking, m.rotation = PoleFrame.spin (s b) (p b) ∧
      Real.pi*m.scale.a^2 = magnitude (p b) ∧ m.scale.S^4 = m.scale.a := by
    let v : Period := ![magnitude (p b),0,0]
    have hp := (dom b).1
    have h : horizontal v = magnitude (p b) := by
      simp [v,horizontal,Real.sqrt_sq hp.le]
    have e : magnitude v = magnitude (p b) := by
      rw [magnitude,h]
      simp [v,Real.sqrt_sq hp.le]
    obtain ⟨P,area,eq,fit,_⟩ := get v (h.symm ▸ hp) (e.symm ▸ small b)
    obtain ⟨unit,band,_⟩ := PoleFrame.spin_spec (dom b)
    exact ⟨⟨P,_,unit,band.le,fit⟩,rfl,area.trans e,eq⟩
  choose m rot area eq using one
  obtain ⟨c,_,le⟩ := Finset.exists_max_image Finset.univ (fun b => (m b).scale.S)
    Finset.univ_nonempty
  let M : IndependentMarking := ⟨m,(m c).scale,fun b => le b (Finset.mem_univ _)⟩
  refine ⟨M,fun b => ⟨rot b,area b,eq b,?_⟩⟩
  intro side i
  rw [M.period,show M.tip b = m b from rfl,rot,area,(PoleFrame.spin_spec (dom b)).2.2,
    PoleFrame.unitPart,div_mul_cancel₀ _ (dom b).1.ne']

theorem independent_periods : ∃ η : ℝ, 0 < η ∧ ∀ p : Tip → Period,
    (∀ b, magnitude (p b) ∈ Ioo (0:ℝ) η) → ∃ (M : IndependentMarking) (s : Tip → Bool),
    M.Realizes p s ∧
    (∀ i e, ContDiff ℝ (⊤ : ℕ∞) (bundled (M.field e i)) ∧ extDeriv (bundled (M.field e i))=0) ∧
    ∀ i x, ∃ A : C2 ≃L[ℝ] C2, ∀ e : ℍ, e.re=0 → e≠0 → 0<pf (M.field e i x) (A ∘ oriented) := by
  obtain ⟨η,hη,get⟩ := prescribed_frames
  refine ⟨η,hη,?_⟩
  intro p hp
  choose s _ dom using fun b => PoleFrame.cover (hp b).1
  obtain ⟨M,h⟩ := get p s dom (fun b => (hp b).2)
  exact ⟨M,s,h,fun i e => M.smooth_closed e i,M.definite⟩

end IndependentMarking

end Ricci5.Kummer.Forms
