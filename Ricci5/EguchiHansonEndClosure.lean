import Ricci5.EguchiHansonPolarSurjection
import Ricci5.EguchiHansonEndJets

/-! Pass from almost everywhere vanishing in a fundamental Euler box to
the classical closedness equation on the whole exterior double cover. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf Ricci5.EguchiHanson.PeriodForm
local notation "D" => LocalMetric.partialDeriv

abbrev Triple := Fin 4 × Fin 4 × Fin 4
abbrev ThreeCoeffs := Triple → ℝ

def curl (F : Components) (x : Source) (p : Triple) :=
  D (F p.2.1 p.2.2) p.1 x+D (F p.2.2 p.1) p.2.1 x+D (F p.1 p.2.1) p.2.2 x

def EvenEnd (F : Components) := ∀ i j x, 1<mass x → F i j (-x)=F i j x

variable {F : Components} {C a : ℝ}

theorem curl_continuous (jets : ∀ i j, EndJets (F i j) C) (p : Triple)
    {x : Source} (hx : 1<mass x) : ContinuousAt (fun y => curl F y p) x := by
  have cont (i j k) : ContinuousAt (D (F j k) i) x :=
    (((jets j k).smooth x hx.le).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const
  exact ((cont _ _ _).add (cont _ _ _)).add (cont _ _ _)

theorem curl_odd (jets : ∀ i j, EndJets (F i j) C) (even : EvenEnd F)
    {x : Source} (hx : 1<mass x) (p : Triple) : curl F (-x) p= -curl F x p := by
  have odd (i j k) : D (F j k) i (-x)= -D (F j k) i x := by
    let N := -(ContinuousLinearMap.id ℝ Source)
    have neg (z : Source) : N z= -z := rfl
    have germ : (F j k ∘ N) =ᶠ[𝓝 x] F j k := by
      filter_upwards [continuous_mass.continuousAt.eventually (lt_mem_nhds hx)] with z hz
      exact even j k z hz
    have d := ((jets j k).smooth (N x) (by rw [neg,mass_neg]; exact hx.le)).differentiableAt (by norm_num)
    have e := LocalMetric.partial_germ_eq germ i
    rw [LocalMetric.partialDeriv,fderiv_comp x d N.differentiableAt,N.hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply,neg,neg,map_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  simp only [curl,odd]
  ring

theorem closed_of_ae (jets : ∀ i j, EndJets (F i j) C) (even : EvenEnd F)
    (ha : 0<a) (ha1 : a≤1)
    (h : ∀ᵐ y ∂metricEndVolume a a, 1<y.1 → curl F (polarLift y)=0) : ClosedEnd F := by
  intro x hx i j k
  let p : Triple := (i,j,k)
  have cont : ContinuousOn (fun y => curl F (polarLift y) p) (fullBox 1) := by
    intro y hy
    have hr : 1<y.1 := hy.1
    have hm : 1<mass (polarLift y) := by rw [polarLift_mass]; nlinarith
    exact ((curl_continuous jets p hm).comp polarLift_continuous.continuousAt).continuousWithinAt
  have eq := vanishes_on_fullBox ha ha1 cont (h.mono (fun y hy hr => congrFun (hy hr) p))
  have hr : 1<Real.sqrt (mass x) := by simpa using Real.sqrt_lt_sqrt zero_le_one hx
  obtain ⟨y,hy,_,ey⟩ := polarLift_covers x (by linarith) hr (Real.sq_sqrt (mass_nonneg x)).symm
  have e : curl F (polarLift y) p=0 := eq hy
  change curl F x p=0
  rcases ey with ey|ey
  · rwa [ey] at e
  · rw [ey,curl_odd jets even hx,neg_eq_zero] at e
    exact e

end Ricci5.Kummer.FlatCone.Exterior
