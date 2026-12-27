import Ricci5.KummerTailExtract
import Ricci5.FibreRoughLimit

/-! Extract ordinary coordinate jets from convergence of Fréchet
derivatives. Only germs at the moving points enter the equations. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
open LocalMetric LocalMetric.ShiftedSlice
variable {d : ℕ} {x : ℕ → CoordinateSpace d} {p : CoordinateSpace d}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ
local notation "E" => CoordinateSpace d


theorem replace_germs {u w : ℕ → E → ℝ} {v z : E → ℝ} (h : FirstJetLimit atTop x p u v)
    (he : ∀ᶠ n in atTop, u n =ᶠ[𝓝 (x n)] w n) (hl : v =ᶠ[𝓝 p] z) :
    FirstJetLimit atTop x p w z := by
  refine ⟨?_,?_,h.limit_diff.congr_of_eventuallyEq hl.symm,?_⟩
  · rw [← hl.eq_of_nhds]
    exact h.value.congr' (he.mono fun _ hn => hn.eq_of_nhds)
  · filter_upwards [h.diff,he] with n hn hne
    exact hn.congr_of_eventuallyEq hne.symm
  · intro k
    unfold partialDeriv
    rw [← hl.fderiv_eq (𝕜:=ℝ)]
    apply (h.partial_limit k).congr'
    filter_upwards [he] with n hn
    unfold partialDeriv
    rw [hn.fderiv_eq]

theorem linear_partial (L : V →L[ℝ] ℝ) {v : E → V} {y : E}
    (h : DifferentiableAt ℝ v y) (i : Fin d) :
    partialDeriv (fun z => L (v z)) i y = L (D v y (Pi.single i 1)) := by
  have e := (L.hasFDerivAt.comp y h.hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[ℝ] ℝ => T (Pi.single i 1)) e

theorem linear_jet {u : ℕ → E → V} {v : E → V} (L : V →L[ℝ] ℝ)
    (hx : Tendsto x atTop (𝓝 p)) (h : ConvergesAround u v)
    (h₁ : ConvergesAround (fun n => D (u n)) (D v))
    (hr : ∀ᶠ n in atTop, DifferentiableAt ℝ (u n) (x n)) (hs : DifferentiableAt ℝ v p) :
    FirstJetLimit atTop x p (fun n y => L (u n y)) (fun y => L (v y)) := by
  refine ⟨(L.continuous.tendsto _).comp (h.along hx),
    hr.mono fun n hn => L.differentiableAt.comp _ hn,L.differentiableAt.comp _ hs,?_⟩
  intro k
  let T := L.comp (ContinuousLinearMap.apply ℝ V (Pi.single k 1 : CoordinateSpace d))
  rw [linear_partial L hs]
  apply ((T.continuous.tendsto _).comp (h₁.along hx)).congr'
  filter_upwards [hr] with n hn
  exact (linear_partial L hn k).symm

theorem TailC2Limit.linear_derivative {u : ℕ → E → V} {v : E → V}
    (h : TailC2Limit u v) (hr : TailC2Bounds u) (L : V →L[ℝ] ℝ)
    (hx : Tendsto x atTop (𝓝 p)) (i : Fin d) :
    FirstJetLimit atTop x p (fun n y => partialDeriv (fun z => L (u n z)) i y)
      (fun y => partialDeriv (fun z => L (v z)) i y) := by
  let T := L.comp (ContinuousLinearMap.apply ℝ V (Pi.single i 1 : CoordinateSpace d))
  have reg := hr.regular_along hx
  have diff : ∀ᶠ n in atTop, DifferentiableAt ℝ (D (u n)) (x n) :=
    reg.mono fun _ hn => (hn.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have lim : DifferentiableAt ℝ (D v) p :=
    (h.reg.contDiffAt.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  apply replace_germs (linear_jet T hx h.first h.second diff lim)
  · filter_upwards [reg] with n hn
    filter_upwards [hn.eventually (by norm_num)] with y hy
    exact (linear_partial L (hy.differentiableAt (by norm_num)) i).symm
  · exact Eventually.of_forall fun y =>
      (linear_partial L (h.reg.differentiable (by norm_num) y) i).symm

theorem TailC2Limit.covector {u : ℕ → E → E} {v : E → E}
    (h : TailC2Limit u v) (hr : TailC2Bounds u) (hx : Tendsto x atTop (𝓝 p)) :
    OneFormJetLimit atTop x p u v := by
  let P (j : Fin d) : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact ⟨fun j => linear_jet (P j) hx h.value h.first
    ((hr.regular_along hx).mono fun _ hn => hn.differentiableAt (by norm_num))
    (h.reg.differentiable (by norm_num) p),fun i j => h.linear_derivative hr (P j) hx i⟩

end Ricci5.Kummer.ChartCompactness
