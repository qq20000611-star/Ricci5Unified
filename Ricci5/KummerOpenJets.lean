import Ricci5.KummerOpenExtraction
import Ricci5.KummerTailJets

/-! The convergence obtained inside an open set gives the jets needed
for the rough Laplace equation, including at moving marked points. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
open LocalMetric LocalMetric.ShiftedSlice
variable {d : ℕ} {x : ℕ → CoordinateSpace d} {p : CoordinateSpace d}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ
local notation "E" => CoordinateSpace d

variable {Ω : Set (CoordinateSpace d)}

theorem open_linear_jet {u : ℕ → E → V} {v : E → V} (L : V →L[ℝ] ℝ)
    (ho : IsOpen Ω) (hp : p∈Ω) (hx : Tendsto x atTop (𝓝 p))
    (h : ConvergesAround (fun n (y : Ω) => u n y) (fun y => v y))
    (h₁ : ConvergesAround (fun n (y : Ω) => D (u n) y) (fun y => D v y))
    (hr : ∀ᶠ n in atTop, DifferentiableAt ℝ (u n) (x n)) (hs : DifferentiableAt ℝ v p) :
    FirstJetLimit atTop x p (fun n y => L (u n y)) (fun y => L (v y)) := by
  refine ⟨(L.continuous.tendsto _).comp (around_on_along (u:=u) (v:=v) ho h hp hx),
    hr.mono fun n hn => L.differentiableAt.comp _ hn,L.differentiableAt.comp _ hs,?_⟩
  intro k
  let T := L.comp (ContinuousLinearMap.apply ℝ V (Pi.single k 1 : CoordinateSpace d))
  rw [linear_partial L hs]
  apply ((T.continuous.tendsto _).comp (around_on_along (u:=fun n => D (u n)) (v:=D v) ho h₁ hp hx)).congr'
  filter_upwards [hr] with n hn
  exact (linear_partial L hn k).symm

theorem OpenC2Limit.linear_derivative {u : ℕ → E → V} {v : E → V}
    (ho : IsOpen Ω) (hp : p∈Ω) (h : OpenC2Limit Ω u v) (hr : OpenC2Bounds Ω u) (L : V →L[ℝ] ℝ)
    (hx : Tendsto x atTop (𝓝 p)) (i : Fin d) :
    FirstJetLimit atTop x p (fun n y => partialDeriv (fun z => L (u n z)) i y)
      (fun y => partialDeriv (fun z => L (v z)) i y) := by
  let T := L.comp (ContinuousLinearMap.apply ℝ V (Pi.single i 1 : CoordinateSpace d))
  have reg := hr.regular_along hp hx
  have diff : ∀ᶠ n in atTop, DifferentiableAt ℝ (D (u n)) (x n) :=
    reg.mono fun _ hn => (hn.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have lim : DifferentiableAt ℝ (D v) p :=
    ((h.reg p hp).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  apply replace_germs (open_linear_jet (u:=fun n => D (u n)) (v:=D v) T ho hp hx h.first h.second diff lim)
  · filter_upwards [reg] with n hn
    filter_upwards [hn.eventually (by norm_num)] with y hy
    exact (linear_partial L (hy.differentiableAt (by norm_num)) i).symm
  · filter_upwards [ho.mem_nhds hp] with y hy
    exact (linear_partial L ((h.reg y hy).differentiableAt (by norm_num)) i).symm

theorem OpenC2Limit.covector {u : ℕ → E → E} {v : E → E}
    (ho : IsOpen Ω) (hp : p∈Ω) (h : OpenC2Limit Ω u v) (hr : OpenC2Bounds Ω u) (hx : Tendsto x atTop (𝓝 p)) :
    OneFormJetLimit atTop x p u v := by
  let P (j : Fin d) : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact ⟨fun j => open_linear_jet (u:=u) (v:=v) (P j) ho hp hx h.value h.first
    ((hr.regular_along hp hx).mono fun _ hn => hn.differentiableAt (by norm_num))
    ((h.reg p hp).differentiableAt (by norm_num)),fun i j => h.linear_derivative ho hp hr (P j) hx i⟩

end Ricci5.Kummer.ChartCompactness
