import Ricci5.KummerMovingJetBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Positivity on an entire neighbourhood follows from the metric
representation of the physical equation, including after the anisotropic
cap dilation. No positivity is required outside the physical chart. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open MetricBounds

def MovingPositive (p : E) (m : ℕ → MetricField) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x : ℕ → E, Tendsto x atTop (𝓝 p) →
    ∀ᶠ n in atTop, (m (φ n) (x n)).PosDef

theorem diagonal_positive {A : Mat} (h : A.PosDef) {w : E} (hw : ∀ j, w j≠0) :
    (DiagonalChart.congruence w A).PosDef := by
  have inj : Function.Injective (Matrix.diagonal w).mulVec := by
    intro x y e
    funext j
    exact mul_left_cancel₀ (hw j) (by simpa only [Matrix.mulVec_diagonal] using! congrFun e j)
  have eq : (Matrix.diagonal w)ᴴ=Matrix.diagonal w := by
    ext i j
    by_cases he : i=j
    · subst j; simp
    · simp [he,Ne.symm he]
  rw [DiagonalChart.congruence_eq]
  simpa only [eq] using! h.conjTranspose_mul_mul_same inj

theorem cap_positive (H : ∀ n, Equations (D n) (u n) (f n)) (h : Shrinking D)
    (b : Tip) (i : Bool) (p : E) :
    MovingPositive p (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i)) := by
  intro φ hφ x hx
  filter_upwards [small_radius (h.cap.comp hφ) hx] with n hn
  let P := (D (φ n)).scale
  let q : affineDomain := ⟨CapHodgeScale.linear P.a (coord.symm (x n)),hn⟩
  have z : coord q.val = DiagonalChart.point (CapBlowup.stretch P.a) (x n) := by
    change coord (CapHodgeScale.linear P.a (coord.symm (x n))) = _
    rw [CapBlowup.coord_dilate,ContinuousLinearEquiv.apply_symm_apply]
  have v := ((H (φ n)).cap.metric b i q).positive
  rw [z] at v
  exact diagonal_positive v (w:=fun j => CapBlowup.stretch P.a j / P.a)
    (fun j => div_ne_zero (CapBlowup.stretch_ne P.ha j) P.ha.ne')

theorem cone_positive (H : ∀ n, Equations (D n) (u n) (f n))
    (b : Tip) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n,0<r n)
    (hp : p∈punctured) :
    MovingPositive p (zoom r (fun n => (D n).cone b)) := by
  intro φ hφ x hx
  filter_upwards [shell_radius (hr.comp hφ) hx,hx.eventually (punctured_open.mem_nhds hp)] with n hn ne
  obtain ⟨i,q,hl,he⟩ := lift_site (smul_ne_zero (rp (φ n)).ne' (show x n≠0 from ne)) hn
  have v := ((H (φ n)).cone.metric b i q _ hl he).positive
  rw [ContinuousLinearEquiv.apply_symm_apply] at v
  simpa only [zoom,Dilation.metric,Dilation.coord,zero_add] using! v

theorem outer_positive (H : ∀ n, Equations (D n) (u n) (f n)) (h : Shrinking D)
    (hp : p∈Exterior.domain) : MovingPositive p (fun n => (D n).flat) := by
  classical
  intro φ hφ x hx
  have reg : quotientPoint (wrap p)∈regular := regular_of_not_half hp
  have hc : Continuous quotientPoint := continuous_quotient_mk'
  have lim := (hc.comp continuous_wrap).continuousAt.tendsto.comp hx
  let y (n : ℕ) := if hn : quotientPoint (wrap (x n))∈regular then
      windowParam (wrap (x n)) (center (wrap (x n)) hn) else windowParam (wrap p) (center (wrap p) reg)
  have hr : ∀ᶠ n in atTop, quotientPoint (wrap (x n))∈regular :=
    (hx.eventually (Exterior.domain_open.mem_nhds hp)).mono fun _ hv => regular_of_not_half hv
  have bl : Tendsto (fun n => blowdown (y n)) atTop (𝓝 (quotientPoint (wrap p))) := by
    apply lim.congr'
    filter_upwards [hr] with n hn
    rw [show y n = windowParam (wrap (x n)) (center (wrap (x n)) hn) by simp only [y,dif_pos hn]]
    exact (center_eq _ hn).symm
  filter_upwards [hr,exterior_of_regular_limit (P:=fun n => (D (φ n)).scale) (y:=y)
    (h.cut.comp hφ) reg bl] with n hn ext
  exact ((H (φ n)).exterior.metric _ hn (by simpa only [y,dif_pos hn] using! ext)).positive

end Physical
end Ricci5.Kummer.Concentration
