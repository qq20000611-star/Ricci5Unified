import Ricci5.KummerRoughNeighbourhood

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The normalized source in all three limits is obtained by lifting the
same physical f. Each identity holds on a whole fixed neighbourhood
for every sufficiently small scale. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

theorem cap_source (E : ∀ n, Equations (D n) (u n) (f n)) (h : Shrinking D)
    (b : Tip) (i : Bool) (p : R) :
    EquationAt p (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i))
      (fun n => realCap (D n).scale (-ν) (u n) b i)
      (fun n => realCap (D n).scale (-(ν+2)) (f n) b i) := by
  apply fixed_neighbourhood
  intro φ hφ x hx
  filter_upwards [small_radius (h.cap.comp hφ) hx] with n hn
  let P := (D (φ n)).scale
  let q : affineDomain := ⟨CapHodgeScale.linear P.a (coord.symm (x n)),hn⟩
  have z : coord q.val = DiagonalChart.point (CapBlowup.stretch P.a) (x n) := by
    change coord (CapHodgeScale.linear P.a (coord.symm (x n))) = _
    rw [CapBlowup.coord_dilate,ContinuousLinearEquiv.apply_symm_apply]
  have e := (E (φ n)).cap.equation b i q
  rw [z] at e
  rw [CapBlowup.normalized,CapBlowup.normalized,CapBlowup.rescale,
    DiagonalChart.rough (CapBlowup.stretch_ne P.ha) P.ha]
  have a : P.a^(ν-1)*P.a^2=P.a^(ν+2-1) := by
    rw [show ν+2-1=ν-1+(2:ℝ) by ring,Real.rpow_add P.ha,Real.rpow_two]
  funext j
  unfold DiagonalChart.form
  rw [a,e]

theorem cone_source (E : ∀ n, Equations (D n) (u n) (f n))
    (b : Tip) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n,0<r n)
    (hp : p∈punctured) :
    EquationAt p (zoom r (fun n => (D n).cone b))
      (pull r ν (fun n => lifted (u n) b))
      (pull r (ν+2) (fun n => lifted (f n) b)) := by
  apply fixed_neighbourhood
  intro φ hφ x hx
  filter_upwards [shell_radius (hr.comp hφ) hx,hx.eventually (punctured_open.mem_nhds hp)] with n hn ne
  have e := (E (φ n)).cone.equation b _ (smul_ne_zero (rp (φ n)).ne' (show x n≠0 from ne)) hn
  funext j
  rw [zoom,pull,Dilation.rough,pull]
  simp only [Dilation.form,Dilation.coord,zero_add,e,Real.rpow_add (rp (φ n)),Real.rpow_two]

theorem outer_source (E : ∀ n, Equations (D n) (u n) (f n)) (h : Shrinking D)
    (hp : p∈Exterior.domain) :
    EquationAt p (fun n => (D n).flat) (fun n => onCover (u n)) (fun n => onCover (f n)) := by
  classical
  apply fixed_neighbourhood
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
  apply (E (φ n)).exterior.equation _ hn
  simpa only [y,dif_pos hn] using! ext

end Physical
end Ricci5.Kummer.Concentration
