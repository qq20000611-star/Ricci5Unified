import Ricci5.KummerCapRealBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Vary the cap parameter while keeping both the cutoff and the chart
fixed. The rescaling uses the original background, so its derivative
with respect to the parameter introduces no moving-chart terms. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness DiagonalChart Concentration CapBlowup

/-- The actual cutoff metric matrix at area scale P.a * b, in the
unscaled chart. The cutoff radius remains P.S. -/
def capAreaBackground (P : BackgroundScale) (b : ℝ) (x : R) : Mat := fun i j =>
  realPair (metricFrame (P.a*b) P.S (coord.symm x)) (coord.symm (ax i)) (coord.symm (ax j))

theorem cap_area_background_eq {P Q : BackgroundScale} {b : ℝ}
    (ha : Q.a = P.a*b) (hs : Q.S = P.S) :
    capAreaBackground P b = CapBlowup.background Q := by
  funext x i j
  simp only [capAreaBackground,CapBlowup.background,ha,hs]

theorem cap_area_momentum (P : BackgroundScale) {b : ℝ} (hb : 0 < b)
    {p : C2} (h : P.a^2 * radiusSq p < P.S) :
    capQ (P.a*b) P.S (CapScale.dilate P.a p) = P.a^2 * EHMaximum.Q b p ∧
    capD (P.a*b) P.S (CapScale.dilate P.a p) = 1 := by
  have cut := Radial.inner_model (P.a*b) P.hS h
  simp only [capQ,capD,CapScale.dilate_radius]
  refine ⟨cut.1.trans ?_,cut.2⟩
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (EHMaximum.Q_pos hb p).le)).mp
  have eq : fibreSquare p = (radiusSq p)^2 := (radiusSq_square p).symm
  rw [Real.sq_sqrt (by positivity),EHMaximum.Q,mul_pow (P.a^2) (Real.sqrt _) 2,
    Real.sq_sqrt (add_nonneg (by positivity) (fibreSquare_nonneg p)),eq]
  ring

theorem cap_area_energy (P : BackgroundScale) {b : ℝ} (hb : 0 < b)
    {p : C2} (h : P.a^2 * radiusSq p < P.S) (w : C2) :
    backgroundEnergy (P.a*b) P.S (CapScale.dilate P.a p) (CapScale.dilate P.a w) =
      P.a^2 * energy (EHMaximum.Q b p) 1 p w := by
  obtain ⟨hq,hd⟩ := cap_area_momentum P hb h
  rw [backgroundEnergy,hq,hd,energy,energy,CapScale.dilate_vertical]
  simp only [CapScale.dilate,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  field_simp [P.ha.ne',(EHMaximum.Q_pos hb p).ne',(weight_pos p.1).ne']

private theorem area_polar (H : HermitianCoframe) (u v : C2) :
    H.square (u+v) = H.square u + H.square v + 2 * realPair H u v := by
  have sq (w : C2) : H.square w = realPair H w w := by
    rw [realPair,HermitianCoframe.diagonal,Complex.ofReal_re]
  rw [sq,sq u,sq v,real_add,real_symm H (u+v) u,real_symm H (u+v) v,real_add,real_add,
    real_symm H v u]
  ring

theorem cap_area_pair (P : BackgroundScale) {b : ℝ} (hb : 0 < b)
    {p : C2} (h : P.a^2 * radiusSq p < P.S) (u v : C2) :
    realPair (metricFrame (P.a*b) P.S (CapHodgeScale.linear P.a p))
      (CapHodgeScale.linear P.a u) (CapHodgeScale.linear P.a v) =
      P.a^2 * realPair (frame b p) u v := by
  let L := CapHodgeScale.linear P.a
  let G := metricFrame (P.a*b) P.S (L p)
  have e (w : C2) : G.square (L w) = P.a^2 * (frame b p).square w := cap_area_energy P hb h w
  have q := e (u+v)
  rw [map_add,area_polar,e u,e v,area_polar (frame b p)] at q
  change realPair G (L u) (L v) = _
  linarith only [q]

theorem cap_area_rescale (P : BackgroundScale) {b : ℝ} (hb : 0 < b) {x : R}
    (h : P.a^2 * radiusSq (coord.symm x) < P.S) :
    CapBlowup.rescale P (capAreaBackground P b) x = gram b x := by
  ext i j
  have e := cap_area_pair P hb h (coord.symm (ax i)) (coord.symm (ax j))
  rw [scale_axis,scale_axis,real_mul,real_symm,real_mul,real_symm] at e
  simp only [capAreaBackground,CapBlowup.rescale,DiagonalChart.metric,congruence,
    Matrix.of_apply,symm_dilate,EHMaximum.RealChart.gram]
  have ha := P.ha
  field_simp
  linarith only [e]

theorem cap_area_rescale_germ (P : BackgroundScale) {b : ℝ} (hb : 0 < b) {x : R}
    (h : P.a^2 * radiusSq (coord.symm x) < P.S) :
    CapBlowup.rescale P (capAreaBackground P b) =ᶠ[𝓝 x] gram b := by
  have op : IsOpen {y : R | P.a^2 * radiusSq (coord.symm y) < P.S} :=
    isOpen_lt (continuous_const.mul (radiusSq_continuous.comp coord.symm.continuous)) continuous_const
  filter_upwards [op.mem_nhds h] with y hy
  exact cap_area_rescale P hb hy

end Ricci5.Kummer.RealGeometry
