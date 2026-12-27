import Ricci5.KummerOrbitInterpolationMean

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


theorem ModeSite.correction_regular {M : IndependentMarking} {a : OrbitSeq}
    (cv : AllFrames a) (patches : M.OrbitPatches a) (s : ModeSite)
    {x : C2} (hx : x ∈ modeBall) : ContDiffAt ℝ 3 (s.correction a) x := by
  obtain ⟨i,inst,o,r,t,D,eq,hr,ht,dom,reg⟩ := patches (s.point x)
  have sub : modeBall ⊆ M.zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  let b : ModeSite := ⟨i,inst,o,r,t,hr,ht,fun z hz => i.chart_target ▸ (sub hz).1⟩
  have mem : s.point x ∈ b.region := by
    have e : b.point 0 = s.point x := by change i.chart.symm (zoom o r t 0) = _;simp [zoom,eq]
    exact e ▸ b.mem_region (x:=0) (mem_ball_self (by norm_num))
  have ct : ContDiffAt ℝ (↑(3:ℕ)) (b.correction a) (b.coord (s.point x)) :=
    (classical_patch (M:=M) cv i o dom reg).1.contDiffAt (isOpen_ball.mem_nhds mem.2)
  exact (ModeSite.jet_transport (s:=s) (t:=b) (w:=fun _ => a) (z:=fun _ => x) M cv
    (fun _ => cv) hx mem tendsto_const_nhds (JetAlong.fixed ct tendsto_const_nhds)).target

def ModeSite.massFactor (b : ModeSite) :=
  2 * Complex.normSq b.i.areaCoefficient * (b.r*b.t)^2

theorem ModeSite.massFactor_pos (b : ModeSite) : 0 < b.massFactor := by
  exact mul_pos (lt_of_le_of_ne (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (area_nonzero b.i).symm) (sq_pos_of_pos (mul_pos b.hr b.ht))

def ModeSite.represents (b : ModeSite) (X : b.Ltwo) (f : C2 → ChartTriple) :=
  (fun y => X y) =ᵐ[flatMeasure.restrict b.region] fun y => f (b.coord y)

theorem ModeSite.spatial_mass (b : ModeSite) {X : b.Ltwo} {f : C2 → ChartTriple}
    (hf : b.represents X f) (ct : ContinuousOn f modeBall)
    {K : Set C2} (hk : IsCompact K) (sub : K ⊆ modeBall) :
    b.massFactor * (∫ x in K, ‖f x‖^2 ∂windowHaar) ≤ ‖X‖^2 := by
  let g := fun y => ‖f (b.coord y)‖^2
  have eq : (fun y => ‖X y‖^2) =ᵐ[flatMeasure.restrict b.region] g :=
    hf.mono fun y hy => by simp only [g,hy]
  have hi : Integrable (b.region.indicator g) flatMeasure :=
    (integrable_indicator_iff b.open_region.measurableSet).mpr
      (((Lp.memLp X).integrable_norm_pow (by norm_num)).congr eq)
  rw [b.ltwo_norm,integral_congr_ae eq,←integral_indicator b.open_region.measurableSet,
    massFactor,mul_assoc]
  apply zoom_integral_le b.i b.o b.hr b.ht hk (fun _ hx => b.target (sub hx)) hi
    (fun y => indicator_nonneg (fun _ _ => sq_nonneg _) y)
    (((ct.mono sub).norm.pow 2).integrableOn_compact hk)
  intro x hx
  change _ ≤ b.region.indicator g (b.point x)
  rw [indicator_of_mem (b.mem_region (sub hx))]
  simp only [g,Pi.pow_apply,b.coord_point (sub hx),le_refl]


theorem ModeSite.represents.sub {b : ModeSite} {X Y : b.Ltwo} {f g : C2 → ChartTriple}
    (hf : b.represents X f) (hg : b.represents Y g) : b.represents (X-Y) (f-g) := by
  filter_upwards [hf,hg,Lp.coeFn_sub X Y] with y hy hz he
  rw [he,Pi.sub_apply,hy,hz,Pi.sub_apply]

theorem ModeSite.represents.smul {b : ModeSite} {X : b.Ltwo} {f : C2 → ChartTriple}
    (hf : b.represents X f) (c : ℝ) : b.represents (c • X) (c • f) := by
  filter_upwards [hf,Lp.coeFn_smul c X] with y hy he
  rw [he,Pi.smul_apply,hy,Pi.smul_apply]

theorem ModeSite.cubic (b : ModeSite) {X : b.Ltwo} {f : C2 → ChartTriple}
    (hf : b.represents X f) (ct : ContinuousOn f modeBall)
    {x : C2} {R L r D : ℝ} (sub : closedBall x R ⊆ modeBall)
    (h : LocalOrder f x R 3 L) (lp : 0 ≤ L) (rp : 0 < r) (hr : 3*r ≤ R)
    (lim : ‖X‖ ≤ D*r^5) :
    ‖f x‖ ≤ cubicFactor L (D^2 / b.massFactor) * r^3 := by
  have hk := isCompact_closedBall x R
  apply cubic_interpolation hk (ct.mono sub) Subset.rfl h lp rp hr
  rw [div_mul_eq_mul_div,le_div_iff₀' b.massFactor_pos,←mul_pow]
  exact (b.spatial_mass hf ct hk sub).trans (pow_le_pow_left₀ (norm_nonneg _) lim 2)

end Ricci5.Kummer.Forms.IndependentMarking
