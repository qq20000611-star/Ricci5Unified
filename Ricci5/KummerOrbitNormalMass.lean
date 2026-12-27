import Ricci5.KummerOrbitSiteRadius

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

set_option synthInstance.maxHeartbeats 500000
local instance instNormalMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

variable {d D θ : ℝ}

theorem ScaleChart.comparison_pointwise (hd : 0 < d) (ht : 0 < θ) (D : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ScaleChart d D, z.a ≤ 1 → z.width θ → ∀ b,
      (z.M.tip b).scale.S < modeShell → ∀ x ∈ modeBall,
      ‖z.site.read z.M (z.M.comparisonField b) x‖^2 ≤
        L * (z.a^2 / radiusAt z.a z.y ^ 4)^2 := by
  obtain ⟨G,gp,ctrl⟩ := field_control hd D
  obtain ⟨B,bp,dec⟩ := comparison_energy_decay hd D
  obtain ⟨W,wp,cmp⟩ := radius_compare (d:=d) (D:=D) ht
  refine ⟨G * B * W^2,by positivity,?_⟩
  intro z al wide b hs x hx
  have l := ctrl z (z.M.comparisonField b) x hx
  rw [z.M.comparisonField_energy] at l
  let R := radiusAt z.a z.y
  let S := radiusAt z.a (z.site.point x)
  have rp : 0 < R := z.ha.trans_le (radius_lower z.ha _)
  have sp : 0 < S := z.ha.trans_le (radius_lower z.ha _)
  have a : z.a^2 / S^4 ≤ W * (z.a^2 / R^4) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left (cmp z al wide x hx) (sq_nonneg _)).trans_eq (by ring)
  have k := (dec z.h z.det z.ha al b hs (z.strip b) (z.site.point x)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) bp)
  exact (l.trans (mul_le_mul_of_nonneg_left k gp.le)).trans_eq (by unfold R;ring)

def normalMass (z : ScaleChart d D) (V : GlobalModeForm) (ρ : ℝ) :=
  ∫ x in closedBall (0:C2) ρ, ‖z.site.read z.M (z.M.inAtlas V) x‖^2 ∂windowHaar

theorem ScaleChart.normal_mass_compare (z : ScaleChart d D)
    {u : ℕ → SmoothPotentialTriple} {g Z P Q} (data : z.M.GlobalModeData z.A u g Z P Q)
    {b : Tip} (hs : (z.M.tip b).scale.S < modeShell)
    {B : ℝ} (bn : 0 ≤ B) (bd : ∀ x ∈ modeBall, ‖z.site.read z.M (z.M.comparisonField b) x‖^2 ≤ B)
    {ρ : ℝ} (hp : ρ < 1/2) :
    normalMass z (Q b) ρ ≤ 2 * patchVolume * B + 2 * normalErrorMass z b (Q b) ρ := by
  let T := closedBall (0:C2) ρ
  let U := z.site.read z.M (z.M.inAtlas (Q b))
  let V := z.site.read z.M (z.M.actualError b (Q b))
  let A := z.site.read z.M (z.M.comparisonField b)
  have sub : T ⊆ modeBall := closedBall_subset_ball hp
  have cp := isCompact_closedBall (0:C2) ρ
  have i : IntegrableOn (fun x => ‖U x‖^2) T windowHaar :=
    ((((data.projected b).read_continuous (data.normal_local b) z.site).mono sub).norm.pow 2).integrableOn_compact cp
  have j : IntegrableOn (fun x => ‖V x‖^2) T windowHaar :=
    (((data.actual_cont hs z.site).mono sub).norm.pow 2).integrableOn_compact cp
  have c : IntegrableOn (fun _ => 2 * B) T windowHaar := integrableOn_const cp.measure_lt_top.ne
  have le (x) (hx : x ∈ T) : ‖U x‖^2 ≤ 2*B + 2 * ‖V x‖^2 := by
    have eq : U x = A x - V x := by
      simp only [U,V,A,ModeSite.read,actualError,zoomField,Pi.sub_apply,map_sub,sub_sub_cancel]
    rw [eq]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    have a : ‖A x‖^2 ≤ B := bd x (sub hx)
    linarith only [a,sq_nonneg (‖A x‖ - ‖V x‖)]
  have h := setIntegral_mono_on i (c.add (j.const_mul 2)) cp.measurableSet le
  simp only [Pi.add_apply,integral_add c (j.const_mul 2),integral_const_mul,setIntegral_const,smul_eq_mul] at h
  have vol : windowHaar.real T ≤ patchVolume :=
    (measureReal_mono (closedBall_subset_closedBall (by linarith : ρ ≤ 2))
      (isCompact_closedBall (0:C2) 2).measure_lt_top.ne).trans (le_add_of_nonneg_left zero_le_one)
  apply h.trans
  exact add_le_add (by linarith only [mul_le_mul_of_nonneg_right vol bn]) le_rfl


theorem normal_mass_uniform {c : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < θ) (C D K : ℝ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScaleChart d D, z.p = relativePeriod (R^8) p v → z.a = R^8 → z.width θ →
      ∀ {q E H : ℝ} {u : ℕ → SmoothPotentialTriple},
      z.M.PointwiseSolution z.A (R^8) K q E H u →
      (∀ n, z.M.WeightedEnergyBall (R^8) K (u n)) →
      ∀ {g Z P Q}, z.M.GlobalModeData z.A u g Z P Q → ∀ b, ∀ ρ < (1:ℝ)/2,
      normalMass z (Q b) ρ ≤ L * (z.a^2 / (radiusAt z.a z.y)^4)^2 := by
  obtain ⟨B,bp,dec⟩ := ScaleChart.comparison_pointwise hd ht D
  obtain ⟨δ,dp,cmp⟩ := comparison_uniform hc C
  obtain ⟨ε,L,ep,lp,err⟩ := normal_error_scale hc hd ht C D K
  obtain ⟨U,up,ub⟩ := RealGeometry.GaugeWeight.radius_upper
  have pp := patchVolume_pos
  refine ⟨min 1 (min δ ε),2 * patchVolume * B + 2 * L * U^4,
    lt_min one_pos (lt_min dp ep),by positivity,?_⟩
  intro R hr p v band hv z eq ea wide q E H u sol stay g Z P Q data b ρ hp
  obtain ⟨rp,ro,hδ,hε⟩ : 0 < R ∧ R < 1 ∧ R < δ ∧ R < ε := by
    simpa only [mem_Ioo,lt_min_iff] using hr
  have al : z.a ≤ 1 := ea.le.trans (pow_le_one₀ rp.le ro.le)
  have r := z.h
  rw [eq] at r
  have hs := (cmp R ⟨rp,hδ⟩ band hv r b).1
  have e := err R ⟨rp,hε⟩ band hv z eq ea wide sol stay data b ρ hp
  have h := z.normal_mass_compare data hs (by positivity) (dec z al wide b hs) hp
  let s := radiusAt z.a z.y
  have sp : 0 < s := z.ha.trans_le (radius_lower z.ha _)
  have le : L * (z.a^2 / s^2)^2 ≤ L * U^4 * (z.a^2 / s^4)^2 := by
    calc
      _ = L * s^4 * (z.a^2 / s^4)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le (ub z.ha al z.y) 4) lp) (sq_nonneg _)
  exact (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (e.trans le)
    (by norm_num : (0:ℝ) ≤ 2)))).trans_eq (by unfold s;ring)

end Ricci5.Kummer.Forms.IndependentMarking
