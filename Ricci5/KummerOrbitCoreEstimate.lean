import Ricci5.KummerOrbitCoreRadius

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
local instance instCoreEstimateTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C d D K B : ℝ}

def ScaleChart.CoreBound (z : ScaleChart d D) (b : Tip) (V : GlobalModeForm)
    (u : OrbitSeq) (k : ℕ) (T : ℝ) : Prop :=
  let Y := z.site.read z.M (z.M.inAtlas V)
  let Z := z.site.tensorRead z.M z.A u V
  ModeBound (z.a^2 • (z.coreForm b - Y)) (1/4) k (T*z.a^2) ∧
  ModeBound (fun x => z.a^2 • (tensorSlots (z.bare x,z.coreForm b x) - Z x)) (1/4) k (T*z.a^2)

theorem core_spatial_orders (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) (hD : 0 < D) (K B : ℝ) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ k, ∃ T : ℝ, 0 ≤ T ∧
      ∀ R ∈ Ioo (0:ℝ) η, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScalePatch d D B ε, z.b.p = relativePeriod (R^8) p v → z.b.a = R^8 →
      z.b.A = normalizer (R^8) (p+v) →
      ∀ {q E H : ℝ}, z.b.M.PointwiseSolution z.b.A (R^8) K q E H z.seq →
      (∀ n, z.b.M.WeightedEnergyBall (R^8) K (z.seq n)) →
      ∀ {g Z P Q}, z.b.M.GlobalModeData z.b.A z.seq g Z P Q →
      ∀ b j, z.b.i = .cap b j → 2 * radiusAt z.b.a z.b.y ^ 2 < d*z.b.a →
        z.b.InCore b j ∧ z.b.CoreBound b (Q b) z.seq k T := by
  obtain ⟨ε,ep,est⟩ := core_section_orders hd hD B
  obtain ⟨η,L,lp,ln,bd⟩ := normal_mass_uniform hc hd (by norm_num : (0:ℝ) < 1/64) C D K
  obtain ⟨τ,F,tp,fp,far⟩ := normal_cap_uniform hc hd C D K
  obtain ⟨σ,sp,probe⟩ := comparison_uniform hc C
  obtain ⟨J,ρ,jp,rp,sh⟩ := axis_shift_rate (C+c/4)
  refine ⟨ε,min η (min τ (min σ (min ρ 1))),ep,by positivity,?_⟩
  intro k
  obtain ⟨T,tp',get⟩ := est L F J ln fp jp.le (1/4) (by constructor <;> norm_num) k
  refine ⟨T,tp',?_⟩
  intro R hr p v band hv z eq ea em q E H sol stay g Z P Q data b j cap size
  obtain ⟨hp,hη,hτ,hσ,hρ,h1⟩ : 0 < R ∧ R < η ∧ R < τ ∧ R < σ ∧ R < ρ ∧ R < 1 := by
    simpa only [mem_Ioo,lt_min_iff] using hr
  have h := z.b.h
  rw [eq] at h
  have hs := (probe R ⟨hp,hσ⟩ band hv h b).1
  have inner := z.b.in_core_of_small cap hs size
  have reg := data.normal_regular sol z.b.h z.b.det z.b.active z.frame_regular b
  have ap := z.b.ha
  have al : z.b.a ≤ 1 := ea.le.trans (pow_le_one₀ hp.le h1.le)
  have ratio : z.b.a^2 / radiusAt z.b.a z.b.y ^ 4 ≤ (z.b.a^2)⁻¹ := by
    have low := radius_lower ap z.b.y
    have sl := ap.trans_le low
    rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
    exact pow_le_pow_left₀ ap.le low 4
  have m (r : ℝ) (h : r ∈ Ioo (0:ℝ) (1/2)) : normalMass z.b (Q b) r ≤ L*((z.b.a^2)⁻¹)^2 :=
    (bd R ⟨hp,hη⟩ band hv z.b eq ea (z.b.cap_width cap) sol stay data b r h.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio 2) ln)
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun i => (mag_sup _).1.trans (band i).2
  have shift : ‖matrixAct z.b.A - ContinuousLinearMap.id ℝ ChartTriple‖ ≤ J*z.b.a^2 := by
    rw [em,ea]
    have ra := pow_le_of_le_one hp.le h1.le (by decide : 8 ≠ 0)
    exact (sh _ ⟨pow_pos hp 8,ra.trans_lt hρ⟩ _ ((norm_add_le _ _).trans (add_le_add np hv))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (pow_pos hp 8).le
        (ra.trans h1.le) (by decide)) jp.le)
  refine ⟨inner,get ⟨z,b,j,_,inner,reg,m,?_,shift⟩⟩
  intro r h
  rw [ScaleChart.core_mass cap]
  have t := (far R ⟨hp,hτ⟩ band hv z.b eq ea sol stay data b j cap r h.2).2.1
  apply le_of_mul_le_mul_left _ (show 0 < (z.b.a^2)^2 by positivity)
  exact t.trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
