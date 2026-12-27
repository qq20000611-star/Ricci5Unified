import Ricci5.KummerRoundPointwise

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Integrate the round bound over angles. No choice of values at the polar endpoints is used. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

def roundLink (v : Link.Form) : Prop :=
  |Link.integral (Link.Mode.wedge v)| ≤ Link.integral (Link.Mode.density v)

def roundAngular (M : IndependentMarking) (β : SmoothPotentialTriple) : Prop :=
  ∀ b j, let P := (M.tip b).scale
    ∀ᵐ r ∂volume.restrict (radiiCell P.a P.S),
      roundLink (linkPull P.a r (.cap b false) (β.val j))

theorem round_rate {r δ : ℝ} (hr : 0 < r) (hd : 0 ≤ δ)
    (L : ℝ) {u : Link.Form} (hu : roundLink u) :
    |deriv (trimPower L δ) r * Link.integral (Link.Mode.wedge u)| ≤
      (3/4) * (Link.Mode.power δ r * (2/r) * Link.integral (Link.Mode.density u)) := by
  have hp : 0 < Link.Mode.power δ r := Real.rpow_pos_of_pos (by positivity) _
  refine (trim_rate hd hr L _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (Link.Mode.rate hd hr) hu (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem polar_integrable_ae (P : BackgroundScale) (b : Tip) {F : Resolved → ℝ}
    (hi : Integrable F flatMeasure) :
    ∀ᵐ r ∂volume.restrict (radiiCell P.a P.S),
      IntegrableOn (fun z => polarDensity P.a (F ∘ northInv b) (coords r z)) Link.box := by
  have hw : MeasurePreserving windowLinear volume windowHaar :=
    ⟨windowLinear.continuous.measurable,rfl⟩
  have hp := (hw.restrict_preimage_emb windowLinear.toHomeomorph.measurableEmbedding
    (affineCell P.S)).integrable_comp_of_integrable (patch_affine P b hi).1
  have hd := (polar_change P.ha P.hS (F ∘ northInv b) hp).1
  have t := ((split_restrict P.a P.S).integrable_comp_of_integrable hd).prod_right_ae
  simpa only [Function.comp_apply,split_coords,IntegrableOn] using t

theorem round_slice (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (β : SmoothPotentialTriple) {A : ℝ} (ha : 0 < A) (b : Tip) (j : Fin 3) :
    let P := (M.tip b).scale
    let g := M.weightedRow β A j ∘ northInv b
    ∀ᵐ r ∂volume.restrict (radiiCell P.a P.S),
      Link.Mode.power (A^4-P.a^4) r * (2/r) *
        Link.integral (Link.Mode.density (linkPull P.a r (.cap b false) (β.val j))) ≤
      1/2 * polarSlice P.a g r := by
  intro P g
  filter_upwards [polar_integrable_ae P b (row_int h ha β j),
    ae_restrict_mem (radial_cell_meas P.a P.S)] with r hi hr
  let u := linkPull P.a r (.cap b false) (β.val j)
  have rp := P.ha.trans hr.1
  have pos : 0 < Link.Mode.power (A^4-P.a^4) r := by
    apply Real.rpow_pos_of_pos
    linarith only [pow_lt_pow_left₀ hr.1 P.ha.le (by decide : 4 ≠ 0),pow_pos ha 4]
  unfold polarSlice Link.integral
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_mono_of_nonneg _ (hi.const_mul _)
  · filter_upwards [ae_regular_angle] with z hz
    have hx : coords r z ∈ EguchiHanson.chart P.a := ⟨hr.1,hz⟩
    have hy := euler_inside P hx hr.2
    have e : northInv b (eulerPoint P.a (coords r z)) = chartParam b false ⟨_,hy⟩ :=
      @ChartIndex.chart_symm_param _ (.cap b false) ⟨boltParameter 0⟩ ⟨_,hy⟩
    have he : criticalWeight A (northInv b (eulerPoint P.a (coords r z))) =
        Link.Mode.power (A^4-P.a^4) r := by
      rw [e]
      exact (shifted_chart ha 0 0 P.a r b false ⟨_,hy⟩ (euler_radius P.ha hx)).1
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (M.round_pointwise h (β.property j) b r z ⟨hr,hz⟩)
      pos.le).trans_eq ?_
    simp only [polarDensity,Function.comp_apply,weightedRow,he]
    change _ = 1/2 * (r^3 * Real.sin z.1 / 2 * (_ * _))
    ring
  · filter_upwards [ae_restrict_mem Link.measurable_box] with z hz
    exact mul_nonneg (by positivity) (Link.Mode.density_pos u z.1 hz.1 z.2)

end Ricci5.Kummer.Forms.IndependentMarking
