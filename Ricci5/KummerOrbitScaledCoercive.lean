import Ricci5.KummerOrbitDifferentiated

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

theorem scaled_frame_id (M : IndependentMarking) {i : ChartIndex} [Nonempty i.domain]
    {o x : C2} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : x ∈ M.zoomDomain i o r t)
    {a : RealCovector} (ha : SmoothCovector a) :
    let D := scaledExact i o r t a x
    let y := i.chart.symm (zoom o r t x)
    M.scaledRows i o r t x D = M.pairedDerivative a y ∧
    formPf D = Complex.normSq i.areaCoefficient * M.exactSquare a y := by
  intro D y
  let q := zoom o r t x
  have h : q ∈ M.activeChart i := hx
  let u : i.domain := ⟨q,i.chart_target ▸ h.1⟩
  have eq : y = i.param u := i.chart_symm_param u
  have act : i.param u ∈ i.active M.atlas.S := eq ▸ (show y ∈ i.active M.atlas.S from h.2)
  rw [eq]
  constructor
  · simp only [D,scaledRows,scaledExact,ContinuousLinearMap.comp_apply,liftTwo_inverse hr ht]
    funext k
    exact (M.wedgeMoment_frame ha (e:=component k) rfl (i.atParam u) act).symm
  · have nz : Complex.normSq i.areaCoefficient ≠ 0 :=
      fun z => area_nonzero i (by rw [z,mul_zero])
    rw [M.exactSquare_frame ha (i.atParam u) act]
    change formPf (liftTwo r t _) = Complex.normSq i.areaCoefficient *
      (formPf (exactTest a i q) / Complex.normSq i.areaCoefficient)
    rw [pf_liftTwo hr ht,mul_div_cancel₀ _ nz]

theorem pi_sq_le {E : Type} [NormedAddCommGroup E] {f : Fin 3 → E} {s : ℝ}
    (h : ∀ i, ‖f i‖^2 ≤ s) : ‖f‖^2 ≤ s := by
  have a : ‖f‖ ≤ Real.sqrt s :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => Real.le_sqrt_of_sq_le (h j)
  exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans_eq
    (Real.sq_sqrt ((sq_nonneg _).trans (h 0)))

theorem scaled_row_cost (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {i : ChartIndex} [Nonempty i.domain]
    {o x : C2} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : x ∈ M.zoomDomain i o r t)
    {a : RealCovector} (ha : SmoothCovector a) :
    let D := scaledExact i o r t a x
    let y := i.chart.symm (zoom o r t x)
    ‖M.scaledRows i o r t x D‖^2 ≤ M.positiveEnergy a y ∧
    -formPf D ≤ M.negativeEnergy a y := by
  intro D y
  obtain ⟨e,f⟩ := M.scaled_frame_id hr ht hx ha
  rw [e,f,←M.energy_split h ha]
  constructor
  · apply le_trans _ (M.energy_window h a y (det y) le_rfl).1
    apply pi_sq_le
    intro k
    rw [Real.norm_eq_abs,sq_abs,sq]
    exact Finset.single_le_sum (f:=fun j => M.pairedDerivative a y j * M.pairedDerivative a y j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
  · have le : Complex.normSq i.areaCoefficient ≤ 1 := by
      cases i with
      | window _ => norm_num [ChartIndex.areaCoefficient]
      | cap _ b => cases b <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
    obtain ⟨hp,hn⟩ := M.energy_signs h a y
    nlinarith only [mul_le_of_le_one_left hn le,mul_nonneg (Complex.normSq_nonneg i.areaCoefficient) hp]

theorem scaled_control {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) :
    ∃ G : ℝ, 0 < G ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
      M.Realizes p s → M.densityClose →
      ∀ (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ}, 0 < r → 0 < t →
      ∀ x ∈ M.zoomDomain i o r t, rowJet (M.scaledRows i o r t) x ∈ L →
      ∀ a : SmoothPotentialTriple, ‖chartTriple i o r t a x‖^2 ≤
        G * M.tripleEnergy a.val (i.chart.symm (zoom o r t x)) := by
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hl
  obtain ⟨ε,C,ep,cp,bd⟩ := uniform_local_symbol (fun z : L => z.val.1) (fun _ => 0)
    continuous_subtype_val.fst continuous_const (fun z => kn _ z.property)
  refine ⟨(C+1)/ε,by positivity,?_⟩
  intro M p s h det i inst o r t hr ht x hx hlx a
  let y := i.chart.symm (zoom o r t x)
  apply pi_sq_le
  intro j
  let D := scaledExact i o r t (a.val j) x
  have z := bd ⟨rowJet (M.scaledRows i o r t) x,hlx⟩ D 0
  simp only [localCost,rowJet,map_zero,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero] at z
  have le : M.exactEnergy (a.val j) y ≤ M.tripleEnergy a.val y :=
    Finset.single_le_sum (f:=fun k => M.exactEnergy (a.val k) y)
      (fun _ _ => M.exactEnergy_nonneg h _ _) (Finset.mem_univ j)
  obtain ⟨pos,neg⟩ := M.scaled_row_cost h det hr ht hx (a.property j)
  obtain ⟨hp,hn⟩ := M.energy_signs h (a.val j) y
  change ‖D‖^2 ≤ (C+1)/ε * M.tripleEnergy a.val y
  rw [div_mul_eq_mul_div,le_div_iff₀ ep]
  unfold exactEnergy at le
  change ε * ‖D‖^2 + formPf D ≤ C * ‖M.scaledRows i o r t x D‖^2 at z
  change ‖M.scaledRows i o r t x D‖^2 ≤ M.positiveEnergy (a.val j) y at pos
  change -formPf D ≤ M.negativeEnergy (a.val j) y at neg
  nlinarith only [z,neg,hp,hn,le,mul_le_mul_of_nonneg_left pos cp.le,
    mul_le_mul_of_nonneg_left le cp.le,mul_nonneg cp.le hn]

end Ricci5.Kummer.Forms.IndependentMarking
