import Ricci5.KummerOrbitComparisonError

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
local instance instFieldScalingTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
local instance instFieldScalingTwo : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup

variable {M : IndependentMarking} {p : Labels} {σ : Tip → Bool}
  {y : Resolved} {s : ModeSite}

theorem formEnergy_dominates (r : M.Realizes p σ) (B : Two) :
    let F := M.atlas.frame y
    ‖M.pairRows F.index F.parameter.val B‖^2 ≤ M.formEnergy F B ∧
      -framePair F B B ≤ M.formEnergy F B := by
  intro F
  let v := M.pairRows F.index F.parameter.val B
  have lower : v ⬝ᵥ v ≤ M.frameCoeff F B ⬝ᵥ v := by
    obtain ⟨b,e⟩ := M.density_model r y
    let d := (M.tip b).scale.relativeDensity y
    have hp := realizes_pos r b
    have dp : 0 < d := (M.tip b).scale.relativeDensity_positive y
    have dl : d ≤ 1 := RealGeometry.relativeDensity_le_one _ _
    have inv : (M.wedgeDensity y)⁻¹ = raw d⁻¹ (p b) := by
      apply Matrix.inv_eq_right_inv
      rw [e,raw_mul _ _ hp,mul_inv_cancel₀ dp.ne',raw_one]
    change _ ≤ ((M.wedgeDensity y)⁻¹ *ᵥ v) ⬝ᵥ v
    rw [inv,raw_quadratic]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ((one_le_inv₀ dp).mpr dl)) (sq_nonneg _))
  have hf := M.atlas.frame_active y
  have bd : |framePair F B B| ≤ M.formEnergy F B := by
    apply le_of_sq_le_sq _ (formEnergy_nonneg r hf B)
    rw [sq_abs,sq (M.formEnergy F B)]
    exact formEnergy_cauchy r hf B B
  refine ⟨?_,neg_le.mp (abs_le.mp bd).1⟩
  have a : v ⬝ᵥ v ≤ M.formEnergy F B := by
    have e : M.formEnergy F B = 2 * (M.frameCoeff F B ⬝ᵥ v) - framePair F B B := rfl
    linarith only [e,lower,(abs_le.mp bd).2]
  apply pi_sq_le
  intro k
  rw [Real.norm_eq_abs,sq_abs,sq]
  exact (Finset.single_le_sum (f:=fun j => v j * v j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)).trans a

theorem framePull_pair (M : IndependentMarking) (F : SurfaceFrame y) (U V : Two) :
    framePair F (M.framePull F U) (M.framePull F V) = framePair (M.atlas.frame y) U V := by
  let G := M.atlas.frame y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [cross_transform (T:=T) (M.framePull_apply F U) (M.framePull_apply F V),area_jacobian F G]
  unfold T
  ring

theorem ModeSite.scaled_pairing (s : ModeSite) (M : IndependentMarking)
    (X Y : Resolved → Two) {x : C2} (hx : x ∈ modeBall) :
    formPfCross (s.read M X x) (s.read M Y x) / (2 * Complex.normSq s.i.areaCoefficient) =
      M.modePairing X Y (s.point x) := by
  let q : s.i.domain := ⟨_,s.inside x hx⟩
  unfold read
  rw [zoomField_frame _ q.property,zoomField_frame _ q.property,cross_liftTwo s.hr s.ht,
    point,s.i.chart_symm_param q]
  exact M.framePull_pair (s.i.atParam q) _ _

theorem ModeSite.scaled_pairRows (act : s.active M) (X : Resolved → Two)
    {x : C2} (hx : x ∈ modeBall) :
    let F := M.atlas.frame (s.point x)
    M.scaledRows s.i s.o s.r s.t x (s.read M X x) = M.pairRows F.index F.parameter.val (X (s.point x)) := by
  intro F
  funext j
  have eq := s.scaled_pairing M X (M.atFrame (M.markedTest (component j))) hx
  have a : s.read M (M.atFrame (M.markedTest (component j))) x =
      liftTwo s.r s.t (M.markedTest (component j) s.i (zoom s.o s.r s.t x)) :=
    zoomField_test (act hx) (M.marked_regular rfl)
  rw [a,←cross_liftTwo (inv_pos.mpr s.hr) (inv_pos.mpr s.ht),liftTwo_inverse s.hr s.ht] at eq
  exact eq


theorem ModeSite.scaled_cost (r : M.Realizes p σ) (act : s.active M) (X : Resolved → Two)
    {x : C2} (hx : x ∈ modeBall) :
    let E := M.formEnergy (M.atlas.frame (s.point x)) (X (s.point x))
    ‖M.scaledRows s.i s.o s.r s.t x (s.read M X x)‖^2 ≤ E ∧ -formPf (s.read M X x) ≤ E := by
  intro E
  obtain ⟨a,b⟩ := formEnergy_dominates (y:=s.point x) r (X (s.point x))
  rw [scaled_pairRows act X hx]
  refine ⟨a,?_⟩
  have l := s.scaled_pairing M X X hx
  rw [cross_diagonal,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at l
  have h := s.area_bounds
  have hp : 0 < Complex.normSq s.i.areaCoefficient := lt_of_lt_of_le (by norm_num) h.1
  change -M.modePairing X X (s.point x) ≤ E at b
  rw [←l,←neg_div,div_le_iff₀ hp] at b
  exact b.trans (mul_le_of_le_one_right (formEnergy_nonneg r (M.atlas.frame_active _) _) h.2)

attribute [local instance] ScaleChart.inst

theorem ScaleChart.field_control {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ b : ScaleChart d D, ∀ X : Resolved → Two, ∀ x ∈ modeBall,
      ‖b.site.read b.M X x‖^2 ≤ G * b.M.formEnergy (b.M.atlas.frame (b.site.point x)) (X (b.site.point x)) := by
  obtain ⟨L,cp,kn,mem⟩ := compact_rows hd D
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp cp
  obtain ⟨ε,C,ep,cpos,bd⟩ := uniform_local_symbol (fun z : L => z.val.1) (fun _ => 0)
    continuous_subtype_val.fst continuous_const (fun z => kn _ z.property)
  refine ⟨(C+1)/ε,by positivity,?_⟩
  intro b X x hx
  have h := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
  let U := b.site.read b.M X x
  have z := bd ⟨_,mem b x h⟩ U 0
  simp only [localCost,rowJet,map_zero,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero] at z
  obtain ⟨a,v⟩ := ModeSite.scaled_cost b.h b.active X hx
  let E := b.M.formEnergy (b.M.atlas.frame (b.site.point x)) (X (b.site.point x))
  change ε * ‖U‖^2 + formPf U ≤ C * ‖b.M.scaledRows b.i b.o b.r b.t x U‖^2 at z
  change ‖b.M.scaledRows b.i b.o b.r b.t x U‖^2 ≤ E at a
  change -formPf U ≤ E at v
  change ‖U‖^2 ≤ (C+1)/ε * E
  rw [div_mul_eq_mul_div,le_div_iff₀ ep]
  linarith only [z,v,mul_le_mul_of_nonneg_left a cpos.le]

end Ricci5.Kummer.Forms.IndependentMarking
