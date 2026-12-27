import Ricci5.KummerOrbitVariationCoercive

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


variable {M : IndependentMarking} {u v : OrbitSeq} {A : Mat}

theorem AllFrames.axis_frame (h : AllFrames v) (A : Mat) {y : Resolved}
    (F : SurfaceFrame y) (act : y ∈ F.index.active M.atlas.S) (i j : Fin 3) :
    framePair F (orbitLimit v F i) (M.axisField A F.index F.parameter.val j) =
      (A *ᵥ M.projectedRows v y i) j := by
  rw [projected_axis]
  let G := M.atlas.frame y
  have l := framePair_limit F (tendsto_pi_nhds.mp (h F).limit i)
    (tendsto_const_nhds (x:=M.axisField A F.index F.parameter.val j))
  have r := framePair_limit G (tendsto_pi_nhds.mp (h G).limit i)
    (tendsto_const_nhds (x:=M.axisField A G.index G.parameter.val j))
  apply tendsto_nhds_unique l
  apply r.congr
  intro n
  exact M.testMoment_frame ((v n).property i) (M.marked_regular (e:=axis (A j)) rfl) F act

theorem AllFrames.mixed_frame (h : AllFrames v) (g : AllFrames u) {y : Resolved}
    (F : SurfaceFrame y) (act : y ∈ F.index.active M.atlas.S) (i j : Fin 3) :
    framePair F (orbitLimit v F i) (orbitLimit u F j) = M.mixedVariation u v y i j := by
  let G := M.atlas.frame y
  have l := framePair_limit F (tendsto_pi_nhds.mp (h F).limit i) (tendsto_pi_nhds.mp (g F).limit j)
  have r := framePair_limit G (tendsto_pi_nhds.mp (h G).limit i) (tendsto_pi_nhds.mp (g G).limit j)
  apply tendsto_nhds_unique l
  apply r.congr
  intro n
  exact M.testMoment_frame ((v n).property i) (M.exact_regular ((u n).property j)) F act

def ModeSite.linearRow (b : ModeSite) (M : IndependentMarking) (A : Mat)
    (u v : OrbitSeq) (x : C2) (i : Fin 3) :=
  balanceVariation i (M.approximateTriple A b.i b.o b.r b.t x)
    (b.correction u x) 0 (b.correction v x)

theorem ModeSite.linearRow_eq (b : ModeSite) (act : b.active M)
    (g : AllFrames u) (h : AllFrames v) {x : C2} (hx : x ∈ modeBall) (i j : Fin 3) :
    b.linearRow M A u v x i j / (2 * Complex.normSq b.i.areaCoefficient) =
      M.variationRows A u v (b.point x) i j := by
  let p : b.i.domain := ⟨_,b.inside x hx⟩
  let F := b.i.atParam p
  have ac : b.i.param p ∈ b.i.active M.atlas.S := by
    rw [←b.i.chart_symm_param p];exact (act hx).2
  have z := h.axis_frame (M:=M) A F ac i j
  have l := h.mixed_frame (M:=M) g F ac i j
  have r := h.mixed_frame (M:=M) g F ac j i
  rw [show b.point x = b.i.param p from b.i.chart_symm_param p]
  have cu := (patchLimit_frame g b.i b.o b.r b.t x p.property).2
  have cv := (patchLimit_frame h b.i b.o b.r b.t x p.property).2
  simp only [linearRow,balanceVariation,map_zero,_root_.zero_apply,add_zero,
    zero_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (formPfCross (patchLimit b.i b.o b.r b.t v x i) (liftTwo b.r b.t (M.axisField A F.index F.parameter.val j)) +
    (2:ℝ)⁻¹ * (formPfCross (patchLimit b.i b.o b.r b.t v x i) (patchLimit b.i b.o b.r b.t u x j) +
      formPfCross (patchLimit b.i b.o b.r b.t u x i) (patchLimit b.i b.o b.r b.t v x j))) / _ = _
  rw [cv,cv,cu,cu,cross_liftTwo b.hr b.ht,cross_liftTwo b.hr b.ht,cross_liftTwo b.hr b.ht,
    cross_commute (orbitLimit u F i)]
  unfold variationRows
  rw [←z,←l,←r]
  unfold framePair
  change _ = _ / (2 * Complex.normSq b.i.areaCoefficient) +
    (_ / (2 * Complex.normSq b.i.areaCoefficient) + _ / (2 * Complex.normSq b.i.areaCoefficient))/2
  ring


theorem ModeSite.variation_bound (b : ModeSite) (act : b.active M)
    (g : AllFrames u) (h : AllFrames v) {x : C2} (hx : x ∈ modeBall)
    {L : ℝ} (bd : ∀ i, ‖b.linearRow M A u v x i‖^2 ≤ L) :
    M.variationSquare A u v (b.point x) ≤ 36 * L := by
  have lo : 1/2 ≤ 2 * Complex.normSq b.i.areaCoefficient := by
    cases b.i with
    | window w => norm_num [ChartIndex.areaCoefficient]
    | cap t s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  have e (i j) : M.variationRows A u v (b.point x) i j *
      M.variationRows A u v (b.point x) i j ≤ 4*L := by
    rw [←b.linearRow_eq act g h hx i j,←sq,div_pow]
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b.linearRow M A u v x i) j) 2
    rw [Real.norm_eq_abs,sq_abs] at a
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith only [lo]))).mpr
    apply (a.trans (bd i)).trans
    have pos := (sq_nonneg _).trans (bd i)
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lo 2) pos]
  unfold variationSquare rowSquare dotProduct
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => e i j).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

theorem PointwiseSolution.chart_coercive {a K q D H : ℝ} {p : Labels} {s : Tip → Bool}
    (sol : M.PointwiseSolution A a K q D H u)
    (r : M.Realizes p s) (d : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8) (h : RowBounded M v)
    {b : Resolved → ModeSite} (reg : ∀ y, y ∈ (b y).region ∧ (b y).active M)
    {g : Resolved → ℝ} (gi : Integrable g flatMeasure)
    (bd : ∀ y i, ‖(b y).linearRow M A u v ((b y).coord y) i‖^2 ≤ g y) :
    (∫ y, M.variationDensity v y ∂flatMeasure) ≤
      (2304/7:ℝ) * ∫ y, g y ∂flatMeasure := by
  have z := sol.variation_coercive r d hn ha small h (gi.const_mul 36) (fun y => by
    have e := (b y).variation_bound (reg y).2 (fun F => sol.convergence F)
      h.frames (reg y).1.2 (bd y)
    rwa [(b y).point_coord (reg y).1] at e)
  rw [integral_const_mul] at z
  linarith only [z]

end Ricci5.Kummer.Forms.IndependentMarking
