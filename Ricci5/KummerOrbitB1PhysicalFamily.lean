import Ricci5.KummerOrbitB1Weight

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
local instance instOrbitB1PhysicalFamilyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! The same family works for all orders, including actual Gram matrix derivatives
evaluated using arbitrary moving orthonormal bases. -/

namespace Length
variable {P : BackgroundScale} {R l a c C ε : ℝ} {d : ModeConstants c C}
  {s : Labels → ModeSlice P R} {ξ : Labels} {K L D : ℕ → ℝ}


/-- No regularity of the choice of orthonormal bases is required.
The contracted integrands are independent of this choice. -/
theorem gram_integrable (hl : 0 < l) (h : B1Family d ε K L D (centralLabel a ξ) s)
    {u} (hu : u ∈ d.ball) {E : TangentBases} (he : isFrame l (s u) E) (i k : ModeIndex) :
    let t := s u
    Integrable (fun y => ∑ r, ∑ q, t.M.modeFamily t.A t.seq t.Q i y (E y r) (E y q) *
      t.M.modeFamily t.A t.seq t.Q k y (E y r) (E y q)) (measure l) := by
  let t := s u
  have g := t.data.tensor_integrable (h.geometry u hu).modes.toModeIntegrals _
    ((frame_iff hl t _).mp he) i k
  apply ((g.const_mul (l^4)⁻¹).smul_measure (c:=ENNReal.ofReal (l^4))
    ENNReal.ofReal_ne_top).congr
  filter_upwards with y
  simp only [Finset.mul_sum,scaleBasis_apply,modeFamily,tensor_scale]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  field_simp
  rfl

theorem tail_integrable (hl : 0 < l) (h : B1Family d ε K L D (centralLabel a ξ) s)
    {u} (hu : u ∈ d.ball) {E : TangentBases} (he : isFrame l (s u) E)
    (b : Tip) (j : Fin 3) (v : List Labels) (r : ℝ) :
    IntegrableOn (fun y => scaleRadius l (R^8) y ^ 2 * labelSquare s b j v u y (E y))
      (tipTail b (r/l)) (measure l) := by
  have g := h.toGluingFamily.toControlledModes.weightedLabel_integrable hu b j v
    ((frame_iff hl _ _).mp he)
  apply Integrable.integrableOn
  apply ((((g.const_mul (l^2)⁻¹).smul_measure (c:=(2:ENNReal)⁻¹) (by simp)).smul_measure
    (c:=ENNReal.ofReal (l^4)) ENNReal.ofReal_ne_top)).congr
  filter_upwards with y
  rw [weightedLabelSquare,square_scale,scaleRadius]
  field_simp

theorem gram_derivatives (hl : 0 < l) (e : l * R^8 = a)
    (h : B1Family d ε K L D (centralLabel a ξ) s)
    (E : Labels → TangentBases) (he : ∀ v ∈ d.ball, isFrame l (s v) (E v))
    {u} (hu : u ∈ d.ball) (n : ℕ) (i k : ModeIndex) :
    ‖iteratedFDeriv ℝ n (fun v => gram l (s v) (E v) i k -
        (if i = k then 1 else 0)) u‖ ≤ (L n / l^4) * a^4 := by
  have m : (fun v => gram l (s v) (E v) i k - (if i = k then 1 else 0)) =ᶠ[𝓝 u]
      (fun v => prescribedGram (R^8) (centralLabel a ξ) v i k - (if i = k then 1 else 0)) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    rw [gram_eq hl,h.gram v hv _ ((frame_iff hl _ _).mp (he v hv))]
  rw [(m.iteratedFDeriv ℝ n).self_of_nhds]
  apply (h.gramJets u hu n i k).trans_eq
  rw [←e]
  field_simp

def Joint (l : ℝ) (d : ModeConstants c C) (s : Labels → ModeSlice P R) : Prop :=
  ∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
    z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width d.θ ∧ z.site.active z.M.collarAtlas ∧
    z.site.coord y = 0 ∧ ModeJoint s d.ball z.site ∧
    ∀ u ∈ d.ball, ∀ x ∈ ball (0:C2) (1/4),
      ContDiffAt ℝ ∞ (fun q : Labels × C2 => expand l (z.site.familyFrame s q.1 q.2)) (u,x) ∧
      ContDiffAt ℝ ∞ (fun q : Labels × C2 =>
        l^2 • metricEntries (z.site.familyFrame s q.1 q.2)) (u,x)

theorem joint (l : ℝ) {p} (h : B1Family d ε K L D p s) : Joint l d s := by
  intro y
  obtain ⟨z,za,ma,zy,zw,act,cen,tr,mo,reg⟩ := h.charts y
  refine ⟨z,za,ma,zy,zw,act,cen,mo,?_⟩
  intro u hu x hx
  have xm : x ∈ modeBall := (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2)) hx
  exact ⟨(tr u hu x xm).const_smul (l^2),(reg u hu x hx).const_smul (l^2)⟩

structure PhysicalFamily (l : ℝ) (d : ModeConstants c C) (ε : ℝ) (K L D : ℕ → ℝ)
    (ha : 0 < a) (ξ : Labels) (s : Labels → ModeSlice P R) : Prop where
  scale : l * R^8 = a
  normalized : ∃ K' L' D', B1Family d ε K' L' D' (centralLabel a ξ) s
  smooth : Joint l d s
  geometry : ∀ u ∈ d.ball, PhysicalSlice l (s u) (ξ + a^2 • u)
  exactChart : ExactChart l ha ξ s d.ball
  rawPeriodError : ∀ side, ∀ u ∈ d.ball, ∀ n,
    ‖iteratedFDeriv ℝ n (fun v => raw l (s v) side - exact l (s v) side) u‖ ≤ D n * a^6
  integrableTail : ∀ u ∈ d.ball, ∀ E, isFrame l (s u) E → ∀ b j v r,
    IntegrableOn (fun y => scaleRadius l (R^8) y ^ 2 * labelSquare s b j v u y (E y))
      (tipTail b (r/l)) (measure l)
  integrableGram : ∀ u ∈ d.ball, ∀ E, isFrame l (s u) E → ∀ i k : ModeIndex,
    let t := s u
    Integrable (fun y => ∑ r, ∑ q, t.M.modeFamily t.A t.seq t.Q i y (E y r) (E y q) *
      t.M.modeFamily t.A t.seq t.Q k y (E y r) (E y q)) (measure l)
  tail : ∀ u ∈ d.ball, ∀ n, Tail l a s u n (K n)
  gram : ∀ u ∈ d.ball, ∀ E, isFrame l (s u) E →
    Length.gram l (s u) E = prescribedGram (R^8) (centralLabel a ξ) u
  gramJets : ∀ E : Labels → TangentBases, (∀ v ∈ d.ball, isFrame l (s v) (E v)) →
    ∀ u ∈ d.ball, ∀ n i k,
      ‖iteratedFDeriv ℝ n (fun v => Length.gram l (s v) (E v) i k -
        (if i = k then 1 else 0)) u‖ ≤ L n * a^4

theorem family (hl : 0 < l) (ha : 0 < a) (e : l * R^8 = a)
    (hk : ∀ n, 0 ≤ K n) (h : B1Family d ε K L D (centralLabel a ξ) s) :
    PhysicalFamily l d ε (fun n => K n * max 1 l⁻¹) (fun n => L n / l^4)
      (fun n => D n / l^4) ha ξ s := by
  refine ⟨e,⟨K,L,D,h⟩,joint l h,fun _ hu => slices hl ha e h hu,exact_chart ha e h,
    fun side _ hu => raw_error hl e h side hu,
    fun _ hu _ he => tail_integrable hl h hu he,fun _ hu _ he => gram_integrable hl h hu he,?_,?_,
    fun E he _ hu => gram_derivatives hl e h E he hu⟩
  · intro u hu n
    exact e ▸ tail hl (hk n) (h.tail u hu n)
  · intro u hu E he
    rw [gram_eq hl,h.gram u hu _ ((frame_iff hl _ _).mp he)]

theorem PhysicalFamily.raw_rate {ha : 0 < a} (h : PhysicalFamily l d ε K L D ha ξ s)
    (le : a ≤ 1) (hd : ∀ n, 0 ≤ D n) (side : Bool) {u} (hu : u ∈ d.ball) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => raw l (s v) side - exact l (s v) side) u‖ ≤
      D n * a^(181/32:ℝ) := by
  apply (h.rawPeriodError side u hu n).trans
  apply mul_le_mul_of_nonneg_left _ (hd n)
  rw [←Real.rpow_natCast a 6]
  exact Real.rpow_le_rpow_of_exponent_ge ha le (by norm_num)

end Length

end Ricci5.Kummer.Forms.IndependentMarking
