import Ricci5.KummerB1InputCoordinates

/-! Uniform passage from the prescribed periods of the closed model to the actual period integrals. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Length

variable [FlatShape] {l a c C ε : ℝ} {d : ModeConstants c C}
  {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {ξ : Labels}

def inputBall (d : ModeConstants c C) : Set Labels := ball (0:Labels) (d.d/2)

/-- The input triple has precisely the requested framed data. Its integral
and the period of the corrected triple use the same fixed exceptional sphere. -/
def InputPeriods (l a : ℝ) (ξ : Labels) (r : ℝ) (D : ℕ → ℝ)
    (t : Labels → ModeSlice P R) : Prop :=
  (∃ σ : Tip → Bool, ∀ v ∈ ball (0:Labels) r,
    (t v).M.Realizes ((l^2)⁻¹ • (ξ + a^2 • v)) σ ∧
    ∀ side, raw l (t v) side = ξ + a^2 • v) ∧
  ∀ side, InputChart a ξ r D (fun v => exact l (t v) side)

theorem gluing_parameters (d : ModeConstants c C) (ε : ℝ)
    (hl : 0 < l) (hC : 0 < C) :
    ∃ η : ℝ, ∃ M D : ℕ → ℝ, 0 < η ∧ (∀ n, 0 < D n) ∧
      ∀ {a : ℝ}, a ∈ Ioo (0:ℝ) η → a ≤ 1 →
      ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {ξ : Labels},
      l*R^8 = a → GluingFamily d ε (centralLabel a ξ) s →
      let φ := forwardShift (R^8) (centralLabel a ξ)
      Substitution φ (inputBall d) d.ball M ∧
      LeftInvOn (preimageShift (R^8) (centralLabel a ξ)) φ (inputBall d) ∧
      InputPeriods l a ξ (d.d/2) D (s ∘ φ) := by
  obtain ⟨δ,K,dp,kp,coord⟩ := uniform_coordinates (C:=C) d.dp
  obtain ⟨M,m⟩ := grid_shift_bounds (d.d/2) K
  refine ⟨l*δ,M,fun n => K n / l^4,mul_pos hl dp,fun _ => div_pos (kp _) (pow_pos hl _),?_⟩
  intro a ha ha' P R s ξ e g φ
  let p := centralLabel a ξ
  have small : R^8 ∈ Ioo (0:ℝ) δ :=
    ⟨g.scale.1,(mul_lt_mul_iff_right₀ hl).mp (e.trans_lt ha.2)⟩
  obtain ⟨h,co⟩ := coord (R^8) small p (g.central_bound hC)
  have inc : MapsTo φ (inputBall d) d.ball := fun _ hv => (h _ hv).1
  have left : LeftInvOn (preimageShift (R^8) p) φ (inputBall d) := fun _ hv => (h _ hv).2.1
  have sm (v) (hv : v ∈ inputBall d) : ContDiffAt ℝ ∞ φ v := by
    have eq : φ = relativeOutput (R^8) p ∘ correctedPeriods (R^8) p := by
      funext z
      rw [Function.comp_apply,←corrected_identity,relativeOutput_period g.scale.1]
    rw [eq]
    exact ((relativeOutput_smooth _ _).contDiffAt.comp v
      ((co _ (Set.eqOn_refl _ _)).analytic v hv)).of_le le_top
  refine ⟨⟨isOpen_ball,inc,sm,?_⟩,left,?_,?_⟩
  · intro v hv
    apply m φ v hv (sm v hv)
    intro n
    exact ((h v hv).2.2.2 n).trans (mul_le_of_le_one_right (kp n).le
      (pow_le_one₀ g.scale.1.le g.scale.2))
  · obtain ⟨σ,r⟩ := g.raw_map
    refine ⟨σ,?_⟩
    intro v hv
    have q := r (φ v) (inc hv)
    have b : preimageShift (R^8) (centralLabel a ξ) (φ v) = v := left hv
    rw [b] at q
    have unit : (l^2)⁻¹ • (ξ + a^2 • v) = relativePeriod (R^8) (centralLabel a ξ) v := by
      rw [←period_formula ha.1 e,inv_smul_smul₀ (pow_pos hl _).ne']
    rw [unit]
    refine ⟨q.1,?_⟩
    intro side
    rw [Function.comp_apply,raw_eq,(q.2 side),period_formula ha.1 e]
  · intro side
    let F := fun v => (s (φ v)).exactPeriods side
    have z : EqOn F (correctedPeriods (R^8) p) (inputBall d) := by
      intro v hv
      exact (g.exact_map side (inc hv)).trans (corrected_identity _ _ v)
    have E : (fun v => exact l ((s ∘ φ) v) side) = fun v => l^2 • F v :=
      funext fun _ => exact_eq _ _ _
    rw [E]
    exact chart_scale hl ha.1 ha' e kp (co F z)

end Length
end Ricci5.Kummer.Forms.IndependentMarking
