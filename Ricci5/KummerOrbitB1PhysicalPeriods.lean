import Ricci5.KummerOrbitB1PhysicalSlice
import Ricci5.KummerOrbitB1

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
local instance instOrbitB1PhysicalPeriodsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! All period jets for the physical fundamental forms, and for the closed
model used before the period-map inversion. -/
namespace Length
variable {P : BackgroundScale} {R l a c C ε : ℝ} {d : ModeConstants c C}
  {s : Labels → ModeSlice P R} {ξ : Labels} {K L D : ℕ → ℝ}

def exact (l : ℝ) (t : ModeSlice P R) (side : Bool) : Labels :=
  fun b j => ∫ z : ℂ, density l t j b side z

def raw (l : ℝ) (t : ModeSlice P R) (side : Bool) : Labels :=
  fun b j => ∫ z : ℂ, l^2 * t.M.density b side j z

theorem exact_eq (l : ℝ) (t : ModeSlice P R) (side : Bool) :
    exact l t side = l^2 • t.exactPeriods side := by
  funext b j
  change (∫ z : ℂ, l^2 * t.M.fundamentalDensity t.A t.seq j b side z) = l^2 * _
  rw [integral_const_mul]
  rfl

theorem raw_eq (l : ℝ) (t : ModeSlice P R) (side : Bool) :
    raw l t side = l^2 • t.rawPeriods side := by
  funext b j
  rw [raw,integral_const_mul]
  rfl

omit flatShapeData in
theorem period_formula (ha : 0 < a) (e : l * R^8 = a) (ξ u : Labels) :
    l^2 • relativePeriod (R^8) (centralLabel a ξ) u = ξ + a^2 • u := by
  change l^2 • ((R^8)^2 • (centralLabel a ξ + u)) = _
  rw [smul_smul,←mul_pow,e]
  exact centralLabel_formula ha ξ u

theorem slices (hl : 0 < l) (ha : 0 < a) (e : l * R^8 = a)
    (h : B1Family d ε K L D (centralLabel a ξ) s) {u} (hu : u ∈ d.ball) :
    PhysicalSlice l (s u) (ξ + a^2 • u) :=
  period_formula ha e ξ u ▸ slice hl (h.geometry u hu)

def ExactChart (l : ℝ) (ha : 0 < a) (ξ : Labels) (s : Labels → ModeSlice P R)
    (U : Set Labels) : Prop :=
  ∀ side, let F := fun u => exact l (s u) side
    EqOn F (fun u => ξ + a^2 • u) U ∧
    LeftInvOn (physicalChart ha ξ).symm F U ∧
    RightInvOn (physicalChart ha ξ).symm F (F '' U) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (physicalChart ha ξ).symm ∧
    ∀ u ∈ U, ContDiffAt ℝ (⊤ : WithTop ℕ∞) F u ∧
      ∀ n, iteratedFDeriv ℝ n (fun v => F v - (ξ + a^2 • v)) u = 0

theorem exact_chart (ha : 0 < a) (e : l * R^8 = a)
    (h : B1Family d ε K L D (centralLabel a ξ) s) : ExactChart l ha ξ s d.ball := by
  intro side F
  have eq : EqOn F (fun u => ξ + a^2 • u) d.ball := by
    intro u hu
    change exact l (s u) side = ξ + a^2 • u
    rw [exact_eq,show (s u).exactPeriods side = _ from h.toGluingFamily.exact_map side hu,
      period_formula ha e]
  have g := physicalChart_formula ha ξ
  have m : EqOn F (physicalChart ha ξ) d.ball := fun u hu => (eq hu).trans (g.1 u).symm
  have left : LeftInvOn (physicalChart ha ξ).symm F d.ball := by
    intro u hu
    rw [show F u = _ from m hu,Homeomorph.symm_apply_apply]
  refine ⟨eq,left,?_,g.2.2,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact congrArg F (left hu)
  intro u hu
  refine ⟨g.2.1.contDiffAt.congr_of_eventuallyEq
    (m.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu)),?_⟩
  intro n
  have z : (fun v => F v - (ξ + a^2 • v)) =ᶠ[𝓝 u] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    exact sub_eq_zero.mpr (eq hv)
  rw [(z.iteratedFDeriv ℝ n).self_of_nhds]
  simp

theorem raw_error (hl : 0 < l) (e : l * R^8 = a)
    (h : B1Family d ε K L D (centralLabel a ξ) s) (side : Bool) {u} (hu : u ∈ d.ball) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => raw l (s v) side - exact l (s v) side) u‖ ≤
      (D n / l^4) * a^6 := by
  let f := fun v => (s v).rawPeriods side - (s v).exactPeriods side
  have shift : (fun v => raw l (s v) side - exact l (s v) side) = l^2 • f := by
    funext v
    rw [raw_eq,exact_eq,←smul_sub]
    rfl
  rw [shift,jet_scale,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (h.rawPeriodError side u hu n) (sq_nonneg l)).trans_eq
  rw [←e]
  field_simp

end Length

end Ricci5.Kummer.Forms.IndependentMarking
