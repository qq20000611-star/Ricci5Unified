import Ricci5.KummerOrbitB1ClosedTail
import Ricci5.KummerOrbitB1Common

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
local instance instOrbitB1InUnitsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! Uniform choice of the physical cutoff and all relative-parameter charts. -/

namespace Length
variable {l c C : ℝ}

/-- All constants are chosen before the physical scale, the sixteen directions
and the relative parameters. Each family works at all derivative orders. -/
def B1 (l c C : ℝ) : Prop :=
  ∃ d : ModeConstants c C, ∃ ε a₀ : ℝ, ∃ K L D : ℕ → ℝ, ∃ B : ℕ → ℕ → ℝ,
    0 < ε ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 < d.d ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ L n) ∧ (∀ n, 0 < D n) ∧
    WeightControl l ∧ B1Uniform d ε ∧ PhysicalBounds l d ε ∧ CommonBounds l d ε B ∧
    (∀ N : ℝ, 0 < N → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R},
        ∀ h : GluingFamily d ε p s, l*R^8 < ρ → PhysicalCover l h N) ∧
    ∀ a : ℝ, ∀ ha : a ∈ Ioo (0:ℝ) a₀, ∀ ξ : Labels,
      (∀ b, magnitude (ξ b) ∈ Icc (c*a^2) (C*a^2)) →
    ∃ (R : ℝ) (P : BackgroundScale) (s : Labels → ModeSlice P R), 0 < R ∧ l*R^8 = a ∧
      PhysicalFamily l d ε K L D ha.1 ξ s ∧
      (∃ h : GluingFamily d ε (centralLabel a ξ) s, EstimateCover l a B h) ∧
      (∀ u ∈ d.ball, ∀ n, ClosedTail l a s u n (K n)) ∧
      (∀ side, ∀ u ∈ d.ball, ∀ n,
        ‖iteratedFDeriv ℝ n (fun v => raw l (s v) side - exact l (s v) side) u‖ ≤
          D n * a^(181/32:ℝ)) ∧
      ∀ u ∈ d.ball, PhysicalSlice l (s u) (ξ + a^2 • u) ∧
        (∀ side, exact l (s u) side = ξ + a^2 • u) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range
          ((s u).M.modeFamily (s u).A (s u).seq (s u).Q))) = 48

theorem b1_in_units (hl : 0 < l) (hc : 0 < c) (hC : 0 < C) (hf : 0 < fixedS) :
    B1 l c C := by
  obtain ⟨d,ε,r,K,L,D,ep,rp,kp,lp,dp,h,f⟩ := uniform_family hc hC
  obtain ⟨B,hB⟩ := (bounds h hl).common_bounds hl
  have dpos (n) := div_pos (dp n) (pow_pos hl 4)
  refine ⟨d,ε,min (l*r^8) 1,fun n => K n * max 1 l⁻¹,fun n => L n / l^4,
    fun n => D n / l^4,B,ep,by positivity,min_le_right _ _,d.dp,fun n =>
    mul_nonneg (kp n) (le_max_of_le_left zero_le_one),
    fun n => div_nonneg (lp n) (pow_pos hl _).le,dpos,weight_control hl hf,h,bounds h hl,hB,
    covers hl h,?_⟩
  intro a ha ξ band
  obtain ⟨R,hr,eq⟩ := eighth_parameter rp (a:=a/l)
    ⟨div_pos ha.1 hl,(div_lt_iff₀' hl).mpr (lt_min_iff.mp ha.2).1⟩
  have e : l*R^8 = a := by rw [eq,mul_div_cancel₀ _ hl.ne']
  obtain ⟨P,s,g⟩ := f R hr (centralLabel a ξ) (centralLabel_band ha.1 ξ band)
  have t := family hl ha.1 e kp g
  refine ⟨R,P,s,hr.1,e,t,⟨g.toGluingFamily,hB.cover hl e _⟩,fun _ hu => t.closed_tail hl hu,fun side _ hu n =>
    t.raw_rate (lt_min_iff.mp ha.2).2.le (fun n => (dpos n).le) side hu n,?_⟩
  intro u hu
  exact ⟨t.geometry u hu,fun side => (t.exactChart side).1 hu,(t.geometry u hu).dimension⟩

end Length

end Ricci5.Kummer.Forms.IndependentMarking
