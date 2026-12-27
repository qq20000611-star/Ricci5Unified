import Ricci5.KummerOrbitB1Uniform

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
local instance instB1Triple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C a ε : ℝ}

section Lattice
variable [flatShapeData : FlatShape]

/-- Physical scale and center, with a relative parameter measured in units of a². -/
def centralLabel (a : ℝ) (ξ : Labels) : Labels := (a^2)⁻¹ • ξ

omit flatShapeData in
theorem centralLabel_band (ha : 0 < a) (ξ : Labels)
    (band : ∀ b, magnitude (ξ b) ∈ Icc (c*a^2) (C*a^2)) :
    ∀ b, magnitude (centralLabel a ξ b) ∈ Icc c C := by
  intro b
  have ap := pow_pos ha 2
  rw [centralLabel,Pi.smul_apply,magnitude_scale _ (inv_pos.mpr ap),inv_mul_eq_div]
  exact ⟨(le_div_iff₀ ap).mpr (band b).1,(div_le_iff₀ ap).mpr (band b).2⟩

omit flatShapeData in
theorem centralLabel_formula (ha : 0 < a) (ξ u : Labels) :
    relativePeriod a (centralLabel a ξ) u = ξ + a^2 • u := by
  change a^2 • ((a^2)⁻¹ • ξ + u) = _
  rw [smul_add,smul_inv_smul₀ (pow_pos ha 2).ne']

def physicalChart (ha : 0 < a) (ξ : Labels) : Labels ≃ₜ Labels where
  toFun := relativePeriod a (centralLabel a ξ)
  invFun := relativeOutput a (centralLabel a ξ)
  left_inv := relativeOutput_period ha _
  right_inv := period_relativeOutput ha _
  continuous_toFun := (relativePeriod_smooth _ _).continuous
  continuous_invFun := (relativeOutput_smooth _ _).continuous

theorem physicalChart_formula (ha : 0 < a) (ξ : Labels) :
    (∀ u, physicalChart ha ξ u = ξ + a^2 • u) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (physicalChart ha ξ) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (physicalChart ha ξ).symm :=
  ⟨centralLabel_formula ha ξ,relativePeriod_smooth _ _,relativeOutput_smooth _ _⟩

omit flatShapeData in
theorem eighth_parameter {r : ℝ} (hr : 0 < r) (ha : a ∈ Ioo (0:ℝ) (r^8)) :
    ∃ R ∈ Ioo (0:ℝ) r, R^8 = a := by
  let R := a ^ ((↑(8:ℕ) : ℝ)⁻¹)
  have rp : 0 < R := Real.rpow_pos_of_pos ha.1 _
  have e : R^8 = a := Real.rpow_inv_natCast_pow ha.1.le (by decide)
  refine ⟨R,⟨rp,?_⟩,e⟩
  by_contra! h
  exact ha.2.not_ge (e ▸ pow_le_pow_left₀ hr.le h 8)

/-- B1 for the marked resolution of the unit-covolume flat four-torus. The chart
has exact periods. The closed model has a period displacement of order a⁶.
The estimate for the a²-normalized core modes has weight a². -/
theorem b1_unimodular_torus (hc : 0 < c) (hC : 0 < C) :
    ∃ d : ModeConstants c C, ∃ ε a₀ : ℝ, ∃ K L D : ℕ → ℝ, 0 < ε ∧ 0 < a₀ ∧ 0 < d.d ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ L n) ∧ (∀ n, 0 < D n) ∧ B1Uniform d ε ∧
    ∀ a ∈ Ioo (0:ℝ) a₀, ∀ ξ : Labels, (∀ b, magnitude (ξ b) ∈ Icc (c*a^2) (C*a^2)) →
    ∃ (R : ℝ) (P : BackgroundScale) (s : Labels → ModeSlice P R),
      0 < R ∧ R^8 = a ∧ B1Family d ε K L D (centralLabel a ξ) s ∧
      ∀ u ∈ d.ball, B1Slice (s u) (ξ + a^2 • u) ∧
        (∀ side, (s u).exactPeriods side = ξ + a^2 • u) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range
          ((s u).M.modeFamily (s u).A (s u).seq (s u).Q))) = 48 := by
  obtain ⟨d,ε,r,K,L,D,ep,rp,kp,lp,dp,h,f⟩ := uniform_family hc hC
  refine ⟨d,ε,r^8,K,L,D,ep,pow_pos rp _,d.dp,kp,lp,dp,h,?_⟩
  intro a ha ξ band
  obtain ⟨R,hr,eq⟩ := eighth_parameter rp ha
  obtain ⟨P,s,g⟩ := f R hr (centralLabel a ξ) (centralLabel_band ha.1 ξ band)
  refine ⟨R,P,s,hr.1,eq,g,?_⟩
  intro u hu
  have e : relativePeriod (R^8) (centralLabel a ξ) u = ξ + a^2 • u := by
    rw [eq,centralLabel_formula ha.1]
  have t := g.geometry u hu
  exact ⟨e ▸ t,fun side => (g.toGluingFamily.exact_map side hu).trans e,t.modes.dim⟩

end Lattice

/-- Specialization to the standard unit square lattice. -/
theorem b1_standard_torus (hc : 0 < c) (hC : 0 < C) :
    letI := squareShape
    ∃ d : ModeConstants c C, ∃ ε a₀ : ℝ, ∃ K L D : ℕ → ℝ, 0 < ε ∧ 0 < a₀ ∧ 0 < d.d ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ L n) ∧ (∀ n, 0 < D n) ∧ B1Uniform d ε ∧
    ∀ a ∈ Ioo (0:ℝ) a₀, ∀ ξ : Labels, (∀ b, magnitude (ξ b) ∈ Icc (c*a^2) (C*a^2)) →
    ∃ (R : ℝ) (P : BackgroundScale) (s : Labels → ModeSlice P R),
      0 < R ∧ R^8 = a ∧ B1Family d ε K L D (centralLabel a ξ) s ∧
      ∀ u ∈ d.ball, B1Slice (s u) (ξ + a^2 • u) ∧
        (∀ side, (s u).exactPeriods side = ξ + a^2 • u) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range
          ((s u).M.modeFamily (s u).A (s u).seq (s u).Q))) = 48 := by
  let := squareShape
  exact b1_unimodular_torus hc hC

end Ricci5.Kummer.Forms.IndependentMarking
