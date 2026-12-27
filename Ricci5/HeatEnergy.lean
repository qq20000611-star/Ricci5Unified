import Ricci5.EntropyNash
import Ricci5.EnergyODE

/-! Energy identities for rows and columns of the ordinary forward heat kernel.
The same Dirichlet form appears in the entropy comparison and in the energy
derivative. A fixed upper bound for the scalar potential is never used. -/

noncomputable section
open MeasureTheory Filter Set Topology
namespace Ricci5

/-- In the geometric application the tests are smooth nonzero heat sections
and the form is the integral of their squared spatial gradient. -/
structure HeatForm (X : Type*) where
  test : ℝ → (X → ℝ) → Prop
  dirichlet : ℝ → (X → ℝ) → ℝ

def scalarPotential {X : Type*} [MeasurableSpace X] (μ : Measure X) (R f : X → ℝ) : ℝ :=
  ∫ x, R x * f x^2 ∂μ

def UniformEntropy {X : Type*} [MeasurableSpace X] (T S : ℝ) (μ : ℝ → Measure X)
    (R : ℝ → X → ℝ) (form : HeatForm X) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ f, form.test t f → 0 < squareMass (μ t) f → ∀ τ ∈ Ioc (0:ℝ) 1,
    normalizedEntropy (μ t) f ≤
      τ*(4*form.dirichlet t f + scalarPotential (μ t) (R t) f)/squareMass (μ t) f -
        (5/2)*Real.log τ + S

structure HeatTest {X : Type*} [MeasurableSpace X] (μ : Measure X) (R f : X → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  integrable : Integrable f μ
  positive_mass : 0 < ∫ x, f x ∂μ
  square_integrable : Integrable (fun x => f x^2) μ
  entropy_integrable : Integrable (fun x => f x^2*Real.log (f x)) μ
  potential_integrable : Integrable (fun x => R x*f x^2) μ

theorem HeatTest.square_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} {R f : X → ℝ}
    (test : HeatTest μ R f) : 0 < squareMass μ f := by
  by_contra! h
  have hz := le_antisymm h (integral_nonneg (fun x => sq_nonneg (f x)))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) test.square_integrable).mp hz
  have hf : f =ᵐ[μ] 0 := hzero.mono fun x hx => by
    change f x ^ 2 = 0 at hx
    exact sq_eq_zero_iff.mp hx
  exact test.positive_mass.ne' (integral_eq_zero_of_ae hf)

theorem HeatTest.potential_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R f : X → ℝ} {κ : ℝ} (test : HeatTest μ R f) (hR : ∀ x, -κ ≤ R x) :
    -κ * squareMass μ f ≤ scalarPotential μ R f := by
  unfold squareMass scalarPotential
  rw [← integral_const_mul]
  exact integral_mono (test.square_integrable.const_mul _) test.potential_integrable
    (fun x => mul_le_mul_of_nonneg_right (hR x) (sq_nonneg _))

/-- Positive elapsed time u is distinct from ordinary time clock(u).
For conjugate heat clock(u) decreases. Its energy derivative has the same sign. -/
structure EnergySection {X : Type*} [MeasurableSpace X] (H : ℝ) (μ : ℝ → Measure X)
    (R : ℝ → X → ℝ) (form : HeatForm X) (clock : ℝ → ℝ) (f : ℝ → X → ℝ) : Prop where
  slice : ∀ u ∈ Ioc 0 H, HeatTest (μ (clock u)) (R (clock u)) (f u)
  admissible : ∀ u ∈ Ioc 0 H, form.test (clock u) (f u)
  dirichlet_nonneg : ∀ u ∈ Ioc 0 H, 0 ≤ form.dirichlet (clock u) (f u)
  continuous_energy : ContinuousOn (fun u => squareMass (μ (clock u)) (f u)) (Ioc 0 H)
  energy_derivative : ∀ u ∈ Ioo 0 H, HasDerivAt (fun v => squareMass (μ (clock v)) (f v))
    (-2*form.dirichlet (clock u) (f u) - scalarPotential (μ (clock u)) (R (clock u)) (f u)) u

def nashDamping (S A : ℝ) : ℝ := (2*nashConstant S*A ^ (4/5 : ℝ))⁻¹

theorem nashDamping_pos (S : ℝ) {A : ℝ} (hA : 0 < A) : 0 < nashDamping S A := by
  unfold nashDamping nashConstant
  positivity

theorem EnergySection.squared_norm_bound {X : Type*} [MeasurableSpace X]
    {T H S κ A : ℝ} {μ : ℝ → Measure X} {R : ℝ → X → ℝ} {form : HeatForm X}
    {clock : ℝ → ℝ} {f : ℝ → X → ℝ} (sectionData : EnergySection H μ R form clock f)
    (hH : 0 < H) (hκ : 0 ≤ κ) (hA : 0 < A) (times : ∀ u ∈ Ioc 0 H, clock u ∈ Ico 0 T)
    (entropy : UniformEntropy T S μ R form) (hR : ∀ t ∈ Ico 0 T, ∀ x, -κ ≤ R t x)
    (mass : ∀ u ∈ Ioc 0 H, (∫ x, f u x ∂(μ (clock u))) ≤ A) :
    squareMass (μ (clock H)) (f H) ≤ Real.exp ((κ+1/2)*H) *
      ((2/5 : ℝ)*nashDamping S A*H) ^ (-(5/2) : ℝ) := by
  apply nash_energy_decay hH (by linarith) (nashDamping_pos S hA)
    (fun u hu => (sectionData.slice u hu).square_pos) sectionData.continuous_energy
    sectionData.energy_derivative
  intro u hu
  have hu' : u ∈ Ioc 0 H := ⟨hu.1, hu.2.le⟩
  let E := squareMass (μ (clock u)) (f u)
  let P := scalarPotential (μ (clock u)) (R (clock u)) (f u)
  let D := form.dirichlet (clock u) (f u)
  let Q := 4*D+P+(κ+1)*E
  let M := ∫ x, f u x ∂(μ (clock u))
  have test := sectionData.slice u hu'
  have hE : 0 < E := test.square_pos
  have hP : -κ*E ≤ P := test.potential_lower (hR _ (times u hu'))
  have hD : 0 ≤ D := sectionData.dirichlet_nonneg u hu'
  have hQ : E ≤ Q := by dsimp [Q]; linarith
  have hform : 4*D+P ≤ Q := le_add_of_nonneg_right (mul_nonneg (by linarith) hE.le)
  have hlow := normalizedEntropy_lower test.nonneg test.integrable test.square_integrable
    test.entropy_integrable test.positive_mass hE
  have hn : E ^ (7/5 : ℝ) ≤ nashConstant S*Q*M ^ (4/5 : ℝ) := by
    apply nash_of_entropy hE test.positive_mass hQ hlow
    intro τ hτ
    apply (entropy _ (times u hu') _ (sectionData.admissible u hu') hE τ hτ).trans
    have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hform hτ.1.le) hE.le
    linarith only [z]
  have hN : 0 < nashConstant S := Real.exp_pos _
  have hA' := Real.rpow_pos_of_pos hA (4/5 : ℝ)
  have hm := Real.rpow_le_rpow test.positive_mass.le (mass u hu') (by norm_num : 0 ≤ (4/5 : ℝ))
  have hn' := hn.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hN.le (hE.le.trans hQ)))
  have hdamp : nashDamping S A * E ^ (7/5 : ℝ) ≤ Q/2 := by
    rw [nashDamping, inv_mul_eq_div, div_le_iff₀ (mul_pos (mul_pos (by norm_num) hN) hA')]
    linarith only [hn']
  change -2*D-P ≤ (κ+1/2)*E - nashDamping S A * E ^ (7/5 : ℝ)
  dsimp [Q] at hdamp
  linarith only [hdamp, hP]

/-- Forward kernel mass starts from one as a right limit. Reversed mass is
already exactly one by preservation of constants by the ordinary propagator. -/
structure ForwardMassEvolution {X : Type*} [MeasurableSpace X] (H : ℝ) (μ : ℝ → Measure X)
    (R : ℝ → X → ℝ) (clock : ℝ → ℝ) (f : ℝ → X → ℝ) : Prop where
  continuous_mass : ContinuousOn (fun u => ∫ x, f u x ∂(μ (clock u))) (Ioc 0 H)
  initial_mass : Tendsto (fun u => ∫ x, f u x ∂(μ (clock u))) (𝓝[>] 0) (𝓝 1)
  weighted_integrable : ∀ u ∈ Ioo 0 H, Integrable (fun x => R (clock u) x*f u x) (μ (clock u))
  mass_derivative : ∀ u ∈ Ioo 0 H, HasDerivAt (fun v => ∫ x, f v x ∂(μ (clock v)))
    (-(∫ x, R (clock u) x * f u x ∂(μ (clock u)))) u

theorem ForwardMassEvolution.bound {X : Type*} [MeasurableSpace X]
    {H κ : ℝ} {μ : ℝ → Measure X} {R f : ℝ → X → ℝ} {clock : ℝ → ℝ}
    (mass : ForwardMassEvolution H μ R clock f) (hH : 0 < H)
    (tests : ∀ u ∈ Ioc 0 H, HeatTest (μ (clock u)) (R (clock u)) (f u))
    (hR : ∀ u ∈ Ioo 0 H, ∀ x, -κ ≤ R (clock u) x) :
    (∫ x, f H x ∂(μ (clock H))) ≤ Real.exp (κ*H) := by
  apply mass_bound_of_derivative hH mass.continuous_mass mass.initial_mass mass.mass_derivative
  intro u hu
  have q := tests u ⟨hu.1, hu.2.le⟩
  have hb := integral_mono_ae (q.integrable.const_mul (-κ)) (mass.weighted_integrable u hu)
    (q.nonneg.mono fun x hx => mul_le_mul_of_nonneg_right (hR u hu x) hx)
  rw [integral_const_mul] at hb
  linarith

end Ricci5
