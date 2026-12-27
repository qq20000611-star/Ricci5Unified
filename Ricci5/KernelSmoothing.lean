import Ricci5.HeatEnergy
import Ricci5.Scalar

/-! From the two time directions to a pointwise ordinary heat-kernel bound.
The two factors in the composition are integrated against the same middle slice. -/

noncomputable section
open MeasureTheory Set
namespace Ricci5

structure HeatKernelCalculus {X : Type*} [MeasurableSpace X] (T : ℝ) (μ : ℝ → Measure X)
    (R : ℝ → X → ℝ) (kernel : ℝ → ℝ → X → X → ℝ) (form : HeatForm X) : Prop where
  forward_section : ∀ s H, 0 ≤ s → 0 < H → s+H < T → ∀ y, EnergySection H μ R form
    (fun u => s+u) (fun u z => kernel s (s+u) z y)
  forward_mass : ∀ s H, 0 ≤ s → 0 < H → s+H < T → ∀ y, ForwardMassEvolution H μ R
    (fun u => s+u) (fun u z => kernel s (s+u) z y)
  adjoint_section : ∀ t H, t < T → 0 < H → 0 ≤ t-H → ∀ x, EnergySection H μ R form
    (fun u => t-u) (fun u z => kernel (t-u) t x z)
  compose : ∀ s m t, 0 ≤ s → s < m → m < t → t < T → ∀ x y, kernel s t x y =
    ∫ z, kernel m t x z * kernel s m z y ∂(μ m)

variable {X : Type*} [MeasurableSpace X] {T κ S : ℝ} {μ : ℝ → Measure X}
  {R ric : ℝ → X → ℝ} {K : ℝ → ℝ → X → X → ℝ} {form : HeatForm X}

theorem HeatKernelCalculus.row_nonneg (G : HeatKernelCalculus T μ R K form)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < T) (x : X) :
    ∀ᵐ y ∂(μ s), 0 ≤ K s t x y := by
  have h := sub_pos.mpr hst
  have heq : t-(t-s) = s := by ring
  have q := (G.adjoint_section t (t-s) ht h (by rwa [heq]) x).slice (t-s) ⟨h, le_rfl⟩
  simpa only [heq] using q.nonneg

/-- Since the row and the column have the same squared norm bound, the
arithmetic mean of the two squared norms suffices in the midpoint estimate. -/
theorem integral_product_of_square_bounds {ν : Measure X} {r f g : X → ℝ} {b : ℝ}
    (F : HeatTest ν r f) (G : HeatTest ν r g) (hf : squareMass ν f ≤ b) (hg : squareMass ν g ≤ b) :
    (∫ z, f z*g z ∂ν) ≤ b := by
  have hi := (F.square_integrable.add G.square_integrable).div_const 2
  have hle (z : X) : f z*g z ≤ (f z^2+g z^2)/2 := by nlinarith [sq_nonneg (f z-g z)]
  have hfg : Integrable (fun z => f z*g z) ν := by
    apply hi.mono' (F.integrable.aestronglyMeasurable.mul G.integrable.aestronglyMeasurable)
    filter_upwards [F.nonneg, G.nonneg] with z hz hz'
    change ‖f z*g z‖ ≤ (f z^2+g z^2)/2
    rw [Real.norm_of_nonneg (mul_nonneg hz hz')]
    exact hle z
  have h := integral_mono hfg hi hle
  change (∫ z, f z*g z ∂ν) ≤ ∫ z, (f z^2+g z^2)/2 ∂ν at h
  rw [integral_div, integral_add F.square_integrable G.square_integrable] at h
  unfold squareMass at hf hg
  linarith

def heatUpperConstant (T κ S : ℝ) : ℝ :=
  Real.exp ((κ+1/2)*T) * (nashDamping S (Real.exp (κ*T))/5) ^ (-(5/2) : ℝ)

theorem heatUpperConstant_pos (T κ S : ℝ) : 0 < heatUpperConstant T κ S := by
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
    (div_pos (nashDamping_pos S (Real.exp_pos _)) (by norm_num)) _)

theorem HeatKernelCalculus.pointwise_upper (G : HeatKernelCalculus T μ R K form)
    (entropy : UniformEntropy T S μ R form) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Ico 0 T, ∀ x, -κ ≤ R t x)
    (mass_one : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x, ∫ y, K s t x y ∂(μ s) = 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < T) (x y : X) :
    K s t x y ≤ heatUpperConstant T κ S*(t-s) ^ (-(5/2) : ℝ) := by
  let h := (t-s)/2
  let m := s+h
  have hh : 0 < h := by dsimp [h]; linarith
  have hm : m < t := by dsimp [m,h]; linarith
  have hmid : t-h = m := by dsimp [m,h]; ring
  have hsm : s < m := lt_add_of_pos_right s hh
  have hm0 := hs.trans hsm.le
  have hT := hs.trans (hst.trans ht).le
  let A := Real.exp (κ*T)
  have hA : 0 < A := Real.exp_pos _
  let c := nashDamping S A
  have hc : 0 < c := nashDamping_pos S hA
  let bound := Real.exp ((κ+1/2)*h) * ((2/5 : ℝ)*c*h) ^ (-(5/2) : ℝ)
  have fwd := G.forward_section s h hs hh (hm.trans ht) y
  have rev := G.adjoint_section t h ht hh (by rwa [hmid]) x
  have ftimes : ∀ u ∈ Ioc 0 h, s+u ∈ Ico 0 T := fun u hu =>
    ⟨add_nonneg hs hu.1.le, lt_of_le_of_lt (add_le_add_right hu.2 s) (hm.trans ht)⟩
  have rtimes : ∀ u ∈ Ioc 0 h, t-u ∈ Ico 0 T := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2]
  have col : squareMass (μ m) (fun z => K s m z y) ≤ bound := by
    apply fwd.squared_norm_bound hh hκ hA ftimes entropy hR
    intro u hu
    have huT := (ftimes u hu).2
    have small := G.forward_section s u hs hu.1 huT y
    have ev := G.forward_mass s u hs hu.1 huT y
    have hmass := ev.bound hu.1 small.slice (fun v hv => hR _ (ftimes v ⟨hv.1, hv.2.le.trans hu.2⟩))
    exact hmass.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hκ))
  have row : squareMass (μ m) (K m t x) ≤ bound := by
    rw [← hmid]
    apply rev.squared_norm_bound hh hκ hA rtimes entropy hR
    intro u hu
    rw [mass_one (rtimes u hu).1 (by linarith [hu.1]) ht x]
    exact Real.one_le_exp (mul_nonneg hκ hT)
  have rowTest : HeatTest (μ m) (R m) (K m t x) := by
    simpa only [hmid] using rev.slice h ⟨hh, le_rfl⟩
  have hmidBound := integral_product_of_square_bounds rowTest (fwd.slice h ⟨hh, le_rfl⟩) row col
  rw [G.compose s m t hs hsm hm ht x y]
  refine hmidBound.trans ?_
  have hfactor : (2/5 : ℝ)*c*h = (c/5)*(t-s) := by dsimp [h]; ring
  unfold bound
  rw [hfactor, Real.mul_rpow (by positivity : 0 ≤ c/5) (sub_nonneg.mpr hst.le)]
  change _ ≤ (Real.exp ((κ+1/2)*T) * (c/5) ^ (-(5/2):ℝ)) * (t-s) ^ (-(5/2):ℝ)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg
    (Real.rpow_nonneg (div_nonneg hc.le (by norm_num : 0 ≤ (5:ℝ))) _)
    (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [h]; linarith) (by linarith))

theorem HeatKernelCalculus.forwardHeatData (G : HeatKernelCalculus T μ R K form)
    (rep : HeatRepresentation T μ R ric K) (entropy : UniformEntropy T S μ R form)
    (hκ : 0 ≤ κ) (initial : ∀ x, |R 0 x| ≤ κ) :
    ForwardHeatData T (heatUpperConstant T κ S) μ R ric K := by
  have hR := scalar_lower_of_heat_representation rep G.row_nonneg initial
  refine { toHeatRepresentation := rep, kernel_bounds := ?_ }
  intro s t hs hst ht x
  exact (G.row_nonneg hs hst ht x).mono fun y hy =>
    ⟨hy, G.pointwise_upper entropy hκ hR rep.mass_one hs hst ht x y⟩

end Ricci5
