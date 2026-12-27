import Ricci5.KummerOrbitExceptionalPairControl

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

theorem stokes_ae_increments {r f : ℕ → Resolved → ℝ} {v e : Resolved → ℝ}
    {B : ℝ} (nonneg : ∀ n y, 0 ≤ r n y) (hi : ∀ n, Integrable (r n) flatMeasure)
    (bound : ∀ n, (∫ y, r n y ∂flatMeasure) ≤ (1/64)^n * B)
    (en : ∀ y, 0 ≤ e y) (ei : Integrable e flatMeasure)
    (hc : ∀ n, Integrable (f n) flatMeasure) (hz : ∀ n, (∫ y, f n y ∂flatMeasure) = 0)
    (diff : ∀ᵐ y ∂flatMeasure, ∀ n, (f (n+1) y - f n y)^2 ≤ r n y * e y)
    (hl : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => f n y) atTop (𝓝 (v y))) :
    Integrable v flatMeasure ∧ (∫ y, v y ∂flatMeasure) = 0 := by
  obtain ⟨b,ib,bnd⟩ := energy_majorant nonneg hi bound
  let D := fun y => |f 0 y| + 2*(b y + e y)
  have idom : Integrable D flatMeasure := (hc 0).abs.add ((ib.add ei).const_mul 2)
  have dom (n : ℕ) : ∀ᵐ y ∂flatMeasure, ‖f n y‖ ≤ D y := by
    filter_upwards [bnd,diff] with y hy dy
    have bp : 0 ≤ b y := (mul_nonneg (by norm_num) (nonneg 0 y)).trans (hy 0)
    have ep := en y
    have step (k : ℕ) : |f (k+1) y - f k y| * 2^k ≤ b y + e y := by
      apply le_of_sq_le_sq _ (add_nonneg bp ep)
      rw [mul_pow,sq_abs,←pow_mul,mul_comm k, pow_mul,show (2:ℝ)^2 = 4 by norm_num]
      have m := mul_le_mul_of_nonneg_right (dy k) (by positivity : (0:ℝ) ≤ 4^k)
      have z := mul_le_mul_of_nonneg_right (hy k) ep
      nlinarith only [m,z,sq_nonneg (b y - e y),sq_nonneg (b y + e y)]
    have aux (k : ℕ) : |f k y| + 2*(b y+e y)/2^k ≤ D y := by
      induction k with
      | zero => simp [D]
      | succ k ih =>
        have s := (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr (step k)
        have l := abs_add_le (f (k+1) y - f k y) (f k y)
        rw [sub_add_cancel] at l
        rw [pow_succ,show 2*(b y+e y)/(2^k*2) = (b y+e y)/2^k by ring]
        rw [mul_div_assoc] at ih
        linarith
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (by positivity)).trans (aux n)
  have hm (n) : AEStronglyMeasurable (f n) flatMeasure := (hc n).aestronglyMeasurable
  refine ⟨idom.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,?_⟩
  · filter_upwards [hl,ae_all_iff.mpr dom] with y hy hd
    exact le_of_tendsto hy.norm (Eventually.of_forall hd)
  · have t := tendsto_integral_of_dominated_convergence D hm idom dom hl
    simp_rw [hz] at t
    exact tendsto_nhds_unique t tendsto_const_nhds

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {g : GaugeMetric}
  {X Y : Resolved → Two} {b : Tip}

def vanishingPair (M : IndependentMarking) (X Y : Resolved → Two) : Prop :=
  Integrable (M.modePairing X Y) flatMeasure ∧ (∫ y, M.modePairing X Y y ∂flatMeasure) = 0

theorem WeakRepresentative.vanish (rep : M.WeakRepresentative A u g b X)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (loc : M.LocalModeField Y)
    (cl : ∀ v, SmoothCovector v → M.weakOrthogonal Y (exactTest v)) :
    M.vanishingPair Y X := by
  obtain ⟨C,cp,bd⟩ := loc.control sol h det
  obtain ⟨w,B,_,step,cv⟩ := rep.approximation
  have hw (n) : SmoothCovector (w n) := (step n).1
  let d (n) := w (n+1) - w n
  have hd (n) : SmoothCovector (d n) := smoothCovector_sub (hw (n+1)) (hw n)
  apply stokes_ae_increments (r:=fun n => M.exactEnergy (d n))
    (f:=fun n => M.modePairing Y (M.atFrame (exactTest (w n)))) (e:=fun _ => C)
    (fun n => M.exactEnergy_nonneg h (d n)) (fun n => (M.exactEnergy_integral h (hd n)).1)
    (fun n => (step n).2.2.2 1) (fun _ => cp) (integrable_const _)
    (fun n => (cl _ (hw n)).1) (fun n => (cl _ (hw n)).2)
  · filter_upwards [bd] with y hy
    intro n
    have e : M.modePairing Y (M.atFrame (exactTest (w (n+1)))) y -
        M.modePairing Y (M.atFrame (exactTest (w n))) y =
        M.modePairing Y (M.atFrame (exactTest (d n))) y := by
      unfold modePairing
      rw [sub_eq_iff_eq_add,framePair_swap _ (Y y),framePair_swap _ (Y y),
        framePair_swap _ (Y y),←framePair_add]
      unfold atFrame d
      rw [exactTest_sub_frame (hw _) (hw _),sub_add_cancel]
    rw [e,mul_comm]
    exact hy _ (hd n)
  · filter_upwards [cv] with y hy
    exact framePair_limit (M.atlas.frame y) tendsto_const_nhds hy

end Ricci5.Kummer.Forms.IndependentMarking
