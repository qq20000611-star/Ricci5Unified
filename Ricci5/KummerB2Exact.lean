import Ricci5.KummerB2Axis

/-! # Exact splitting identities, both intrinsic and expanded in the marked parameters -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Axis
open OrthogonalSlice (lieMetric)
variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : Param 2 → Param m} {u : Param 2} {q : X}

structure Exact (M : MetricFamily 4 m) (V : GaugeFamily 4 m)
    (P : Param 2 → Param m) (u : Param 2) (q : X) : Prop where
  regular : FamilyRegular M V P u q
  phase : ∀ a, corrected M V P u a q = pathTensor (modes M V) P u a q
  strain : S (axialMetric M V P (u 1)) (insertSlice (u 0) q) = corrected M V P u 0 q
  speedSq : sizeSq (axialMetric M V P (u 1)) (insertSlice (u 0) q) =
    trace ((M (P u) q)⁻¹ *
      (corrected M V P u 0 q * ((M (P u) q)⁻¹ * corrected M V P u 0 q)))
  normal : NN M V P u q = -sizeSq (axialMetric M V P (u 1)) (insertSlice (u 0) q)/2
  mixed : ∀ j, NH M V P u q j = ∑ i, M (P u) q i j * velocity V P u q i
  horizontal : HH M V P u q = corrected M V P u 1 q - materialS M V P u q +
    corrected M V P u 0 q * ((M (P u) q)⁻¹ * corrected M V P u 0 q)
  scalar_curvature : scalar (axialMetric M V P (u 1)) (insertSlice (u 0) q) =
    -sizeSq (axialMetric M V P (u 1)) (insertSlice (u 0) q)/4
  first : velocity V P u q = mixedFirst V P u q
  expanded : ∀ i j, HH M V P u q i j = linear M V P u q i j +
    axialQuadratic V (modes M V) P u q (M (P u) q)⁻¹ i j

theorem identities (r : FamilyRegular M V P u q) (tr : TraceFreeNear M V (P u) q)
    (b : GaugeEquation M V (P u) q) (rf : Local.RF (M (P u)) q) :
    Exact M V P u q := by
  obtain ⟨nn,nh,hh,sc⟩ := gauged_family_defect r tr b rf
  have m := r.marked
  refine ⟨r,corrected_eq r,m.strain.trans (corrected_eq r 0).symm,?_,nn,?_,?_,sc,
    velocity_eq r,hh⟩
  · have e : tangents (product M V P u q) = M (P u) q := m.point.metric
    unfold product at e
    rw [sizeSq,e,m.square,corrected_eq r]
  · intro j
    rw [velocity_eq r]
    exact nh j
  · ext i j
    rw [Matrix.add_apply,Matrix.sub_apply,materialS_eq r,corrected_eq r,corrected_eq r]
    exact (hh i j).trans (path_tensor_defect (fun i => (r.phase i).of_le (by norm_num))
      r.param_modes m.point.spatial r.spatial_modes _ _ _).symm

theorem linear_kernel [FlatShape] (r : FamilyRegular M V P u q)
    (k : ∀ l, TTKernel (M (P u)) (modes M V l (P u)) q) :
    TTKernel (M (P u)) (linear M V P u) q := by
  have e : linear M V P u = ∑ l, heat P u l • modes M V l (P u) := by
    funext x
    ext i j
    simp [linear,Finset.sum_apply,Matrix.sum_apply,mul_comm]
  rw [e]
  exact TTKernel.sum r.fibre k _ _

theorem path_kernel [FlatShape] (r : FamilyRegular M V P u q)
    (k : ∀ l, TTKernel (M (P u)) (modes M V l (P u)) q) (a) :
    TTKernel (M (P u)) (pathTensor (modes M V) P u a) q := by
  have e : pathTensor (modes M V) P u a =
      ∑ l, ShiftedSlice.speed P u a l • modes M V l (P u) := by
    funext x
    ext i j
    simp [pathTensor,Finset.sum_apply,Matrix.sum_apply,mul_comm]
  rw [e]
  exact TTKernel.sum r.fibre k _ _

end Axis
end Ricci5.Kummer.AxialGauge
