import Ricci5.EguchiHansonTangent
import Ricci5.EguchiHansonRay

/-! Elimination of the borderline r⁻² term without a Newton expansion.
For each pair of indices choose a third axis. Closedness recovers the
axial derivative there from the two tangential derivatives. The sphere
oscillation estimate extends the result to the whole end. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf
local notation "D" => LocalMetric.partialDeriv

abbrev Components := Fin 4 → Fin 4 → Source → ℝ

def ClosedEnd (F : Components) : Prop :=
  ∀ x, 1<mass x → ∀ i j k,
    D (F j k) i x+D (F k i) j x+D (F i j) k x=0

variable {F : Components} {C : ℝ}

theorem unit_axis (i : Fin 4) : mass (Pi.single i 1)=1 := by
  rw [←normal_self,normal_axis,Pi.single_eq_same]

theorem ray_mass (i : Fin 4) (r : ℝ) : mass (axis 0 i r)=r^2 := by
  rw [axis,zero_add,mass_scale,unit_axis,mul_one]

theorem tangent_axis {f : Source → ℝ} (h : EndData f C) {i j : Fin 4} (ij : i≠j)
    {t : ℝ} (ht : 1<t) : |D f j (axis 0 i t)|≤2*C/t^4 := by
  have hx : 1<mass (axis 0 i t) := by rw [ray_mass]; nlinarith
  have nz : normal (Pi.single j 1) (axis 0 i t)=0 := by
    simp [axis,normal_axis,Pi.single_eq_of_ne ij]
  have v := h.tangent (unit_axis j) hx nz
  rw [ray_mass,Real.rpow_neg (sq_nonneg _),Real.rpow_two,←pow_mul,show 2*2=4 by rfl,←div_eq_mul_inv] at v
  exact v

theorem axis_component (data : ∀ i j, EndData (F i j) C) (dF : ClosedEnd F)
    {i j k : Fin 4} (ij : i≠j) (ik : i≠k) {r : ℝ} (hr : 1<r) :
    |F j k (axis 0 i r)|≤(4*C)/3/r^3 := by
  apply ray_bound (v:=fun t => D (F j k) i (axis 0 i t)) _ _ _ hr
  · intro t ht
    apply axis_deriv
    apply ((data j k).smooth _ _).differentiableAt (by norm_num)
    rw [ray_mass]
    nlinarith
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨R,hR⟩ := (data j k).infinity (ε/2) (by positivity)
    filter_upwards [(tendsto_pow_atTop (by decide : 2≠0) (α:=ℝ)).eventually (eventually_ge_atTop R)] with t ht
    rw [Real.dist_eq,sub_zero]
    exact (hR _ (by rw [ray_mass]; exact ht)).trans_lt (by linarith)
  · intro t ht
    have dc := dF (axis 0 i t) (by rw [ray_mass]; nlinarith) i j k
    have a := abs_le.mp (tangent_axis (data k i) ij ht)
    have b := abs_le.mp (tangent_axis (data i j) ik ht)
    rw [show (4*C)/t^4=2*C/t^4+2*C/t^4 by ring]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem closed_end_decay (data : ∀ i j, EndData (F i j) C) (dF : ClosedEnd F)
    (j k : Fin 4) {x : Source} {r : ℝ} (hr : 1<r) (hx : mass x=r^2) :
    |F j k x|≤(16*C/3)/r^3 := by
  obtain ⟨i,ij,ik⟩ := (show ∀ j k : Fin 4, ∃ i : Fin 4, i≠j ∧ i≠k by decide) j k
  have ho := (data j k).oscillation (x:=x) (y:=axis 0 i r) (by nlinarith)
    ((ray_mass i r).trans hx.symm)
  rw [hx,Real.sqrt_sq (by linarith),Real.rpow_neg (sq_nonneg _),Real.rpow_two] at ho
  apply (le_of_eq (congrArg abs (sub_add_cancel (F j k x) (F j k (axis 0 i r))).symm)).trans
  apply (abs_add_le _ _).trans
  apply (add_le_add ho (axis_component data dF ij ik hr)).trans
  have hr' : 0<r := by linarith
  exact le_of_eq (by field_simp; ring)

end Ricci5.Kummer.FlatCone.Exterior
