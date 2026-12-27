import Ricci5.EguchiHansonReflection
import Ricci5.EguchiHansonEndDecay

/-! On each sphere the angular oscillation improves by an extra power.
Only two-point bounds on the inner trace and the flat Laplacian occur. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf

structure EndData (f : Source → ℝ) (C : ℝ) : Prop where
  pos : 0<C
  smooth : ∀ x, 1≤mass x → ContDiffAt ℝ 2 f x
  infinity : SmallAtInfinity f
  trace : ∀ x y, mass x=1 → mass y=1 → |f x-f y|≤C*‖x-y‖
  source : ∀ x y, 1<mass x → mass y=mass x →
    |lap f x-lap f y|≤C*‖x-y‖*mass x^((-5/2:ℝ)-1)

variable {f : Source → ℝ} {C : ℝ}

theorem normal_norm {n : Source} (hn : mass n=1) : ‖n‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact (component_le_mass n i).trans_eq hn

theorem mirror_distance {n : Source} (hn : mass n=1) {x : Source} (lx : 0≤normal n x) :
    ‖x-mirror n x‖≤2*normal n x := by
  rw [mirror_apply,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (normal_norm hn)

theorem EndData.odd (h : EndData f C) {n : Source} (hn : mass n=1) (x : Source)
    (hx : 1≤mass x) (lx : 0≤normal n x) :
    |f x-f (mirror n x)|≤2*(2*C)*(normal n x*mass x^(-2:ℝ)) := by
  let g : Source → ℝ := fun y => f y-f (mirror n y)
  have hc := h.pos
  have sr (y : Source) (hy : 1≤mass y) : ContDiffAt ℝ 2 f (mirror n y) :=
    h.smooth _ (by rwa [mirror_mass hn])
  have sm (y : Source) (hy : 1≤mass y) : ContDiffAt ℝ 2 (f ∘ mirror n) y :=
    (sr _ hy).comp y (mirror n).contDiff.contDiffAt
  apply odd_decay (normal n) (f:=g) (by positivity : 0<2*C)
    (fun y hy => (h.smooth y hy).sub (sm y hy)) _ _ _ _ x hx lx
  · intro ε he
    obtain ⟨R,hR⟩ := h.infinity (ε/2) (by positivity)
    refine ⟨R,fun y hy => (abs_sub _ _).trans ?_⟩
    linarith [hR y hy,hR (mirror n y) (by rwa [mirror_mass hn])]
  · intro y hy ly
    apply (h.trace y (mirror n y) hy ((mirror_mass hn y).trans hy)).trans
    linarith [mul_le_mul_of_nonneg_left (mirror_distance hn ly) hc.le]
  · intro y _ ly
    simp [g,mirror_fixed ly]
  · intro y hy ly
    have lg : lap g y=lap f y-lap f (mirror n y) := by
      have eg : g=fun z => f z+(-1)*(f ∘ mirror n) z := by funext z; simp [g,sub_eq_add_neg]
      rw [eg,lap_add (h.smooth _ hy.le) (contDiffAt_const.mul (sm _ hy.le)),lap_scale,
        lap_mirror hn (sr _ hy.le)]
      ring
    rw [lg]
    apply (h.source y _ hy (mirror_mass hn y)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (mass_nonneg y) _)
    linarith [mul_le_mul_of_nonneg_left (mirror_distance hn ly.le) hc.le]

theorem mass_scale (r : ℝ) (x : Source) : mass (r • x)=r^2*mass x := by
  simp only [mass,Pi.smul_apply,smul_eq_mul]
  ring

theorem reflecting_plane {x y : Source} (eq : mass y=mass x) (ne : x≠y) :
    ∃ n : Source, mass n=1 ∧ 0≤normal n x ∧ mirror n x=y := by
  let r := Real.sqrt (mass (x-y))
  have hr : 0<r := Real.sqrt_pos.mpr (mass_pos (sub_ne_zero.mpr ne))
  let n := r⁻¹ • (x-y)
  have hn : mass n=1 := by
    rw [show n=r⁻¹ • (x-y) from rfl,mass_scale,inv_pow,show r^2=mass (x-y) from Real.sq_sqrt (mass_nonneg _)]
    exact inv_mul_cancel₀ (mass_pos (sub_ne_zero.mpr ne)).ne'
  have yn : x-r • n=y := by rw [show r • n=x-y from smul_inv_smul₀ hr.ne' _,sub_sub_cancel]
  have en : 2*normal n x=r := by
    have hm := mass_step n x r
    rw [yn,eq,hn] at hm
    apply mul_left_cancel₀ hr.ne'
    linarith
  exact ⟨n,hn,by linarith,by rw [mirror_apply,en,yn]⟩

theorem EndData.oscillation (h : EndData f C) {x y : Source} (hx : 1≤mass x)
    (eq : mass y=mass x) : |f x-f y|≤4*C*(Real.sqrt (mass x)*mass x^(-2:ℝ)) := by
  have hc := h.pos
  have hm := mass_nonneg x
  by_cases e : x=y
  · rw [e,sub_self,abs_zero]
    rw [←e]
    positivity
  obtain ⟨n,hn,hx',hy⟩ := reflecting_plane eq e
  have hn' : normal n x≤Real.sqrt (mass x) := by
    have sq := mass_step n x (normal n x)
    rw [hn] at sq
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq,mass_nonneg (x-normal n x • n)]
  have ho := h.odd hn x hx hx'
  rw [hy] at ho
  apply ho.trans
  rw [show 2*(2*C)=4*C by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn' (by positivity)) (by positivity)

end Ricci5.Kummer.FlatCone.Exterior
