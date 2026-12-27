import Ricci5.EguchiHansonShell
import Ricci5.EguchiHansonClosedL2

/-! A sufficient pointwise criterion for the two end barriers. No
asymptotic coefficient, two-point bound or L² hypothesis is needed. -/
noncomputable section
open MeasureTheory
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf Ricci5.EguchiHanson.PeriodForm

structure EndJets (f : Source → ℝ) (C : ℝ) : Prop where
  pos : 0<C
  smooth : ∀ x, 1≤mass x → ContDiffAt ℝ 2 f x
  infinity : SmallAtInfinity f
  unit : ∀ x, mass x=1 → |f x|≤C
  first : ∀ x, (1/2:ℝ)^2≤mass x → DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖≤C
  residual : ∀ x r, 1<r → mass x=r^2 → |lap f x|≤C/r^6
  gradient : ∀ x r, 1/2≤r → mass x=r^2 →
    DifferentiableAt ℝ (lap f) x ∧ ‖fderiv ℝ (lap f) x‖≤C/r^7

variable {f : Source → ℝ} {C : ℝ}

theorem EndJets.square (h : EndJets f C) (x : Source) (hx : 1≤mass x) :
    |f x|≤2*C*mass x^(-1:ℝ) := by
  apply inverse_square h.pos h.smooth h.infinity h.unit _ x hx
  intro y hy
  let r := Real.sqrt (mass y)
  have hr : 1<r := by simpa using Real.sqrt_lt_sqrt zero_le_one hy
  have eq : mass y=r^2 := (Real.sq_sqrt (mass_nonneg y)).symm
  apply (h.residual y r hr eq).trans_eq
  rw [eq,Real.rpow_neg (sq_nonneg _),show (3:ℝ)=↑(3:ℕ) by norm_num,Real.rpow_natCast,←pow_mul,div_eq_mul_inv]

theorem EndJets.angular (h : EndJets f C) : EndData f (1024*C) := by
  have hc := h.pos
  refine ⟨by positivity,h.smooth,h.infinity,?_,?_⟩
  · intro x y hx hy
    have e := sphere_lipschitz (g:=f) (r:=1) one_pos hc.le
      (fun z hz => by simpa only [one_pow,mul_one] using h.unit z (by simpa using hz))
      h.first (by simpa using hx : mass x=1^2) (by simpa using hy : mass y=1^2)
    exact e.trans (mul_le_mul_of_nonneg_right (by linarith : 8*C≤1024*C) (norm_nonneg _))
  · intro x y hx hy
    let r := Real.sqrt (mass x)
    have hr : 1<r := by simpa using Real.sqrt_lt_sqrt zero_le_one hx
    have rp : 0<r := by linarith
    have ex : mass x=r^2 := (Real.sq_sqrt (mass_nonneg x)).symm
    let A := 128*C/r^7
    have bound (z : Source) (hz : mass z=r^2) : |lap f z|≤A*r := by
      apply (h.residual z r hr hz).trans
      dsimp [A]
      field_simp
      <;> linarith
    have deriv (z : Source) (hz : (r/2)^2≤mass z) :
        DifferentiableAt ℝ (lap f) z ∧ ‖fderiv ℝ (lap f) z‖≤A := by
      let s := Real.sqrt (mass z)
      have hs : r/2≤s := Real.le_sqrt_of_sq_le hz
      obtain ⟨d,b⟩ := h.gradient z s (by linarith) (Real.sq_sqrt (mass_nonneg _)).symm
      refine ⟨d,b.trans ?_⟩
      calc
        C/s^7 ≤ C/(r/2)^7 := div_le_div_of_nonneg_left hc.le (by positivity)
          (pow_le_pow_left₀ (by positivity) hs _)
        _ = A := by dsimp [A]; field_simp; ring
    apply (sphere_lipschitz rp (by dsimp [A]; positivity) bound deriv ex (hy.trans ex)).trans_eq
    have pow : mass x^((-5/2:ℝ)-1)=(r^7)⁻¹ := by
      rw [ex,←Real.rpow_natCast,←Real.rpow_mul rp.le,show (↑(2:ℕ):ℝ)*(-5/2-1)= -↑(7:ℕ) by norm_num,
        Real.rpow_neg rp.le,Real.rpow_natCast]
    rw [pow]
    dsimp [A]
    ring

theorem closed_end_L2_of_jets {F : Components} {a R : ℝ}
    (jets : ∀ i j, EndJets (F i j) C) (dF : ClosedEnd F)
    (ha : 0<a) (haR : a≤R) (hR : 1≤R) (i j : Fin 4) :
    MemLp (F i j ∘ polarLift) 2 (metricEndVolume a R) :=
  (closed_end_L2 (fun u v => (jets u v).angular) dF ha haR hR i j).1

end Ricci5.Kummer.FlatCone.Exterior
