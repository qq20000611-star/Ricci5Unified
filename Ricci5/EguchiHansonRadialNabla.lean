import Ricci5.EguchiHansonTensorModes

/-! The full second covariant derivatives needed for cutting off a
radial tensor in the period subspace. -/
noncomputable section
open Matrix Set Filter Topology Function
namespace Ricci5.EguchiHanson.AngularForms.RadialTest
open PeriodForm LocalMetric
variable {a r : ℝ} {x : Space4} {f f' : ℝ → ℝ} {u : ℝ}

def speed (a r : ℝ) := (radialLength a r)⁻¹

theorem speed_deriv (ha : 0<a) (hr : a<r) :
    HasDerivAt (speed a) (2*a^4/r^5*radialLength a r) r := by
  have pr := (ha.trans hr).ne'
  have pd := (disc_pos ha hr).ne'
  have h : (discRoot a r)^2=r^4-a^4 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr.le 4))
  have t := (disc_deriv ha hr).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 pr)
  rw [show speed a=(fun s => discRoot a s / s^2) by funext s; simp [speed,radialLength]]
  apply t.congr_deriv
  dsimp [radialLength]
  rw [show a^4=r^4-(discRoot a r)^2 by linarith only [h]]
  field_simp [pr,pd]

def mode (f : ℝ → ℝ) (v : Fin 3 → ℝ) (x : Space4) := f (x 0) • modeMatrix v

theorem angular (ha : 0<a) (hx : x∈chart a)
    (h : ∀ r, a<r → HasDerivAt f (f' r) r) (v : Fin 3 → ℝ) (n : Fin 3) :
    frameNabla a (frameNabla a (mode f v) n.succ) n.succ x=
    (f (x 0)*(rate a n (x 0))^2) • (if n=2 then 0 else (-4:ℝ) • modeMatrix v) := by
  have e : frameNabla a (mode f v) n.succ=ᶠ[𝓝 x]
      (fun y => (f (y 0)*rate a n (y 0)) • matrixBracket (generator n) (modeMatrix v)) := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
    exact radialNabla_succ ha hy (h _ hy.1) _ n
  have d := (h _ hx.1).mul (rate_derivative ha hx.1 n)
  have p := radialNabla_succ ha hx d (matrixBracket (generator n) (modeMatrix v)) n
  simp only [Pi.mul_apply] at p
  rw [frameNabla_germ a e,p,mode_doubleBracket]
  congr 1
  ring

theorem radial (ha : 0<a) (hx : x∈chart a)
    (h : ∀ r, a<r → HasDerivAt f (f' r) r) (d : HasDerivAt f' u (x 0)) (v : Fin 3 → ℝ) :
    frameNabla a (frameNabla a (mode f v) 0) 0 x=
      (u*speed a (x 0)^2+f' (x 0)*(2*a^4/(x 0)^5)) • modeMatrix v := by
  have e : frameNabla a (mode f v) 0=ᶠ[𝓝 x]
      (fun y => (f' (y 0)*speed a (y 0)) • modeMatrix v) := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
    exact radialNabla_zero ha hy (h _ hy.1) _
  have p := radialNabla_zero ha hx (d.mul (speed_deriv ha hx.1)) (modeMatrix v)
  simp only [Pi.mul_apply] at p
  rw [frameNabla_germ a e,p]
  congr 1
  have ne : radialLength a (x 0)≠0 :=
    div_ne_zero (pow_ne_zero 2 (ha.trans hx.1).ne') (disc_pos ha hx.1).ne'
  unfold speed
  field_simp

theorem acceleration (a r : ℝ) (n : Fin 3) (D : Fin 4 → Mat4) :
    (∑ j,frameConnection a r n.succ j n.succ • D j)=(-rate a n r) • D 0 := by
  simp only [frameConnection,Fin.cases_succ,Matrix.smul_apply,smul_eq_mul,generator_vertical_column]
  rw [Finset.sum_eq_single (0:Fin 4)]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

end Ricci5.EguchiHanson.AngularForms.RadialTest
