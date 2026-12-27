import Ricci5.KummerA5Norms

/-! # Affine parabolic coordinates and exact transport of the backward cylinder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- Unit-chart time is τ∈[−κ²,0], and space is y∈(−κ,κ). -/
def Qbox (κ : ℝ) := {v : Point | |v.2| < κ ∧ v.1 ∈ Icc (-(κ^2)) 0}
def boxMap (u : Point) (r : ℝ) (v : Point) : Point := (u.1+r^2*v.1,u.2+r*v.2)
def scaled (u : Point) (r : ℝ) (f : Fn) : Fn := f ∘ boxMap u r
def rescaled (u : Point) (r : ℝ) (U : Jet) : Jet :=
  fun j v => r^(deg j) * scaled u r (U j) v
def Fits (p : Params) := (1+p.κ^2)*p.R^2 ≤ p.T-p.t₀

variable {p : Params} {u v x y : Point} {r κ c : ℝ}

theorem boxMap_dx (u x y : Point) (r : ℝ) :
    (boxMap u r y).2-(boxMap u r x).2 = r*(y.2-x.2) := by simp [boxMap,mul_sub]

theorem boxMap_dt (u x y : Point) (r : ℝ) :
    (boxMap u r y).1-(boxMap u r x).1 = r^2*(y.1-x.1) := by simp [boxMap,mul_sub]

theorem boxMap_dist (u x y : Point) (d : 0 < r) :
    distP (boxMap u r x) (boxMap u r y) = r * distP x y := by
  rw [distP,distP,boxMap_dx,boxMap_dt,abs_mul,abs_mul,abs_of_pos d,abs_of_nonneg (sq_nonneg r),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq d.le,mul_add]

theorem boxMap_surj (u : Point) (d : 0 < r) : Function.Surjective (boxMap u r) := by
  intro y
  exact ⟨((y.1-u.1)/r^2,(y.2-u.2)/r),by
    simp only [boxMap,mul_div_cancel₀ _ (by positivity : r^2 ≠ 0),mul_div_cancel₀ _ d.ne',
      add_sub_cancel,Prod.mk.eta]⟩

theorem boxMap_cyl (d : 0 < r) : boxMap u r v ∈ cyl p u (κ*r) ↔
    boxMap u r v ∈ p.strip ∧ v ∈ Qbox κ := by
  have i := sq_pos_of_pos d
  simp only [cyl,mem_ofPred_eq,boxMap,Qbox,mem_Icc,add_sub_cancel_left,abs_mul,abs_of_pos d,
    mul_comm κ r,mul_lt_mul_iff_right₀ d,sub_add_cancel_left,mul_pow]
  constructor
  · rintro ⟨e,h,g,k⟩
    exact ⟨e,h,(mul_le_mul_iff_right₀ i).mp (by linarith),
      (mul_le_mul_iff_right₀ i).mp (by linarith)⟩
  rintro ⟨e,h,g,k⟩
  exact ⟨e,h,by linarith [mul_le_mul_of_nonneg_left k i.le],
    by linarith [mul_le_mul_of_nonneg_left g i.le]⟩

theorem window_image (a : Centre p c u) (f : Fits p) :
    boxMap u (p.ρ c u) '' Qbox p.κ = window p c u := by
  ext y
  obtain ⟨v,rfl⟩ := boxMap_surj u a.pos y
  constructor
  · rintro ⟨w,h,l⟩
    rw [←l]
    apply cyl_unclipped a f
    · simp only [boxMap,add_sub_cancel_left,abs_mul,abs_of_pos a.pos,mul_comm p.κ]
      exact mul_lt_mul_of_pos_left h.1 a.pos
    · simp only [boxMap]; nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg (p.ρ c u)) h.2.2]
    simp only [boxMap,mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg (p.ρ c u))]
  exact fun h => ⟨v,((boxMap_cyl a.pos).mp h).2,rfl⟩

end Ricci5.Kummer.Terminal
