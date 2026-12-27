import Ricci5.KummerB3ODE

/-! # The terminal shift, uniqueness, and preservation of terminal weights -/
noncomputable section
open Set Real MeasureTheory intervalIntegral Topology
namespace Ricci5.Kummer.Projection.BoundedDrift
variable (b : BoundedDrift) {q : ℝ → ℝ} {x y : ℝ}

structure Solution (q : ℝ → ℝ) : Prop where
  continuous : ContinuousOn q (Icc b.U b.T)
  terminal : q b.T = 0
  derivative : ∀ x ∈ Ioo b.U b.T, HasDerivAt q (-b.d (q x) x) x

def fixed := b.contract.fixedPoint b.iterate
def shift := b.read b.fixed

theorem shift_integral (hx : x ∈ Icc b.U b.T) :
    b.shift x = ∫ t in x..b.T, b.d (b.shift t) t := by
  have he : b.iterate b.fixed = b.fixed := b.contract.fixedPoint_isFixedPt
  have e := DFunLike.congr_fun he ⟨x,hx⟩
  unfold shift
  rw [read_eq _ _ hx,← e]
  change b.weight x * (∫ t in x..b.T, b.source b.fixed t)/b.weight x = _
  rw [mul_div_cancel_left₀ _ (b.weight_pos x).ne']; rfl

theorem shift_solves : b.Solution b.shift := by
  refine ⟨(b.read_cont _).continuousOn,?_,?_⟩
  · rw [b.shift_integral (right_mem_Icc.mpr b.time.le),integral_same]
  intro x hx
  have cont : ContinuousOn (b.source b.fixed) (Ioo b.U b.T) :=
    b.cont _ (b.read_cont b.fixed).continuousOn
  have d := integral_hasDerivAt_left
    (restrict_tail (Ioo_subset_Icc_self hx) (b.source_int b.fixed))
    (cont.stronglyMeasurableAtFilter isOpen_Ioo _ hx) (cont.continuousAt (isOpen_Ioo.mem_nhds hx))
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact b.shift_integral (Ioo_subset_Icc_self ht)

theorem integrated (h : b.Solution q) (hx : x ∈ Icc b.U b.T) :
    q x = ∫ t in x..b.T, b.d (q t) t := by
  have hi := integrable_bounded_open b.time.le
    (b.cont q (h.continuous.mono Ioo_subset_Icc_self))
    (fun x hx => b.bound x hx _)
  have eq := integral_eq_sub_of_hasDerivAt_of_le hx.2
    (h.continuous.mono (Icc_subset_Icc hx.1 le_rfl))
    (fun t ht => h.derivative t ⟨lt_of_le_of_lt hx.1 ht.1,ht.2⟩)
    (restrict_tail hx hi).neg
  rw [intervalIntegral.integral_neg,h.terminal,zero_sub,neg_inj] at eq
  exact eq.symm

def encode (q : ℝ → ℝ) (h : b.Solution q) : b.Path where
  toFun x := b.weight x * q x
  continuous_toFun :=
    (by unfold weight; fun_prop : Continuous fun x : Icc b.U b.T => b.weight x).mul
      (continuousOn_iff_continuous_domRestrict.mp h.continuous)

theorem decode (h : b.Solution q) (hx : x ∈ Icc b.U b.T) : b.read (b.encode q h) x = q x := by
  rw [b.read_eq _ hx]
  exact mul_div_cancel_left₀ _ (b.weight_pos _).ne'

theorem unique (h : b.Solution q) : EqOn q b.shift (Icc b.U b.T) := by
  have he : b.encode q h = b.fixed := by
    apply b.contract.fixedPoint_unique
    ext t
    change b.weight t * (∫ x in t.val..b.T, b.source (b.encode q h) x) = b.weight t * q t
    rw [b.integrated h t.property]
    congr 1
    apply integral_congr
    intro x hx
    rw [uIcc_of_le t.property.2] at hx
    rw [source,b.decode h ⟨t.property.1.trans hx.1,hx.2⟩]
  intro x hx
  rw [← b.decode h hx,he]; rfl

theorem shift_lipschitz (hx : x ∈ Icc b.U b.T) (hy : y ∈ Icc b.U b.T) :
    |b.shift x-b.shift y| ≤ b.M*|x-y| := by
  rw [shift_integral _ hx,shift_integral _ hy]
  change |(∫ t in x..b.T, b.source b.fixed t) - ∫ t in y..b.T, b.source b.fixed t| ≤ _
  rw [integral_symm b.T x,integral_symm b.T y, neg_sub_neg,integral_interval_sub_left
    (restrict_tail hy (b.source_int b.fixed)).symm (restrict_tail hx (b.source_int b.fixed)).symm,
    ← norm_eq_abs,abs_sub_comm x y]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z hz
  rw [norm_eq_abs]
  exact b.bound z (uIcc_subset_Icc hx hy (uIoc_subset_uIcc hz)) _

theorem shift_small (hx : x ∈ Icc b.U b.T) : |b.shift x| ≤ b.M * (b.T-x) := by
  have he := b.shift_lipschitz hx (right_mem_Icc.mpr b.time.le)
  rwa [b.shift_solves.terminal,sub_zero,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2)] at he

theorem preserves {z : ℝ} (hx : x ∈ Icc b.U b.T) (h : b.T-x ≤ 1) :
    radius b.T (z+b.shift x,x) ≤ (1+b.M)*radius b.T (z,x) ∧
      radius b.T (z,x) ≤ (1+b.M)*radius b.T (z+b.shift x,x) := by
  have aux (a : ℝ) : b.T-x ≤ radius b.T (a,x) := by
    have he := radius_sq (x := (a,x)) (T := b.T) hx.2
    simp only at he
    nlinarith [radius_nn b.T (a,x),sq_nonneg a,hx.2]
  have hp : pd (z+b.shift x,x) (z,x) = |b.shift x| := by simp [pd]
  have f := radius_lipschitz (x := (z+b.shift x,x)) (y := (z,x)) (T := b.T) hx.2 hx.2
  have g := radius_lipschitz (x := (z,x)) (y := (z+b.shift x,x)) (T := b.T) hx.2 hx.2
  rw [hp] at f
  rw [pd_symm,hp] at g
  constructor
  · linarith [b.shift_small hx,mul_le_mul_of_nonneg_left (aux z) b.pos.le]
  · linarith [b.shift_small hx,mul_le_mul_of_nonneg_left (aux (z+b.shift x)) b.pos.le]

end Ricci5.Kummer.Projection.BoundedDrift
