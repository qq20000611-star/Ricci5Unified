import Ricci5.KummerOrbitWindowDisk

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

set_option synthInstance.maxHeartbeats 500000
local instance instDiskExactTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {r : ℝ} {S : Set Labels} {P : Labels → C2 → WedgeRows}

/-- Local exact variations with a primitive supported in the closed disk. -/
def diskExact (r : ℝ) : Submodule ℝ (DiskLp r Two) where
  carrier := {X | ∃ a : One C2 ℝ, ContDiff ℝ ∞ a ∧ tsupport a ⊆ closedBall (0:C2) r ∧
    ∀ᵐ x ∂diskMeasure r, X x = dOne a x}
  zero_mem' := by
    refine ⟨0,contDiff_const,?_,?_⟩
    · simp
    filter_upwards [Lp.coeFn_zero Two 2 (diskMeasure r)] with x hx
    rw [hx]
    exact (zero_dOne (a:=0) (x:=x) EventuallyEq.rfl).symm
  add_mem' := by
    rintro X Y ⟨a,c,h,k⟩ ⟨b,d,g,l⟩
    refine ⟨a+b,c.add d,?_,?_⟩
    · intro x hx
      by_contra e
      have i := notMem_tsupport_iff_eventuallyEq.mp (mt (@h x) e)
      have j := notMem_tsupport_iff_eventuallyEq.mp (mt (@g x) e)
      exact (notMem_tsupport_iff_eventuallyEq.mpr (by simpa only [add_zero] using i.add j)) hx
    filter_upwards [k,l,Lp.coeFn_add X Y] with x hi hj he
    have u : asOne (a+b) = asOne a + asOne b := by
      funext z
      simp only [asOne,Pi.add_apply,map_add]
    rw [he,Pi.add_apply,hi,hj,dOne,dOne,dOne,u,extDeriv_add
      ((asOne_smoothAt (c.contDiffAt (x:=x))).differentiableAt (by simp))
      ((asOne_smoothAt (d.contDiffAt (x:=x))).differentiableAt (by simp))]
  smul_mem' := by
    rintro t X ⟨a,c,h,k⟩
    refine ⟨t • a,c.const_smul t,?_,?_⟩
    · intro x hx
      by_contra e
      have i := notMem_tsupport_iff_eventuallyEq.mp (mt (@h x) e)
      apply (notMem_tsupport_iff_eventuallyEq.mpr _ hx)
      filter_upwards [i] with y hy
      simp only [Pi.smul_apply,hy,Pi.zero_apply,smul_zero]
    filter_upwards [k,Lp.coeFn_smul t X] with x hi he
    have u : asOne (t • a) = t • asOne a := by
      funext z
      simp only [asOne,Pi.smul_apply,map_smul]
    rw [he,Pi.smul_apply,hi,dOne,dOne,u,extDeriv_smul]

theorem diskExact_bound {ε C : ℝ} (ep : 0 < ε) (cp : 0 < C)
    {A : C2 → WedgeRows}
    (bd : ∀ x ∈ closedBall (0:C2) r, ∀ D, ε * ‖D‖^2 + formPf D ≤ C * ‖A x D‖^2)
    {X : DiskLp r Two} (h : X ∈ diskExact r)
    {Y : DiskLp r Period} (eq : ∀ᵐ x ∂diskMeasure r, Y x = A x (X x)) :
    ‖X‖ ≤ Real.sqrt (C/ε) * ‖Y‖ := by
  obtain ⟨a,ca,sup,rep⟩ := h
  have hk := isCompact_closedBall (0:C2) r
  have ct : Continuous (dOne a) := continuous_iff_continuousAt.mpr fun _ =>
    (dOne_smoothAt ca.contDiffAt).continuousAt
  have i : Integrable (fun x => formPf (dOne a x)) (diskMeasure r) :=
    (pf_continuous.comp ct).continuousOn.integrableOn_compact hk
  have j := ((Lp.memLp X).integrable_norm_pow (p:=2) (by norm_num)).const_mul ε
  have k := ((Lp.memLp Y).integrable_norm_pow (p:=2) (by norm_num)).const_mul C
  have q := integral_mono_ae (j.add i) k (by
    filter_upwards [eq,rep,ae_restrict_mem measurableSet_closedBall] with x he hr hx
    simp only [Pi.add_apply,he,hr]
    exact bd x hx _)
  rw [integral_add' j i,integral_const_mul,integral_const_mul,
    show (∫ x, formPf (dOne a x) ∂diskMeasure r) = 0 from cut_pf_zero windowHaar hk ca sup,add_zero] at q
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ ep,mul_comm,window_ltwo_norm,window_ltwo_norm]
  exact q


structure DiskSymbol (S : Set Labels) (r : ℝ) (P : Labels → C2 → WedgeRows) : Prop where
  op : IsOpen S
  reg : ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) r,
    ContDiffAt ℝ ∞ (fun z : Labels × C2 => P z.1 z.2) (u,x)
  bound : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) r, ∀ D,
    ε * ‖D‖^2 + formPf D ≤ C * ‖P u x D‖^2

theorem disk_symbol (op : IsOpen S) {T : Set Labels} (cp : IsCompact T) (inc : S ⊆ T)
    (reg : ∀ u ∈ T, ∀ x ∈ closedBall (0:C2) r,
      ContDiffAt ℝ ∞ (fun z : Labels × C2 => P z.1 z.2) (u,x))
    (neg : ∀ u ∈ T, ∀ x ∈ closedBall (0:C2) r, negativeKernel (P u x)) :
    DiskSymbol S r P := by
  let K := T ×ˢ closedBall (0:C2) r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (cp.prod (isCompact_closedBall _ _))
  let A := fun z : K => P z.val.1 z.val.2
  have c : Continuous A := continuous_iff_continuousAt.mpr fun z =>
    (reg _ z.property.1 _ z.property.2).continuousAt.comp (f:=fun v : K => v.val) continuousAt_subtype_val
  obtain ⟨ε,C,ep,hc,k⟩ := uniform_local_symbol A (fun _ => 0) c continuous_const
    (fun z => neg _ z.property.1 _ z.property.2)
  refine ⟨op,fun u hu => reg u (inc hu),ε,C,ep,hc,?_⟩
  intro u hu x hx D
  simpa [localCost,A] using k ⟨(u,x),inc hu,hx⟩ D 0

theorem DiskSymbol.exact_smooth (h : DiskSymbol S r P)
    {a : Labels → One C2 ℝ} (sm : ∀ u ∈ S, ContDiff ℝ ∞ (a u))
    (supp : ∀ u ∈ S, tsupport (a u) ⊆ closedBall (0:C2) r)
    (src : DiskSmooth S r (fun u x => P u x (dOne (a u) x))) :
    DiskSmooth S r (fun u => dOne (a u)) := by
  let _ := two_finite
  let _ := FiniteDimensional.complete ℝ Two
  have c (u) (hu : u ∈ S) : ContinuousOn (dOne (a u)) (closedBall (0:C2) r) :=
    fun _ _ => (dOne_smoothAt (sm u hu).contDiffAt).continuousAt.continuousWithinAt
  choose! X hx using fun u hu => disk_two_exists (c u hu)
  obtain ⟨Y,cy,hy⟩ := src
  obtain ⟨B,cb,hb⟩ := disk_operator h.op h.reg
  obtain ⟨ε,C,ep,cp,bd⟩ := h.bound
  have eq (u) (hu : u ∈ S) : B u (X u) = Y u := by
    apply Lp.ext
    filter_upwards [hb u hu (X u),hx u hu,hy u hu] with x e t k
    rw [e,t,k]
  refine ⟨X,mode_affine_lift (K:=diskExact r) h.op
    (Real.sqrt_pos.mpr (div_pos cp ep)) cb cy eq 0 ?_ ?_,hx⟩
  · intro u hu
    rw [sub_zero]
    exact ⟨a u,sm u hu,supp u hu,hx u hu⟩
  · intro u hu z hz
    exact diskExact_bound ep cp (bd u hu) hz (hb u hu z)

end Ricci5.Kummer.Forms.IndependentMarking
