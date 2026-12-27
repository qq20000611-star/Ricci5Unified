import Ricci5.KummerOrbitDiskSmooth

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
local instance instWindowDiskTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {r : ℝ} {b : ModeSite} {S : Set Labels}

theorem disk_two_exists {f : C2 → Two} (c : ContinuousOn f (closedBall (0:C2) r)) :
    ∃ X : DiskLp r Two, ∀ᵐ x ∂diskMeasure r, X x = f x := by
  let _ := two_finite
  have m : MemLp f 2 (diskMeasure r) :=
    (memLp_two_iff_integrable_sq_norm (c.aestronglyMeasurable measurableSet_closedBall)).mpr
      ((c.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _))
  exact ⟨_,m.coeFn_toLp⟩

def ModeSite.diskGraph (b : ModeSite) (r : ℝ) :
    Submodule ℝ (b.formsL2 × DiskLp r Two) where
  carrier := {p | ∃ f : C2 → Two, ContinuousOn f (closedBall (0:C2) r) ∧
    (∀ᵐ y ∂b.windowMeasure, p.1 y = f (b.coord y)) ∧ (∀ᵐ x ∂diskMeasure r, p.2 x = f x)}
  zero_mem' := by
    refine ⟨fun _ => 0,continuousOn_const,?_,?_⟩
    · exact Lp.coeFn_zero _ _ _
    · exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro X Y ⟨f,c,h,k⟩ ⟨g,d,l,m⟩
    refine ⟨fun x => f x + g x,c.add d,?_,?_⟩
    · filter_upwards [h,l,Lp.coeFn_add X.1 Y.1] with y a b' e
      exact e.trans (congrArg₂ (· + ·) a b')
    · filter_upwards [k,m,Lp.coeFn_add X.2 Y.2] with y a b' e
      exact e.trans (congrArg₂ (· + ·) a b')
  smul_mem' := by
    rintro a X ⟨f,c,h,k⟩
    refine ⟨fun x => a • f x,(continuousOn_const (c:=a)).smul c,?_,?_⟩
    · filter_upwards [h,Lp.coeFn_smul a X.1] with y i e
      exact e.trans (congrArg (a • ·) i)
    · filter_upwards [k,Lp.coeFn_smul a X.2] with y i e
      exact e.trans (congrArg (a • ·) i)

theorem ModeSite.diskGraph_bound (b : ModeSite) (hr : r < 1/4)
    (p : b.formsL2 × DiskLp r Two) (hp : p ∈ b.diskGraph r) :
    ‖p.2‖ ≤ Real.sqrt b.massFactor⁻¹ * ‖p.1‖ := by
  obtain ⟨f,c,h,k⟩ := hp
  let g := fun y => ‖f (b.coord y)‖^2
  let K := closedBall (0:C2) r
  have inc : K ⊆ ball (0:C2) (1/4) := closedBall_subset_ball hr
  have sub : K ⊆ modeBall := inc.trans (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2))
  have hk := isCompact_closedBall (0:C2) r
  have eq : (fun y => ‖p.1 y‖^2) =ᵐ[b.windowMeasure] g := h.mono fun y hy => by simp only [g,hy]
  have eq' : (fun x => ‖p.2 x‖^2) =ᵐ[diskMeasure r] fun x => ‖f x‖^2 :=
    k.mono fun x hx => by simp only [hx]
  have hi : Integrable (b.window.indicator g) flatMeasure :=
    (integrable_indicator_iff b.open_window.measurableSet).mpr
      (((Lp.memLp p.1).integrable_norm_pow (by norm_num)).congr eq)
  have pos := b.massFactor_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),le_inv_mul_iff₀ pos]
  rw [window_ltwo_norm,window_ltwo_norm,integral_congr_ae eq,integral_congr_ae eq',
    ←integral_indicator b.open_window.measurableSet,massFactor,mul_assoc]
  apply zoom_integral_le b.i b.o b.hr b.ht hk (fun _ hx => b.target (sub hx)) hi
    (fun y => indicator_nonneg (fun _ _ => sq_nonneg _) y)
    ((c.norm.pow 2).integrableOn_compact hk)
  intro x hx
  have m : b.point x ∈ b.window := ⟨(b.mem_region (sub hx)).1,
    show b.coord (b.point x) ∈ ball 0 (1/4) by rw [b.coord_point (sub hx)]; exact inc hx⟩
  change _ ≤ b.window.indicator g (b.point x)
  rw [indicator_of_mem m]
  simp only [g,Pi.pow_apply,b.coord_point (sub hx),le_refl]

theorem ModeSite.disk_smooth (op : IsOpen S) (hr : r < 1/4)
    {f : Labels → C2 → Two} (c : ∀ u ∈ S, ContinuousOn (f u) (closedBall (0:C2) r))
    {X : Labels → b.formsL2} (d : ContDiffOn ℝ ∞ X S)
    (e : ∀ u ∈ S, ∀ᵐ y ∂b.windowMeasure, X u y = f u (b.coord y)) :
    DiskSmooth S r f := by
  let _ := two_finite
  let _ := FiniteDimensional.complete ℝ Two
  choose! Y h using fun u hu => disk_two_exists (c u hu)
  exact ⟨Y,disk_graph_smooth (K:=b.diskGraph r) op d (fun u hu => ⟨f u,c u hu,e u hu,h u hu⟩)
    (b.diskGraph_bound hr),h⟩

end Ricci5.Kummer.Forms.IndependentMarking
