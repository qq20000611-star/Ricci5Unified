import Ricci5.KummerUpgradeLocal

/-! # Joint convergence of spatial difference quotients up to both time faces -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

def slide (i : Ix) (s : ℝ) (z : Y) : Y := (z.1,z.2+s • e i)

def diff (i : Ix) (F : Field) (s : ℝ) (z : Y) :=
  (F (slide i s z) - F z)/s

def Direction (i : Ix) (F G : Field) (z : Y) :=
  HasDerivAt (fun r => F (slide i r z)) (G z) 0

abbrev right := 𝓝[>] (0:ℝ)

@[simp] theorem slide_zero (i : Ix) (z : Y) : slide i 0 z = z := by simp [slide]

theorem Direction.move (h : Direction i F G (slide i s z)) :
    HasDerivAt (fun r => F (slide i r z)) (G (slide i s z)) s := by
  have b := (show HasDerivAt _ _ _ from h).scomp_of_eq s ((hasDerivAt_id' s).sub_const s)
    (by simp)
  simpa only [slide,Function.comp_def,add_assoc,←add_smul,add_sub_cancel,one_smul] using! b

theorem spatial_direction (h : SpatialAt F z) (i : Ix) : Direction i F (ds i F) z := by
  have b := line_dx (x:=z.2) (s:=0) (i:=i) (f:=slice F z.1) (by simpa using! h)
  simpa only [zero_smul,add_zero] using! b

theorem slide_lim (i : Ix) :
    Tendsto (fun p : ℝ × Y => slide i p.1 p.2) (𝓝 (0:ℝ) ×ˢ 𝓝[slab T] z)
      (𝓝[slab T] z) := by
  have c : Continuous (fun p : ℝ × Y => slide i p.1 p.2) := by unfold slide; fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,tendsto_snd.eventually self_mem_nhdsWithin⟩
  exact ((c.tendsto (0,z)).mono_left
    (show 𝓝 (0:ℝ) ×ˢ 𝓝[slab T] z ≤ 𝓝 (0,z) by
      rw [nhds_prod_eq]; exact Filter.prod_mono le_rfl nhdsWithin_le_nhds)).trans
    (by rw [slide_zero])

theorem segment (i : Ix) {P : Y → Prop} (g : ∀ᶠ y in 𝓝[slab T] z, P y) :
    ∀ᶠ p in joint right T z, ∀ s ∈ Icc 0 p.1, P (slide i s p.2) := by
  obtain ⟨U,u,V,v,e⟩ := Filter.mem_prod_iff.mp ((slide_lim i).eventually g)
  obtain ⟨r,a,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
  have f : ∀ᶠ t in right, t < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a)
  filter_upwards [joint_fst.eventually f,joint_snd.eventually v] with p w y s l
  have m : s ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg l.1]
    exact l.2.trans w.le
  exact e (show (s,p.2) ∈ U ×ˢ V from ⟨b m,y⟩)

theorem diff_lim (u : ∀ᶠ y in 𝓝[slab T] z, Direction i F G y)
    (c : ContinuousWithinAt G (slab T) z) :
    Converges right T (diff i F) G z := by
  apply tendsto_def.mpr
  intro S d
  filter_upwards [segment i (u.and (show ∀ᶠ y in 𝓝[slab T] z, G y ∈ S from c d)),
    joint_fst.eventually (show ∀ᶠ t in right, 0 < t from self_mem_nhdsWithin)] with p a h
  have b (s) (w : s ∈ Icc 0 p.1) := (a s w).1.move
  obtain ⟨s,l,m⟩ := exists_hasDerivAt_eq_slope (fun r => F (slide i r p.2))
    (fun r => G (slide i r p.2)) h (fun r g => (b r g).continuousAt.continuousWithinAt)
      (fun r g => b r (Ioo_subset_Icc_self g))
  rw [slide_zero,sub_zero] at m
  change (F (slide i p.1 p.2)-F p.2)/p.1 ∈ S
  rw [←m]
  exact (a s (Ioo_subset_Icc_self l)).2

end Ricci5.Upgrade
