import Ricci5.KummerReadingIncludes
import Ricci5.KummerPanelGlobal

/-! # Singular exterior compactness and high order vanishing from the physical scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

variable (w : Series X p n) (g : ∀ a, Includes (X a) c)
include g

theorem limit_value (h : 0 < ρ x) (m : t ∈ Ico 0 (duration L)) (j : J) :
    ∀ᶠ i in p, |w.exterior j i (t,x)| ≤ weight L c t x := by
  filter_upwards [reads w g h m j,w.open_time m] with i b u
  exact b.value (admits _ h u) (weight_pos _ _ _ h)

theorem vanishing (d : 0 ≤ c+1) (j : J) :
    Puncture.VanishesAt p Outer.angles L.z (duration L) c (2^(c+1)) (w.exterior j) := by
  rw [Puncture.VanishesAt,Outer.angles_event]
  have h : ‖off (axisPt L.z)‖ < physical.ι := by
    simpa [axisPt,Outer.off_axis] using physical.injective
  filter_upwards [off.continuous.norm.continuousAt.eventually (gt_mem_nhds h)] with x a k
  have l : ρ x = ‖off x‖ := by
    change ‖off x‖ < physical.ι at a
    rw [Outer.off_norm] at a ⊢
    exact physical.chart x a.le
  have m : 0 < ρ x := l ▸ norm_pos_iff.mpr k
  filter_upwards [Ico_mem_nhdsLT (duration_pos L)] with t j'
  exact (limit_value w g m j' j).mono fun _ b =>
    b.trans (local_price j' d m (le_of_lt a))

theorem cover (d : 0 ≤ c+1) : w.CoverBounds c := by
  refine ⟨?_,?_,⟨(3+physical.R)^(c+1),?_,?_⟩,fun j => ⟨_,vanishing w g d j⟩,?_⟩
  · intro z m j
    exact recover (last_admits m.2 (Ioo_subset_Icc_self m.1)) m.1 L.p.holder
      (weight_pos _ _ _ m.2) (tendsto_nhdsWithin_iff.mp w.time).1
        (reads w g m.2 ⟨m.1.1.le,m.1.2⟩ j)
  · intro x k j
    exact recover_zero (span_pos L k) L.p.holder (weight_pos _ _ _ k)
      (reads w g k ⟨le_rfl,duration_pos L⟩ j)
  · exact Real.rpow_nonneg (by linarith [physical.size]) _
  · intro z h j
    have m : z.1 ∈ Ico 0 (duration L) := ⟨h.1.1.le,h.1.2⟩
    filter_upwards [limit_value w g h.2 m j] with i k
    exact (mul_le_mul_of_nonneg_right k h.2.le).trans (global_price m d h.2)
  intro z h j
  have m : z.1 ∈ Ico 0 (duration L) := ⟨h.1.1.le,h.1.2⟩
  exact vanishes w.decay ((w.open_time m).mono fun _ u => admits _ h.2 u)
    (reads w g h.2 m j) (weight_pos _ _ _ h.2)

end Ricci5.Reading
