import Ricci5.KummerB4Flow

/-! # Independent axial and fibre chart scales -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def stretch (k : ℝ) : Lin (Space X) (Space X) :=
  slot x => (k*q x) • axis + vertical x

theorem stretch_apply (k : ℝ) (x : Space X) :
    stretch k x = (k*q x) • axis + vertical x := rfl
@[simp] theorem stretch_axis (k : ℝ) :
    stretch k (axis : Space X) = k • axis := by simp [stretch_apply]
@[simp] theorem stretch_up (k : ℝ) (x : X) : stretch k (up x) = up x := by simp [stretch_apply]
@[simp] theorem stretch_v (k : ℝ) (x : Space X) : v (stretch k x) = v x := by simp [stretch_apply]

def Jet.slow (g : Jet (Space X)) (k : ℝ) : Jet (Space X) :=
  (g.val,g.d.comp (stretch k),slot2 u t => g.dd (stretch k u) (stretch k t))

def Shift.slow (b : Shift X) (k : ℝ) : Shift X :=
  (k • b.β,k • b.d.comp (stretch k),
   slot2 u t => k • b.dd (stretch k u) (stretch k t))

variable (g : Jet (Space X)) (b : Shift X) (k : ℝ)
theorem Jet.slow_val : (g.slow k).val = g.val := rfl
theorem Jet.slow_d (x : Space X) : (g.slow k).d x = g.d (stretch k x) := rfl
theorem Jet.slow_dd (x y : Space X) :
    (g.slow k).dd x y = g.dd (stretch k x) (stretch k y) := rfl
theorem Jet.slow_leaf : (g.slow k).leaf = g.leaf := by
  apply jet_ext
  · intro x y; rfl
  · intros; simp only [←leaf_d,slow_d,stretch_up]
  · intros; simp only [←leaf_dd,slow_dd,stretch_up]
theorem Shift.slow_β : (b.slow k).β = k • b.β := rfl
theorem Shift.slow_d (x : Space X) : (b.slow k).d x = k • b.d (stretch k x) := rfl
theorem Shift.slow_dd (x y : Space X) :
    (b.slow k).dd x y = k • b.dd (stretch k x) (stretch k y) := rfl

theorem Shift.slow_n : stretch k (b.slow k).n = k • b.n := by
  simp [n,slow_β,smul_sub]

end Ricci5.Kummer.Residual
