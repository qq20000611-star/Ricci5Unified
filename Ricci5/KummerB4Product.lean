import Ricci5.KummerB4BlockMetric

/-! # LC connection and its derivative on a frozen product -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Jet
variable (g : Jet X) (k : ℝ)
def product : Jet (Space X) :=
  (block k g.val,
    slot3 x y z => g.d (v x) (v y) (v z),
    slot4 t x y z => g.dd (v t) (v x) (v y) (v z))

theorem product_val : (g.product k).val = block k g.val := rfl
theorem product_d (x y z : Space X) : (g.product k).d x y z =
    g.d (v x) (v y) (v z) := rfl
theorem product_dd (t x y z : Space X) : (g.product k).dd t x y z =
    g.dd (v t) (v x) (v y) (v z) := rfl

theorem product_leaf : (g.product k).leaf = g := by
  apply jet_ext
  · intro x y; simp [←leaf_val,product_val,block_apply]
  · intros; rfl
  · intros; rfl

variable {g} {b : Sharp X}
theorem Sym.product (s : g.Sym) : (g.product k).Orthogonal k := by
  constructor
  · constructor
    · intro x y; rw [product_val,block_apply,block_apply,s.base]; ring
    · intro x y z; rw [product_d,product_d,s.first]
    · intro t x y z; rw [product_dd,product_dd,s.second]
    · intro t x
      apply ContinuousLinearMap.ext; intro y
      apply ContinuousLinearMap.ext; intro z
      rw [product_dd,product_dd,s.commute]
  · intro x; simp [product_val,block_apply]
  · intros; simp [product_d]
  · intros; simp [product_dd]

theorem Metric.product (m : g.Metric b) (e : 0 < k) :
    (g.product k).Metric (sharpBlock k b) := by
  apply (m.toSym.product k).metric _ e
  rw [product_leaf]; exact m

variable (g b)
theorem product_christ (x y : Space X) :
    christ (sharpBlock k b) (g.product k).d x y = up (christ b g.d (v x) (v y)) := by
  have e : koszul (g.product k).d x y = (koszul g.d (v x) (v y)).comp v := by
    apply ContinuousLinearMap.ext; intro z
    rw [ContinuousLinearMap.comp_apply,koszul_apply,koszul_apply,product_d,product_d,product_d]
  rw [christ_apply,e,sharpBlock_up,christ_apply]

theorem product_dc (t x y : Space X) :
    dc (sharpBlock k b) (g.product k) t x y = up (dc b g (v t) (v x) (v y)) := by
  have e : koszulL ((g.product k).dd t) x y -
      (g.product k).d t (christ (sharpBlock k b) (g.product k).d x y) =
      (koszulL (g.dd (v t)) (v x) (v y) - g.d (v t) (christ b g.d (v x) (v y))).comp v := by
    apply ContinuousLinearMap.ext; intro z
    rw [product_christ]
    rfl
  rw [dc_apply,e,sharpBlock_up,dc_apply]

end Jet

end Ricci5.Kummer.Residual
