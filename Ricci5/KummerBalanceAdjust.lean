import Ricci5.KummerB4Regular

/-! # Differentiated Koszul contraction with an independent first slot -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

def variation (g : Jet V) (b : Sharp V) (F : Tri V ℝ) (H : Quad V ℝ) : Tri V V :=
  slot3 t x y => b (koszulL (H t) x y - g.d t (christ b F x y))

def metricChange (h : Form V) (C : Bi V V) : Tri V ℝ :=
  slot3 i j k => h (C i j) k + h j (C i k)

theorem lowering {h : Form V} {C : Bi V V} (s : ∀ i j, h i j = h j i)
    (u : ∀ i j, C i j = C j i) (x y : V) :
    koszul (metricChange h C) x y = h (C x y) := by
  ext z
  simp only [koszul_apply,metricChange,bundle3_apply,u,s]
  ring

structure Adjust (g : Jet V) (F : Tri V ℝ) (H : Quad V ℝ) (C : Bi V V) (D : Tri V V) : Prop where
  sym : ∀ x y, C x y = C y x
  symD : ∀ t x y, D t x y = D t y x
  grad : F = g.d + metricChange g.val C
  hess : ∀ t, H t = g.dd t + metricChange (g.d t) C + metricChange g.val (D t)

namespace Adjust
variable {F : Tri V ℝ} {H : Quad V ℝ} {C : Bi V V} {D : Tri V V} (r : Adjust g F H C D)
include m r

theorem value : christ b F = christ b g.d + C := by
  ext x y
  rw [christ_apply,add_apply,add_apply,christ_apply,r.grad]
  change b (koszulL (g.d + metricChange g.val C) x y) = _
  simp only [map_add,add_apply,show koszulL (metricChange g.val C) x y = g.val (C x y)
    from lowering m.base r.sym x y,m.left]
  rfl

theorem derivative : variation g b F H = dc b g + D := by
  ext t x y
  rw [variation,bundle3_apply,r.hess,r.value m]
  have e : koszulL (metricChange (g.d t) C) x y = g.d t (C x y) :=
    lowering (m.first t) r.sym x y
  have q : koszulL (metricChange g.val (D t)) x y = g.val (D t x y) :=
    lowering m.base (r.symD t) x y
  simp only [map_add,add_apply,e,q,dc_apply,map_sub,m.left]
  abel

end Adjust

end Ricci5.Balance
