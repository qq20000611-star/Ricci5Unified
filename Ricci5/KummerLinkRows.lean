import Ricci5.KummerLinkExterior

/-! Cyclic components and the vertical combination in the round coframe. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


variable {ι : Type*} (s : Finset ι) (w : ι → Wave)
def second (v : Wave) (x : ℝ) := Y v.n (v.b.A x) (v.b.V x)
def lastRow (v : Wave) (x : ℝ) := v.b.U x + v.m*v.b.A x

theorem rowX (x : ℝ) (y : Tor) :
    exterior (form s w) 0 (x,y) =
      synth s w false (fun i => first (w i).b (w i).m (w i).n x) y := by
  change dy (fun z => synth s w true (fun i => (w i).b.C z.1) z.2) (x,y) -
    dz (fun z => synth s w true (fun i => (w i).b.P z.1) z.2) (x,y) = _
  rw [dy_synth s w true (fun t i => (w i).b.C t),
    dz_synth s w true (fun t i => (w i).b.P t)]
  simp only [synth, Bool.not_true, ite_true, ← Finset.sum_sub_distrib, first, X]
  apply Finset.sum_congr rfl
  intros; ring

theorem rowY (x : ℝ) (hx : x ∈ polar) (y : Tor) :
    exterior (form s w) 1 (x,y) =
      synth s w true (fun i => second (w i) x) y := by
  change dz (fun z => synth s w false (fun i => (w i).b.A z.1) z.2) (x,y) -
    dx (fun z => synth s w true (fun i => (w i).b.C z.1) z.2) (x,y) = _
  rw [dz_synth s w false (fun t i => (w i).b.A t),
    dx_synth s w (fun t i => (w i).b.C t) (fun i => (w i).b.V x) x y
      (fun i => (w i).b.dc x hx)]
  simp only [synth, Bool.not_false, Bool.false_eq_true, ite_false,
    ← Finset.sum_sub_distrib, second, Y]
  apply Finset.sum_congr rfl
  intros; ring

theorem rowLast (x : ℝ) (hx : x ∈ polar) (y : Tor) :
    exterior (form s w) 2 (x,y) =
      synth s w true (fun i => lastRow (w i) x) y := by
  change dx (fun z => synth s w true (fun i => (w i).b.P z.1) z.2) (x,y) -
    dy (fun z => synth s w false (fun i => (w i).b.A z.1) z.2) (x,y) = _
  rw [dy_synth s w false (fun t i => (w i).b.A t),
    dx_synth s w (fun t i => (w i).b.P t) (fun i => (w i).b.U x) x y
      (fun i => (w i).b.dp x hx)]
  simp only [synth, Bool.not_false, Bool.false_eq_true, ite_false,
    ← Finset.sum_sub_distrib, lastRow]
  apply Finset.sum_congr rfl
  intros; ring

theorem rowZ (x : ℝ) (hx : x ∈ polar) (y : Tor) :
    exterior (form s w) 2 (x,y) + cos x * exterior (form s w) 1 (x,y) =
      synth s w true (fun i => third (w i).b (w i).m (w i).n x) y := by
  rw [rowLast s w x hx, rowY s w x hx]
  simp only [synth, Finset.mul_sum, ← Finset.sum_add_distrib, lastRow, second, third, Z]
  apply Finset.sum_congr rfl
  intros; ring


end Ricci5.EguchiHanson.Link.Mode
