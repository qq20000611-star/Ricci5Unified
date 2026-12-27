import Ricci5.EguchiHansonBoltFlux

/-! Subtracting a multiple of a second solution preserves the cylinder
equation and the angular seam and end conditions. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

def minus (u v : Form) (c : ℝ) : Form := fun i x => u i x-c*v i x
def remove (u v : Family) (c : ℝ) : Family := fun s => minus (u s) (v s) c

namespace Regular
variable {u v : Form}

theorem mx (h : Regular u) (k : Regular v) (c) (i) (a) (m : a∈box) :
    dx (minus u v c i) a=dx (u i) a-c*dx (v i) a :=
  ((h.x i a m).sub ((k.x i a m).const_mul c)).deriv
theorem my (h : Regular u) (k : Regular v) (c) (i) (a) (m : a∈box) :
    dy (minus u v c i) a=dy (u i) a-c*dy (v i) a :=
  ((h.y i a m).sub ((k.y i a m).const_mul c)).deriv
theorem mz (h : Regular u) (k : Regular v) (c) (i) (a) (m : a∈box) :
    dz (minus u v c i) a=dz (u i) a-c*dz (v i) a :=
  ((h.z i a m).sub ((k.z i a m).const_mul c)).deriv

theorem lin (h : Regular u) (k : Regular v) (c) : Regular (minus u v c) where
  cont i := (h.cont i).sub (continuousOn_const.mul (k.cont i))
  cx i := ((h.cx i).sub (continuousOn_const.mul (k.cx i))).congr (fun _ m => h.mx k c i _ m)
  cy i := ((h.cy i).sub (continuousOn_const.mul (k.cy i))).congr (fun _ m => h.my k c i _ m)
  cz i := ((h.cz i).sub (continuousOn_const.mul (k.cz i))).congr (fun _ m => h.mz k c i _ m)
  x i a m := by rw [h.mx k c i a m]; exact (h.x i a m).sub ((k.x i a m).const_mul c)
  y i a m := by rw [h.my k c i a m]; exact (h.y i a m).sub ((k.y i a m).const_mul c)
  z i a m := by rw [h.mz k c i a m]; exact (h.z i a m).sub ((k.z i a m).const_mul c)
  seamY i t ht q hq := by simp only [minus,h.seamY i t ht q hq,k.seamY i t ht q hq]
  seamZ i t ht p hp := by simp only [minus,h.seamZ i t ht p hp,k.seamZ i t ht p hp]
  pole p hp q hq t ht := by
    simp only [minus,h.pole p hp q hq t ht,k.pole p hp q hq t ht]
    ring

theorem d_lin (h : Regular u) (k : Regular v) (c) (i) (a) (m : a∈box) :
    exterior (minus u v c) i a=exterior u i a-c*exterior v i a := by
  fin_cases i <;> simp [exterior,h.mx k c _ _ m,h.my k c _ _ m,h.mz k c _ _ m] <;> ring

end Regular

variable {u b v d : Family}

theorem Joint.lin (h : Joint u) (k : Joint v) (c) : Joint (remove u v c) :=
  fun i => (h i).sub (continuousOn_const.mul (k i))

theorem Cylinder.lin (h : Cylinder u b) (k : Cylinder v d) (c) :
    Cylinder (remove u v c) (remove b d c) where
  smooth s hs := (h.smooth s hs).lin (k.smooth s hs) c
  joint := h.joint.lin k.joint c
  tangent := h.tangent.lin k.tangent c
  x i := (h.x.lin k.x c i).congr fun _ m => (h.smooth _ m.1).mx (k.smooth _ m.1) c i _ m.2
  y i := (h.y.lin k.y c i).congr fun _ m => (h.smooth _ m.1).my (k.smooth _ m.1) c i _ m.2
  z i := (h.z.lin k.z c i).congr fun _ m => (h.smooth _ m.1).mz (k.smooth _ m.1) c i _ m.2
  closed i x hx s hs := by
    have m := Ioo_subset_Icc_self hs
    rw [remove,(h.smooth _ m).d_lin (k.smooth _ m) c i _ hx]
    exact (h.closed i x hx s hs).sub ((k.closed i x hx s hs).const_mul c)

theorem Traces.lin (h : Traces b) (k : Traces d) (c) : Traces (remove b d c) where
  outer i x hx := by simp [remove,minus,h.outer i x hx,k.outer i x hx]
  horizontal i hi x hx := by
    simp [remove,minus,h.horizontal i hi x hx,k.horizontal i hi x hx]
  base t ht p hp q hq := by
    simp only [remove,minus,h.base t ht p hp q hq,k.base t ht p hp q hq]

theorem period_lin (h : Joint b) (k : Joint d) (c) :
    period (remove b d c)=period b-c*period d := by
  let base := fun (b : Family) (x : ℝ × ℝ) => b 0 2 (x.1,x.2,0)
  have ic (v : Family) (j : Joint v) : IntegrableOn (base v) (polar ×ˢ az) volume := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (j.at_slice (s:=0) ⟨le_rfl,zero_le_one⟩ 2).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      (fun _ m => ⟨m.1,m.2,le_rfl,by positivity⟩)
  have p (v : Family) (j : Joint v) : period v=∫ x in polar ×ˢ az, base v x :=
    (setIntegral_prod _ (ic v j)).symm
  rw [p _ (h.lin k c),p _ h,p _ k,←integral_const_mul,←integral_sub (ic b h) ((ic d k).const_mul c)]
  rfl

end Ricci5.EguchiHanson.Link
