import Mathlib.Analysis.Calculus.Deriv.Mul
import Ricci5.EguchiHansonLinkForms

/-! Stokes for the alternating product of two angular one-forms.
The azimuthal faces cancel by periodicity, the polar faces vanish by
the degeneracy of the frame along the two Hopf axes. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.EguchiHanson.Link

variable {u v : Form}

theorem zeroX (h : Regular u) (k : Regular v) : integral (term dx u v 1 2)=0 := by
  have c := term_cont h k h.cx k.cx 1 2
  apply flux_x c
  intro p hp q hq
  let g := fun t => u 1 (t,p,q)*v 2 (t,p,q)-u 2 (t,p,q)*v 1 (t,p,q)
  apply line (g:=g) Real.pi_pos.le
  · intro t ht
    have hx : (t,p,q)∈box := ⟨ht,hp,hq⟩
    exact ((h.x 1 _ hx).mul (k.x 2 _ hx)).sub ((h.x 2 _ hx).mul (k.x 1 _ hx))
  · exact c.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hp,hq⟩)
  · have same (t) (ht : t∈({0,Real.pi} : Set ℝ)) : g t=0 := by
      unfold g
      rw [h.pole p hp q hq t ht,k.pole p hp q hq t ht]
      ring
    exact (same Real.pi (by simp)).trans (same 0 (by simp)).symm

theorem zeroY (h : Regular u) (k : Regular v) : integral (term dy u v 2 0)=0 := by
  have c := term_cont h k h.cy k.cy 2 0
  apply flux_y c
  intro t ht q hq
  let g := fun p => u 2 (t,p,q)*v 0 (t,p,q)-u 0 (t,p,q)*v 2 (t,p,q)
  apply line (g:=g) (by positivity)
  · intro p hp
    have hx : (t,p,q)∈box := ⟨ht,hp,hq⟩
    exact ((h.y 2 _ hx).mul (k.y 0 _ hx)).sub ((h.y 0 _ hx).mul (k.y 2 _ hx))
  · exact c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hp => ⟨ht,hp,hq⟩)
  · simp only [g,h.seamY _ t ht q hq,k.seamY _ t ht q hq]

theorem zeroZ (h : Regular u) (k : Regular v) : integral (term dz u v 0 1)=0 := by
  have c := term_cont h k h.cz k.cz 0 1
  apply flux_z c
  intro t ht p hp
  let g := fun q => u 0 (t,p,q)*v 1 (t,p,q)-u 1 (t,p,q)*v 0 (t,p,q)
  apply line (g:=g) (by positivity)
  · intro q hq
    have hx : (t,p,q)∈box := ⟨ht,hp,hq⟩
    exact ((h.z 0 _ hx).mul (k.z 1 _ hx)).sub ((h.z 1 _ hx).mul (k.z 0 _ hx))
  · exact c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ hq => ⟨ht,hp,hq⟩)
  · simp only [g,h.seamZ _ t ht p hp,k.seamZ _ t ht p hp]

theorem stokes (h : Regular u) (k : Regular v) :
    integral (dot u (exterior v))=integral (dot v (exterior u)) := by
  have ix := (term_cont h k h.cx k.cx 1 2).integrableOn_compact (μ:=volume) compact_box
  have iy := (term_cont h k h.cy k.cy 2 0).integrableOn_compact (μ:=volume) compact_box
  have iz := (term_cont h k h.cz k.cz 0 1).integrableOn_compact (μ:=volume) compact_box
  have iu := (cont_dot h.cont k.cext).integrableOn_compact (μ:=volume) compact_box
  have iv := (cont_dot k.cont h.cext).integrableOn_compact (μ:=volume) compact_box
  symm
  unfold integral
  apply sub_eq_zero.mp
  rw [←integral_sub iv iu]
  simp_rw [divergence]
  have sum : Integrable (fun a => term dx u v 1 2 a+term dy u v 2 0 a) (volume.restrict box) := ix.add iy
  rw [integral_add sum iz,integral_add ix iy]
  exact (show integral (term dx u v 1 2)+integral (term dy u v 2 0)+integral (term dz u v 0 1)=0 by
    rw [zeroX h k,zeroY h k,zeroZ h k,add_zero,add_zero])

end Ricci5.EguchiHanson.Link
