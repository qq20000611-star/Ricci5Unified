import Ricci5.KummerA2Attainment
import Ricci5.KummerA2Extrema
import Ricci5.KummerA2RoughSolution

/-! # A coordinate maximum principle on the periodic cover, including the top time face -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {T ε : ℝ} {V : Tower} {z : Y} {L : Cover}

theorem Jets.maximum (d : Jets (Icc 0 T) V 2) (x : z ∈ slab T) (g : 0 < z.1)
    (m : ∀ y ∈ slab T, tilted (V []) ε y ≤ tilted (V []) ε z) :
    ε ≤ P V z := by
  have a (i : Ix) : V (second i) z ≤ 0 := by
    let f := fun s : ℝ => V [] (z.1,z.2+s • e i)
    let u := fun s : ℝ => V [some i] (z.1,z.2+s • e i)
    have q (s) : f s ≤ f 0 := by
      have p := m (z.1,z.2+s • e i) x
      simp only [tilted,sub_le_sub_iff_right] at p
      simpa only [f,zero_smul,add_zero,Prod.mk.eta] using! p
    exact maximum_second (g:=u) q ((d.space [] (by decide) i z.1 x).slide z.2)
      (d.space [some i] (by simp [cost]) i z.1 x z.2)
  have t : 0 ≤ V dt z - ε := by
    apply maximum_time (f:=fun s => tilted (V []) ε (s,z.2)) g x.2 (fun s l => m _ l)
    have b := (d.time [] (by decide) z.2 z.1 x).sub
      (((hasDerivAt_id' z.1).const_mul ε).hasDerivWithinAt)
    simpa only [tilted,mul_one,Prod.mk.eta,dt] using! b
  rw [P]
  exact (sub_nonneg.mp t).trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (Finset.sum_nonpos fun i _ => a i)))

theorem maximum_principle (d : Jets (Icc 0 T) V 2) (c : ContinuousOn (V []) (slab T))
    (h : Periodic L T (V [])) (u : Initial V) (e : ∀ y ∈ slab T, P V y ≤ 0)
    (x : z ∈ slab T) : V [] z ≤ 0 := by
  by_contra! j
  have g : 0 < z.1 := x.1.lt_of_ne (by
    intro q
    have p := u z.2
    rw [q,Prod.mk.eta] at p
    exact j.ne (q.trans p.symm))
  let δ := V [] z / (2*z.1)
  have b : 0 < δ := by unfold δ; positivity
  have y : 0 < tilted (V []) δ z := by
    rw [tilted,sub_pos]
    unfold δ
    field_simp
    linarith
  obtain ⟨w,l,m⟩ := (h.tilt δ).maximum (x.1.trans x.2) (tilted_cont c δ)
  have p := y.trans_le (m z x)
  have v : 0 < w.1 := by
    rcases l.1.eq_or_lt with r|r
    · have q := u w.2
      rw [r,Prod.mk.eta] at q
      rw [tilted,q,←r,mul_zero,sub_zero] at p
      exact (lt_irrefl _ p).elim
    exact r
  exact not_lt.mpr ((d.maximum l v m).trans (e _ l)) b

end Ricci5.Kummer.AxisHeat
