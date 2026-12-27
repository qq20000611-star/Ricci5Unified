import Ricci5.KummerA1LocalProduct

/-! # Interpolation for increments below the radius -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem short_power (u : 0 < h) (j : h ≤ r) (l : a ≤ p) (e : 0 ≤ c) :
    c * r^q * h^p ≤ c * r^(q+(p-a)) * h^a := by
  rw [Real.rpow_add (u.trans_le j), mul_assoc c, mul_assoc, mul_assoc]
  have t := Real.rpow_le_rpow u.le j (sub_nonneg.mpr l)
  have y : h^p ≤ r^(p-a) * h^a := by
    simpa only [← Real.rpow_add u, sub_add_cancel] using
      mul_le_mul_of_nonneg_right t (Real.rpow_nonneg u.le a)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left y (Real.rpow_nonneg (u.le.trans j) q)) e

theorem AtScale.family {ι : Type} [Finite ι] {A : ι → Scalar}
    (f : ∀ i, AtScale D q (A i)) :
    ∃ C, 0 < C ∧ ∀ i z, Good D z → Bdd (back z) (A i) (C * rad z ^ q) :=
  finite_constant (p:=fun i C => ∀ z, Good D z → Bdd (back z) (A i) (C * rad z ^ q))
    (fun _ _ _ h l z t => (h z t).mono
      (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg t.pos.le _)))
    (fun i => (f i).imp fun _ j => j.2)

theorem Loc1.osc (p : Fraction a) (f : Loc1 D a q F) : AH D a q F := by
  obtain ⟨C,c,b⟩ := AtScale.family fun i => (f.dx i).b
  obtain ⟨M,m,t⟩ := f.tick
  refine ⟨5*C+M,by positivity,fun z g x u y v h d j => ?_⟩
  let l := min h (rad z)
  have r : 0 < l := lt_min d g.pos
  have w : l ≤ rad z := min_le_right _ _
  have n := back_cut u v j
  have i := back_mixed u v
  have e := (f.smooth.restrict g.inside).space (back_convex z) i v rfl
    (fun _ a k => b k _ g _ (path_in (back_convex _) i v a))
  have k := t z g u i r ⟨by simpa using r.le,n.time⟩ rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow r.le (min_le_left h (rad z)) p.pos.le)
      (mul_nonneg (by positivity) (Real.rpow_nonneg g.pos.le (q-a))))
  apply (abs_sub_le _ (F (y.1,x.2)) _).trans
  rw [add_mul,add_mul]
  apply add_le_add
  · have o := short_power (q:=q-1) r w p.lt.le (show 0 ≤ 5*C by positivity)
    rw [show q-1+(1-a)=q-a by ring,Real.rpow_one,mul_assoc 5 C] at o
    exact e.trans ((mul_le_mul_of_nonneg_left n.space
      (mul_nonneg (by norm_num) (mul_nonneg c.le (Real.rpow_nonneg g.pos.le _)))).trans o)
  have o := short_power (q:=q-1-a) (p:=1+a) (a:=a) r w (by linarith) m.le
  rw [show q-1-a+(1+a-a)=q-a by ring] at o
  exact k.trans o

end Ricci5.Kummer.AxisChart
