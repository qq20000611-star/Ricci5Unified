import Ricci5.KummerA5Operations

/-! # Estimates along the two sides of parabolic rectangles -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {D : Set Point} {f g : Fn} {U : Jet} {u y v : Point}
  {α r c M N h : ℝ}

structure Rect (p : Params) (D : Set Point) : Prop where
  sub : D ⊆ p.strip
  hor : ∀ ⦃u⦄, u ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ x ∈ uIcc u.2 y.2, (u.1,x) ∈ D
  ver : ∀ ⦃u⦄, u ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ t ∈ uIcc u.1 y.1, (t,y.2) ∈ D

theorem rect_strip (p : Params) : Rect p p.strip :=
  ⟨Subset.rfl,fun _ x _ _ _ _ => x,fun _ x _ y _ h => uIcc_subset_Icc x y h⟩

theorem rect_patch (p : Params) (c r) : Rect p (patch p c r) := by
  constructor
  · exact Box.sub
  · intro u x y s z j
    refine ⟨x.mem,?_,x.past⟩
    rcases mem_uIcc.mp j with b|b <;> rw [abs_le] <;>
      constructor <;> linarith [b.1,b.2,abs_le.mp x.space,abs_le.mp s.space]
  intro u x y s t b
  refine ⟨uIcc_subset_Icc x.mem s.mem b,s.space,?_⟩
  rcases mem_uIcc.mp b with l|l <;> linarith [x.past,s.past,l.1]

theorem rect_cyl (p : Params) (v r) : Rect p (cyl p v r) := by
  constructor
  · exact fun _ a => a.1
  · intro u x y s z j
    refine ⟨x.1,?_,x.2.2⟩
    rcases mem_uIcc.mp j with b|b <;> rw [abs_lt] <;>
      constructor <;> linarith [b.1,b.2,abs_lt.mp x.2.1,abs_lt.mp s.2.1]
  intro u x y s t b
  refine ⟨uIcc_subset_Icc x.1 s.1 b,s.2.1,?_⟩
  rcases mem_uIcc.mp b with l|l <;> constructor <;>
    linarith [x.2.2.1,s.2.2.1,x.2.2.2,s.2.2.2,l.1,l.2]

theorem Rect.corner (a : Rect p D) (b : u ∈ D) (d : y ∈ D) : (u.1,y.2) ∈ D :=
  a.hor b d _ right_mem_uIcc

theorem Rect.space (a : Rect p D) (b : u ∈ D) (d : y ∈ D)
    (x : ∀ t ∈ p.I, ∀ s, HasDerivAt (fun z => f (t,z)) (g (t,s)) s)
    (m : Bdd D g M) : |f (u.1,y.2)-f u| ≤ M * |y.2-u.2| :=
  AxisHeat.real_segment (x _ (a.sub b)) (fun _ h => m _ (a.hor b d _ h))

theorem Rect.time (a : Rect p D) (b : u ∈ D) (d : y ∈ D)
    (x : ∀ z, ∀ t ∈ p.I, HasDerivWithinAt (fun s => f (s,z)) (g (t,z)) p.I t)
    (m : Bdd D g M) : |f y-f (u.1,y.2)| ≤ M * |y.1-u.1| := by
  have l : uIcc u.1 y.1 ⊆ p.I := uIcc_subset_Icc (a.sub b) (a.sub d)
  simp only [←Real.norm_eq_abs] at ⊢
  exact (convex_uIcc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t j => (x y.2 t (l j)).mono l)
    (fun t j => by rw [Real.norm_eq_abs]; exact m _ (a.ver b d _ j))
    left_mem_uIcc right_mem_uIcc

theorem Rect.variation (a : Rect p D) (s : Classical p U) (b : u ∈ D) (d : y ∈ D)
    (m : Bdd D (U .z) M) (n : Bdd D (U .t) N) :
    |U .v y-U .v u| ≤ M * |y.2-u.2| + N * |y.1-u.1| := by
  rw [add_comm]
  exact (abs_sub_le _ (U .v (u.1,y.2)) _).trans (add_le_add
    (a.time b d s.time n) (a.space b d s.space m))

theorem Osc.cont (e : Osc D f α M) (d : 0 < α) : ContinuousOn f D := by
  intro u x
  apply Metric.continuousWithinAt_iff.mpr
  intro ε h
  obtain ⟨s,w,t⟩ := AxisHeat.small_modulus d M h
  refine ⟨min (s/2) ((s/2)^2),by positivity,fun y l b => ?_⟩
  have j : Close u y (s/2) := by
    simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
      max_lt_iff,lt_min_iff] at b
    exact ⟨b.1.2.le,b.2.1.le⟩
  rw [Real.dist_eq]
  exact (e x l w (by linarith [j.dist])).trans_lt t

end Ricci5.Kummer.Terminal
