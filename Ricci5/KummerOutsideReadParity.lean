import Ricci5.KummerOutsideDistance

/-! # Half-periodicity of physical tensor components on the exterior cover -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

theorem observe_reflect (U : Tensor) (m : 0 < ρ x) (j : J) (t : ℝ) :
    observe U j (t,reflect x) = parity j * observe U j (t,x) := by
  change frame (reflect x) (U (t,project (reflect x))) j = _
  rw [project_reflect,frame_flip m]
  rfl

theorem observe_shift (h : ProductAtlas.Symmetric U) (m : 0 < ρ x)
    (e : foot y = halfPeriod b + foot x) (k : Circle.exp (y 0) = Circle.exp (x 0)) (j : J) (t : ℝ) :
    observe U j (t,y) = observe U j (t,x) := by
  let g : G := Multiplicative.ofAdd (b,0)
  obtain ⟨z,w,l⟩ := foot_surjective (foot y) (x 0)
  obtain ⟨p,_,d⟩ := shift m g (w.trans e) (by simpa [g,angle] using l)
  have a := congrFun (d U t) j
  rw [h g,sign_apply,factor_eq,ite_eq_left (by rfl : g.toAdd.2 = 0),one_mul] at a
  have b : Circle.exp (y 0) = Circle.exp (z 0) := by rw [l,k]
  have u : 0 < ρ y := by rw [same_radius w.symm]; exact p
  change frame y (U (t,project y)) j = _
  rw [frame_pos u p w.symm b,project_eq w.symm b]
  exact a.symm

theorem observe_period (h : ProductAtlas.Symmetric U)
    (k : v ∈ Outer.physical.Λ) (j : J) (t : ℝ) (x : E) :
    observe U j (t,x+v) = observe U j (t,x) ∨ ρ x = 0 := by
  rcases (Outer.physical.radius.nn x).eq_or_lt with m|m
  · exact Or.inr m.symm
  have k' : v ∈ Outer.periods Outer.angles := by rw [←Outer.cell_periods Outer.aligned]; exact k
  obtain ⟨⟨i,l⟩,e⟩ := (period v).mp k'
  obtain ⟨b,f,_⟩ := (fixed_iff_halfPeriod _).mp e
  refine Or.inl (observe_shift (b:=b) h m (by rw [foot_add,f,add_comm]) ?_ j t)
  exact Circle.exp_eq_exp.mpr ⟨i,by simp [l]⟩

end Ricci5.Outside
