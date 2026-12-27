import Ricci5.KummerOutsideRead

/-! # Half-lattice and circle actions in the oriented exterior frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p q : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

theorem foot_surjective (p : Torus) (r : ℝ) : ∃ y : E, foot y = p ∧ y 0 = r := by
  obtain ⟨z,k⟩ := wrap_surjective p
  exact ⟨ProductLattice.join r z,by rw [foot,ProductLattice.tail_join,k],ProductLattice.join_zero _ _⟩

theorem foot_turn (g : G) (x : E) : foot (turn g x) = foot x := by
  obtain ⟨⟨v,s⟩,rfl⟩ := flat.surjective x
  rw [turn_flat,foot_flat,foot_flat]

theorem Reads.shift (m : Reads A u x) (g : G) (l : foot y = halfPeriod g.toAdd.1 + foot x)
    (a : y 0 = ProductAtlas.angle g (x 0)) : Reads (A.moved g) (turn g u) y := by
  constructor
  · obtain ⟨p,e,k⟩ := m.window
    refine ⟨halfPeriod g.toAdd.1 + p,?_,by rw [l,k,foot_turn,add_assoc]⟩
    change A.index.shifted _ = _
    rw [e]; rfl
  · obtain ⟨j,k⟩ := Site.matched g m.mem
    have d := (A.moved g).chart.map_source j
    rwa [k,m.chart] at d
  · rw [a,turn_zero]
    by_cases k : g.toAdd.2 = 0 <;> simp [ProductAtlas.angle,k,Circle.exp_neg,m.angle]

theorem shift (h : 0 < ρ x) (g : G) (l : foot y = halfPeriod g.toAdd.1 + foot x)
    (a : y 0 = ProductAtlas.angle g (x 0)) :
    0 < ρ y ∧ project y = travel g (project x) ∧
    ∀ U t, frame x (act g U (t,project x)) = sign g (frame y (U (t,project y))) := by
  have m := center h (arc_at _).choose_spec
  have n := m.shift g l a
  have j := Site.matched g m.mem
  have e : project y = travel g (project x) := by
    rw [←n.back,← m.chart,← j.2]
    exact OpenPartialHomeomorph.left_inv _ j.1
  refine ⟨n.pos,e,fun U t => ?_⟩
  rw [m.frame_eq,n.frame_eq,e]
  exact act_at g m.mem U t

end Ricci5.Outside
