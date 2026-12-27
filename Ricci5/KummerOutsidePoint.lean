import Ricci5.KummerOutsideWindow

/-! # Exact identification of the resolved regular point in every window -/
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

theorem window_back (e : A.index = .window p) (l : u ∈ A.chart.target) :
    blowdown (A.chart.symm u).1 = quotientPoint (p + foot u) ∧
    quotientPoint (p + foot u) ∈ Kummer.regular := by
  obtain ⟨⟨v,t⟩,rfl⟩ := flat.surjective u
  rw [A.target,flat.symm_apply_apply,A.domain] at l
  rw [A.back,flat.symm_apply_apply,foot_flat]
  obtain ⟨i,q,c⟩ := A
  change i = .window p at e
  subst i
  let y : windowDomain p := ⟨v,l.1⟩
  have b := @ChartIndex.chart_symm_param _ (.window p) q y
  change blowdown ((@ChartIndex.chart _ (.window p) q).symm y.val) = _ ∧ _
  rw [b]
  exact ⟨rfl,window_regular p y⟩

namespace Reads
variable (m : Reads A u x)
include m

theorem pos : 0 < ρ x := by
  obtain ⟨p,e,k⟩ := m.window
  rw [positive,k]
  exact (window_back e m.openSet).2

theorem back : A.chart.symm u = project x := by
  obtain ⟨p,e,k⟩ := m.window
  obtain ⟨b,h⟩ := window_back e m.openSet
  refine Prod.ext (eq_of_regular_blowdown (b.symm ▸ h) ?_) ?_
  · rw [b,project,Prod.fst,blowdown_lift,k]
  · rw [A.back]
    exact m.angle.symm

theorem mem : project x ∈ A.chart.source := m.back ▸ A.chart.map_target m.openSet

theorem chart : A.chart (project x) = u := by rw [←m.back,A.chart.right_inv m.openSet]

theorem move {i : E} (l : u + i ∈ A.chart.target) : Reads A (u+i) (x+i) := by
  refine ⟨?_,l,?_⟩
  · obtain ⟨p,e,k⟩ := m.window
    exact ⟨p,e,by rw [foot_add,foot_add,k,add_assoc]⟩
  simp only [PiLp.add_apply,Circle.exp_add,m.angle]

theorem around : ∀ᶠ i in 𝓝 (0:E), Reads A (u+i) (x+i) :=
  ((continuous_const.add continuous_id').continuousAt.tendsto.eventually
    (A.chart.open_target.eventually_mem (by simpa using m.openSet : u + (0:E) ∈ A.chart.target))).mono
      fun _ h => m.move h

end Reads

end Ricci5.Outside
