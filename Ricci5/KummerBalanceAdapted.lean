import Ricci5.KummerBalancePrincipal

/-! # The adapted decomposition suffices for the complete inverse product identity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g f : Jet (Space X)} {b d : Sharp (Space X)} {dt : Form (Space X)} {A : Square}
  {a : Frame (Space X) Ix} {B M H : Ix → Ix → HeatJet.Jet A}
  {β : Shift X} {τ c : X} {dc : Lin (Space X) X} {u : Space X} {du : Lin (Space X) (Space X)}
  {i j k : Ix}

open Matrix
structure Adapted (a : Frame (Space X) Ix) (β : Shift X) (τ : X)
    (g : Jet (Space X)) (b : Sharp (Space X)) (dt : Form (Space X))
    {A : Square} (M H : Ix → Ix → HeatJet.Jet A) : Prop where
  axial : Axial a
  sym : β.Sym
  metric : g.Metric b
  counter : Counter a β τ (β.sharp b) H
  inverse : of M * of (chart a A g dt (β.sharp b)) = 1
  values : ∀ i j, (M i j).v = co a b i j

namespace Adapted
variable (r : Adapted a β τ g b dt M H)
include r

theorem product (s : ∀ i j, (HeatJet.push M H i j).v = A i j) :
    Product a (β.coord g) (β.sharp b) (β.rate g dt τ) (HeatJet.push M H) := by
  have e := r.counter.symbol r.axial r.values s
  apply of_mat r.axial.basis (β.coord_metric r.sym r.metric) e
  have t : β.rate g dt τ = Data.time β.raw (rateShift τ) g dt := by
    apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y
    rfl
  rw [t,Shift.coord,Data.action _ _ _ _ _ _ _ e]
  exact Data.cancel _ _ _ _ r.inverse (r.counter.cancel r.axial)

theorem evolves (s : ∀ i j, (HeatJet.push M H i j).v = A i j) (h : invertible A)
    (j : f.Metric d)
    (e : ∀ x y, β.operator a 1 f d g b dt (β.twist τ c dc) c dc u du x y = 0) :
    Evolve (HeatJet.push M H) (components a (up c + u - traceConn a (β.sharp b) (β.coord f) (β.sharp d)))
      (rate a ((⇑(up.comp dc) + ⇑du) - traceRate a (β.coord g) (β.sharp b) (β.coord f) (β.sharp d)))
      (lower (HeatJet.push M H)) := by
  apply (r.product s).evolves h
  · exact LinearAt.of_linear a (up.comp dc + du)
  intro x y
  obtain ⟨x,rfl⟩ := β.J.surjective x
  obtain ⟨y,rfl⟩ := β.J.surjective y
  rw [←β.operator_classical _ _ _ _ _ _ _ _ _ _ _ r.sym j r.metric,e]

end Adapted

end Ricci5.Balance
