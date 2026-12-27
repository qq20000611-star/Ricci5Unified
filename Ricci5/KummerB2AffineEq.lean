import Ricci5.KummerB2AffineLink

/-! # The inhomogeneous Bianchi equation under a moving change of chart -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m : ℕ} {Ω ι Λ : Type*}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {A : Atlas Λ ι V}

namespace Marking
variable {M : Marking A Ω m} {a : Ω → ℝ} {c : Ω → Param m → ℝ}

open MeasureTheory
open Schauder.SecondOrder.Change
open Local
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ρ : Radii a M.s}
  {vol : M.Volumes U ρ Y} {Q : Geometry vol}
  {B : M.Correction U} {V₀ : ℝ}
  {w w' : Ω} {P P' : Param 2 → Param m} {u u' : Param 2}
  {i k : ι} {x : X}
local notation "J" => Schauder.SecondOrder.Change.jac

open OrthogonalSlice (lieMetric)
variable {T : V → V} {b : Fin 2 → V} {F : X → X} {R : Fin 2 → Maps}

variable [FlatShape] (h : Conclusion Q B c V₀) (j : Path U w P u) (j' : Path U w' P' u')
    (e : M.Moving c T b w w' P P' u u')
include h j j' e

theorem Moving.transport (l : Fin 2) {v : V} (m : M.Equation c w' P' u' l v) :
    M.Equation c w P u l (T v + b l) := by
  intro i x hx
  obtain ⟨k,F,R,r⟩ := e i x hx
  have a := r.chart h j j'
  have s := ((h.paths w P u j.admissible).exact_defect i x hx).regular
  have d := changeRate_diff ((h.paths w' P' u' j'.admissible).exact_defect k _ r.target).regular l
  have sm : ∀ i, ContDiffAt ℝ 2 (fun y => generator (R l) y i) x :=
    contDiffAt_pi.mp ((r.change l).smooth.of_le (by simp))
  have eq := bianchi_change a d (r.derivative h j j' l)
  rw [h.factor.rough M w _ j.mem i _ x hx,map_add,map_add,Pi.add_apply,
    ← h.factor.rough M w _ j.mem i _ x hx,← h.factor.rough M w _ j.mem i _ x hx,
    roughOne_germ _ (r.pull v),rough a (v:=M.cov w' k v) (M.cov_c2 w' k v _ r.target),
    roughOne_germ _ (r.velocity l)]
  rw [pullForm] at eq
  rw [pullForm,m _ _ r.target,← eq]
  funext t
  rw [Pi.add_apply,bianchi_sub a.source (changeRate_diff s l) (lie_diff a.source sm),
    bianchi_lie a.source sm]
  have rt : ∀ i' j', OrthogonalSlice.fibreRicci (M.fibre c w i (P u)) x i' j' = 0 :=
    h.ricci w _ j.mem i x hx
  simp only [rt,zero_mul,Finset.sum_const_zero,add_zero,sub_add_cancel]

theorem Moving.dual (l : Fin 2) :
    B.dual c w P u l = T (B.dual c w' P' u' l) + b l :=
  (((h.paths _ _ _ j.admissible).dual l _).mp
    (e.transport h j j' l (((h.paths _ _ _ j'.admissible).dual l _).mpr rfl))).symm


end Marking
end Ricci5.Kummer.AxialGauge
