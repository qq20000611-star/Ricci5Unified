import Ricci5.KummerEventExclusion

/-! # Unsigned observation at the canonical representative of a reflection orbit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}
omit [FlatShape] in
theorem choose (h : Real.cos u = Real.cos v) (b : Tip) :
    ∃ g : G, g.toAdd.1 = b ∧ Circle.exp v = Circle.exp (ProductAtlas.angle g u) := by
  obtain ⟨i,f|f⟩ := Real.cos_eq_cos_iff.mp h
  · refine ⟨Multiplicative.ofAdd (b,0),rfl,Circle.exp_eq_exp.mpr ⟨i,?_⟩⟩
    change v = u + _
    rw [f]; ring
  refine ⟨Multiplicative.ofAdd (b,1),rfl,Circle.exp_eq_exp.mpr ⟨i,?_⟩⟩
  simp [ProductAtlas.angle,f]; ring

theorem read (h : ProductAtlas.Symmetric U₀) (m : 0 < ρ x)
    (d : foot x' = halfPeriod i₀ + foot x) (e : Real.cos (x 0) = Real.cos (x' 0))
    (j : J) (t : ℝ) :
    |component U₀ j (t,x)| = |component U₀ j (t,x')| := by
  obtain ⟨g,k,v⟩ := choose e i₀
  obtain ⟨y,a,b⟩ := Outside.foot_surjective (foot x') (ProductAtlas.angle g (x 0))
  obtain ⟨r,_,q⟩ := Outside.shift m g (y:=y) (by rw [a,k,d]) b
  have u := congrFun (q U₀ t) j
  rw [h g,sign_apply,factor_eq] at u
  have c : Outside.close x' y := ⟨a.symm,by rw [b,v]⟩
  rw [Outside.agree c,Outside.component_eq (z:=(t,x)) m,Outside.component_eq (z:=(t,y)) r]
  change |Outside.frame x _ j| = |Outside.frame y _ j|
  rw [u,abs_mul]
  split_ifs <;> simp

end Ricci5.Voyage
