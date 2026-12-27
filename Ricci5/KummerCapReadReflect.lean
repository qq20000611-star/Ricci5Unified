import Ricci5.KummerCapReadLinear

/-! # Half-period translations and axial inversion act exactly on the cap readings -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

omit [FlatShape] in
theorem turn (g : G) (v : Fibre) : block (sign g v) = block v := by
  apply ContinuousLinearMap.ext
  intro i
  apply ContinuousLinearMap.ext
  intro j
  simp only [block_eq,sign,assign_value,ContinuousLinearEquiv.coe_coe,embed_eq,turn_flat,map_zero]

omit [FlatShape] in
theorem target (g : G) (m : r ∈ a.map.target) :
    angle g r ∈ (moveArc g a).map.target := by
  by_cases h : g.toAdd.2 = 0
  · simpa only [moveArc,angle,h,ite_true] using! m
  rw [moveArc,angle,ite_eq_right h,ite_eq_right h]
  change -r ∈ (univ : Set ℝ) ∧ - -r ∈ a.map.target ∩ (a.map.symm ⁻¹' univ)
  simp [m]

theorem action (fit : Collar.Fits S) (g : G) (b : Tip) (U : Tensor) (t r : ℝ) :
    field S b (act g U) t r = field S (g.toAdd.1+b) U t (angle g r) := by
  funext d p
  by_cases m : p ∈ affineDomain
  · obtain ⟨a,k⟩ := arc_at r
    rw [at_site m k,at_site m (target g k),take_action (a:=site b d a) (z:=(t,flat (p,r))) U g (place b d m k),turn,turn_flat]
    rfl
  rw [outside fit m,outside fit m]

theorem reflect (fit : Collar.Fits S) (g : G) (b : Tip) (U : Tensor) (t r : ℝ)
    (k : g.toAdd.2 ≠ 0) :
    slope (field S b (act g U)) t r = -slope (field S (g.toAdd.1+b) U) t (-r) := by
  funext d p
  simp only [slope,action fit,angle,ite_eq_right k,ContinuousLinearEquiv.neg_apply,Pi.neg_apply]
  exact deriv_comp_neg (fun s => field S (g.toAdd.1+b) U t s d p) r

end Ricci5.CapRead
