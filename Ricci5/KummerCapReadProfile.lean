import Ricci5.KummerCapReadMatch

/-! # Local descriptions for values, spatial derivatives, and time derivatives -/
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

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

abbrev View := ℝ → ℝ → Bool → C2 → Form C2
abbrev Data := Site → J → Field

def views (W : Tensor) : Data := fun a => a.take W
def axial (D : Data) : Data := fun a c => ds 0 (D a c)
def temporal (T : ℝ) (D : Data) : Data := fun a c => rate T (D a c)
def slope (H : View) : View := fun t r d p => deriv (fun s => H t s d p) r
def speed (H : View) : View := fun t r d p => deriv (fun u => H u r d p) t
def lift (H : View) (y : Y) := H y.1 (height y.2)

structure Model (T S : ℝ) (b : Tip) (D : Data) (H : View) : Prop where
  chart : ∀ t ∈ Icc 0 T, ∀ a : Arc, ∀ r ∈ a.map.target, ∀ d, ∀ p ∈ affineDomain,
    H t r d p = keep S p • block (live (D (site b d a)) (t,flat (p,r)))
  away : ∀ p, p ∉ affineDomain → ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 T, ∀ r d, H t r d q = 0

theorem model (u : Collar.Fits S) (T : ℝ) (b : Tip) (W : Tensor) :
    Model T S b (views W) (field S b W) where
  chart t _ a r m d _ k := at_site k m _ _ _ _ _
  away _ k := (off u k).mono fun q m t _ r d => by rw [field,m,zero_smul]

omit [FlatShape] in
theorem change_angle (p : C2) (r : ℝ) :
    HasDerivAt (fun s : ℝ => flat (p,s)) (e 0) r := by
  have q : flat (0,1) = e 0 := by
    rw [← HeatGauge.eu_axis]
    apply congrArg HeatGauge.eu
    funext i
    fin_cases i <;> rfl
  rw [←q]
  exact flat.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r p).prodMk (hasDerivAt_id' r))

omit [FlatShape] in
theorem vertical_rate {F : Field} (m : SpatialAt F (t,flat (p,r))) :
    HasDerivAt (fun s => F (t,flat (p,s))) (ds 0 F (t,flat (p,r))) r :=
  by
    change DifferentiableAt ℝ (slice F t) (flat (p,r)) at m
    have e := m.hasFDerivAt.comp_hasDerivAt r (change_angle p r)
    exact e

end Ricci5.CapRead
