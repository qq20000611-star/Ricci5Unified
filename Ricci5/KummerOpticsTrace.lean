import Ricci5.KummerOpticsRead
import Ricci5.KummerOpticsInitial

/-! # Trace on the actual weighted charts meeting the initial slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

open Lens (zoom inspect)

theorem zero_carry (h : ∀ P, U (0,P) = 0) (r : ℝ) (u : Tip) (d : Bool) (x : E) (j : J) :
    carry r u d U j (0,x) = 0 := by
  change live (carry r u d U) (0,x) j = 0
  rw [carry_at]
  have e : live (slice u d U) (change (CapLens.frame r) (0,x)) = 0 := by
    funext k
    change slice u d U k (0,CapLens.frame r x) = 0
    simp only [CapLens.slice,h,map_zero,Pi.zero_apply]
  rw [e,map_zero,Pi.zero_apply]

theorem zero_ext (h : ∀ P, U (0,P) = 0) (x : E) (j : J) :
    Outside.component U j (0,x) = 0 := by
  change (if 0 < Outside.ρ x then Outside.frame x (U (0,Outside.project x)) j else 0) = _
  simp [h]

theorem trace (h : ∀ P, U (0,P) = 0) (q : RingAt a) (k : (chart c q).initial = true)
    (x : E) (j : J) : (chart c q).view U j (0,x) = 0 := by
  rcases q with q|q
  · have e : q.shift = 0 := Admits.begins k
    change q.gain c * Outside.component U j ((zoom q.shift q.radius q.x).act (0,x)) = 0
    simp only [zoom,Lens.Map.act,Lens.Map.clock,e,mul_zero,add_zero,zero_ext h]
  have e : q.shift = 0 := Admits.begins k
  change q.gain c * carry q.mass q.b q.d U j ((zoom q.shift q.radius q.origin).act (0,x)) = 0
  simp only [zoom,Lens.Map.act,Lens.Map.clock,e,mul_zero,add_zero,zero_carry h]

end Ricci5.Optics
