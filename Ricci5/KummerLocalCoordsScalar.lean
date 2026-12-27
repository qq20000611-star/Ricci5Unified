import Ricci5.KummerHeatChangeExists

/-! # A bounded scalar inverse with specified spatial drift -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

def evolution (T : ℝ) (q : Coeff J) (b : Ix → Field) :=
  (fun U => localize T (mainRow (fun _ : Unit => q.excess) U)) +
    drift T (fun _ : Unit => b) (fun _ _ => id) (fun _ _ => ()) (fun _ i => some i)

def expression (q : Coeff J) (b : Ix → Field) (V : Tower) (z : Y) :=
  (∑ i, ∑ j, q.excess i j z * V [some i,some j] z) + ∑ j, b j z * V [some j] z

theorem evolution_eq (q : Coeff J) (b : Ix → Field) (U : Unit → Tower)
    (m : z ∈ slab T) :
    evolution T q b U () z = expression q b (U ()) z := by
  simp only [evolution,drift,Pi.add_apply,localize,ext_eq _ m]; rfl

structure Global (T α B : ℝ) (q : Coeff J) (b : Ix → Field) : Prop where
  frac : Fraction α
  bound : 0 < B
  time : 0 ≤ T
  horizon : T ≤ B^2
  small : Upgrade.Small T α B q
  lower : ∀ j, Good T α (b j)

theorem Global.inverse (g : Global T α B q b) : Solvable T α (evolution T q b) := by
  have k : Frozen T α B (fun _ : Unit => q.excess) := fun _ => g.small
  exact k.inverse g.frac g.time g.bound g.horizon
    (lower_drift (b:=fun _ : Unit => b) (g:=fun _ _ => id) g.frac
      (fun _ => g.lower) (fun _ _ => ()) (fun _ i => some i))

theorem shrink (e : t ≤ T) : slab t ⊆ slab T := fun _ d => ⟨d.1,d.2.trans e⟩

theorem restrict_good (e : t ≤ T) (a : Good T α F) : Good t α F := by
  obtain ⟨S,u,c,d⟩ := a
  refine ⟨S ∩ slab t,⟨inter_subset_right,fun y h l => ⟨u.2 y (shrink e h) l,h⟩⟩,
    c.inter_right (isClosed_Icc.preimage continuous_fst),fun y h => ⟨?_,contDiffAt_id⟩⟩
  obtain ⟨D,a,M,b,f,g⟩ := (d y h.1).1
  exact ⟨D,nhdsWithin_mono _ (shrink e) a,M,b,f,g⟩

theorem Global.cut (g : Global T α B q b) (m : t ∈ Icc 0 T) : Global t α B q b :=
  ⟨g.frac,g.bound,m.1,m.2.trans g.horizon,
    fun i j => ⟨restrict_good m.2 (g.small i j).1,(g.small i j).2.restrict (shrink m.2)⟩,
    fun i => restrict_good m.2 (g.lower i)⟩

end Ricci5.LocalCoords
