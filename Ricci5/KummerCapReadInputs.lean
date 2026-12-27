import Ricci5.KummerCapReadContinuity
import Ricci5.KummerCapReadTangent
import Ricci5.KummerCapReadTime

/-! # Input regularity for material integration on every active prefix -/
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

theorem Model.eligible (m : Model T S b R F) (h : ContinuousData s R) (e : s ≤ T)
    (t' : t ∈ Icc 0 s) (a : BoltFrame.Match (F t r)) : Transverse.Eligible (F t r) := by
  refine ⟨a,fun d => continuousOn_univ.mp ?_⟩
  intro p j
  exact m.cont h e (t:=fun _ => t) (r:=fun _ => r) (p:=id) j (fun _ _ => t')
    continuousWithinAt_const continuousWithinAt_const continuousWithinAt_id d

theorem Estimates.input (h : Estimates L α D) (k : Fraction α)
    (g : ∀ l, Model T S b (D l) (H l))
    (m : ∀ l, ∀ t ∈ Icc 0 T, ∀ r, BoltFrame.Match (H l t r)) :
    ∀ a, y ∈ slab (L.time a) → Transverse.Input (lift (H a) y) := by
  intro a v
  have t := (g a).eligible (h.cont k a) (L.mem a).2 v (m a _ (L.sub a v) (height y.2))
  exact ⟨t.1,Transverse.opened (t.2 false)⟩

theorem Estimates.tested {P₀ : BaseMetric.Path} (h : Estimates L α D)
    (p : Transverse.Thin T α P₀) (s : Collar.Fits S) (k : Fraction α) (e : 0 < T)
    (u : z ∈ slab T) (g : ∀ l, Model T S b (D l) (H l))
    (m : ∀ l, ∀ t ∈ Icc 0 T, ∀ r, BoltFrame.Match (H l t r)) :
    Transverse.Tested L α (Transverse.size P₀) (fun a => lift (H a)) z :=
  p.tested k e u (h.control u g s) (Eventually.of_forall fun _ => h.input k g m)

end Ricci5.CapRead
