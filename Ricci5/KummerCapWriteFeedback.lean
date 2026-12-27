import Ricci5.KummerCapWriteReaction
import Ricci5.KummerBaseMetricHeat

/-! # Linearity and boundedness of the geometric nonlocal term -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.Forms Kummer.AxisHeat
variable {U V : Tip → Spin}

open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack value_stack)
open Collar (Fits)
variable {M : Form C2} {x y : E} {T α t : ℝ} {z : Y} {P Q : FiveManifold}
  {A B : Site} {c : J}

open ProductAtlas.Site
open BaseMetric (Good exists_good split_jac lateral_at Path period domain)
variable {f : BaseMetric.Path} {H K : Tip → BaseMetric.Path} {W : Tensor}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {D : ι → Tensor} {R : ι → Tip → BaseMetric.Path}

theorem feedback (s : Fits S) (h : Ready S T α f) (k : Fraction α) (p : 0 < T)
    (l : Admissible T α W) : LinearFeedback l.atlas.atlas (reaction s f T) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ι L D q
    exact output s h k (bounded s h k p (CapRead.of_family l q)) l
  · intro U V a b y m
    have d := CapRead.good ((strong_iff l k).mp a) k
    have e := CapRead.good ((strong_iff l k).mp b) k
    have g : (fun i => shifts f T S (U-V) i y.1 y.2.2) =
        (fun i => shifts f T S U i y.1 y.2.2) - fun i => shifts f T S V i y.1 y.2.2 := by
      funext i
      simp only [shifts,Pi.neg_apply,Pi.sub_apply,CapRead.moment_sub s d e m.1 h.toThin,neg_sub_neg,
        neg_sub]
    simp only [reaction,send,Pi.sub_apply,g,map_sub]
  intro U a r y m
  have d := CapRead.good ((strong_iff l k).mp a) k
  have g : (fun i => shifts f T S (r • U) i y.1 y.2.2) =
      r • fun i => shifts f T S U i y.1 y.2.2 := by
    funext i
    simp only [shifts,Pi.neg_apply,Pi.smul_apply,CapRead.moment_scale s d m.1 h.toThin,smul_neg]
  simp only [reaction,send,Pi.smul_apply,g,map_smul]

end Ricci5.CapWrite
