import Ricci5.KummerCapWriteFive

/-! # Site-independent global extension by zero -/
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

theorem across (s : Fits S) (h : Small S v) (U : Tip → Spin) (m : Good S A P) (n : Good S B P) :
    Across v U A.index B.index (A.plane P.1) (B.plane P.1)
      (fderiv ℂ (A.change B) (A.plane P.1)) := by
  let _ := A.avail
  let _ := B.avail
  obtain ⟨x,e⟩ := A.index.source_rep ((A.source P).mp m.1).1
  obtain ⟨y,f⟩ := B.index.source_rep ((B.source P).mp n.1).1
  have g : A.plane P.1 = x.val := by rw [←e]; exact A.index.chart_param x
  have j : B.plane P.1 = y.val := by rw [←f]; exact B.index.chart_param y
  rw [g,j]
  exact descent s h U A.index B.index x y (e.trans f.symm)
    (e.symm ▸ m.2) (f.symm ▸ n.2)


def raw (A : Site) (v : Spin) (U : Tip → Spin) (p : C2) :=
  embed (localPart v U A.index p)

def install (s : Fits S) (v : Spin) (U : Tip → Spin) (P : FiveManifold) : Fibre :=
  let A := (exists_good s P).choose
  (A.pick P).symm (raw A v U (A.plane P.1))

theorem convert_raw (s : Fits S) (h : Small S v) (U : Tip → Spin)
    (m : Good S A P) (n : Good S B P) :
    assign (A.jac B P) (raw B v U (B.plane P.1)) = raw A v U (A.plane P.1) := by
  have l := across s h U m n
  funext c
  rw [←key_of c,assign_key,←value_e (raw A v U (A.plane P.1)) c.val.1 c.val.2]
  unfold raw
  rw [embed_value (symm _ _ _ _),embed_value (symm _ _ _ _),split_jac m.1 n.1,split_jac m.1 n.1]
  simp only [lateral,flat.symm_apply_apply]
  exact l _ _

theorem extract (s : Fits S) (h : Small S v) (U : Tip → Spin) (m : Good S A P) :
    A.pick P (install s v U P) = raw A v U (A.plane P.1) := by
  let B := (exists_good s P).choose
  have n : Good S B P := (exists_good s P).choose_spec
  unfold install
  dsimp only
  rw [pick_convert m.1 n.1]
  exact convert_raw s h U m n

end Ricci5.CapWrite
