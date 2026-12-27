import Ricci5.KummerCapWriteTransfer

/-! # Hölder estimates for the time-dependent injection coefficients -/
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

omit [FlatShape] in
theorem mild_lateral (k : Fraction α) (z : Y) (T : ℝ) :
    Mild T α Prod.snd z := by
  have l : Mild T α (fun y => HeatGauge.eu.symm y.2) z :=
    Mild.pi (g:=fun i y => HeatGauge.eu.symm y.2 i) fun i =>
      ProductAtlas.mild k (Local.c1 k ((contDiffAt_apply ℝ ℝ i _).comp z
        (HeatGauge.eu.symm.contDiff.contDiffAt.comp z contDiffAt_snd)))
  simpa only [Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using!
    l.comp HeatGauge.eu.contDiff.contDiffAt

def column (d : Bool) (p : Spin × E) : Spin →ₗ[ℝ] Fibre :=
  embed.toLinearMap.comp (insert p.1 d (lateral p.2))

theorem column_smooth (p : Spin × E) (q : Mark.Band p.1) (d : Bool) (u : Spin) (c : J) :
    ContDiffAt ℝ 1 (fun r => column d r u c) p := by
  have l : ContDiffAt ℝ ∞ (fun r : Spin × E => lateral r.2) p :=
    contDiffAt_fst.comp p (flat.symm.contDiff.contDiffAt.comp p contDiffAt_snd)
  have a := smooth_put (F:=Prod.fst) q contDiffAt_fst l u d
  exact (contDiffAt_apply ℝ ℝ c _).comp p
    ((embed.contDiff.contDiffAt.comp p a).of_le (by simp))

theorem cap_bound (h : Transverse.Thin T α f) (k : Fraction α) (m : z ∈ slab T)
    {P : ι → Y → Spin} (v : Transverse.Vector L α P z) (d : Bool) (c : J) :
    Uniform L α (fun i y => column d (period f y,y.2) (P i y) c) z := by
  have r := (h.mild_path k m).prod (mild_lateral k z T)
  have j (i : Fin 3) := (v i).mul (r.comp
    (column_smooth (period f z,z.2) (h.at_point z) d (Spatial.unit i) c)).scalar
  refine (Uniform.total j).congr (Eventually.of_forall fun y i => ?_)
  have e := congrArg (column d (period f y,y.2)) (Spatial.expand (P i y))
  rw [map_sum] at e
  simp only [map_smul] at e
  have t := congrFun e c
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at t
  simp only [Function.comp_apply,mul_comm]
  exact t

end Ricci5.CapWrite
