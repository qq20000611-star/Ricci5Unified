import Ricci5.KummerCapWriteRecover
import Ricci5.KummerBaseMetricSymmetric

/-! # Uniform Hölder feedback transfers through arbitrary product atlas charts -/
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
theorem expand (h : Fibre) : (∑ d, h d • (Pi.single d 1 : Fibre)) = h := by
  funext c
  simp [Finset.sum_apply,Pi.single_apply]

theorem transfer (s : Fits S) (k : Fraction α)
    (g : ∀ (A : Site) (z : Y), z.2 ∈ domain S A → z ∈ slab T →
      ∀ c, Uniform L α (fun i => A.take (D i) c) z)
    (m : z.2 ∈ A.chart.target) (e : z ∈ slab T) (c : J) :
    Uniform L α (fun i => A.take (D i) c) z := by
  obtain ⟨B,n⟩ := exists_good s (A.chart.symm z.2)
  have d := Site.smooth m n.1
  let F (y : Y) := fderiv ℝ (A.convert B) y.2
  have l : ContDiffAt ℝ ∞ F z := (d.fderiv_right (m:=∞) (by simp)).comp z contDiffAt_snd
  have v (j : J) := ((g B (change (A.convert B) z) (BaseMetric.domain_mem n) e j).comp
    (d.of_le (by norm_num))).mul (Local.c1 k
      ((assign_smooth (M:=fun _ => Pi.single j 1) l contDiffAt_const c).of_le (by simp)))
  refine (Uniform.total v).congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (continuousAt_snd.eventually (A.chart.open_target.mem_nhds m)),
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually ((A.chart.continuousAt_symm m).eventually
      (B.chart.open_source.mem_nhds n.1)))] with y i j u
  have o := BaseMetric.between i j (D u) y.1
  have a := congrArg (assign (F y)) (expand (live (B.take (D u)) (change (A.convert B) y)))
  rw [map_sum] at a
  simp only [map_smul] at a
  have b := congrFun (a.trans o.symm) c
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using! b

end Ricci5.CapWrite
