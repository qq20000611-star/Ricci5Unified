import Ricci5.KummerAtlasHeatInsert

/-! # Support and exact action of the error columns -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

open Metric
variable {S : Atlas X J T α}

namespace Patch
variable (v : Patch S B) {p : ℝ × X}

open scoped Classical

variable [Fintype J]

def lead (V : Tower) (z : Y) :=
  P V z - ∑ i, ∑ j, v.excess i j z * V [some i,some j] z

def coeff (c : J) (o : Dir) (d : J) :=
  v.a.q.offset T (v.basis c) d o

def output (c : J) (o : Dir) := v.push (v.coeff c o)

def error (c : J) (V : Tower) (p : ℝ × X) : J → ℝ :=
  ∑ o, V (trunc o) (v.a.map p) • v.output c o p

theorem coeff_zero (c : J) (o : Dir) (d : J) (h : z ∉ v.piece) :
    v.coeff c o d z = 0 :=
  v.a.q.offset_zero (fun e => v.basis_zero c e h) d o

theorem coeff_local (c : J) (o : Dir) (d : J) (k : Fraction α)
    (t : 0 < T) (w : z ∈ v.a.map.target) (l : z ∈ slab T) :
    Local T α (v.coeff c o d) z :=
  (S.regular _ v.frame _ w l).offset k t (v.basis_smooth c) d o

theorem output_zero (c : J) (o : Dir) (h : p ∉ v.carrier) :
    v.output c o p = 0 := v.push_zero (fun _ w d => v.coeff_zero c o d w) h

theorem error_zero (c : J) (h : p ∉ v.carrier) : v.error c V p = 0 := by
  simp [error,fun o => v.output_zero c o h]

theorem read_error (c d : J) (h : p ∈ v.a.map.source) :
    v.a.pick p.2 (v.error c V p) d =
      ∑ o, v.coeff c o d (v.a.map p) * V (trunc o) (v.a.map p) := by
  simp [error,output,v.push_at h,Finset.sum_apply,mul_comm]

omit [Fintype J] in
theorem lead_eq (k : Fraction α) (t : 0 < T) (a : z ∈ slab T) (w : z ∈ v.piece)
    (f : Par T V 2 α M) (n : 0 ≤ M) :
    v.a.q.principal T (V []) z = v.lead V z := by
  simp only [v.a.q.principal_eq k f n t a,Coeff.correction,lead,excess,v.retain w,one_mul]

theorem own (c : J) (k : Fraction α) (t : 0 < T) (a : p ∈ zone T X) (w : p ∈ v.carrier)
    (f : Par T V 2 α M) (n : 0 ≤ M) :
    At T v.a (v.atom c (V [])) p ∧
    v.a.op T (v.atom c (V [])) p = v.atom c (v.lead V) p + v.error c V p := by
  obtain ⟨i,l⟩ := v.carrier_mem w
  have o := v.a.time.mpr a
  have b (d) : Smooth T (v.basis c d) (v.a.map p) :=
    Smooth.of_c2 ((v.basis_smooth c d).contDiffAt.of_le (by simp))
  have g := Tower.smooth k f n o
  have r := v.recover i (fun d => v.basis c d * V [])
  refine ⟨fun d => ((b d).mul g).congr (r d),?_⟩
  apply (v.a.pick p.2).injective
  rw [Frame.op,LinearEquiv.apply_symm_apply,map_add,atom,atom,v.push_at i,LinearEquiv.apply_symm_apply]
  funext d
  rw [Pi.add_apply,v.read_error c d i]
  have j (o' : Dir) : first o' (V []) (v.a.map p) = V (trunc o') (v.a.map p) := by
    cases o' with
    | none => rfl
    | some m => exact Tower.ds_eq k f n m (by decide) o
  rw [v.a.q.act_congr r d,v.a.q.act_mul b g t o,v.lead_eq k t o l f n]
  simp only [j,coeff,Pi.mul_apply]

end Patch

end Ricci5.AtlasHeat
