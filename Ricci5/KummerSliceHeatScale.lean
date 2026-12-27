import Ricci5.KummerSliceHeatFinite

/-! # Homogeneity of the bundle equation on strong sections -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

variable {X J : Type} [TopologicalSpace X] [Fintype J] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

variable {v : Section X J} {r : ℝ}

omit [Fintype J] in
theorem view_scale (a : Frame X J) (r : ℝ) (v : Section X J) :
    a.view (r • v) = fun i => (fun _ => r) * a.view v i := by
  funext i y
  simp [Frame.view]

theorem act_scale (q : Coeff J) {V : J → Field} (v : ∀ i, Smooth T (V i) z)
    (c : J) (r : ℝ) (t : 0 < T) (m : z ∈ slab T) :
    q.act T (fun i => (fun _ => r) * V i) c z = r * q.act T V c z := by
  have d : Smooth T (fun _ => r) z := Smooth.const r
  have a (i : Ix) : ds i (fun _ => r) = 0 := by
    funext y
    simp [ds,show slice (fun _ => r) y.1 = (fun _ => r) from rfl]
  have b : rate T (fun _ => r) z = 0 := by simp [rate]
  simp only [Coeff.act,Coeff.principal,Coeff.contract,Pi.mul_apply,d.rate_mul (v _) t m,
    d.d2_mul (v _),d.ds_mul (v _),b,a,ds_zero,Pi.zero_apply,zero_mul,
    add_zero,zero_add,mul_sub,mul_add,Finset.mul_sum,mul_left_comm r]

theorem op_scale (t : 0 < T) (j : p ∈ zone T X) (v : Section X J)
    (e : At T a v p) (r : ℝ) : a.op T (r • v) p = r • a.op T v p := by
  rw [Frame.op,Frame.op,view_scale,← map_smul]
  exact congrArg _ (funext fun c => act_scale _ e c r t (a.time.mpr j))

omit [Fintype J] in
theorem strong_scale (t : 0 < T) (h : Strong S v) (r : ℝ) : Strong S (r • v) := by
  intro a i p j b d
  rw [view_scale]
  exact (Second.const r).mul (h a i p j b d) t

omit [Fintype J] in
theorem strong_add {w : Section X J} (t : 0 < T) (h : Strong S v) (g : Strong S w) :
    Strong S (v+w) := by
  intro a i p j b d
  rw [Frame.view_add]
  exact (h a i p j b d).add (g a i p j b d) t

omit [Fintype J] in
theorem LinearFeedback.add {R : Section X J → Section X J} {w : Section X J}
    (b : LinearFeedback S R) (t : 0 < T) (h : Strong S v) (g : Strong S w) :
    EqOn (R (v+w)) (R v + R w) (zone T X) := by
  intro p m
  have e := b.sub h (strong_scale t g (-1)) m
  rw [Pi.sub_apply,b.scale _ g (-1) m,←Pi.sub_apply] at e
  simpa only [neg_one_smul,sub_neg_eq_add] using e

end Ricci5.SliceHeat
