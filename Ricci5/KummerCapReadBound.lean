import Ricci5.KummerCapReadMoment

/-! # Uniform Hölder bounds for the actual geometric feedback reader -/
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

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

omit [FlatShape] in
theorem axial_eq {f : ℝ → ℝ → ℝ} {V : Field} (k : ∀ x, V (t,x) = f t (height x))
    (u : SpatialAt V (t,x)) :
    deriv (f t) (height x) = ds 0 V (t,x) := by
  have g : HasDerivAt (fun r => V (t,flat (lateral x,r))) (ds 0 V (t,x)) (height x) := by
    have e := BaseMetric.split x
    have a : SpatialAt V (t,flat (lateral x,height x)) := by rwa [e]
    have h := vertical_rate a
    rwa [e] at h
  simpa only [k,height,flat.symm_apply_apply] using g.deriv

omit [FlatShape] in
theorem size_eq (h : Transverse.Thin T α P₀) (k : Fraction α) (u : 0 < T) (m : z ∈ slab T) :
    deriv (area P₀ z.1) (height z.2) = ds 0 (Transverse.size P₀) z ∧
    deriv (deriv (area P₀ z.1)) (height z.2) = ds 0 (ds 0 (Transverse.size P₀)) z := by
  have b (x : E) : deriv (area P₀ z.1) (height x) = ds 0 (Transverse.size P₀) (z.1,x) :=
    axial_eq (f:=area P₀) (fun _ => rfl)
      ((h.regular_size k u (z:=(z.1,x)) m).value.near.self_of_nhdsWithin m)
  exact ⟨b _,axial_eq (f:=fun t => deriv (area P₀ t)) (fun x => (b x).symm)
    (((h.regular_size k u m).space 0).near.self_of_nhdsWithin m)⟩

theorem read_eq (h : Transverse.Thin T α P₀) (fit : Collar.Fits S) (k : Fraction α)
    (u : 0 < T) (m : z ∈ slab T) (b : Tip) (U : Tensor) :
    moment P₀ T S U b z.1 (Circle.exp (height z.2)) =
    Transverse.shift P₀ T (lift (field S b U)) (lift (slope (field S b U))) z := by
  rw [moment_exp fit,atLift,(size_eq h k u m).2,(size_eq h k u m).1]
  rfl

theorem FirstData.bound (v : FirstData L α W) (h : Transverse.Thin T α P₀) (fit : Collar.Fits S)
    (k : Fraction α) (u : 0 < T) (m : z ∈ slab T) (b : Tip) :
    Transverse.Vector L α (fun a y => moment P₀ T S (W a) b y.1 (Circle.exp (height y.2))) z := by
  have e := Transverse.shift_bound h k u m (v.body h fit k u m b) (v.tangent h fit k u m b)
  intro i
  refine (e i).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y l
  exact fun a => congrFun (read_eq h fit k u l b (W a)).symm i

end Ricci5.CapRead
