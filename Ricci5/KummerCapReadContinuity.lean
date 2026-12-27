import Ricci5.KummerCapReadAlong

/-! # Joint continuity on every time prefix in both affine coordinates including the bolt -/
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

def ContinuousData (T : ℝ) (D : Data) : Prop :=
  ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T → ∀ c,
    ContinuousWithinAt (D a c) (slab T) z

theorem Estimates.cont (h : Estimates L α D) (k : Fraction α) (i : ι) :
    ContinuousData (L.time i) (D i) :=
  fun a z m v c => (restrict (h a z m (L.sub i v) c) i).cont k

theorem Model.cont (m : Model T S b R F) (h : ContinuousData s R) (e : s ≤ T)
    {X : Type} [TopologicalSpace X] {A : Set X} {x : X}
    {t r : X → ℝ} {p : X → C2} (j : x ∈ A) (u : MapsTo t A (Icc 0 s))
    (t' : ContinuousWithinAt t A x) (r' : ContinuousWithinAt r A x)
    (p' : ContinuousWithinAt p A x) (d : Bool) :
    ContinuousWithinAt (fun y => F (t y) (r y) d (p y)) A x := by
  have q : MapsTo t A (Icc 0 T) := fun _ k => ⟨(u k).1,(u k).2.trans e⟩
  by_cases l : p x ∈ affineDomain
  · obtain ⟨a,w⟩ := arc_at (r x)
    let C := site b d a
    let ζ := fun y => (t y,flat (p y,r y))
    have g : ContinuousWithinAt ζ A x :=
      t'.prodMk_nhds (flat.continuous.continuousAt.comp_continuousWithinAt
        (f:=fun y => (p y,r y)) (p'.prodMk_nhds r'))
    have z : ContinuousWithinAt (fun y => live (R C) (ζ y)) A x :=
      continuousWithinAt_pi.mpr fun c =>
        (h C (ζ x) (place b d l w) (u j) c).comp (f:=ζ) g (fun _ v => u v)
    have f := ((keep_smooth S).continuous.continuousAt.comp_continuousWithinAt p').smul
      (block.continuous.continuousAt.comp_continuousWithinAt z)
    refine f.congr_of_eventuallyEq ?_ (m.chart _ (q j) a _ w d _ l)
    filter_upwards [self_mem_nhdsWithin,p'.eventually (affineDomain_open.eventually_mem l),
      r'.eventually (a.map.open_target.eventually_mem w)] with y b' c v
    exact m.chart _ (q b') a _ v d _ c
  refine (continuousWithinAt_const (b:=(0:Form C2))).congr_of_eventuallyEq ?_
    ((m.away _ l).self_of_nhds _ (q j) _ d)
  filter_upwards [self_mem_nhdsWithin,p'.eventually (m.away _ l)] with y w g
  exact g _ (q w) _ d

end Ricci5.CapRead
