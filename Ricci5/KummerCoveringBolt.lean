import Ricci5.KummerCoveringStage

/-! # Observation in the cap coordinates with no cutoff error -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

open CapRead (site)

def liftedRadius (r : ℝ) (z : Spin × C2) := radial (z.1,Portal.axes r z.2)

theorem lifted_regular (h : Mark.Band v) (r : ℝ) (q : C2) :
    ContDiffAt ℝ ∞ (liftedRadius r) (v,q) :=
  (cap_radius_smooth h (Portal.axes r q)).comp (v,q)
    (f:=fun z => (z.1,Portal.axes r z.2)) (contDiffAt_fst.prodMk
      ((Portal.axes r).contDiff.contDiffAt.comp _ contDiffAt_snd))

theorem lifted_local (b : Tip) (d : Bool) (v : Spin) (j : radiusSq (Portal.axes r q) < patch) :
    ∀ᶠ z in 𝓝 (v,q), liftedRadius r z = localValue (.cap b d) (z.1,Portal.axes r z.2) := by
  have c : ContinuousAt (fun z : Spin × C2 => radiusSq (Portal.axes r z.2)) (v,q) :=
    radiusSq_continuous.continuousAt.comp
      ((Portal.axes r).continuous.continuousAt.comp continuousAt_snd)
  filter_upwards [c.eventually (gt_mem_nhds j)] with z i
  simp only [localValue,CapRead.full fits (le_of_lt i),one_mul,liftedRadius]

theorem lifted_scale (k : 0 < r) (v : Spin) (q : C2) :
    liftedRadius r (r^2 • v,r • q) = r * radial (v,q) := by
  have a : 0 ≤ magnitudeSq v + fibreSquare q := by
    rw [magnitudeSq_eq]
    exact add_nonneg (by positivity) (fibreSquare_nonneg _)
  have s (x : C2) : fibreSquare x = radiusSq x^2 := (radiusSq_square x).symm
  unfold liftedRadius radial
  simp only [Portal.scales k,magnitudeSq_scale]
  rw [←root_scale k _ a,s,s,CapScale.dilate_radius]
  congr 1
  ring

variable {u u' : Stroke}

theorem zoom_bolt (hu : Mark.Band u.value) (hv : Mark.Band u'.value)
    (k : 0 < r) (e : Magnify.Related r (r^2) u u') (d : Bool) (q : C2) (M : Form Room) :
    price (Meridian.patch d) radial u' q M =
      r * price (Portal.pulled r d) (liftedRadius r) u (r • q) M :=
  scale_price (Portal.match_cap hv k d q) e (Meridian.patch_sound hv q d).regular
    (Portal.sound hu k d _).regular (cap_radius_smooth hv q) (lifted_regular hu r _)
    (Eventually.of_forall fun z => (lifted_scale k z.1 z.2).symm) M

theorem bolt_view (h : Active a U V) (k : 0 < r) (m : t ∈ Icc 0 a.T)
    (j : radiusSq (Portal.axes r (lateral x)) < patch)
    (l₀ : radiusSq (Portal.axes r (lateral x)) <
      64 * Mark.scale (Rhythm.line L a.l a.H t (height x)).value) (b : Tip) (d : Bool) :
    View a U t (Flux.lifted r b d x)
      (liftedRadius r ((Rhythm.line L a.l a.H t (height x)).value,lateral x))
      (price (Portal.pulled r d) (liftedRadius r) (Rhythm.line L a.l a.H t (height x))
        (lateral x) (decode (live (CapLens.carry r b d U) (t,x)))) := by
  have f := CapLens.tangent k x
  have y : lateral (CapLens.frame r x) ∈ affineDomain := by
    rw [f.1]
    exact CapRead.inside fits (le_trans j.le (by linarith [fits.pos]))
  obtain ⟨o,e⟩ := arc_at (height (CapLens.frame r x))
  have n := CapLens.at_site y e b d
  have g : CapLens.frame r x ∈ BaseMetric.domain patch (site b d o) :=
    ⟨n,(site b d o).chart.map_target n,mem_univ _⟩
  have u := h.reads _ (t,CapLens.frame r x) g m
  simp only [f.2] at u
  have q := h.band (t,x) m
  have w₀ := change_price (Portal.bridge k x) (CapLens.transports k y e U)
    (Portal.fits_cap q k d b j l₀) (h.cap k b d m j l₀).toReady u.toReady
    (lifted_regular q r _) (local_smooth (.cap b d) q _) (lifted_local b d _ j)
  rw [Flux.lifted,← CapRead.realPoint_eq b d o,BaseMetric.split]
  refine ⟨site b d o,⟨(site b d o).chart.map_target n,mem_univ _⟩,?_,?_⟩
  · rw [radiusAt,phaseAt,(site b d o).chart.right_inv n,f.2,f.1]
    rfl
  rw [billAt,phaseAt,(site b d o).chart.right_inv n,f.2]
  exact w₀.symm

end Ricci5.Covering
