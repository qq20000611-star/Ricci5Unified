import Ricci5.KummerOrbitHarmonicCover
import Ricci5.KummerOrbitModeLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instHarmonicSmoothTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R G : ℝ} {ι : Type} [Fintype ι]
    {S : Set Labels} {t : Labels → ModeSlice P R} {b : ι → ModeSite}

/-- On a finite cover the harmonic representative varies smoothly as a tuple
of local L² forms, with all fields read in the fixed atlas. -/
theorem windows_harmonic_smooth (op : IsOpen S) (gp : 0 < G)
    (cov : ∀ y, ∃ i, y ∈ (b i).window)
    (act : ∀ i, ∀ u ∈ S, (b i).active (t u).M)
    (reg : ∀ i, (b i).smoothTriple t S)
    (bd : ∀ u ∈ S, WindowControl b (t u) G)
    (a : Tip) (mom : ContDiffOn ℝ ∞ (fun u => (t u).M.seedMoment (t u).A (t u).seq a) S) :
    ∃ X : Labels → WindowForms b, ContDiffOn ℝ ∞ X S ∧
      ∀ u, ∀ i, (b i).stores (t u).M ((t u).harmonic a) (X u i) := by
  let _ := two_finite
  let _ := FiniteDimensional.complete ℝ Two
  obtain ⟨B,regB,read⟩ := windows_smooth_operator op act reg
  choose X hx using fun u i => (b i).store_harmonic (t u) a
  let g : Labels → WindowRows b := fun u i => Lp.const 2 (b i).windowMeasure
    ((t u).M.seedMoment (t u).A (t u).seq a)
  have dg : ContDiffOn ℝ ∞ g S := by
    apply contDiffOn_pi.mpr
    intro i
    exact (Lp.constL (E:=Period) 2 (b i).windowMeasure ℝ).contDiff.comp_contDiffOn mom
  have eq (u) (hu : u ∈ S) : B u (X u) = g u := by
    funext i
    apply Lp.ext
    filter_upwards [read u hu _ _ (hx u) i,ae_restrict_of_ae ((t u).harmonic_rows a),
      Lp.coeFn_const 2 (b i).windowMeasure ((t u).M.seedMoment (t u).A (t u).seq a)] with y h k e
    exact h.trans (k.trans e.symm)
  let K := windowSpan b (t 0) a
  have mem (u) : X u - X 0 ∈ K := by
    refine ⟨_,(t u).harmonic_mem (t 0) a,?_⟩
    intro i
    exact ((hx u i).change ((t u).same_atlas (t 0))).sub (hx 0 i)
  have low (u) (hu : u ∈ S) : ∀ z ∈ K, ‖z‖ ≤ windowConstant ι G * ‖B u z‖ := by
    rintro z ⟨V,hV,hz⟩
    have store (i) := (hz i).change ((t 0).same_atlas (t u))
    exact window_lower cov gp (bd u hu) hV z (B u z) store (read u hu V z store)
  have cp : 0 < windowConstant ι G := by unfold windowConstant; positivity
  exact ⟨X,mode_affine_lift op cp regB dg eq (X 0) (fun u _ => mem u) low,hx⟩


def SmoothHarmonicWindow (t : Labels → ModeSlice P R) (S : Set Labels) (w : ModeSite) : Prop :=
  ∀ a : Tip, ∃ X : Labels → w.formsL2, ContDiffOn ℝ ∞ X S ∧
    ∀ u, w.stores (t u).M ((t u).harmonic a) (X u)

variable {m D : ℝ}
attribute [local instance] ScaleChart.inst

theorem scale_harmonic_smooth (op : IsOpen S) (mp : 0 < m)
    (sites : ∀ y, ∃ z : ScaleChart m D, z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y)
    (band : ∀ u ∈ S, (t u).inBand m D)
    (reg : ∀ z : ScaleChart m D, z.a = R^8 → z.M.atlas = P → z.site.smoothTriple t S)
    (mom : ∀ a, ContDiffOn ℝ ∞ (fun u => (t u).M.seedMoment (t u).A (t u).seq a) S)
    (w : ScaleChart m D) (hw : w.a = R^8) (aw : w.M.atlas = P) :
    SmoothHarmonicWindow t S w.site := by
  classical
  let Z := {z : ScaleChart m D // z.a = R^8 ∧ z.M.atlas = P}
  let U := fun z : Z => z.val.site.window
  have cov : (univ : Set Resolved) ⊆ ⋃ z, U z := by
    intro y _
    obtain ⟨z,ha,hm,rfl⟩ := sites y
    refine mem_iUnion.mpr ⟨⟨z,ha,hm⟩,?_⟩
    exact z.site_zero ▸ z.site.window_zero
  obtain ⟨L,hL⟩ := isCompact_univ.elim_finite_subcover U
    (fun z => z.val.site.open_window) cov
  let A := insert (⟨w,hw,aw⟩ : Z) L
  let f := fun i : ↥A => i.val.val.site
  have cover (y) : ∃ i, y ∈ (f i).window := by
    obtain ⟨z,hz,k⟩ := mem_iUnion₂.mp (hL (mem_univ y))
    exact ⟨⟨z,Finset.mem_insert_of_mem hz⟩,k⟩
  have r (i : ↥A) := reg i.val.val i.val.property.1 i.val.property.2
  obtain ⟨H,hp,control⟩ := ScaleChart.field_control mp D
  have reuse (i : ↥A) (u) (hu : u ∈ S) :
      ∃ z : ScaleChart m D, z.M = (t u).M ∧ z.site = f i := by
    obtain ⟨z,k,l,_⟩ := i.val.val.reuse (t u) i.val.property.1 i.val.property.2 (band u hu)
    exact ⟨z,k,l⟩
  have act (i) (u) (hu : u ∈ S) : (f i).active (t u).M := by
    obtain ⟨z,h,k⟩ := reuse i u hu
    rw [←k,←h]
    exact z.active
  have bd (u) (hu : u ∈ S) : WindowControl f (t u) H := by
    intro i V y hy
    obtain ⟨z,h,k⟩ := reuse i u hu
    have a := (f i).window_region hy
    have q := control z V ((f i).coord y) a.2
    rw [k,h,(f i).point_coord a] at q
    exact q
  intro a
  obtain ⟨X,cx,hx⟩ := windows_harmonic_smooth op hp cover act r bd a (mom a)
  let j : ↥A := ⟨⟨w,hw,aw⟩,Finset.mem_insert_self _ _⟩
  exact ⟨fun u => X u j,contDiffOn_pi.mp cx j,fun u => hx u j⟩

end Ricci5.Kummer.Forms.IndependentMarking
