import Ricci5.KummerOrbitGridFields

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
local instance instGridTripleTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D G W : ℝ}
    {s : Labels → ModeSlice P R} {S : Set Labels} {B : ℕ → ℝ}
    {u : Labels} {l : List ModeIncrement} {b : ModeSite}

theorem ModeGrid.congr {E : Type} [AddCommGroup E] [Module ℝ E] {f g : Labels → E}
    (grid : ModeGrid S l u) (eq : EqOn f g S) : modeDelta l f u = modeDelta l g u := by
  induction l generalizing S f g with
  | nil => exact eq grid.base
  | cons w l ih =>
    apply ih (S:=w.domain S) (f:=w.diff f) (g:=w.diff g) grid
    intro x hx
    rw [ModeIncrement.diff,ModeIncrement.diff,eq hx.1,eq hx.2]

def gridTripleCost (B : ℕ → ℝ) (G : ℝ) (n : ℕ) :=
  (2 * bilinearSize axisCross * B n)^2 * G

theorem SiteJetBound.triple_energy (h : SiteJetBound ModeSlice.onSite s S m D B)
    (op : IsOpen S) (cv : Convex ℝ S) (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ S, (s v).inBand m D)
    (grid : ModeGrid S l u) (n : ℕ) (len : l.length ≤ n) (j : Fin 3) (y : Resolved) :
    (s u).energy (modeDelta l (fun x => (s x).triple j) u) y ≤ gridTripleCost B G n := by
  let t := s u
  let U := modeDelta l (fun x => (s x).triple j) u
  have b (V : Resolved → Two) :
      (t.M.modePairing U V y)^2 ≤ gridTripleCost B G n * t.energy V y := by
    let L : (Resolved → Two) →ₗ[ℝ] ℝ :=
      { toFun := fun X => t.M.modePairing X V y
        map_add' := fun _ _ => framePair_add _ _ _ _
        map_smul' := fun _ _ => framePair_smul _ _ _ _ }
    let f := fun w => t.M.modePairing ((s w).triple j) V y
    have k (a) (ha : a ∈ S) := h.test_jet (Y:=ModeSlice.triple)
      (fun w z q hm j V => w.test_chart z q hm j V) g bp t (band u grid.base) ha y j V
    have d : ContDiffOn ℝ ∞ f S := fun a ha => (k a ha).1.contDiffWithinAt
    have ep := t.energy_nonneg V y
    have bp' := bp n
    have c := bilinearSize_nonneg axisCross
    have z := modeDelta_bound op cv d
      (K:=2 * bilinearSize axisCross * B n * Real.sqrt (G * t.energy V y))
      (by positivity) grid (fun a ha p sh le => (k a ha).2 n p sh (le.le.trans len))
    change ‖modeDelta l (L ∘ (fun x => (s x).triple j)) u‖ ≤ _ at z
    rw [modeDelta_linear,Real.norm_eq_abs] at z
    have r := pow_le_pow_left₀ (abs_nonneg _) z 2
    rw [sq_abs,mul_pow (2 * _ * _),Real.sq_sqrt (by positivity),←mul_assoc] at r
    exact r
  rcases t.energy_dual b with z | z
  · exact z
  · change t.energy U y ≤ _
    rw [z]
    unfold gridTripleCost
    positivity

theorem SiteJetBound.local_triple (h : SiteJetBound ModeSlice.onSite s S m D B)
    (op : IsOpen S) (cv : Convex ℝ S) (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ S, (s v).inBand m D)
    (wp : 0 < W) (ctrl : ∀ v ∈ S, b.controls (s v) W) (act : ∀ v ∈ S, b.active (s v).M)
    (grid : ModeGrid S l u) (n : ℕ) (len : l.length ≤ n)
    (j : Fin 3) {x : C2} (hx : x ∈ modeBall) :
    ‖modeDelta l (fun v => b.familyFrame s v x j) u‖ ≤ Real.sqrt (W * gridTripleCost B G n) := by
  let t := s u
  let L : (Resolved → Two) →ₗ[ℝ] Two :=
    { toFun := fun X => b.read t.M X x
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun a V => map_smul (t.M.zoomPull b.i b.o b.r b.t x) a (V (b.point x)) }
  have e : EqOn (fun v => b.familyFrame s v x j) (L ∘ fun v => (s v).triple j) S := by
    intro v hv
    change _ = b.read t.M ((s v).triple j) x
    rw [b.read_same (t.same_atlas (s v))]
    exact ((s v).sol.zoom_fundamental (act v hv hx) j).symm
  rw [grid.congr e,modeDelta_linear]
  exact Real.le_sqrt_of_sq_le ((ctrl u grid.base _ x hx).trans (mul_le_mul_of_nonneg_left
    (h.triple_energy op cv bp gp g band grid n len j (b.point x)) wp.le))

end Ricci5.Kummer.Forms.IndependentMarking
