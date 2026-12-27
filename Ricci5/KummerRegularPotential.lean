import Ricci5.KummerCovectorLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The primitive descends through the lattice and the two-sheeted quotient. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open Hopf FibreWeight
open private mk_neg from Ricci5.KummerTorusWeightLimit

theorem primitive_invariant {a : RealCovector} {f : C2 → ℝ}
    (hf : PrimitiveOn (liftedOne a) freeCover f) {x z : C2} (hx : x ∈ freeCover)
    (he : quotientPoint (periods z) = quotientPoint (periods x)) : f z = f x := by
  rcases (Quotient.exact he : signSetoid.r (periods z) (periods x)) with h|h
  · have hn : -x ∈ freeCover := by
      change quotientPoint (periods (-x)) ∈ regular
      rw [map_neg,mk_neg]; exact hx
    have e := potential_reflection hf (p:=z-x) (by rw [map_sub,h,sub_self]) hn
    have en := potential_reflection hf (p:=0) (map_zero _) hx
    rw [zero_sub] at en
    rwa [sub_neg_eq_add,sub_add_cancel,en] at e
  have e := potential_reflection hf (p:=z+x) (by rw [map_add,h,neg_add_cancel]) hx
  rwa [add_sub_cancel_right] at e

theorem period_surjective : Surjective periods := by
  intro t
  obtain ⟨v,hv⟩ := wrap_surjective t
  exact ⟨complexCoordinates v,(periods_complexCoordinates v).trans hv⟩

def PotentialAt (a : RealCovector) (g : Resolved → ℝ) (y : Resolved) :=
  ∀ F : SurfaceFrame y, HasFDerivAt (inCoordinates F g)
    (covChart a F.index F.parameter.val) F.parameter.val

theorem potential_change {a : RealCovector} {g : Resolved → ℝ} {y : Resolved}
    (G : SurfaceFrame y) (h : HasFDerivAt (inCoordinates G g)
      (covChart a G.index G.parameter.val) G.parameter.val) : PotentialAt a g y := by
  intro F
  have ht := ((chart_change_hol F G).differentiableAt (by simp)).restrictScalars ℝ
  have h' : HasFDerivAt (inCoordinates G g)
      (covChart a G.index ((G.chart ∘ F.chart.symm) F.parameter.val))
      ((G.chart ∘ F.chart.symm) F.parameter.val) := by rw [transition_value]; exact h
  rw [(covChart_pull a F G).eq_of_nhds]
  exact (h'.comp _ ht.hasFDerivAt).congr_of_eventuallyEq (change_coordinates F G g)

theorem regular_potential {a : RealCovector} (ha : SmoothCovector a) (hc : ClosedCovector a) :
    ∃ g : Resolved → ℝ, ∀ y, blowdown y ∈ regular → PotentialAt a g y := by
  obtain ⟨f,hf⟩ := freeCover_primitive (liftedOne_closed ha hc)
  have rep (y : Resolved) : ∃ x, quotientPoint (periods x) = blowdown y := by
    obtain ⟨t,ht⟩ := Quotient.exists_rep (blowdown y)
    obtain ⟨x,rfl⟩ := period_surjective t
    exact ⟨x,ht⟩
  choose r hr using rep
  let g := fun y => f (r y)
  refine ⟨g,?_⟩
  intro y hy
  let x := r y
  let t := periods x
  let i := ChartIndex.window t
  have hrep : quotientPoint t = blowdown y := hr y
  have hx : x ∈ freeCover := show quotientPoint t ∈ regular by rwa [hrep]
  let p : i.domain := ⟨0,window_origin hx⟩
  have hp : i.param p = y := by
    apply eq_of_regular_blowdown (x:=i.param p) (y:=y) (window_regular t p)
    change quotientPoint (t + periods 0) = blowdown y
    rw [map_zero,add_zero,hrep]
  let F : SurfaceFrame y := ⟨i,p,hp⟩
  let : Nonempty i.domain := ⟨p⟩
  have germ : inCoordinates F g =ᶠ[𝓝 (0:C2)] fun z => f (x+z) := by
    filter_upwards [i.domain_open.mem_nhds p.property] with z hz
    let q : i.domain := ⟨z,hz⟩
    have eq : quotientPoint (periods (x+z)) = blowdown (i.param q) := by rw [map_add]; rfl
    have h : x+z ∈ freeCover := by
      change quotientPoint (periods (x+z)) ∈ regular
      rw [eq]; exact window_regular t q
    change f (r (i.chart.symm q.val)) = _
    rw [i.chart_symm_param]
    exact primitive_invariant hf h ((hr _).trans eq.symm)
  apply potential_change F
  have d : HasFDerivAt (fun z : C2 => x+z) (ContinuousLinearMap.id ℝ C2) 0 :=
    (hasFDerivAt_id (𝕜:=ℝ) _).const_add x
  have h : HasFDerivAt f (liftedOne a x) (x+0) := by rw [add_zero]; exact hf x hx
  exact (h.comp 0 d).congr_of_eventuallyEq germ

end Ricci5.Kummer.Forms.IndependentMarking
