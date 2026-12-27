import Ricci5.KummerOrbitExceptionalPairIdentity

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

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {g : GaugeMetric}
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

theorem framePair_triple {y : Resolved} (F : SurfaceFrame y) (U : Two) (B : ChartTriple)
    (v : Period) : framePair F U (tripleMap B v) = v ⬝ᵥ (fun j => framePair F U (B j)) := by
  simp only [framePair,cross_linear,dotProduct,Fin.sum_univ_three]
  ring

theorem seedIntersection_off (M : IndependentMarking) {b c : Tip} (ne : b ≠ c) :
    M.seedIntersection b c = 0 := by
  have z (i : ChartIndex) (x : C2) :
      M.exceptionalSeed b i x = 0 ∨ M.exceptionalSeed c i x = 0 := by
    cases i with
    | window w => exact Or.inl (M.exceptional_window b w x)
    | cap d side =>
      by_cases e : d = b
      · exact Or.inr (M.exceptional_other (e ▸ ne : d ≠ c) side x)
      · exact Or.inl (M.exceptional_other e side x)
  have eq : M.modePairing (M.seedField b) (M.seedField c) = fun _ => 0 := by
    funext y
    let F := M.atlas.frame y
    change framePair F (M.exceptionalSeed b F.index F.parameter.val)
      (M.exceptionalSeed c F.index F.parameter.val) = 0
    rcases z F.index F.parameter.val with e|e <;> rw [e] <;>
      simp [framePair,formPfCross,formPf,pf]
  rw [seedIntersection,eq,integral_zero]

theorem GlobalModeData.projection_pair (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (b c : Tip) :
    M.modePairing (M.projectedField A u b (X b)) (M.projectedField A u c (X c)) =ᵐ[flatMeasure]
      (fun y => M.modePairing (M.representativeField b (X b)) (M.representativeField c (X c)) y -
        M.seedMoment A u c ⬝ᵥ M.seedMoment A u b) := by
  filter_upwards [(d.weak c).coordinates sol,(d.weak b).equation] with y ec eb
  let F := M.atlas.frame y
  let B := M.limitTriple A u F
  let V := M.projectedField A u c (X c) y
  let S := M.representativeField b (X b) y
  let T := M.representativeField c (X c) y
  have orth : WedgeNormal B V := normalPart_orth (sol.unit F (M.atlas.frame_active y)) T
  have z (v : Period) : framePair F (tripleMap B v) V = 0 := by
    rw [framePair_swap,framePair_triple]
    have o : (fun j => framePair F V (B j)) = 0 := by
      funext j
      rw [framePair_swap,framePair,orth j,zero_div]
      rfl
    rw [o,dotProduct_zero]
  have sub (W R Z : Two) : framePair F (W-R) Z = framePair F W Z - framePair F R Z := by
    rw [eq_sub_iff_add_eq,←framePair_add,sub_add_cancel]
  change framePair F (S - tripleMap B (wedgeCoordinates B S)) V =
    framePair F S T - _
  rw [sub,z,sub_zero]
  have e : V = T - tripleMap B (M.seedMoment A u c) := by
    change T - tripleMap B (wedgeCoordinates B T) = _
    exact congrArg (fun v => T - tripleMap B v) ec
  rw [e,framePair_swap,sub,framePair_swap F T S,framePair_swap F (tripleMap _ _) S,
    framePair_triple,show (fun j => framePair F S (B j)) = M.seedMoment A u b from funext eb]

theorem GlobalModeData.projected_integral (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (b c : Tip) : M.representsPair (M.projectedField A u b (X b)) (M.projectedField A u c (X c))
      (M.seedIntersection b c - M.seedMoment A u c ⬝ᵥ M.seedMoment A u b) := by
  obtain ⟨i,e⟩ := d.intersection sol h det b c
  have eq := d.projection_pair sol b c
  exact ⟨(i.sub (integrable_const _)).congr eq.symm,by
    rw [integral_congr_ae eq,integral_sub i (integrable_const _),e]
    simp⟩

end Ricci5.Kummer.Forms.IndependentMarking
