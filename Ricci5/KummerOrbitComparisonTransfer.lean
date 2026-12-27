import Ricci5.KummerOrbitComparisonProjection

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
local instance instComparisonTransferTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}
  {a K q D H : ℝ} {A : Mat} {u : ℕ → SmoothPotentialTriple}

def comparisonField (M : IndependentMarking) (b : Tip) (y : Resolved) :=
  M.collarAtlas.framePull (M.atlas.frame y) (M.collarAtlas.atFrame (M.comparisonTest b) y)

theorem collar_transfer (M : IndependentMarking) (b : Tip) (y : Resolved) (B C : Two)
    (e : M.collarAtlas.framePull (M.atlas.frame y) C = B) :
    framePair (M.atlas.frame y) (M.comparisonField b y) B =
      framePair (M.collarAtlas.atlas.frame y) (M.collarAtlas.atFrame (M.comparisonTest b) y) C := by
  let F := M.atlas.frame y
  let G := M.collarAtlas.atlas.frame y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  rw [←e]
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [comparisonField,cross_transform (T:=T) (M.collarAtlas.framePull_apply F _)
    (M.collarAtlas.framePull_apply F _),area_jacobian F G]
  unfold T
  ring

theorem comparison_regular_pair {V : WedgeTest} (h : M.RegularTest V) (b : Tip) :
    M.modePairing (M.comparisonField b) (M.atFrame V) =
      M.collarAtlas.modePairing (M.collarAtlas.atFrame (M.comparisonTest b)) (M.collarAtlas.atFrame V) := by
  funext y
  apply M.collar_transfer
  ext z
  rw [show z = ![z 0,z 1] by funext j;fin_cases j <;> rfl,framePull_apply]
  exact (h.natural _ _ (M.atlas.frame_active y) (collar_active (M.collarAtlas.atlas.frame_active y)) _ _).symm

theorem PointwiseSolution.comparison_transfer (sol : M.PointwiseSolution A a K q D H u)
    (b : Tip) (y : Resolved) (j : Fin 3) :
    framePair (M.atlas.frame y) (M.comparisonField b y) (M.limitTriple A u (M.atlas.frame y) j) =
      M.comparisonProjection b A u j y := by
  apply M.collar_transfer b y _ (M.limitTriple A u (M.collarAtlas.atlas.frame y) j)
  ext z
  rw [show z = ![z 0,z 1] by funext k;fin_cases k <;> rfl,framePull_apply]
  exact (sol.natural _ _ (M.atlas.frame_active y) (collar_active (M.collarAtlas.atlas.frame_active y)) j _ _).symm

theorem comparisonField_self (M : IndependentMarking) (b : Tip) :
    M.modePairing (M.comparisonField b) (M.comparisonField b) =
      M.collarAtlas.modePairing (M.collarAtlas.atFrame (M.comparisonTest b))
        (M.collarAtlas.atFrame (M.comparisonTest b)) :=
  funext fun y => M.collar_transfer b y _ _ rfl

theorem comparisonField_energy (M : IndependentMarking) (b : Tip) (y : Resolved) :
    M.formEnergy (M.atlas.frame y) (M.comparisonField b y) = M.comparisonEnergy b y := by
  let F := M.atlas.frame y
  let G := M.collarAtlas.atlas.frame y
  have rows : M.pairRows F.index F.parameter.val (M.comparisonField b y) =
      M.pairRows G.index G.parameter.val (M.collarAtlas.atFrame (M.comparisonTest b) y) :=
    funext fun j => congrFun (comparison_regular_pair (M.marked_regular (e:=component j) rfl) b) y
  have eq : framePair F (M.comparisonField b y) (M.comparisonField b y) =
      framePair G (M.collarAtlas.atFrame (M.comparisonTest b) y)
        (M.collarAtlas.atFrame (M.comparisonTest b) y) := congrFun (M.comparisonField_self b) y
  unfold comparisonEnergy formEnergy frameCoeff
  rw [rows,eq]

theorem formEnergy_exact (r : M.Realizes p σ) (v : RealCovector) (y : Resolved) :
    M.formEnergy (M.atlas.frame y) (M.atFrame (exactTest v) y) = M.exactEnergy v y := by
  rw [formEnergy_split r (M.atlas.frame_active y),sub_div,
    frame_positive_pf r (M.atlas.frame_active y),sub_eq_add_neg,←neg_div]
  rfl


variable {g : GaugeMetric} {X : Resolved → Two}

theorem WeakRepresentative.comparison_vanish (rep : M.WeakRepresentative A u g b X)
    (r : M.Realizes p σ) (d : M.densityClose) (hs : (M.tip b).scale.S < modeShell) :
    M.vanishingPair (M.comparisonField b) X := by
  let Y := M.comparisonField b
  have cl (v) (hv : SmoothCovector v) : M.vanishingPair Y (M.atFrame (exactTest v)) := by
    unfold vanishingPair Y
    rw [comparison_regular_pair (M.exact_regular hv)]
    exact (comparison_probe hs).stokes v hv
  obtain ⟨w,B,_,step,cv⟩ := rep.approximation
  have hw (n) : SmoothCovector (w n) := (step n).1
  let z (n) := w (n+1) - w n
  have hz (n) : SmoothCovector (z n) := smoothCovector_sub (hw (n+1)) (hw n)
  apply stokes_ae_increments (r:=fun n => M.exactEnergy (z n))
    (f:=fun n => M.modePairing Y (M.atFrame (exactTest (w n)))) (e:=M.comparisonEnergy b)
    (fun n => M.exactEnergy_nonneg r (z n)) (fun n => (M.exactEnergy_integral r (hz n)).1)
    (fun n => (step n).2.2.2 1) (comparisonEnergy_nonneg r b)
    (comparisonEnergy_mass r d hs (r b).2.2.1).1 (fun n => (cl _ (hw n)).1) (fun n => (cl _ (hw n)).2)
  · filter_upwards with y
    intro n
    have e : M.modePairing Y (M.atFrame (exactTest (w (n+1)))) y -
        M.modePairing Y (M.atFrame (exactTest (w n))) y =
        M.modePairing Y (M.atFrame (exactTest (z n))) y := by
      unfold modePairing
      rw [sub_eq_iff_eq_add,framePair_swap _ (Y y),framePair_swap _ (Y y),
        framePair_swap _ (Y y),←framePair_add]
      unfold atFrame z
      rw [exactTest_sub_frame (hw _) (hw _),sub_add_cancel]
    rw [e,mul_comm,←M.comparisonField_energy,←formEnergy_exact r]
    exact formEnergy_cauchy r (M.atlas.frame_active y) _ _
  · filter_upwards [cv] with y hy
    exact framePair_limit (M.atlas.frame y) tendsto_const_nhds hy

theorem WeakRepresentative.comparison_pairing (rep : M.WeakRepresentative A u g b X)
    (r : M.Realizes p σ) (d : M.densityClose) (hs : (M.tip b).scale.S < modeShell) :
    M.representsPair (M.comparisonField b) (M.representativeField b X) (-1/2) := by
  have s : M.representsPair (M.comparisonField b) (M.atFrame (M.exceptionalSeed b)) (-1/2) := by
    unfold representsPair
    rw [comparison_regular_pair (M.exceptional_regular b)]
    have z := comparison_pair hs b
    simp only [ite_true] at z
    exact z
  have z := rep.comparison_vanish r d hs
  have eq : M.modePairing (M.comparisonField b) (M.representativeField b X) =
      M.modePairing (M.comparisonField b) (M.atFrame (M.exceptionalSeed b)) +
      M.modePairing (M.comparisonField b) X := by
    funext y
    simp only [modePairing,representativeField,Pi.add_apply]
    rw [framePair_swap,framePair_add,framePair_swap,framePair_swap _ (X y)]
  unfold representsPair
  rw [eq]
  refine ⟨s.1.add z.1,?_⟩
  simp only [Pi.add_apply,integral_add s.1 z.1,s.2,z.2,add_zero]


def comparisonError (M : IndependentMarking) (b : Tip) (X : Resolved → Two) :=
  M.comparisonField b - M.representativeField b X

theorem framePair_sub {y : Resolved} (F : SurfaceFrame y) (U V W : Two) :
    framePair F (U-V) W = framePair F U W - framePair F V W := by
  rw [eq_sub_iff_add_eq,←framePair_add,sub_add_cancel]

theorem GlobalModeData.comparison_null {Z : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}
    (data : M.GlobalModeData A u g Z P Q) (sol : M.PointwiseSolution A a K q D H u)
    (r : M.Realizes p σ) (d : M.densityClose) (hs : (M.tip b).scale.S < modeShell) :
    M.vanishingPair (M.comparisonError b (Z b)) (M.comparisonError b (Z b)) := by
  let Y := M.comparisonField b
  let W := M.representativeField b (Z b)
  have l : M.representsPair Y Y (-1/2) := by
    unfold representsPair Y
    rw [M.comparisonField_self]
    exact comparison_square hs
  have t := (data.weak b).comparison_pairing r d hs
  have m := data.intersection sol r d b b
  rw [M.seedIntersection_diagonal] at m
  have eq : M.modePairing (Y-W) (Y-W) =
      (M.modePairing Y Y - M.modePairing Y W) - (M.modePairing Y W - M.modePairing W W) := by
    funext y
    simp only [modePairing,Pi.sub_apply]
    rw [framePair_sub,framePair_swap,framePair_sub,framePair_swap _ (W y) (Y y),
      framePair_swap _ (W y),framePair_sub]
  change M.vanishingPair (Y-W) (Y-W)
  unfold vanishingPair
  rw [eq]
  refine ⟨(l.1.sub t.1).sub (t.1.sub m.1),?_⟩
  refine (integral_sub (l.1.sub t.1) (t.1.sub m.1)).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub l.1 t.1,integral_sub t.1 m.1,l.2,t.2,m.2]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
