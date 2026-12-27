import Ricci5.KummerOrbitPairJets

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
local instance instMixedScaleDataTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


structure JetConstants where
  m : ℝ
  D : ℝ
  d : ℝ
  k : ℝ
  B : ℝ
  ε : ℝ
  θ : ℝ
  mp : 0 < m
  dp : 0 < d
  hd : 1 ≤ D
  kp : 0 < k
  tp : 0 < θ
  H : ℝ
  hp : 0 ≤ H
  bg : ℕ → ℕ → ℝ
  gr : ℕ → ℕ → ℝ
  mass : ℕ → ℝ
  bgp : ∀ i j, 0 ≤ bg i j
  grp : ∀ i j, 0 ≤ gr i j
  massp : ∀ i, 0 ≤ mass i
  base : ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n,
    WeightedInterior (fun z : ScalePatch m D B ε => z.b.weight) ScalePatch.X r n
  linear : ∀ {ι : Type} (z : ι → ScalePatch m D B ε)
      (Y : ι → C2 → ChartTriple) (δ : ι → ℝ), (∀ i, 0 < δ i) →
      (∀ i, RowsClosed (Y i)) →
      (∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
        (∫ x in closedBall (0:C2) r, ‖Y i x‖^2 ∂windowHaar) ≤ C*(δ i)^2) →
      (∀ n, UniformMass (fun i => applyTriple (z i).symbol (removeWeight δ Y i)) n) →
      ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ Y r n

structure JetReady (c : JetConstants) (M : Labels → IndependentMarking)
    (A : Labels → Mat) (T : CorrectionMap) (u : Labels) (R : ℝ)
    (b : ScaleChart c.m c.D) : Prop where
  em : b.M = M u
  ea : b.A = A u
  er : b.a = R^8
  small : b.small
  wide : b.width c.θ
  size : c.B * b.weight ≤ c.ε
  reg : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (solutionField T u b.site) x
  low : ∀ x ∈ modeBall, ∀ n ≤ 4,
    ‖iteratedFDeriv ℝ n (solutionField T u b.site) x‖ ≤ c.B * b.weight

structure JetFamily (c : JetConstants) where
  M : Labels → IndependentMarking
  A : Labels → Mat
  T : CorrectionMap
  P : BackgroundScale
  u : Labels
  hu : u ∈ ball (0:Labels) (c.d/2)
  R : ℝ
  rp : 0 < R
  K : ℝ
  q : ℝ
  E : ℝ
  H : ℝ
  atlas : ∀ w, (M w).atlas = P
  data : VariationData M A T P (closedBall 0 c.d)
  joint : JointSmoothFamily M A T c.d
  law : ∀ l, l ≠ [] → ResponseLaw M A T c.d (relativeField T l) (relativeSource M A T l)
  point : (M u).PointwiseSolution (A u) (R^8) K q E H (correctionOrbit T u)
  region : (M u).ShiftRegion c.k (c.D*R^8) R
  small : |K*gain (R^8)| ≤ 1/8
  tiny : criticalRate c.D * (K*gain (R^8))^2 ≤ 1/4
  cover : ScaleSelection M (closedBall 0 c.d) (JetReady c M A T u R)
  initial : Integrable ((M u).variationDensity (correctionOrbit T u)) flatMeasure ∧
    (∫ y, rowWeight c.D c.k R y * (M u).variationDensity (correctionOrbit T u) y ∂flatMeasure)
      ≤ c.H * errorSize (R^8)^2
  gram : ∀ l, ShortLabels l → l ≠ [] →
    RowMass (rowWeight c.D c.k R) (gramLabelJet M A l u) (c.mass l.length * errorSize (R^8)^2)
  bg : ∀ b, JetReady c M A T u R b → ∀ i n : ℕ, ∀ l, ShortLabels l → l.length ≤ i →
    ∀ x ∈ modeBall, JetCap n (fun y => relativeJet l (b.site.background M A) (u,y)) x (c.bg i n)
  gr : ∀ b, JetReady c M A T u R b → ∀ n : ℕ, ∀ l, ShortLabels l → l ≠ [] →
    ∀ j, ∀ x ∈ modeBall,
      JetCap n (fun y => gramLabelJet M A l u (b.site.point y) j) x (c.gr l.length n*b.weight)

variable {c : JetConstants}

abbrev JetFamily.ready (a : JetFamily c) := JetReady c a.M a.A a.T a.u a.R
abbrev JetFamily.pick (a : JetFamily c) := a.cover.cover
abbrev JetFamily.weight (a : JetFamily c) := rowWeight c.D c.k a.R
def JetFamily.X (a : JetFamily c) (l : List Labels) := relativeField a.T l a.u

theorem JetFamily.big (a : JetFamily c) : a.u ∈ closedBall (0:Labels) c.d :=
  ball_subset_closedBall (ball_subset_ball (half_le_self c.dp.le) a.hu)

theorem JetFamily.act (a : JetFamily c) {b : ScaleChart c.m c.D} (h : a.ready b) :
    CommonSite a.M (closedBall 0 c.d) b.site :=
  b.common h.em a.atlas _

theorem JetFamily.closed (a : JetFamily c) (l : List Labels) (ne : l ≠ [])
    {b : ScaleChart c.m c.D} (h : a.ready b) : RowsClosed (a.X l b.site) :=
  (a.law l ne).closed b.site (a.act h) a.u a.hu

theorem JetFamily.reg (a : JetFamily c) (l : List Labels) {b : ScaleChart c.m c.D}
    (h : a.ready b) (x : C2) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (a.X l b.site) x := by
  by_cases ne : l = []
  · subst l;exact h.reg x hx
  exact (a.closed l ne h).reg x hx

def JetFamily.patch (a : JetFamily c) {b : ScaleChart c.m c.D} (h : a.ready b) :
    ScalePatch c.m c.D c.B c.ε :=
  ⟨b,correctionOrbit a.T a.u,⟨a.K,a.q,a.E,a.H,by rw [h.em,h.ea,h.er];exact a.point⟩,
    h.small,h.size,h.reg,h.low⟩

structure MixedIndex (c : JetConstants) (k : ℕ) where
  a : JetFamily c
  b : ScaleChart c.m c.D
  h : a.ready b
  l : List Labels
  hs : ShortLabels l
  len : l.length = k

variable {k : ℕ}
def MixedIndex.patch (i : MixedIndex c k) := i.a.patch i.h
def MixedIndex.Y (i : MixedIndex c k) := i.a.X i.l i.b.site
def MixedIndex.δ (i : MixedIndex c k) := i.b.weight

def EnergyOrder (c : JetConstants) (k : ℕ) :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ a : JetFamily c, ∀ l, ShortLabels l → l.length ≤ k →
    RowMass a.weight (a.pick.readField (a.X l)) (H * errorSize (a.R^8)^2)

def SpatialOrder (c : JetConstants) (k : ℕ) :=
  ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ a : JetFamily c,
    ∀ b, a.ready b → ∀ l, ShortLabels l → l.length ≤ k →
    ∀ x ∈ closedBall (0:C2) r, JetCap n (a.X l b.site) x (B*b.weight)

def SourceOrderMass (c : JetConstants) (k : ℕ) :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ a : JetFamily c, ∀ l, ShortLabels l → l.length = k →
    RowMass a.weight (a.pick.readSource a.A a.T a.u (a.X l)) (H * errorSize (a.R^8)^2)

end Ricci5.Kummer.Forms.IndependentMarking
