import Ricci5.KummerOrbitNormalInterior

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
local instance instNormalOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open QuatCalc
variable {c C d D B ε θ K : ℝ}

def ModeBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : C2 → E) (r : ℝ) (k : ℕ) (T : ℝ) : Prop :=
  ∀ n ≤ k, ∀ x ∈ ball (0:C2) r, ‖iteratedFDeriv ℝ n V x‖ ≤ T ∧
    ∀ y ∈ ball (0:C2) r, ∀ α ∈ Ioc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ n V x - iteratedFDeriv ℝ n V y‖ ≤ T * dist x y ^ α

structure NormalSection (d D B ε L : ℝ) where
  patch : ScalePatch d D B ε
  V : C2 → Two
  δ : ℝ
  pos : 0 < δ
  reg : ContDiffOn ℝ ∞ V modeBall ∧ ∀ x ∈ modeBall,
    extDeriv V x = 0 ∧ WedgeNormal (patch.exactFrame x) (V x)
  mass : ∀ ρ ∈ Ioo (0:ℝ) (1/2),
    (∫ x in closedBall (0:C2) ρ, ‖V x‖^2 ∂windowHaar) ≤ L*δ^2

theorem normal_section_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 ≤ L → ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ k,
      ∃ T : ℝ, 0 ≤ T ∧ ∀ z : NormalSection d D B ε L, ModeBound z.V r k (T*z.δ) := by
  obtain ⟨ε,ep,h⟩ := normal_interior hd hD B
  refine ⟨ε,ep,?_⟩
  intro L lp r hr k
  exact h (NormalSection.patch (L:=L)) NormalSection.V NormalSection.δ
    NormalSection.pos NormalSection.reg (fun ρ hρ => ⟨L,lp,fun z => z.mass ρ hρ⟩) r hr k

open scoped Classical
def normalWeight (z : ScaleChart d D) (b : Tip) :=
  if ∃ i j, z.i = ChartIndex.cap i j ∧ i ≠ b then z.a^2 / (radiusAt z.a z.y)^2
  else z.a^2 / (radiusAt z.a z.y)^4

theorem normalWeight_pos (z : ScaleChart d D) (b : Tip) : 0 < normalWeight z b := by
  have p := z.ha
  have q := p.trans_le (radius_lower p z.y)
  unfold normalWeight
  split <;> positivity

theorem normal_weighted_mass (hc : 0 < c) (hd : 0 < d) (ht : 0 < θ) (C D K : ℝ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScaleChart d D, z.p = relativePeriod (R^8) p v → z.a = R^8 → z.width θ →
      ∀ {q E H : ℝ} {u : OrbitSeq},
      z.M.PointwiseSolution z.A (R^8) K q E H u →
      (∀ n, z.M.WeightedEnergyBall (R^8) K (u n)) →
      ∀ {g Z P Q}, z.M.GlobalModeData z.A u g Z P Q → ∀ b, ∀ ρ < (1:ℝ)/2,
      normalMass z (Q b) ρ ≤ L * (normalWeight z b)^2 := by
  obtain ⟨ε,L,ep,lp,est⟩ := normal_mass_uniform hc hd ht C D K
  obtain ⟨η,F,hp,_,far⟩ := normal_cap_uniform hc hd C D K
  refine ⟨min ε η,max L F,lt_min ep hp,le_max_of_le_left lp,?_⟩
  intro R hr p v band hv z eq ea wide q E H u sol stay g Z P Q data b ρ hρ
  unfold normalWeight
  split
  · next h =>
      obtain ⟨i,j,hi,ne⟩ := h
      have k := (far R ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ band hv z eq ea
        sol stay data i j hi ρ hρ).2.2 b ne
      exact k.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · have k := est R ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ band hv z eq ea wide sol stay data b ρ hρ
    exact k.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

theorem normal_spatial_orders (hc : 0 < c) (hd : 0 < d) (hD : 0 < D) (ht : 0 < θ) (C K B : ℝ) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ k,
      ∃ T : ℝ, 0 ≤ T ∧ ∀ R ∈ Ioo (0:ℝ) η, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScalePatch d D B ε, z.b.p = relativePeriod (R^8) p v → z.b.a = R^8 → z.b.width θ →
      ∀ {q E H : ℝ}, z.b.M.PointwiseSolution z.b.A (R^8) K q E H z.seq →
      (∀ n, z.b.M.WeightedEnergyBall (R^8) K (z.seq n)) →
      ∀ {g Z P Q}, z.b.M.GlobalModeData z.b.A z.seq g Z P Q → ∀ b,
      ModeBound (z.b.site.read z.b.M (z.b.M.inAtlas (Q b))) r k (T * normalWeight z.b b) := by
  obtain ⟨ε,ep,est⟩ := normal_section_orders hd hD B
  obtain ⟨η,L,op,lp,bd⟩ := normal_weighted_mass hc hd ht C D K
  refine ⟨ε,η,ep,op,?_⟩
  intro r hr k
  obtain ⟨T,tp,get⟩ := est L lp r hr k
  refine ⟨T,tp,?_⟩
  intro R hR p v band hv z eq ea wide q E H sol stay g Z P Q data b
  have reg := data.normal_regular sol z.b.h z.b.det z.b.active z.frame_regular b
  exact get ⟨z,_,_,normalWeight_pos z.b b,reg,
    fun ρ hρ => bd R hR band hv z.b eq ea wide sol stay data b ρ hρ.2⟩

end Ricci5.Kummer.Forms.IndependentMarking
