import Ricci5.KummerOrbitTensorCompact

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
local instance instTensorOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D B ε L : ℝ}

def NormalSection.slots (z : NormalSection d D B ε L) (x : C2) :=
  tensorSlots (z.patch.exactFrame x,z.V x)

theorem ModeBound.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : C2 → E} {r : ℝ} {k : ℕ} {T U : ℝ} (b : ModeBound V r k T) (le : T ≤ U) :
    ModeBound V r k U := by
  intro n hn x hx
  obtain ⟨a,c⟩ := b n hn x hx
  exact ⟨a.trans le,fun y hy α hα => (c y hy α hα).trans
    (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg dist_nonneg _))⟩

theorem tensor_section_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 ≤ L → ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ k,
      ∃ T : ℝ, 0 ≤ T ∧ ∀ z : NormalSection d D B ε L,
        ModeBound z.V r k (T*z.δ) ∧ ModeBound z.slots r k (T*z.δ) := by
  obtain ⟨η,G,hp,fr⟩ := frame_compact_orders hd hD B
  obtain ⟨ρ,rp,nm⟩ := normal_compact_orders hd hD B
  let ε := min ρ η
  obtain ⟨fj,mem⟩ := fr ε (min_le_right _ _)
  refine ⟨ε,lt_min rp hp,?_⟩
  intro L lp r hr k
  let I := NormalSection d D B ε L
  let W : I → C2 → ChartTriple := fun z => z.patch.exactFrame
  let V : I → C2 → Two := fun z => z.δ⁻¹ • z.V
  have cf : CompactJets W (k+1) := fun v => fj (k+1) (fun n => (v n).patch)
  have cv : CompactJets V (k+1) := nm ε (min_le_left _ _) L lp (k+1)
  have sw (z : I) (x) (hx : x ∈ modeBall) :=
    z.patch.frame_regular.contDiffAt (isOpen_ball.mem_nhds hx)
  have sv (z : I) (x) (hx : x ∈ modeBall) := z.reg.1.contDiffAt (isOpen_ball.mem_nhds hx)
  have st (z : I) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ z.slots x :=
    (tensorSlots_smooth (w:=(W z x,z.V x)) (unitRegion_unit (mem z.patch x hx))).comp x
      ((sw z x hx).prodMk (sv z x hx))
  let S : Set (ChartTriple × Two) := Prod.fst ⁻¹' unitRegion G
  have cl : IsClosed S := (unitRegion_compact G).isClosed.preimage continuous_fst
  have ct : CompactJets (fun z : I => z.δ⁻¹ • z.slots) (k+1) := by
    have h := (cf.prod cv).post_closed (g:=tensorSlots) cl
      (fun z x hx => mem z.patch x hx) (fun _ h => tensorSlots_smooth (unitRegion_unit h))
    apply h.congr
    intro z x _
    exact (tensorSlots_smul _ _ _).symm
  obtain ⟨A,ap,a⟩ := weighted_interior (δ:=fun z : I => z.δ) (fun z => z.pos) sv
    (cv.sup (fun z x hx => ((sv z x hx).const_smul z.δ⁻¹).contDiffWithinAt)) hr
  obtain ⟨C,_,c⟩ := weighted_interior (δ:=fun z : I => z.δ) (fun z => z.pos) st
    (ct.sup (fun z x hx => ((st z x hx).const_smul z.δ⁻¹).contDiffWithinAt)) hr
  refine ⟨max A C,le_max_of_le_left ap,?_⟩
  intro z
  exact ⟨ModeBound.mono (a z) (mul_le_mul_of_nonneg_right (le_max_left _ _) z.pos.le),
    ModeBound.mono (c z) (mul_le_mul_of_nonneg_right (le_max_right _ _) z.pos.le)⟩


variable {c C θ K : ℝ}

theorem tensor_spatial_orders (hc : 0 < c) (hd : 0 < d) (hD : 0 < D) (ht : 0 < θ) (C K B : ℝ) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ k,
      ∃ T : ℝ, 0 ≤ T ∧ ∀ R ∈ Ioo (0:ℝ) η, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScalePatch d D B ε, z.b.p = relativePeriod (R^8) p v → z.b.a = R^8 → z.b.width θ →
      ∀ {q E H : ℝ}, z.b.M.PointwiseSolution z.b.A (R^8) K q E H z.seq →
      (∀ n, z.b.M.WeightedEnergyBall (R^8) K (z.seq n)) →
      ∀ {g Z P Q}, z.b.M.GlobalModeData z.b.A z.seq g Z P Q → ∀ b,
      ModeBound (z.b.site.read z.b.M (z.b.M.inAtlas (Q b))) r k (T * normalWeight z.b b) ∧
      ModeBound (z.b.site.tensorRead z.b.M z.b.A z.seq (Q b)) r k (T * normalWeight z.b b) := by
  obtain ⟨ε,ep,est⟩ := tensor_section_orders hd hD B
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
