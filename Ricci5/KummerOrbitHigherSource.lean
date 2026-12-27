import Ricci5.KummerOrbitFifthInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 140000
local instance instHigherSourceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

local instance higherTwoFinite : FiniteDimensional ℝ Two := two_finite

def symbolMap : ChartTriple × ChartTriple →L[ℝ] CoupledRows :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => coupledSymbol p.1 p.2
    map_add' := by
      intro a b
      ext Y j : 2
      simp only [Prod.fst_add,Prod.snd_add,coupledSymbol,ContinuousLinearMap.pi_apply,
        Pi.add_apply,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.flip_apply,map_add,smul_add]
      abel
    map_smul' := by
      intro c a
      ext Y j : 2
      simp only [Prod.smul_fst,Prod.smul_snd,coupledSymbol,ContinuousLinearMap.pi_apply,
        _root_.add_apply,Pi.smul_apply,_root_.smul_apply,ContinuousLinearMap.flip_apply,map_smul,smul_add,
        RingHom.id_apply]
      rw [smul_comm (2:ℝ)⁻¹ c,smul_comm (2:ℝ)⁻¹ c] }

def rhsMap (V : ChartTriple) : ChartTriple × ChartTriple →L[ℝ] (Fin 3 → Period) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => tangentRhs (p,V)
    map_add' := by
      intro a b
      funext j
      simp only [Prod.fst_add,Prod.snd_add,tangentRhs,Pi.add_apply,_root_.add_apply,map_add,smul_add]
      abel
    map_smul' := by
      intro c a
      funext j
      simp only [Prod.smul_fst,Prod.smul_snd,tangentRhs,Pi.smul_apply,_root_.smul_apply,map_smul,smul_add,
        RingHom.id_apply,smul_neg]
      rw [smul_comm (2:ℝ)⁻¹ c,smul_comm (2:ℝ)⁻¹ c] }

theorem rhsMap_smooth : ContDiff ℝ ∞ rhsMap := by
  apply contDiff_clm_apply_iff.mpr
  intro p
  exact tangentRhs_smooth.comp (contDiff_const (c:=p) |>.prodMk contDiff_id)


variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {B : ι → C2 → E} {Z : ι → C2 → F}

theorem UniformMass.linear_map (h : UniformMass B n)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x) (L : E →L[ℝ] F) :
    UniformMass (fun i => L ∘ B i) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := h r hr
  refine ⟨‖L‖^2*D,by positivity,?_⟩
  intro i l hs hl
  have a := fun x hx => sm i x (closedBall_subset_ball hr.2 hx)
  refine le_trans (mass_compare (isCompact_closedBall _ _) (χ:=1) continuous_const
    (fun x hx => jet_smooth l (L.contDiff.contDiffAt.comp x (a x hx)))
    (fun x hx => jet_smooth l (a x hx)) (D:=‖L‖^2) ?_)
    (mul_le_mul_of_nonneg_left (bd i l hs hl) (sq_nonneg _))
  intro x hx
  rw [jet_linear l L (a x hx),←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _

theorem UniformMass.pair (h : UniformMass B n) (k : UniformMass Z n)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x)
    (sz : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (Z i) x) :
    UniformMass (fun i x => (B i x,Z i x)) n := by
  let L := ContinuousLinearMap.inl ℝ E F
  let R := ContinuousLinearMap.inr ℝ E F
  refine (h.linear_map sm L).sum_eq (k.linear_map sz R)
    (fun i x hx => L.contDiff.contDiffAt.comp x (sm i x hx))
    (fun i x hx => R.contDiff.contDiffAt.comp x (sz i x hx)) ?_
  intro i x _
  simp [L,R]

variable [TopologicalSpace ι] [CompactSpace ι] [FirstCountableTopology ι]
  {W X : Labels × C2 → ChartTriple} {U : ι → Labels} {V : ι → Labels × C2}

theorem higher_source (cu : Continuous U) (cv : Continuous V)
    (e : ∀ i, SpatialEquation W X (U i)) (s : ∀ i, SmoothSlice X (U i))
    (h : UniformMass (fun i x => X (U i,x)) n) :
    UniformMass (fun i x => coupledSymbol (W (U i,x)) (X (U i,x))) n ∧
    UniformMass (fun i x => coupledSymbol (W (U i,x)) (X (U i,x)) (fderiv ℝ X (U i,x) (V i))) n := by
  obtain ⟨w,v⟩ := compact_background (k:=n) (W:=W) cu cv (fun i => (e i).sw)
  have sw (i) := SmoothSlice.of_smooth (F:=W) (u:=U i) (e i).sw
  have a (i) (x) (hx : x ∈ modeBall) :=
    (sw i).smooth.contDiffAt (isOpen_ball.mem_nhds hx)
  have b (i) (x) (hx : x ∈ modeBall) :=
    (s i).smooth.contDiffAt (isOpen_ball.mem_nhds hx)
  have pair := ((w.sup (fun i => (sw i).smooth)).mass a).pair h a b
  have sm := fun i x hx => (a i x hx).prodMk (b i x hx)
  have reg (i) (x) (hx : x ∈ modeBall) := rhsMap_smooth.contDiffAt.comp x
    (((sw i).first (V i)).contDiffAt (isOpen_ball.mem_nhds hx))
  have m := pair.linear_map (F:=CoupledRows) sm symbolMap
  exact ⟨m,
    pair.chain ((v.post rhsMap_smooth).sup (fun i x hx => (reg i x hx).contDiffWithinAt))
      reg sm (fun i x hx => tangentRhs_eq ((e i).eq x hx (V i)))⟩

end Ricci5.Kummer.Forms.IndependentMarking
