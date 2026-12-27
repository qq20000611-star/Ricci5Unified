import Ricci5.KummerOrbitScaleFour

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
local instance instScaleDirectionsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n k : ℕ}

abbrev BallDirections (ι : Type) := ι × closedBall (0:C2) 1

def dirField (B : ι → C2 → E) (i : BallDirections ι) := along i.2.val (B i.1)

variable {B : ι → C2 → E}

theorem UniformMass.directions (m : UniformMass B (n+1)) :
    UniformMass (dirField B) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := m r hr
  exact ⟨D,dp,fun i l hs hl => bd i.1 _ (hs.cons (mem_closedBall_zero_iff.mp i.2.property))
    (by simp [hl])⟩

theorem UniformJetSup.directions (m : UniformJetSup B (n+1)) :
    UniformJetSup (dirField B) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := m r hr
  exact ⟨D,dp,fun i l hs hl => bd i.1 _ (hs.cons (mem_closedBall_zero_iff.mp i.2.property))
    (by simp [hl])⟩

theorem UniformMass.of_directions (m : UniformMass B n) (t : UniformMass (dirField B) n) :
    UniformMass B (n+1) := by
  intro r hr
  obtain ⟨A,ap,low⟩ := m r hr
  obtain ⟨D,_,high⟩ := t r hr
  refine ⟨max A D,ap.trans (le_max_left _ _),?_⟩
  intro i l hs hl
  cases l with
  | nil => exact le_max_of_le_left (low i [] hs (Nat.zero_le n))
  | cons v l =>
    have hv := hs v (by simp)
    have sh : Short l := fun z hz => hs z (by simp [hz])
    exact le_max_of_le_right (high (i,⟨v,mem_closedBall_zero_iff.mpr hv⟩) l sh (by simpa using hl))

theorem UniformMass.reindex (m : UniformMass B n) {κ : Type} (u : κ → ι) :
    UniformMass (B ∘ u) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := m r hr
  exact ⟨D,dp,fun i => bd (u i)⟩

theorem UniformJetSup.reindex (m : UniformJetSup B n) {κ : Type} (u : κ → ι) :
    UniformJetSup (B ∘ u) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := m r hr
  exact ⟨D,dp,fun i => bd (u i)⟩

theorem UniformMass.bounded_linear (h : UniformMass B n)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x) (L : ι → E →L[ℝ] F)
    {K : ℝ} (bdL : ∀ i, ‖L i‖ ≤ K) :
    UniformMass (fun i => L i ∘ B i) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := h r hr
  refine ⟨K^2*D,by positivity,?_⟩
  intro i l hs hl
  have a := fun x hx => sm i x (closedBall_subset_ball hr.2 hx)
  refine le_trans (mass_compare (isCompact_closedBall _ _) (χ:=1) continuous_const
    (fun x hx => jet_smooth l ((L i).contDiff.contDiffAt.comp x (a x hx)))
    (fun x hx => jet_smooth l (a x hx)) (D:=K^2) ?_)
    (mul_le_mul_of_nonneg_left (bd i l hs hl) (sq_nonneg _))
  intro x hx
  rw [jet_linear l (L i) (a x hx),←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((L i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (bdL i) (norm_nonneg _))) _

theorem InteriorSystem.directions {P : ι → C2 → CoupledRows} {X : ι → C2 → ChartTriple}
    (s : InteriorSystem P X) :
    InteriorSystem (P ∘ (Prod.fst : BallDirections ι → ι)) (dirField X) := by
  refine ⟨fun i => s.reg i.1,?_,?_⟩
  · intro i j x hx
    exact ⟨contDiffAt_pi.mp (jet_smooth [i.2.val] ((s.closed i.1).reg x hx)) j,
      (s.closed i.1).jet [i.2.val] hx j,fderiv_const_apply _⟩
  intro r hr
  obtain ⟨L,cp,neg,mp⟩ := s.cover r hr
  exact ⟨L,cp,neg,fun i => mp i.1⟩

end Ricci5.Kummer.Forms.IndependentMarking
