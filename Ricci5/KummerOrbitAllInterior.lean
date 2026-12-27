import Ricci5.KummerOrbitSmoothEmbedding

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
local instance instAllInteriorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {a : ℝ} {W X : Labels × C2 → ChartTriple}

def InteriorOrders (X : Labels × C2 → ChartTriple) (a : ℝ) : Prop :=
  ∀ n : ℕ, UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) n ∧
    UniformMass (fun i : JointDirections a => familyTangent X i) n ∧
    UniformJetSup (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) n ∧
    UniformJetSup (fun i : JointDirections a => familyTangent X i) n

theorem InteriorFive.all_space (h : InteriorFive X a)
    (e : ∀ i : JointDirections a, SpatialEquation W X i.1.val) (n : ℕ) :
    UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) n := by
  induction n with
  | zero =>
    intro r hr
    obtain ⟨D,dp,bd⟩ := h.nine e r hr
    exact ⟨D,dp,fun i l hs hl => bd i l hs (by omega)⟩
  | succ n ih =>
    by_cases lo : n < 9
    · intro r hr
      obtain ⟨D,dp,bd⟩ := h.nine e r hr
      exact ⟨D,dp,fun i l hs hl => bd i l hs (by omega)⟩
    have m : UniformMass (fun i : JointDirections a => fun x => X (i.1.val,x)) (n-5+1+4) := by
      intro r hr
      obtain ⟨D,dp,bd⟩ := ih r hr
      exact ⟨D,dp,fun i l hs hl => bd i.1 l hs (by omega)⟩
    have cp := m.compact (fun i => (h.smooth i).smooth)
    have prev : UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) (n-1+1) := by
      rw [show n-1+1 = n by omega]
      exact ih
    have t := spatial_increment h.toInteriorFour e prev cp (by omega)
    rwa [show n-1+2 = n+1 by omega] at t

theorem InteriorFive.all_orders (h : InteriorFive X a)
    (e : ∀ i : JointDirections a, SpatialEquation W X i.1.val)
    (weak : ∀ i : JointDirections a, ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun x => fderiv ℝ X (i.1.val,x) (p,0) j)) : InteriorOrders X a := by
  have cu : Continuous (fun i : JointDirections a => i.1.val) := by fun_prop
  have cv : Continuous (fun i : JointDirections a => i.2.val) := by fun_prop
  have sm (i : closedBall (0:Labels) a) := (h.smooth (i,⟨0,by simp⟩)).smooth
  have tan (n : ℕ) : UniformMass (fun i : JointDirections a => familyTangent X i) n := by
    have m : UniformMass (fun i : JointDirections a => fun x => X (i.1.val,x)) (n+4) := by
      intro r hr
      obtain ⟨D,dp,bd⟩ := h.all_space e (n+4) r hr
      exact ⟨D,dp,fun i => bd i.1⟩
    have cp := m.compact (fun i => (h.smooth i).smooth)
    refine compact_tangent_gain (W:=W) (X:=X) cu cv e h.smooth weak h.jets cp ?_
    intro r hr
    obtain ⟨D,dp,bd⟩ := h.variation r hr
    exact ⟨D,dp,fun i l hs hl => bd i l hs (by omega)⟩
  intro n
  exact ⟨h.all_space e n,tan n,(h.all_space e (n+4)).embed sm,
    (tan (n+4)).embed (fun i => (h.smooth i).first i.2.val)⟩

end Ricci5.Kummer.Forms.IndependentMarking
