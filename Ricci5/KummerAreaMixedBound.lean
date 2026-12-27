import Ricci5.KummerAreaFactor
import Ricci5.KummerAreaMixedSmooth
import Ricci5.KummerAreaScale

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each prescribed mixed derivative of the normalized metric error
has a common bound on all the labelled balls. The same constant
controls its Lipschitz seminorm in the spatial variables. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open GaugeWeight

theorem mixed_profile_bound {κ : Type} [Fintype κ] {ε δ : ℝ}
    {H : AreaLabel → κ → ℝ × E → ℝ}
    (smooth : ∀ z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ, ∀ i,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (ℝ × AreaLabel) × E =>
        H w.1.2 i (w.1.1,w.2)) z)
    (compact : IsCompact (areaLabels ε δ)) (centers : Continuous areaCenter)
    (l : List (Option I)) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ areaLabels ε δ, ∀ b ∈ closedBall (1:ℝ) (1/2),
      ∀ i, ∀ x ∈ closedBall (areaCenter q) δ,
      |mixD l (H q i) (b,x)| ≤ M ∧
      ∀ z ∈ closedBall (areaCenter q) δ,
        |mixD l (H q i) (b,x) - mixD l (H q i) (b,z)| ≤
          M * dist x z := by
  let G : (ℝ × AreaLabel) × E → κ → ℝ :=
    fun w i => mixD l (H w.1.2 i) (w.1.1,w.2)
  have sm (w) (h : w ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ) :
      ContDiffAt ℝ 1 G w := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact (profile_mix_smooth (G:=fun v => H v.1.2 i (v.1.1,v.2))
      (smooth w h i) l).of_le (by simp)
  obtain ⟨M,hm,bound,_,osc⟩ := cylinder_bound compact centers sm
  refine ⟨M,hm,?_⟩
  intro q hq b hb i x hx
  constructor
  · exact (norm_le_pi_norm (G ((b,q),x)) i).trans (bound ((b,q),x) ⟨hb,hq,hx⟩)
  · intro z hz
    let D := G ((b,q),x) - G ((b,q),z)
    exact (norm_le_pi_norm D i).trans (osc q hq b hb x hx z hz)

theorem mixD_sub_const (f : ℝ × E → ℝ) (c : ℝ) (l : List (Option I))
    (nonempty : l ≠ []) : mixD l (fun z => f z - c) = mixD l f := by
  induction l with
  | nil => exact (nonempty rfl).elim
  | cons i l ih =>
    by_cases h : l = []
    · subst l
      funext z
      simp only [mixD,fderiv_sub_const]
    · simp only [mixD,ih h]

end Ricci5.Kummer.RealGeometry
