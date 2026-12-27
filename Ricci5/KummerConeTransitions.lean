import Ricci5.KummerOppositePair
import Ricci5.KummerConeDefinition

variable [flatShapeData : Ricci5.Kummer.FlatShape]

open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine

theorem overlap_of_cone {ν δ s θ H : ℝ} (hd : 0 < δ) (hs : 0 < s) (ht : 0 < θ) :
    ∃ t G : ℝ, 0 < t ∧ 0 < G ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      (∀ y, (p y).valid P y δ) →
      ConeTransitions P p ν s θ H → OverlapTransitions P p ν s t G := by
  obtain ⟨r,M,hr,hM,opposite⟩ := opposite_side_transitions hd hs
  refine ⟨min r θ,max M H,lt_min hr ht,hM.trans_le (le_max_left _ _),?_⟩
  intro P p valid cone b i a h hh one ad j x hx z hz ne close f eq change
  cases e : p (chartParam b i f) with
  | flat t =>
    rw [e] at change
    exact False.elim change
  | cap c k q =>
    rw [e] at change
    obtain ⟨rfl,side,nz,rfl⟩ := change
    have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
    exact (opposite (valid _) hh one ad hx hz size side nz e ν j).mono hs.le (le_max_left _ _)
  | cone c k ρ q =>
    rw [e] at change
    obtain ⟨rfl,lower,upper,unit,leadBound,nz,base⟩ := change
    have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    exact (cone _ i a h hh one ad j x hx z hz ne size f eq k ρ q e lower upper unit
      leadBound nz base).mono hs.le (le_max_right _ _)

theorem short_of_cone {ν δ s θ H : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s)
    (le : s ≤ δ) (ht : 0 < θ) :
    ∃ t G : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < G ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      ConeTransitions P p ν s θ H → ShortTransitions P p ν s t G := by
  obtain ⟨r,M,hr,_,step⟩ := overlap_of_cone (ν:=ν) (H:=H) hd hs ht
  obtain ⟨t,G,t0,t1,g0,short⟩ := short_of_overlap (H:=M) lo hd hs le hr
  exact ⟨t,G,t0,t1,g0,fun small valid cone => short small valid (step valid cone)⟩

end Ricci5.Kummer.RealGeometry

