import Ricci5.KummerB4StripFormula

/-! # Continuity in the shifted frame and the regularity of the coordinate fields -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} [Fintype ι]
variable [FiniteDimensional ℝ P]
  {Ω : Set (Chart (Space X))} {r : Chart (Space X) → Raw (Space X)}
  {B : Chart (Space X) → Coefficient X P}
  {a : Frame (Space X) ι} {k : Path P}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure (Chart (Space X))} [μ.IsAddHaarMeasure]

namespace Strip
variable (s : Strip Ω B r) (a : Frame (Space X) ι) (k : Path P)
include s

omit [MeasurableSpace X] [BorelSpace X] in
theorem continuous : Continuous (tensor B r a k) ∧ Continuous (result B r a k) := by
  have g : Continuous (k.ordinary (X:=X)) := by
    rw [←k.zero]
    exact k.low_cont.comp (continuous_const.prodMk continuous_id)
  have c : Continuous (tensor B r a k) :=
    a.form_continuous (Coefficient.coord_cont a s.coefficient g s.geometry)
  have j (x : Space X) : Continuous
      (fun p => ((B p).shift (k.ordinary p) 0).J x) := by
    have h := s.coefficient.fst.clm_apply g.fst
    change Continuous fun p => transport ((B p).1 (k.ordinary p).1) x
    simp only [transport_apply]
    exact continuous_const.sub ((up.continuous.comp h).const_smul (q x))
  refine ⟨c,a.form_continuous fun x y => ?_⟩
  have t := (c.clm_apply (j x)).clm_apply (j y)
  exact t.congr fun p => (B p).read_split _ _ _ _ _

variable {I : Type*} {e : Points I → Chart (Space X)} {d d₁ : Grid I}

theorem finite_strip (b : Bounds B r k e d d₁) (μ : Measure (Chart (Space X)))
    [μ.IsAddHaarMeasure] :
    COne Ω e d d₁ (fun p => (fixedData B r k p).back) ∧
    COne Ω e d d₁ (fun p => (fixedData B r k p).g) ∧
    H d 1 (fun z => (fixedData B r k (e z)).W a) ∧
    Computes a μ Ω (data B r a k) (tensor B r a k) ∧
    Continuous (result B r a k) ∧
    ∀ F, Computes a μ Ω (data B r a k) F → ∀ p ∈ Ω, ∀ x y,
      let j := ((B p).shift (k.ordinary p) 0).J
      F p (j x) (j y) = result B r a k p x y := by
  obtain ⟨v,w,j⟩ := s.regularity a b
  exact ⟨v,w,j,s.computes,(s.continuous a k).2,fun _ h _ hp => s.formula h hp⟩
end Strip

end Weak

end Ricci5.Kummer.Residual
