import Ricci5.KummerB4TestSeparates

/-! # Locality and uniqueness on overlaps of continuous distributional representatives -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure (Chart V)} [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] {Ω Γ : Set (Chart V)} {a : Frame V ι}
  {r s : Chart V → Value V} {R S : Chart V → V → V → ℝ}

theorem Test.parts_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] {ν : Measure Y} {D : Set Y} (T : Test D) (v : Y)
    {f g : Y → ℝ} (e : EqOn f g D) : T.byParts ν v f = T.byParts ν v g := by
  unfold Test.byParts
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ tsupport T.φ
  · rw [e (T.within h)]
  simp only [Test.dx,fderiv_of_notMem_tsupport ℝ h,zero_apply,mul_zero]

namespace Representative

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem mono (h : Representative a μ Ω r R) (k : Γ ⊆ Ω) : Representative a μ Γ r R :=
  ⟨h.1,h.2.1,fun x y T => h.2.2 x y ⟨T.φ,T.smooth,T.compact,T.within.trans k⟩⟩

theorem unique (u : IsOpen Ω) (e : EqOn r s Ω) (h : Representative a μ Ω r R)
    (k : Representative a μ Ω s S) : EqOn R S Ω := by
  intro p hp
  funext x y
  have g : Identity μ Ω (direction a x y) (Current a x y s S)
      (fun i p => (r p).flux a x y i) := by
    intro T
    rw [k.2.2 x y T]
    exact Finset.sum_congr rfl fun i _ => T.parts_eq _ fun _ t => by simp only [e t]
  have b := Identity.unique u ((h.2.1 x y).sub (lower_cont a x y h.1))
    ((k.2.1 x y).sub (lower_cont a x y k.1)) (h.2.2 x y) g hp
  change R p x y - (r p).lower a x y = S p x y - (s p).lower a x y at b
  rw [e hp] at b
  exact sub_left_inj.mp b

theorem overlap (u : IsOpen Ω) (v : IsOpen Γ)
    (e : EqOn r s (Ω ∩ Γ)) (h : Representative a μ Ω r R) (k : Representative a μ Γ s S) :
    EqOn R S (Ω ∩ Γ) :=
  unique (u.inter v) e (h.mono inter_subset_left) (k.mono inter_subset_right)
end Representative

end Weak

end Ricci5.Kummer.Residual
