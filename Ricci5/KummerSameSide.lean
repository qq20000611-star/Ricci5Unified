import Ricci5.KummerCoreFrame
import Ricci5.KummerCoreShift
import Ricci5.KummerCoreRow
import Ricci5.KummerCoreSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In a cap chart using the same affine side as the test, the frozen
frame is constant across the pair. The bound uses the first point's
solution coordinates, without a bound on the original test center. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine

theorem same_side_transitions {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s) :
    ∃ θ H : ℝ, 0 < θ ∧ 0 < H ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {y : Resolved} {b : Tip} {i : Bool} {a : C2} {h : ℝ} {x z : E},
    (p y).valid P y δ → 0 < h → h ≤ 1 → Admissible P h (.core b i a) →
    x ∈ closedBall (0:E) h → ‖x-z‖ < θ*h →
    p y = .cap b i (CenteredCap.location a x) →
    ∀ (ν : ℝ) (j : I), ReadsPair P p ν s H (.core b i a) h j x z := by
  obtain ⟨B,hB,frame⟩ := core_frame_bound hd
  obtain ⟨θ,G,ht,hG,move⟩ := core_shift hB hs
  obtain ⟨N,_,row⟩ := core_row hB
  have hg : 0 < max G N := hG.trans_le (le_max_left _ _)
  refine ⟨θ,max G N,ht,hg,?_⟩
  intro P p y b i a h x z valid hh one ad hx close patch ν j
  have vc : (p y).center = coord (CenteredCap.location a x) := by rw [patch]; rfl
  obtain ⟨tangent,dual⟩ := frame ad.2.1 hx (vc ▸ valid.2.1)
  obtain ⟨mem,dist⟩ := move a tangent hh one x z close
  obtain ⟨L,hL,read⟩ := row a dual j
  let v := CenteredCap.location a x
  refine ⟨y,coord v,coord (CenteredCap.location a z),L,L,?_,?_,
    hL.trans (le_max_right _ _),?_,?_,?_⟩
  · rw [vc]; exact mem_closedBall_self hs.le
  · rw [vc]; exact mem
  · rw [sub_self,norm_zero,mul_zero]
    positivity
  · exact dist.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) (norm_nonneg _))
  · intro u
    rw [rowWeight,one_mul,one_mul,patch]
    exact ⟨read P b i v (ν+2) u x,read P b i v (ν+2) u z⟩

end Ricci5.Kummer.RealGeometry
