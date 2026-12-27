import Ricci5.ProjectedForcing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The moving moment in a fixed material Hilbert space. The time and
axial derivatives include the density in the dual test. The product rule
holds for the Bochner integral of square-integrable material tensors. -/
noncomputable section
open scoped InnerProductSpace
open MeasureTheory
namespace Ricci5.PeriodMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def axialHeat (c : ℝ) (u : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  deriv (fun τ => u τ z) t-c*deriv (deriv (u t)) z

/-- At fixed material reference measure, differentiating a moving pair of
fields twice in space generates the factor two in the cross term. -/
theorem moving_pair_heat {q w : ℝ → ℝ → H} {t z c : ℝ}
    {qt wt qzz wzz : H} {qz wz : ℝ → H}
    (htq : HasDerivAt (fun τ => q τ z) qt t) (htw : HasDerivAt (fun τ => w τ z) wt t)
    (hzq : ∀ x, HasDerivAt (q t) (qz x) x) (hzw : ∀ x, HasDerivAt (w t) (wz x) x)
    (hzzq : HasDerivAt qz qzz z) (hzzw : HasDerivAt wz wzz z) :
    axialHeat c (fun τ x => ⟪q τ x,w τ x⟫_ℝ) t z =
      ⟪q t z,wt-c • wzz⟫_ℝ+⟪qt-c • qzz,w t z⟫_ℝ-2*c*⟪qz z,wz z⟫_ℝ := by
  have hd : deriv (fun x => ⟪q t x,w t x⟫_ℝ)=
      fun x => ⟪q t x,wz x⟫_ℝ+⟪qz x,w t x⟫_ℝ :=
    funext fun x => ((hzq x).inner ℝ (hzw x)).deriv
  have h₂ := (HasDerivAt.add ((hzq z).inner ℝ hzzw) (hzzq.inner ℝ (hzw z))).deriv
  unfold axialHeat
  rw [((htq.inner ℝ htw).deriv),hd]
  change _-c*deriv ((fun x => ⟪q t x,wz x⟫_ℝ)+(fun x => ⟪qz x,w t x⟫_ℝ)) z=_
  rw [h₂]
  simp only [inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left]
  ring

/-- The same differentiated moment, written as the actual slice integral. -/
theorem moving_integral_heat {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {q w : ℝ → ℝ → Lp H 2 μ} {t z c : ℝ}
    {qt wt qzz wzz : Lp H 2 μ} {qz wz : ℝ → Lp H 2 μ}
    (htq : HasDerivAt (fun τ => q τ z) qt t) (htw : HasDerivAt (fun τ => w τ z) wt t)
    (hzq : ∀ x, HasDerivAt (q t) (qz x) x) (hzw : ∀ x, HasDerivAt (w t) (wz x) x)
    (hzzq : HasDerivAt qz qzz z) (hzzw : HasDerivAt wz wzz z) :
    axialHeat c (fun τ x => ∫ y, ⟪q τ x y,w τ x y⟫_ℝ ∂μ) t z =
      ⟪q t z,wt-c • wzz⟫_ℝ+⟪qt-c • qzz,w t z⟫_ℝ-2*c*⟪qz z,wz z⟫_ℝ := by
  simpa only [L2.inner_def] using moving_pair_heat (c:=c) htq htw hzq hzw hzzq hzzw

/-- A transverse slice derivative has been moved to the test. This
combines its contribution with both axial test derivatives at the point. -/
def movingRemainder (c : ℝ) (qt qzz qz adj : Fin 3 → H) (w wz : H) : Coeff :=
  fun i => ⟪adj i,w⟫_ℝ+⟪qt i-c • qzz i,w⟫_ℝ-2*c*⟪qz i,wz⟫_ℝ

/-- The forced system induces homogeneous axial heat for all three
moments, with exactly one multiplier vector when the Gram matrix is invertible. -/
theorem moving_multiplier_iff {q : ℝ → ℝ → Fin 3 → H} {w : ℝ → ℝ → H}
    {t z c : ℝ} {qt qzz adj m : Fin 3 → H} {wt wzz ℒw f : H}
    {qz : ℝ → Fin 3 → H} {wz : ℝ → H} {v : Coeff}
    (htq : ∀ i, HasDerivAt (fun τ => q τ z i) (qt i) t) (htw : HasDerivAt (fun τ => w τ z) wt t)
    (hzq : ∀ i x, HasDerivAt (fun y => q t y i) (qz x i) x) (hzw : ∀ x, HasDerivAt (w t) (wz x) x)
    (hzzq : ∀ i, HasDerivAt (fun y => qz y i) (qzz i) z) (hzzw : HasDerivAt wz wzz z)
    (hslice : ∀ i, ⟪q t z i,ℒw⟫_ℝ=⟪adj i,w t z⟫_ℝ)
    (heq : wt-c • wzz=ℒw+f+synthesize m v)
    (hdet : (pairingMatrix (q t z) m).det≠0) :
    (∀ i, axialHeat c (fun τ x => testMap (q τ x) (w τ x) i) t z=0) ↔
      v=multipliers (pairingMatrix (q t z) m)
        (testMap (q t z) f+movingRemainder c qt qzz (qz z) adj (w t z) (wz z)) := by
  let A := pairingMatrix (q t z) m
  let b := testMap (q t z) f+movingRemainder c qt qzz (qz z) adj (w t z) (wz z)
  have h (i : Fin 3) : axialHeat c (fun τ x => testMap (q τ x) (w τ x) i) t z=
      b i+(A.mulVec v) i := by
    change axialHeat c (fun τ x => ⟪q τ x i,w τ x⟫_ℝ) t z=_
    rw [moving_pair_heat (htq i) htw (hzq i) hzw (hzzq i) hzzw,heq,inner_add_right,
      inner_add_right,hslice]
    have hm := congrFun (test_synthesize (q t z) m v) i
    rw [testMap_apply] at hm
    change _=⟪q t z i,f⟫_ℝ+movingRemainder c qt qzz (qz z) adj (w t z) (wz z) i+_
    rw [hm]
    simp only [movingRemainder,A]
    ring
  constructor
  · intro hz
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
    rw [multipliers_eq hdet]
    ext i
    have e := (h i).symm.trans (hz i)
    change _= -(b i)
    linarith
  · intro hv i
    rw [h,hv,multipliers_eq hdet]
    change b i+ -(b i)=0
    ring

end Ricci5.PeriodMoments
