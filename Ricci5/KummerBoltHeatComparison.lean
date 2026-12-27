import Ricci5.KummerBoltHeatPeak

/-! # Uniform decay implies the scalar ancient Liouville inequality -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltHeat

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open BoltFrame (encode)
open BoltScalar (roof)
open Spatial (standard)
variable {p : C2} {i : Bool} {V : ALE.Spin} {f : Quantity} {w : Space Space4}
  {s T t l u L η D δ z₀ z : ℝ}

variable [FlatShape]
namespace Subheat
variable (h : Subheat V T f)
include h

/-- The compact cylinder argument of EguchiHansonAncientComparison, with
the affine maximum test supplied by the five-dimensional operator. -/
theorem terminal
    (bound : UpperBound T f) (endDecay : VanishingEnd T f) (z₀ : ℝ) (j : Bool) (x : C2) :
    f T z₀ j x≤0 := by
  by_contra! pos
  let ε := f T z₀ j x/4
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨M,b⟩ := bound
  obtain ⟨R,d⟩ := endDecay ε he
  let L := max R (fibreSquare x)+1
  have hR : R<L := by dsimp [L]; linarith [le_max_left R (fibreSquare x)]
  have hX : fibreSquare x<L := by dsimp [L]; linarith [le_max_right R (fibreSquare x)]
  have hL := (fibreSquare_nonneg x).trans_lt hX
  let η := ε/L
  have hη : 0<η := div_pos he hL
  have cap : η*L=ε := div_mul_cancel₀ _ hL.ne'
  let D := 4*η
  have hD : 0<D := by dsimp [D]; positivity
  let δ := η
  have hd : 0<δ := hη
  have cut : D+2*δ < η*16 := by unfold D δ; linarith
  let s := T-(|M|+1)/D
  have hs : s≤T := sub_le_self _ (by positivity)
  have hs' : D*(s-T)=-(|M|+1) := by unfold s; field_simp; ring
  let Z := Real.sqrt ((|M|+1)/δ)
  have hZ : 0<Z := by unfold Z; positivity
  have hZ' : δ*Z^2=|M|+1 := by
    rw [show Z^2=(|M|+1)/δ from Real.sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hd.ne'
  let g := penalize f η D δ T z₀
  have con (i) : ContinuousOn (fun q : HeatPoint => g q.1 q.2.1 i q.2.2) (pastSet T) := by
    have sm := fibreSquare_smooth.continuous
    unfold g penalize
    exact (((h.continuous i).add (continuousOn_const.mul
      (sm.comp continuous_snd.snd).continuousOn)).add (by fun_prop)).sub (by fun_prop)
  have gl (t) (m : t≤T) (z) : Compatible (g t z) := by
    intro i p hp
    unfold g penalize
    rw [h.glue t m z i p hp,fibreSquare_change hp]
  obtain ⟨i,t,z,p,m,top⟩ := cylinder_max con gl hL hs
    (show z₀-Z≤z₀+Z by linarith)
  have high : 4*ε≤g t z i p := by
    apply le_trans _ (top j T z₀ x ⟨⟨hs,le_rfl⟩,⟨by linarith,by linarith⟩,hX.le⟩)
    simp only [g,penalize,sub_self,mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,sub_zero]
    unfold ε
    linarith only [mul_nonneg hη.le (fibreSquare_nonneg x)]
  have sh : η*fibreSquare p≤ε :=
    (mul_le_mul_of_nonneg_left (show fibreSquare p≤L from m.2.2) hη.le).trans cap.le
  have tm : t∈Icc s T := m.1
  have ts := mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.mpr tm.2)
  have qs := mul_nonneg hd.le (sq_nonneg (z-z₀))
  have bd := (b t tm.2 z i p).trans (le_abs_self M)
  unfold g penalize at high
  have inn : fibreSquare p<L := by
    by_contra! r
    linarith only [d t tm.2 z i p (hR.le.trans r),sh,ts,qs,high,he]
  have atime : s<t := by
    apply lt_of_le_of_ne tm.1
    intro e
    rw [e] at hs'
    linarith only [hs',high,he,bd,sh,qs]
  have outside (e : (z-z₀)^2=Z^2) : False := by
    rw [e,hZ'] at high
    linarith only [high,he,bd,sh,ts]
  have axial : z∈Ioo (z₀-Z) (z₀+Z) := by
    refine ⟨lt_of_le_of_ne m.2.1.1 (fun e => outside ?_),
      lt_of_le_of_ne m.2.1.2 (fun e => outside ?_)⟩
    · rw [←e]; ring
    · rw [e]; ring
  exact h.no_peak hη cut (z₀:=z₀) (i:=i) ⟨atime,tm.2⟩ axial inn (top i)

end Subheat

end Ricci5.BoltHeat
