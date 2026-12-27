import Ricci5.KummerRadialFraming
import Ricci5.KummerCapBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The relative marking descends to both actual affine charts of each
resolved Kummer cap. The target is the original flat sign quotient. -/
noncomputable section
open Set Function
open scoped Quaternion
namespace Ricci5.Kummer.PeriodFrame
open Hopf

def linkCoords : ℍ ≃L[ℝ] Source := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun q => ![q.re,q.imI,q.imJ,q.imK]
    invFun := fun v => ⟨v 0,v 1,v 2,v 3⟩
    left_inv := fun _ => rfl
    right_inv := by intro v; funext i; fin_cases i <;> rfl
    map_add' := by intro q v; funext i; fin_cases i <;> rfl
    map_smul' := by intro s q; funext i; fin_cases i <;> rfl }

theorem linkCoords_mass (q : ℍ) : mass (linkCoords q) = Quaternion.normSq q := by
  rw [Quaternion.normSq_def']; rfl

def mark (a : ℝ) (q : ℍ) (v : Source) := linkCoords (turn a q (linkCoords.symm v))

theorem mark_neg (a : ℝ) (q : ℍ) (v : Source) : mark a q (-v) = -mark a q v := by simp [mark,turn_odd]

theorem mark_mass (a : ℝ) {q : ℍ} (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re) (v : Source) :
    mass (mark a q v)=mass v := by
  rw [mark,linkCoords_mass,turn_radius a hq hr,←linkCoords_mass,linkCoords.apply_symm_apply]

def markedParam (a : ℝ) (q : ℍ) (b : Tip) (side : Bool) (p : ℂ × ℂ) :
    FlatQuotient := flatPoint b (mark a q (linePoint side p))

theorem markedParam_sq (a : ℝ) (q : ℍ) (b : Tip) (side : Bool) (s z : ℂ) :
    markedParam a q b side (s,z^2)=flatPoint b (mark a q (orderedPair side z (s*z))) := by
  unfold markedParam linePoint
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (z^2)) with h|h
  · rw [h]
  · rw [h,mul_neg,ordered_neg,mark_neg,flatPoint_neg]

theorem markedParam_continuous {a : ℝ} (ha : 0<a) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (b : Tip) (side : Bool) : Continuous (markedParam a q b side) := by
  have hm : Continuous (mark a q) := linkCoords.continuous.comp
    ((turnEquiv ha hq hr).continuous.comp linkCoords.symm.continuous)
  apply ((IsOpenQuotientMap.id (X:=ℂ)).prodMap square_open_quotient).isQuotientMap.continuous_iff.mpr
  have he : markedParam a q b side ∘ Prod.map id (fun z : ℂ => z^2) =
      fun p : ℂ × ℂ => flatPoint b (mark a q (orderedPair side p.2 (p.1*p.2))) :=
    funext fun p => markedParam_sq a q b side p.1 p.2
  rw [he]
  have hpair : Continuous (fun p : ℂ × ℂ => orderedPair side p.2 (p.1*p.2)) := by
    cases side
    · exact continuous_pair.comp (continuous_snd.prodMk (continuous_fst.mul continuous_snd))
    · exact continuous_pair.comp ((continuous_fst.mul continuous_snd).prodMk continuous_snd)
  exact (continuous_flatPoint b).comp (hm.comp hpair)

/-- Independence of the choice of affine chart, including k=0. -/
theorem markedParam_change (a : ℝ) (q : ℍ) (b : Tip) {s : ℂ} (hs : s≠0) (k : ℂ) :
    markedParam a q b true (s⁻¹,s^2*k)=markedParam a q b false (s,k) := by
  let z := root k
  have he : z^2=k := root_sq k
  have hw : (s*z)^2=s^2*k := by rw [mul_pow,he]
  calc
    _ = flatPoint b (mark a q (orderedPair true (s*z) (s⁻¹*(s*z)))) := hw ▸ markedParam_sq a q b true s⁻¹ (s*z)
    _ = flatPoint b (mark a q (orderedPair false z (s*z))) := by rw [inv_mul_cancel_left₀ hs]; rfl
    _ = _ := he ▸ (markedParam_sq a q b false s z).symm

theorem markedParam_shift (a : ℝ) (q : ℍ) (b t : Tip) (side : Bool) (p : ℂ × ℂ) :
    translate t (markedParam a q b side p)=markedParam a q (t+b) side p := by
  change quotientPoint (halfPeriod t+(halfPeriod b+_))=quotientPoint (halfPeriod (t+b)+_)
  rw [map_add,add_assoc]

theorem markedParam_inner {a : ℝ} (ha : 0<a) (q : ℍ) (b : Tip) (side : Bool)
    (p : ℂ × ℂ) (hp : CapMetric.radiusSq p ≤ a^2) : markedParam a q b side p=flatParam b side p := by
  have h : Quaternion.normSq (linkCoords.symm (linePoint side p))≤a^2 := by
    rw [←linkCoords_mass,linkCoords.apply_symm_apply,line_mass]
    exact hp
  rw [markedParam,mark,turn_inner ha q _ h,linkCoords.apply_symm_apply]
  rfl

/-- The marked map agrees with the actual resolution blowdown on the
entire inner part of the chart, hence on the exceptional curve itself. -/
theorem markedParam_inner_blowdown {a : ℝ} (ha : 0<a) (q : ℍ) (b : Tip) (side : Bool)
    (p : affineDomain) (hp : CapMetric.radiusSq p.val ≤ a^2) :
    markedParam a q b side p.val=blowdown (chartParam b side p) :=
  markedParam_inner ha q b side p.val hp

end Ricci5.Kummer.PeriodFrame
