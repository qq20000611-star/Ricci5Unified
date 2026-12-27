import Ricci5.KummerB1Substitution

/-! Relative derivatives in the input coordinates of the closed glued triple. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Length

variable [FlatShape] {l c C ε : ℝ} {d : ModeConstants c C}
    {U : Set Labels} {φ : Labels → Labels} {M : ℕ → ℝ} {B : ℕ → ℕ → ℝ}

/-- Six estimates with the parameter change inside each derivative. -/
def Along (l B : ℝ) (i : GluingChart d ε) (φ : Labels → Labels) (v : Labels) (n k : ℕ) : Prop :=
  let a := l*i.z.a
  let s := scaleRadius l i.z.a i.z.y
  HolderJet n k (i.tripleError ∘ φ) v (B * (a^(117/32:ℝ) / s^(5/4:ℝ))) ∧
  HolderJet n k (i.metricError ∘ φ) v (B * (a^(117/32:ℝ) / s^(5/4:ℝ))) ∧
  (∀ b : Tip,
    HolderJet n k (((l^2)⁻¹ • (i.mode b).omega) ∘ φ) v (B * (a^2 / s^4)) ∧
    HolderJet n k (((l^2)⁻¹ • (i.mode b).tensor) ∘ φ) v (B * (a^2 / s^4))) ∧
  ∀ b side (cap : i.z.i = .cap b side)
    (size : 2 * radiusAt i.z.a i.z.y ^ 2 < relativeFloor c * i.z.a),
    let e : EHChart d ε := ⟨i,b,side,cap,size⟩
    HolderJet n k (e.formGap ∘ φ) v (B * a^2) ∧
    HolderJet n k (e.tensorGap ∘ φ) v (B * a^2)

def inputBound (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ) (n k : ℕ) :=
  frechetCompCost M (fun j => B j k) n

theorem Substitution.estimates (h : Substitution φ U d.ball M)
    (hl : 0 < l) (hc : 0 < c) (g : GluingEstimate d ε)
    (b : CommonBounds l d ε B) (i : GluingChart d ε) {v} (hv : v ∈ U) (n k : ℕ) :
    Along l (inputBound M B n k) i φ v n k := by
  have hu := h.maps hv
  have get (m) := (b m k).2 i (φ v) hu
  have pos := i.z.ha
  have rp := pos.trans_le (radius_lower pos i.z.y)
  have gp : 0 ≤ gluingWeight l i := by unfold gluingWeight scaleRadius; positivity
  have mp : 0 ≤ (l*i.z.a)^2 / scaleRadius l i.z.a i.z.y ^ 4 := by positivity
  have lift (x : C2) :
      ContDiffAt ℝ ∞ (fun t : Labels × C2 => (t.1,modeContraction t.2)) (φ v,x) :=
    contDiffAt_fst.prodMk (modeContraction_smooth.contDiffAt.comp _ contDiffAt_snd)
  have small (x : C2) (hx : x ∈ ball (0:C2) (1/4)) := modeDisk_sub (ball_subset_closedBall hx)
  refine ⟨h.holder (B:=fun j => B j k) hv ?_ gp (fun m => (get m).1) n,
    h.holder (B:=fun j => B j k) hv ?_ gp (fun m => (get m).2.1) n, ?_, ?_⟩
  · intro x hx
    exact ((i.raw_regular hu _).sub (i.frame_regular hu
      (modeContraction_self (small x hx)))).comp (φ v,x) (lift x)
  · intro x hx
    have hm := small x hx
    have sm := (g.definite i _ hu _ (modeContraction_inside hm)).entries_smooth
    have df := (unitRegion_unit (i.frame_region hu (modeContraction_inside hm))).definite.entries_smooth
    exact ((sm.comp (f:=uncurry i.raw) (φ v,modeContraction x) (i.raw_regular hu _)).sub
      (df.comp (f:=uncurry i.frame) (φ v,modeContraction x)
        (i.frame_regular hu (modeContraction_self hm)))).comp (φ v,x) (lift x)
  · intro r
    refine ⟨h.holder (B:=fun j => B j k) hv ?_ mp (fun m => ((get m).2.2.1 r).1) n,
      h.holder (B:=fun j => B j k) hv ?_ mp (fun m => ((get m).2.2.1 r).2) n⟩
    · exact fun x hx => ((i.mode r).omega_regular _ hu x (small x hx)).const_smul ((l^2)⁻¹)
    · exact fun x hx => ((i.mode r).tensor_regular _ hu x (small x hx)).const_smul ((l^2)⁻¹)
  · intro r j cap size e
    have ip := sq_nonneg (l*i.z.a)
    refine ⟨h.holder (B:=fun j => B j k) hv ?_ ip (fun m => ((get m).2.2.2 r j cap size).1) n,
      h.holder (B:=fun j => B j k) hv ?_ ip (fun m => ((get m).2.2.2 r j cap size).2) n⟩
    · exact fun x hx => (e.error_regular hu (small x hx)).const_smul e.amount
    · exact fun x hx => e.tensor_regular hc hu (small x hx)

end Length
end Ricci5.Kummer.Forms.IndependentMarking
