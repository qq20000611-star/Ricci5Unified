import Ricci5.KummerAreaForcing
import Ricci5.KummerAreaInverse
import Ricci5.KummerPatchUnweight
import Ricci5.KummerTargetNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Weighted covector correction for the actual cut radial family.
This solves the rough equation in the coordinates of the reference
atlas. Ricci flatness is not assumed for the cut backgrounds. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

open GaugeWeight

def RadialGaugeEquation {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}
    (b : ℝ) (w : WeightedC2 P p ν α δ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    roughOne (areaPath P p b y) ((p y).read P ν (WeightedC2.toForm w)) x =
      (p y).scale P ^ (ν+1) • bianchi (areaPath P p b y) (areaRate P (p y) b) x

set_option maxHeartbeats 1500000 in
theorem cut_area_gauge {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ η C D : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < η ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P r →
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∀ b ∈ closedBall (1:ℝ) η, ∃ w : WeightedC2 P p ν α δ,
        (∀ v : WeightedC2 P p ν α δ, RadialGaugeEquation b v ↔ v = w) ∧
        ‖w‖ ≤ C * P.a^(ν+1) ∧
        (∀ y, Physical.length P.energy (WeightedC2.toForm w) y ≤
          C * P.a^(ν+1) / (radiusAt P.a y)^ν) ∧
        ∀ y s, s < δ → OnBall ((p y).unweighted P (WeightedC2.toForm w))
          (p y).center s α (D * P.a^(ν+1) / (radiusAt P.a y)^ν) := by
  obtain ⟨r,δ,B,η,_,hr,hd,le,hB,hη,_,solve⟩ := area_inverse lo hi ha hb
  obtain ⟨t,C,ht,hC,source⟩ := area_forcing lo hi hd le ha hb
  obtain ⟨K,hk,up⟩ := SchauderPatch.uniform_scale hd
  refine ⟨min r (min t 1),δ,min η (1/4),2*B*C,K^ν*(2*B*C),lt_min hr (lt_min ht one_pos),
    hd,le,lt_min hη (by norm_num),by positivity,by positivity,?_⟩
  intro P small
  have red {a : ℝ} (h : min r (min t 1) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L,H⟩ := solve P (red (min_le_left _ _))
  refine ⟨L.patch,L.valid_patch,?_⟩
  intro b hit
  obtain ⟨T,norm,_,spec⟩ := H b (closedBall_subset_closedBall (min_le_left _ _) hit)
  have left : b ∈ ball (1:ℝ) (1/2) :=
    closedBall_subset_ball ((min_le_right η (1/4)).trans_lt (by norm_num)) hit
  obtain ⟨f,bound,read⟩ := source (red ((min_le_right _ _).trans (min_le_left _ _)))
    L.valid_patch b left
  have est : ‖T f‖ ≤ 2*B*C * P.a^(ν+1) := by
    rw [mul_assoc (2*B)]
    exact (T.le_of_opNorm_le norm f).trans (mul_le_mul_of_nonneg_left bound (by positivity))
  have h := ((T f).norm_le_iff).mp est
  refine ⟨T f,?_,est,?_,?_⟩
  · intro v
    rw [← spec]
    constructor
    · intro eq y x hx
      exact (eq y x hx).trans (read y x hx).symm
    · intro eq y x hx
      exact (eq y x hx).trans (read y x hx)
  · intro y
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (P.ha.trans_le (radius_lower P.ha y)) ν)).mpr
    rw [mul_comm (Physical.length _ _ _),radius_pow P.ha]
    exact h.sup y
  · intro y s hs
    have p1 := (red ((min_le_right _ _).trans (min_le_right _ _))).1.le
    rw [mul_assoc (K^ν)]
    exact SchauderPatch.unweight (h.localBound y s hs) h.nonneg lo
      (P.ha.trans_le (radius_lower P.ha y)) hk (L.valid_patch y).scale_pos
      (up P p1 y _ (L.valid_patch y))

end Ricci5.Kummer.RealGeometry
