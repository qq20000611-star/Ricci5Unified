import Ricci5.KummerEncodeBounds
import Ricci5.KummerShellDisplacement

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform control of both the coordinates and the normalized
pullback rows at a pair of close shell arguments. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine Annular

theorem shell_cap_bounds {δ D s ν : ℝ} (hd : 0 < δ) (hD : 0 < D) (hs : 0 < s)
    (lo : 0 < ν) :
    ∃ θ H : ℝ, 0 < θ ∧ 0 < H ∧ ∀ {h t : ℝ}, 0 < h → h ≤ 1 → 1 ≤ t → t ≤ D →
    ∀ (i : Bool) (j : I) (a : C2) (x z : E), ‖x-z‖ < θ*h →
    1/2 ≤ flatNorm (location a x) → flatNorm (location a x) ≤ 2 →
    let p := t • location a x
    let w := t • location a z
    let v := coord (encodeFlat i p)
    let u := coord (encodeFlat i w)
    let L := t^ν • encodeRow i j p
    let R := t^ν • encodeRow i j w
    lead i p ≠ 0 → ‖v‖ ≤ δ⁻¹ → lead i w ≠ 0 ∧ u ∈ closedBall v s ∧
      ‖L‖ ≤ H ∧ h*‖L-R‖ ≤ H*‖x-z‖ ∧ h*‖v-u‖ ≤ H*s*‖x-z‖ := by
  obtain ⟨d,M,d0,m0,bounds⟩ := encode_bounds hd hD
  obtain ⟨N,n0,shift⟩ := shell_displacement hD
  let θ := min (d/N) (s/(M*N))
  let H := max (D^ν*M) (max (D^ν*(M*N)) (M*N/s))
  have ht : 0 < θ := lt_min (by positivity) (by positivity)
  have hm : D^ν*M ≤ H := le_max_left _ _
  have hv : D^ν*(M*N) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hc : M*N ≤ H*s := (div_le_iff₀ hs).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨θ,H,ht,(by positivity : 0 < D^ν*M).trans_le hm,?_⟩
  intro h t hh h1 t1 tD i j a x z close low high p w v u L R hl center
  have small : ‖x-z‖ < θ := close.trans_le (mul_le_of_le_one_right ht.le h1)
  have shift' : ‖p-w‖ ≤ N*‖x-z‖ := shift t1 tD a x z
  have near : ‖p-w‖ < d := by
    refine shift'.trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ n0).mp (small.trans_le (min_le_left _ _))
  obtain ⟨l,r⟩ := scaled_annulus t1 tD low high
  obtain ⟨nz,dist,ln,diff⟩ := bounds i j p hl l r center w near
  have osc : M * ‖p-w‖ ≤ M*N*‖x-z‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left shift' m0.le
  have dvu : ‖v-u‖ ≤ M*N*‖x-z‖ := dist.trans osc
  have tp := one_pos.trans_le t1
  have pow := Real.rpow_le_rpow tp.le tD lo.le
  refine ⟨nz,?_,?_,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
    refine dvu.trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ (mul_pos m0 n0)).mp (small.le.trans (min_le_right _ _))
  · unfold L
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos tp _)]
    exact (mul_le_mul pow ln (norm_nonneg _) (by positivity)).trans hm
  · apply (mul_le_of_le_one_left (norm_nonneg _) h1).trans
    have e : L-R = t^ν • (encodeRow i j p - encodeRow i j w) := by
      exact (_root_.smul_sub (t^ν) (encodeRow i j p) (encodeRow i j w)).symm
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos tp _)]
    apply (mul_le_mul pow (diff.trans osc) (norm_nonneg _) (by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · exact ((mul_le_of_le_one_left (norm_nonneg _) h1).trans dvu).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end Ricci5.Kummer.RealGeometry
