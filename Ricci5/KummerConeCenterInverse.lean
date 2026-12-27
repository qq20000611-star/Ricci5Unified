import Ricci5.KummerCompactInverse
import Ricci5.KummerConePolar
import Ricci5.KummerAnnularInterior
import Ricci5.KummerMarkedSites

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The normalized cone metric has uniformly bounded inverse entries
at unit centers. The compact parameter box includes the endpoints of
both radial coefficient intervals and stays away from the cone vertex. -/
noncomputable section
open Set
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric EHMaximum.RealChart Schauder Concentration Concentration.Physical.CutMetric

theorem cone_center_inverse :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q D : ℝ} {z : C2}, Q ∈ Icc (1:ℝ) 2 →
      D ∈ Icc (1/2:ℝ) 2 → flatNorm z = 1 →
      ∀ (i j : I), |(polar (flatEnergy Q D z))⁻¹ i j| ≤ K := by
  let S := Icc (1:ℝ) 2 ×ˢ (Icc (1/2:ℝ) 2 ×ˢ Annular.centers)
  let m := fun p : ℝ × ℝ × C2 => polar (flatEnergy p.1 p.2.1 p.2.2)
  have hc : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod Annular.centers_compact)
  have hq (p : ℝ × ℝ × C2) (hp : p ∈ S) : 0 < p.1 := one_pos.trans_le hp.1.1
  have hz (p : ℝ × ℝ × C2) (hp : p ∈ S) : 0 < flatNorm p.2.2 :=
    (by norm_num : (0:ℝ) < 1/2).trans_le hp.2.2.1
  have hp (p : ℝ × ℝ × C2) (hs : p ∈ S) : (m p).PosDef :=
    cone_polar_positive (hq p hs) ((by norm_num : (0:ℝ) < 1/2).trans_le hs.2.1.1) (hz p hs)
  have energy (v : C2) :
      ContinuousOn (fun p : ℝ × ℝ × C2 => flatEnergy p.1 p.2.1 p.2.2 v) S := by
    intro p hs
    have a : Continuous (fun w : ℝ × ℝ × C2 => Complex.normSq (area w.2.2 v)) := by
      have h : Continuous (fun w : ℝ × ℝ × C2 => area w.2.2 v) := by unfold area; fun_prop
      exact normSq_smooth.continuous.comp h
    have b : Continuous (fun w : ℝ × ℝ × C2 => Complex.normSq (radialLinear w.2.2 v)) := by
      have h : Continuous (fun w : ℝ × ℝ × C2 => radialLinear w.2.2 v) := by
        unfold radialLinear
        fun_prop
      exact normSq_smooth.continuous.comp h
    have c : Continuous (fun w : ℝ × ℝ × C2 => flatNorm w.2.2) :=
      flatNorm_continuous.comp (continuous_snd.comp continuous_snd)
    exact (((continuous_fst.continuousAt.div (c.continuousAt.pow 2)
      (pow_ne_zero 2 (hz p hs).ne')).mul a.continuousAt).add
      ((((continuous_fst.comp continuous_snd).continuousAt).div
        continuous_fst.continuousAt (hq p hs).ne').mul b.continuousAt)).continuousWithinAt
  have cont (i j : I) : ContinuousOn (fun p => m p i j) S :=
    (((energy (coord.symm (ax i) + coord.symm (ax j))).sub
      (energy (coord.symm (ax i)))).sub (energy (coord.symm (ax j)))).div_const 2
  obtain ⟨K,hK,bound⟩ := compact_inverse (m:=m) hc hp cont
  refine ⟨K,hK,?_⟩
  intro Q D z hQ hD unit
  have mem : z ∈ Annular.centers := by
    change flatNorm z ∈ Icc (1/2:ℝ) 2
    rw [unit]
    norm_num
  exact bound (Q,D,z) ⟨hQ,hD,mem⟩

end Ricci5.Kummer.RealGeometry
