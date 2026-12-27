import Ricci5.KummerLengthRigidity
import Ricci5.KummerRemoteLift
import Ricci5.KummerFlatParallel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. An open flat part contains a curve connecting the two lifts of
one regular point. A parallel covector along this curve is odd under
the deck transformation, hence vanishes. The maximum principle then
forces equality on the entire compact resolution. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

variable {P : BackgroundScale} {patch : Resolved → SchauderPatch}
    {ν α δ C D F : ℝ} {u v f : OneForm} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

/-- Uniqueness on any common valid cover, for arbitrary C² solutions.
Smallness of the background only enters when constructing a cover. -/
theorem ChartSolution.unique (hu : ChartSolution P patch ν δ u f)
    (hv : ChartSolution P patch ν δ v f) (hd : 0 < δ) : u = v := by
  have rigid := hu.length_rigid hv hd
  have loc (y : Resolved) (x : R) (e : patch y = .flat x) :
      ∀ᶠ z in 𝓝 x, onCover (u-v) z = onCover (u-v) x := by
    obtain ⟨χ,_,_,he⟩ := (hu.valid y).length_map hd ν (u-v)
    have data := fun {z} (hz : z ∈ ball (patch y).center δ) => hu.bochner hv y hz
    rw [e] at he
    simp only [e,SchauderPatch.center,SchauderPatch.metric,SchauderPatch.read] at data
    simp only [SchauderPatch.center,SchauderPatch.metric,SchauderPatch.read,
      SchauderPatch.scale,Real.one_rpow,one_pow,one_mul] at he
    apply flat_parallel (L:=(Physical.length P.energy (u-v) y)^2)
    filter_upwards [he,ball_mem_nhds x hd] with z hz hz'
    exact ⟨(data hz').1,(data hz').2.1,hz.trans (rigid (χ z) y)⟩
  obtain ⟨y,zero⟩ := remote_length_zero (u-v) hu.valid loc
  apply sub_eq_zero.mp
  apply (rough_in_charts P (0 : Covector P)).physical.eq_zero (ν:=ν)
  intro z
  have h := rigid z y
  rw [zero,zero_pow (by decide : 2 ≠ 0)] at h
  have zl := sq_eq_zero_iff.mp h
  change (fourth P.a z)^(ν/4) * Physical.length P.energy (u-v) z ≤ 0
  rw [zl,mul_zero]

/-- The estimate obtained by compactness is therefore valid for every
classical solution on the same cover, without a bound on its derivatives. -/
theorem SchauderInverse.regularity (G : SchauderInverse P lo ha hb δ C D)
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D) (a : BoundedApproximation P lo ha hb F f)
    (h : ChartSolution P G.patch ν δ u f) :
    BallSolution P G.patch ν α δ (C*F) (D*F) u f := by
  obtain ⟨v,hv⟩ := G.approximation hd hc hD a
  rw [h.unique hv.classical hd]
  exact hv

theorem cut_classical_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P ε →
      ∃ G : SchauderInverse P lo ha hb δ C D,
        ∀ {F : ℝ} {f : OneForm}, BoundedApproximation P lo ha hb F f →
          (∃! u : OneForm, ChartSolution P G.patch ν δ u f) ∧
          ∀ u, ChartSolution P G.patch ν δ u f →
            BallSolution P G.patch ν α δ (C*F) (D*F) u f := by
  obtain ⟨ε,d,c,k,he,hd,h1,hc,hk,H⟩ := cut_approximation lo hi ha hb
  refine ⟨ε,d,c,k,he,hd,h1,hc,hk,?_⟩
  intro Q small
  obtain ⟨G,solve⟩ := H Q small
  refine ⟨G,?_⟩
  intro B g a
  obtain ⟨w,hw⟩ := solve a
  exact ⟨⟨w,hw.classical,fun _ hu => hu.unique hw.classical hd⟩,
    fun _ h => G.regularity hd hc hk a h⟩

end Ricci5.Kummer.RealGeometry
