import Ricci5.KummerSourceCover
import Ricci5.KummerPatchLength

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover the physical cap components of an entire family from a
Hölder bound in one rescaled Schauder patch. The linear inverse also
works on the exceptional curve. -/
noncomputable section
open Filter Topology Function
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Localize

theorem cap_patch_holder {P : BackgroundScale} {y : Resolved} {ν α : ℝ}
    {u : ℕ → OneForm} {b : Tip} {i : Bool} {z : C2}
    (ha : 0 ≤ α) (_hb : α ≤ 1) (h : CapSite P y b i z)
    (hu : UniformHolderNear α (fun n => (SchauderPatch.cap b i z).read P ν (u n))
      (SchauderPatch.cap b i z).center) :
    ∃ G : SurfaceFrame y, UniformHolderNear α (fun n => representative (u n) G.index)
      G.parameter.val := by
  obtain ⟨q,site,eq,_⟩ := h
  refine ⟨⟨.cap b i,q,site⟩,?_⟩
  let L := CapHodgeScale.linear P.a⁻¹
  have left (v : C2) : L (CapHodgeScale.linear P.a v) = v := by
    refine Prod.ext rfl ?_
    change (P.a⁻¹ ^ 2 : ℝ) • ((P.a ^ 2 : ℝ) • v.2) = v.2
    rw [inv_pow,inv_smul_smul₀ (pow_ne_zero 2 P.ha.ne')]
  have right (v : C2) : CapHodgeScale.linear P.a (L v) = v := by
    refine Prod.ext rfl ?_
    change (P.a ^ 2 : ℝ) • ((P.a⁻¹ ^ 2 : ℝ) • v.2) = v.2
    rw [inv_pow,smul_inv_smul₀ (pow_ne_zero 2 P.ha.ne')]
  let φ := coord ∘ L
  have dφ : ContDiff ℝ 1 φ := coord.contDiff.comp L.contDiff
  have hit : φ q.val = coord z := by simp only [← eq,φ,comp_apply,left]
  change UniformHolderNear α (fun n => realCap P (-ν) (u n) b i) (coord z) at hu
  rw [← hit] at hu
  have dec : ContDiff ℝ 1 Concentration.readReal := covector_of_components_c1
  have field := (hu.precomp ha dφ.contDiffAt).postcomp dec
  let m := FibreWeight.multiplier P.a (-ν)
  have hm : m ≠ 0 := (multiplier_pos P.ha _).ne'
  have sm : ContDiff ℝ 1 (fun v : C2 => L (m⁻¹ • v)) :=
    L.contDiff.comp ((contDiff_const (c:=m⁻¹)).smul (contDiff_id (E:=C2)))
  apply (field.postcomp sm).congr
  filter_upwards with x n
  change representative (u n) (.cap b i) x =
    L (m⁻¹ • Concentration.readReal (realCap P (-ν) (u n) b i (coord (L x))))
  rw [realCap,asReal,ContinuousLinearEquiv.symm_apply_apply,read_coeff,capNormal,
    CapHodgeScale.pull,right,inv_smul_smul₀ hm,left]

end Ricci5.Kummer.RealGeometry
