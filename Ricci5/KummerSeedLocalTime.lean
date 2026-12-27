import Ricci5.KummerSeedMaterialDomain
import Ricci5.TimeStripCutoff

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Material cylinders in translated physical time around any preterminal
time of the circle seed. A single time neighborhood works for all circle points. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace Ricci5.Kummer.MovingDisk
open CircleHeat RealGeometry DifferentialGeometry

theorem seed_local_time (m : ℕ) : ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ t₀∈Ioo (-h) 0,
    ∃ B : ℝ × Circle → Cut, SmoothTimeCut B ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ z : Circle, (B (t,z)).val=circleCut m lam (t₀+t,z) := by
  obtain ⟨h,hh,small⟩ := seed_material_cut m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  obtain ⟨F,hF,sF⟩ := hl
  intro t₀ ht₀
  obtain ⟨u,su,inside,germ⟩ := Ricci5.Analysis.smooth_local_time ht₀
  let τ (t : ℝ) : timeStrip h := ⟨u t,inside t⟩
  have st : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ τ := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff (timeStrip h) τ x).mp (su.contMDiff x)
  refine ⟨fun p => F (τ p.1,p.2),sF.comp ((st.comp contMDiff_fst).prodMk contMDiff_snd),?_⟩
  filter_upwards [germ] with t ht
  intro z
  exact (hF (τ t,z)).trans (congrArg (fun d => circleCut m lam (d,z)) ht)

end Ricci5.Kummer.MovingDisk
