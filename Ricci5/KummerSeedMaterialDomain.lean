import Ricci5.KummerMaterialCylinder
import Ricci5.KummerFourierCut

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The preterminal domains of the actual two-mode Fourier seed. The
small amplitude is chosen simultaneously for the entire time strip and
all circle points, including both approaching events. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace Ricci5.Kummer.MovingDisk
open CircleHeat RealGeometry DifferentialGeometry

def timeStrip (h : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo (-h) 0,isOpen_Ioo⟩

theorem seed_material_cut (m : ℕ) : ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0,
    ∃ B : timeStrip h × Circle → Cut, (∀ p, (B p).val=circleCut m lam (p.1.val,p.2)) ∧
      SmoothCutFamily 𝓘(ℝ,ℝ) B := by
  obtain ⟨h,hh,small⟩ := actual_cut_preterminal m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  let B (p : timeStrip h × Circle) : Cut := ⟨_,(hl _ p.1.property p.2).1,(hl _ p.1.property p.2).2.1⟩
  refine ⟨B,fun _ => rfl,?_⟩
  have tm : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (fun p : timeStrip h × Circle => p.1.val) :=
    (contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (U:=timeStrip h) (n:=∞)).comp contMDiff_fst
  have ax : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) (𝓡 1) ∞ (Prod.snd : timeStrip h × Circle → Circle) := contMDiff_snd
  let incl (p : timeStrip h × Circle) : ℝ × Circle := (p.1.val,p.2)
  change ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ ((circleCut m lam) ∘ incl)
  have inclSmooth : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) ((𝓘(ℝ,ℝ)).prod (𝓡 1)) ∞ incl := tm.prodMk ax
  exact fun p => ((hl _ p.1.property p.2).2.2).comp p (inclSmooth p)

theorem exists_seed_material_domains (m : ℕ) (b : Tip) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∃ (B : timeStrip h × Circle → Cut)
      (sm : SmoothCutFamily 𝓘(ℝ,ℝ) B),
      (∀ p, (B p).val=circleCut m lam (p.1.val,p.2)) ∧ ∀ t₀ : timeStrip h,
      let A := fun z => B (t₀,z)
      let hA := sm.slice t₀
      ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ 5)) axialModel ∞ (materialPlacement b hA sm) ∧
      ∀ (t : timeStrip h) (x : AxialTruncation b A hA),
        (𝓡∂ 5).IsBoundaryPoint (materialSlice b hA sm t x) ↔ (𝓡∂ 5).IsBoundaryPoint x := by
  obtain ⟨h,hh,small⟩ := seed_material_cut m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  obtain ⟨B,exactCut,sm⟩ := hl
  exact ⟨B,sm,exactCut,fun t₀ => ⟨materialPlacement_smooth b (sm.slice t₀) sm,
    materialSlice_boundary b (sm.slice t₀) sm⟩⟩

end Ricci5.Kummer.MovingDisk
