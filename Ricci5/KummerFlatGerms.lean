import Ricci5.KummerFlatMetricComparison

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The local square-root map and its rational inverse transport the flat
Hermitian energy and the holomorphic area form, with the correct coefficient
in the affine charts. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.CapMetric
open CanonicalForm

def branchParam (k : ℂ) (p : C2) : C2 := (p.1,localRoot k p.2)
def unsquareFlat (s : Bool) (u : C2) : C2 := (other s u/lead s u,lead s u)

private theorem square_smooth : ContDiff ℂ ⊤ squareCover := contDiff_fst.prodMk (contDiff_snd.pow 2)

private theorem branch_analytic {p : C2} (hp : p.2≠0) : ContDiffAt ℂ ⊤ (branchParam p.2) p :=
  contDiffAt_fst.prodMk (ContDiffAt.comp (f:=Prod.snd) p (localRoot_analytic hp) contDiffAt_snd)

private theorem unsquare_analytic (s : Bool) {u : C2} (hu : lead s u≠0) : ContDiffAt ℂ ⊤ (unsquareFlat s) u := by
  have hl : ContDiffAt ℂ ⊤ (lead s) u := by cases s; exact contDiffAt_fst; exact contDiffAt_snd
  have ho : ContDiffAt ℂ ⊤ (other s) u := by cases s; exact contDiffAt_snd; exact contDiffAt_fst
  exact (ho.div hl hu).prodMk hl

theorem capLift_pullbacks (s : Bool) {p : C2} (hp : p.2≠0) :
    (∀ v w, area (fderiv ℂ (capLift s p.2) p v) (fderiv ℂ (capLift s p.2) p w)=chartForm s v w) ∧
    (∀ v, flatNorm (fderiv ℂ (capLift s p.2) p v)=energy (radiusSq p) 1 p v) := by
  let f := branchParam p.2
  have hf : DifferentiableAt ℂ f p := (branch_analytic hp).differentiableAt (by simp)
  have hrep : capLift s p.2 = coverFlat s ∘ f := by cases s <;> rfl
  have hlocal : squareCover ∘ f =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_ne_fun continuous_snd (continuous_const (y:=(0:ℂ)))).mem_nhds hp] with x hx
    exact Prod.ext rfl (localRoot_sq hp hx)
  have hpoint := hlocal.self_of_nhds
  change squareCover (f p)=p at hpoint
  have hF (v : C2) : fderiv ℂ (capLift s p.2) p v = fderiv ℂ (coverFlat s) (f p) (fderiv ℂ f p v) := by
    rw [hrep,fderiv_comp p ((coverFlat_analytic s).differentiable (by simp) _) hf]; rfl
  have hI (v : C2) : fderiv ℂ squareCover (f p) (fderiv ℂ f p v)=v := by
    have h := hlocal.fderiv_eq (𝕜:=ℂ)
    rw [fderiv_comp p (square_smooth.differentiable (by simp) _) hf,fderiv_id] at h
    exact congrArg (fun l : C2 →L[ℂ] C2 => l v) h
  have hn : (f p).2≠0 := by
    change localRoot p.2 p.2≠0
    rw [localRoot_center hp]; exact root_ne_zero hp
  have hnorm : flatNorm (coverFlat s (f p))=radiusSq p := (radiusSq_cover s (f p)).symm.trans (congrArg radiusSq hpoint)
  have hpos : 0<radiusSq p := mul_pos (norm_pos_iff.mpr hp) (weight_pos _)
  constructor
  · intro v w
    rw [hF,hF,area_form_on_cover,hI,hI]
  · intro v
    have h := energy_on_cover s hpos.ne' 1 hn (fderiv ℂ f p v)
    rw [hpoint,hI] at h
    rw [hF,←h,←hnorm,flatEnergy_euclidean (hnorm.symm ▸ hpos)]

theorem encode_pullbacks (s : Bool) {u : C2} (hu : lead s u≠0) :
    radiusSq (encodeFlat s u)=flatNorm u ∧
    (∀ v w, chartForm s (fderiv ℂ (encodeFlat s) u v) (fderiv ℂ (encodeFlat s) u w)=area v w) ∧
    (∀ v, energy (flatNorm u) 1 (encodeFlat s u) (fderiv ℂ (encodeFlat s) u v)=flatNorm v) := by
  let f := unsquareFlat s
  have hf : DifferentiableAt ℂ f u := (unsquare_analytic s hu).differentiableAt (by simp)
  have hl : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  have hlocal : coverFlat s ∘ f =ᶠ[𝓝 u] id := by
    filter_upwards [(isOpen_ne_fun hl (continuous_const (y:=(0:ℂ)))).mem_nhds hu] with q hq
    cases s <;> simp_all [f,unsquareFlat,coverFlat,lead,other,northFlat,southFlat,comp_apply]
  have hpoint : coverFlat s (f u)=u := hlocal.self_of_nhds
  have hE : encodeFlat s = squareCover ∘ f := rfl
  have hF (v : C2) : fderiv ℂ (encodeFlat s) u v = fderiv ℂ squareCover (f u) (fderiv ℂ f u v) := by
    rw [hE,fderiv_comp u (square_smooth.differentiable (by simp) _) hf]; rfl
  have hI (v : C2) : fderiv ℂ (coverFlat s) (f u) (fderiv ℂ f u v)=v := by
    have h := hlocal.fderiv_eq (𝕜:=ℂ)
    rw [fderiv_comp u ((coverFlat_analytic s).differentiable (by simp) _) hf,fderiv_id] at h
    exact congrArg (fun l : C2 →L[ℂ] C2 => l v) h
  have hr : radiusSq (encodeFlat s u)=flatNorm u := (radiusSq_cover s (f u)).trans (congrArg flatNorm hpoint)
  have hn : 0<flatNorm u := by
    rw [←hpoint,flatNorm_cover]
    exact mul_pos (Complex.normSq_pos.mpr hu) (weight_pos _)
  refine ⟨hr,?_,?_⟩
  · intro v w
    rw [hF,hF,←area_form_on_cover s,hI,hI]
  · intro v
    rw [hF]
    change energy (flatNorm u) 1 (squareCover (f u)) _=_
    rw [←energy_on_cover s hn.ne' 1 hu,hpoint,hI,flatEnergy_euclidean hn]

end Ricci5.Kummer.CapMetric
