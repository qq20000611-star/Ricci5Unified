import Ricci5.KummerPhysicalLengths
import Ricci5.KummerConeWeightLimit
import Ricci5.KummerConeRoughZero

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pull a single Kummer one-form to the punctured flat double cover.
The calculation at a site is independent of which valid affine side
is supplied, including when the sequence crosses between sides. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open Annular

def side (p : C2) : Bool := if p.1=0 then true else false

def lifted (u : OneForm) (b : Tip) (x : R) : R :=
  coeff (inLift u b (side (coord.symm x)) (coord.symm x))

theorem side_valid {p : C2} (hp : p≠0) : lead (side p) p ≠ 0 := by
  by_cases h : p.1=0
  · simp only [side,h,if_pos,lead]
    exact fun q => hp (Prod.ext h q)
  · simp [side,h,lead]

theorem lifted_at (u : OneForm) (b : Tip) (i : Bool) {p : C2}
    (hl : lead i p ≠ 0) (hd : encodeFlat i p ∈ affineDomain) :
    lifted u b (coord p) = coeff (inLift u b i p) := by
  rw [lifted,ContinuousLinearEquiv.symm_apply_apply]
  cases i
  · change p.1 ≠ 0 at hl
    simp [side,hl]
  · by_cases h : p.1=0
    · simp [side,h]
    · simp only [side,if_neg h,lift_independent u b h hl hd]

def coneTangent (b : Tip) (i : Bool) (q : affineDomain) (p : C2) : C2 → SurfaceTangent (chartParam b i q) :=
  capTangent b i q ∘ fderiv ℂ (encodeFlat i) p

theorem cone_surj (b : Tip) (i : Bool) (q : affineDomain) {p : C2} (hl : lead i p ≠ 0) :
    Surjective (coneTangent b i q p) := (cap_surj b i q).comp (encode_surjective i hl)

theorem cone_eval (u : OneForm) (b : Tip) (i : Bool) (q : affineDomain) {p : C2}
    (hl : lead i p ≠ 0) (he : encodeFlat i p = q.val) (v : C2) :
    lifted u b (coord p) ⬝ᵥ coord v =
    (u (chartParam b i q) (coneTangent b i q p v)).re := by
  rw [lifted_at u b i hl (he.symm ▸ q.property),coeff_apply,lift_eval u b i he]
  rfl

theorem mass_coord (p : C2) : Hopf.mass (coord p) = flatNorm p :=
  (flat_mass (coord p)).symm

theorem cone_size {P : BackgroundScale} {ν : ℝ} {H : Energy} {u : OneForm}
    {b : Tip} {i : Bool} {q : affineDomain} {p : C2} {m : R → Mat}
    (hl : lead i p ≠ 0) (he : encodeFlat i p = q.val)
    (h : Represents H (coneTangent b i q p) (m (coord p))) :
    size P ν H u (chartParam b i q) = FlatCone.Blowup.weight P.a ν (coord p) *
      Dilation.dualLength (m (coord p)) (lifted u b (coord p)) := by
  rw [size,h.length_eq (cone_surj b i q hl) (cone_eval u b i q hl he),
    fourth_chart,← he,(encode_pullbacks i hl).1,FlatCone.Blowup.weight,mass_coord]

theorem lift_site {x : R} (hx : x ≠ 0) (h : Hopf.mass x < coreRadius^2) :
    ∃ (i : Bool) (q : affineDomain), lead i (coord.symm x) ≠ 0 ∧
      encodeFlat i (coord.symm x) = q.val := by
  have nz : coord.symm x ≠ 0 := fun e => hx (coord.symm.injective (e.trans (map_zero _).symm))
  have l := side_valid nz
  have valid : encodeFlat (side (coord.symm x)) (coord.symm x) ∈ affineDomain := by
    change radiusSq _ < coreRadius^2
    rw [(encode_pullbacks _ l).1,← mass_coord,ContinuousLinearEquiv.apply_symm_apply]
    exact h
  exact ⟨_,⟨_,valid⟩,l,rfl⟩

end Physical
end Ricci5.Kummer.Concentration
