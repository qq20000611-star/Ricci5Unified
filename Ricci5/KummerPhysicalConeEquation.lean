import Ricci5.KummerPhysicalCapEquation
import Ricci5.KummerConePhysicalLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The size and right-hand-side bounds on the double cover come from
bounds on the same two global cotangent fields used in the cap charts. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open Annular


structure ConeEquation (H : Energy) (u f : OneForm) (m : Tip → R → Mat) : Prop where
  metric : ∀ b i (q : affineDomain) p, lead i p ≠ 0 → encodeFlat i p = q.val →
    Represents H (coneTangent b i q p) (m b (coord p))
  equation : ∀ b x, x ≠ 0 → Hopf.mass x < coreRadius^2 →
    roughOne (m b) (lifted u b) x = lifted f b x

variable {P : BackgroundScale} {H : Energy} {u f : OneForm} {m : Tip → R → Mat}
  {ν M ε c : ℝ}

theorem ConeEquation.pointwise (h : ConeEquation H u f m) (w : OneForm)
    (hb : SizeBound P ν H w M) (b : Tip) {x : R} (hx : x≠0) (hd : Hopf.mass x < coreRadius^2) :
    FlatCone.Blowup.weight P.a ν x * Dilation.dualLength (m b x) (lifted w b x) ≤ M := by
  obtain ⟨i,q,hl,he⟩ := lift_site hx hd
  have le := hb (chartParam b i q)
  rwa [cone_size hl he (h.metric b i q _ hl he),ContinuousLinearEquiv.apply_symm_apply] at le

theorem ConeEquation.bounds (h : ConeEquation H u f m)
    (hb : SizeBound P ν H u M) (hf : SizeBound P (ν+2) H f ε) (b : Tip) :
    FlatCone.Blowup.Bounds (coreRadius^2) P.a ν M ε (m b) (lifted u b) := by
  intro x hx hd
  rw [h.equation b x hx hd]
  exact ⟨h.pointwise u hb b hx hd,h.pointwise f hf b hx hd⟩

theorem ConeEquation.at_site (h : ConeEquation H u f m)
    {y : Resolved} {b : Tip} {i : Bool} {r : ℝ} {z : C2}
    (site : ConeSite y b i r z) :
    size P ν H u y = FlatCone.Blowup.weight P.a ν (r • coord z) *
      Dilation.dualLength (m b (r • coord z)) (lifted u b (r • coord z)) := by
  obtain ⟨hr,_,leadB,q,rfl,he⟩ := site
  have hl : lead i (r • z) ≠ 0 := by
    rw [show lead i (r • z) = r • lead i z by cases i <;> rfl]
    exact smul_ne_zero hr.ne' (norm_pos_iff.mp (by linarith : 0<‖lead i z‖))
  rw [cone_size hl he (h.metric b i q _ hl he),map_smul]

end Physical
end Ricci5.Kummer.Concentration
