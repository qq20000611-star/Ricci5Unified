import Ricci5.KummerCapPatchHolder
import Ricci5.KummerConePatchHolder
import Ricci5.KummerFlatPatchHolder
import Ricci5.KummerForwardLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A uniform bound on one selected Schauder patch per point gives
local Hölder control in every chart of the resolved surface. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Localize

def PatchBound (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν α s B : ℝ)
    (u : OneForm) : Prop :=
  ∀ y j, Box (closedBall (p y).center s) s α (fun x => (p y).read P (ν+2) u x j) B

namespace PatchBound
variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α s B δ : ℝ}
    {u : ℕ → OneForm}

theorem holder_center (hs : 0 < s) (h : ∀ n, PatchBound P p ν α s B (u n)) (y : Resolved) :
    UniformHolderNear α (fun n => (p y).read P (ν+2) (u n)) (p y).center := by
  have hn : 0 ≤ B := (h 0 y 0).nonneg
  have hc := div_nonneg hn (Real.rpow_nonneg hs.le α)
  refine ⟨closedBall (p y).center s,closedBall_mem_nhds _ hs,B,B/s^α,hc,?_,?_⟩
  · intro n x hx
    exact (pi_norm_le_iff_of_nonneg hn).mpr fun j => (h n y j).sup x hx
  · intro n x hx z hz
    rw [dist_eq_norm,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) α))).mpr
    exact fun j => (h n y j).holder hs x hx z hz

theorem holder_near (valid : ∀ y, (p y).valid P y δ) (hs : 0 < s)
    (ha : 0 < α) (hb : α < 1) (h : ∀ n, PatchBound P p ν α s B (u n)) (y : Resolved) :
    ∃ G : SurfaceFrame y,
      UniformHolderNear α (fun n => representative (u n) G.index) G.parameter.val := by
  have site := (valid y).1
  have near := holder_center hs h y
  generalize p y = A at site near
  cases A with
  | cap b i z => exact cap_patch_holder ha.le hb.le site near
  | cone b i r z => exact cone_patch_holder ha.le hb.le site.1 near
  | flat x => exact flat_patch_holder ha.le hb.le site near

theorem transfer (valid : ∀ y, (p y).valid P y δ) (hs : 0 < s) (ha : 0 < α) (hb : α < 1)
    (h : ∀ n, PatchBound P p ν α s B (u n)) (i : ChartIndex) (q : C2) (dom : q ∈ i.domain) :
    UniformHolderNear α (fun n => representative (u n) i) q := by
  let z : i.domain := ⟨q,dom⟩
  obtain ⟨G,hG⟩ := holder_near valid hs ha hb h (i.param z)
  exact holder_change (i.atParam z) G ha.le hb.le hG

end PatchBound
end Ricci5.Kummer.RealGeometry

