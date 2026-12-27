import Ricci5.KummerCompactInterior
import Ricci5.KummerBallDomains
import Ricci5.KummerSchauderPatch

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. The compact estimates on the individual models give a covering
of the entire resolution. The center can be chosen before the solution. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric

namespace SchauderPatch

def domain (P : BackgroundScale) : SchauderPatch → Set R
  | .cap .. => capDomain P
  | .cone _ i r _ => coneDomain i r
  | .flat _ => flatDomain P

/-- The center represents the prescribed physical point, stays in a
bounded coordinate set, and the whole test ball uses valid coordinates. -/
def valid (A : SchauderPatch) (P : BackgroundScale) (y : Resolved) (δ : ℝ) : Prop :=
  A.based P y ∧ ‖A.center‖ ≤ δ⁻¹ ∧ closedBall A.center δ ⊆ A.domain P

theorem unitEstimate.shrink {A : SchauderPatch} {P : BackgroundScale} {ν α d δ : ℝ}
    (h : A.unitEstimate P ν α δ) (hd : 0 < d) (hle : d ≤ δ) :
    A.unitEstimate P ν α d :=
  fun u f hf => OnBall.mono (h u f hf) (closedBall_subset_closedBall hle)
    (by simpa only [one_div] using one_div_le_one_div_of_le hd hle)

end SchauderPatch

private def covered (P : BackgroundScale) (y : Resolved) (ν α δ : ℝ) :=
  ∃ A : SchauderPatch, A.valid P y δ ∧ A.unitEstimate P ν α δ

variable {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {ν α : ℝ} {e : ℕ → ℝ}

private theorem small_tail (shr : Shrinking (geometry ∘ P)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, SmallScale (P n) δ := by
  filter_upwards [shr.cap.eventually_lt_const hd,shr.cut.eventually_lt_const hd,
    shr.ratio.eventually_lt_const hd] with n a b c
  exact ⟨a,b,c⟩

private theorem cover_tail (he : Tendsto e atTop (𝓝 0)) (ep : ∀ n, 0 < e n)
    (A : ℕ → SchauderPatch) {p : R} (hx : Tendsto (fun n => (A n).center) atTop (𝓝 p))
    (site : ∀ᶠ n in atTop, (A n).based (P n) (y n))
    (valid : ∀ᶠ n in atTop, closedBall (A n).center (e n) ⊆ (A n).domain (P n))
    {δ : ℝ} (hd : 0 < δ) (est : ∀ᶠ n in atTop, (A n).unitEstimate (P n) ν α δ) :
    ∀ᶠ n in atTop, covered (P n) (y n) ν α (e n) := by
  have pos : Tendsto e atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall ep⟩
  have large : Tendsto (fun n => (e n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp pos
  filter_upwards [site,valid,est,he.eventually_lt_const hd,
    hx.norm.eventually_lt_const (lt_add_one ‖p‖),large.eventually_ge_atTop (‖p‖+1)]
    with n s v h small c d
  exact ⟨A n,⟨s,c.le.trans d,v⟩,h.shrink (ep n) small.le⟩

private theorem cap_tail (ha : 0<α) (hb : α<1) (lo : 0<ν) (shr : Shrinking (geometry ∘ P))
    (he : Tendsto e atTop (𝓝 0)) (ep : ∀ n, 0 < e n) (marks : CapMarks P y) :
    ∀ᶠ n in atTop, covered (P n) (y n) ν α (e n) := by
  obtain ⟨b,i,z,p,conv,site⟩ := marks
  have hx := (coord.continuous.tendsto p).comp conv
  obtain ⟨δ,hd,H⟩ := uniform_cap ha hb lo (isCompact_closedBall (coord p) 1) b i
  refine cover_tail he ep (fun n => .cap b i (z n)) hx (Eventually.of_forall site)
    (cap_domain shr hx he) hd ?_
  filter_upwards [small_tail shr hd,hx.eventually (closedBall_mem_nhds _ one_pos)]
    with n small h
  exact fun u f hf => H _ small u f hf _ h

private theorem flat_tail (ha : 0<α) (hb : α<1) (lo : 0<ν) (shr : Shrinking (geometry ∘ P))
    (he : Tendsto e atTop (𝓝 0)) (ep : ∀ n, 0 < e n) (marks : FlatMarks P y) :
    ∀ᶠ n in atTop, covered (P n) (y n) ν α (e n) := by
  obtain ⟨t,p,conv,reg,site⟩ := marks
  obtain ⟨x,hx,rel⟩ := Exterior.lift_moving conv
  have hp := Exterior.rep_mem reg
  obtain ⟨s,hs,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Exterior.domain_open.mem_nhds hp)
  obtain ⟨δ,hd,H⟩ := uniform_flat ha hb lo (isCompact_closedBall _ s) sub
  refine cover_tail he ep (fun n => .flat (x n)) hx ?_ (flat_domain shr hp hx he) hd ?_
  · filter_upwards [rel] with n h
    exact show FlatSite (P n) (y n) (wrap (x n)) from h.symm ▸ site n
  · filter_upwards [small_tail shr hd,hx.eventually (closedBall_mem_nhds _ hs)]
      with n small h
    exact fun u f hf => H _ small u f hf _ h

private theorem cone_tail (ha : 0<α) (hb : α<1) (lo : 0<ν) (shr : Shrinking (geometry ∘ P))
    (he : Tendsto e atTop (𝓝 0)) (ep : ∀ n, 0 < e n) (marks : ConeMarks P y) :
    ∀ᶠ n in atTop, covered (P n) (y n) ν α (e n) := by
  obtain ⟨b,i,r,z,p,hr,ht,conv,unit,leadP,site⟩ := marks
  have hx := (coord.continuous.tendsto p).comp conv
  have hp : coord p ∈ punctured := by
    intro h
    have hz : p = 0 := coord.injective (h.trans (map_zero coord).symm)
    simp [hz,flatNorm] at unit
  obtain ⟨s,hs,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (punctured_open.mem_nhds hp)
  obtain ⟨δ,hd,H⟩ := uniform_cone ha hb lo (isCompact_closedBall _ s) sub b
  refine cover_tail he ep (fun n => .cone b i (r n) (z n)) hx ?_
    (cone_domain i hr (by simpa using leadP) hx he) hd ?_
  · filter_upwards [ht.eventually_lt_const one_pos,
      hr.eventually_lt_const coreRadius_pos] with n ha' hr'
    exact ⟨site n,((div_lt_one (site n).1).mp ha').le,hr'⟩
  · filter_upwards [small_tail shr hd,hr.eventually_lt_const hd,ht.eventually_lt_const hd,
      hx.eventually (closedBall_mem_nhds _ hs)] with n small rs ts h
    exact fun u f hf => H _ small u f hf _ (site n).1 rs ts _ h

/-- Uniformity on the whole compact surface. The patch depends only on
the background and the point, and works for every normalized solution. -/
theorem uniform_cover (ha : 0<α) (hb : α<1) (lo : 0<ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ Q : BackgroundScale, SmallScale Q δ →
      ∀ z : Resolved, ∃ A : SchauderPatch, A.valid Q z δ ∧ A.unitEstimate Q ν α δ := by
  by_contra! bad
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have le (n : ℕ) : d n ≤ 1 := by
    exact one_div_le_one_div_of_le one_pos (le_add_of_nonneg_left (Nat.cast_nonneg n)) |>.trans (by simp)
  have lim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Q small z fail using fun n => bad (d n) (pos n) (le n)
  have shr := shrinking_of_small lim small
  obtain ⟨φ,hm,marks⟩ := classify_sites (P:=Q) z shr.cut shr.ratio
  have sh : Shrinking (geometry ∘ (Q ∘ φ)) := shr.subseq hm
  have he := lim.comp hm.tendsto_atTop
  have ep (n : ℕ) := pos (φ n)
  have cov : ∀ᶠ n in atTop, covered (Q (φ n)) (z (φ n)) ν α (d (φ n)) := by
    rcases marks with h | h | h
    · exact flat_tail ha hb lo sh he ep h
    · exact cap_tail ha hb lo sh he ep h
    · exact cone_tail ha hb lo sh he ep h
  obtain ⟨n,A,ok,est⟩ := cov.exists
  exact fail (φ n) A ok est

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
