import Ricci5.KummerScaledHessians

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform convergence on compact subsets in ordinary coordinates up
to order three. An error is measured before forming inverse matrices
or Christoffel symbols. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
namespace MetricBounds
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {m : MetricField} {α t L : ℝ} {S : Set E} {p x : E}

variable {Ω : Set E} {g : ℕ → MetricField} {G A B : MetricField} {M : ℝ}

def CompactC3 (Ω : Set E) (g : ℕ → MetricField) (G : MetricField) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ x∈K,
      JetBoundAt x (fun y => g n y - G y) (e n) ∧ ThirdAt (fun y => g n y - G y) x (e n)

theorem third_add {a b : E → ℝ} (ha : ContDiffAt ℝ 3 a x) (hb : ContDiffAt ℝ 3 b x)
    (i j k : I) :
    D (D (D (fun z => a z+b z) i) j) k x = D (D (D a i) j) k x + D (D (D b i) j) k x := by
  have e : D (D (fun z => a z+b z) i) j =ᶠ[𝓝 x] fun z => D (D a i) j z + D (D b i) j z := by
    filter_upwards [ha.eventually (by norm_num),hb.eventually (by norm_num)] with y ya yb
    exact SpatialJet.eval_add (.second i j) (ya.of_le (by norm_num)) (yb.of_le (by norm_num))
  rw [partial_germ_eq e]
  exact congrArg (fun A : E →L[ℝ] ℝ => A (Pi.single k 1))
    ((third_diff ha i j).hasFDerivAt.add (third_diff hb i j).hasFDerivAt).fderiv

theorem ThirdAt.add (a : ThirdAt A x L) (b : ThirdAt B x M) :
    ThirdAt (fun z => A z + B z) x (L+M) := by
  refine ⟨fun i j => (a.smooth i j).add (b.smooth i j),?_⟩
  intro i j l k u
  simp only [Matrix.add_apply,third_add (a.smooth i j) (b.smooth i j)]
  exact (abs_add_le _ _).trans (add_le_add (a.bound i j l k u) (b.bound i j l k u))

theorem fixed_third (d : ∀ i j, ContDiffAt ℝ 3 (fun z => G z i j) p) :
    ∃ s K : ℝ, 0<s ∧ 0≤K ∧ ∀ x∈closedBall p s, ThirdAt G x K := by
  obtain ⟨s,K,hs,hK,h⟩ := common_ball (p:=p) (P:=fun _ x L => ThirdAt G x L) (by
    intro φ _ x hx
    have sm : ∀ᶠ n in atTop, ∀ i j, ContDiffAt ℝ 3 (fun z => G z i j) (x n) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        hx.eventually ((d i j).eventually (by norm_num))
    have val (i j l k u : I) :
        ∀ᶠ n in atTop, |D (D (D (fun z => G z i j) l) k) u (x n)|≤(n:ℝ) := by
      have f : ContDiffAt ℝ 2 (D (fun z => G z i j) l) p :=
        ((d i j).fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
      have t : ContDiffAt ℝ 1 (D (D (fun z => G z i j) l) k) p :=
        (f.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
      have r : ContDiffAt ℝ 0 (D (D (D (fun z => G z i j) l) k) u) p :=
        (t.fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const
      exact eventually_small (r.continuousAt.tendsto.comp hx)
    have bound := eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun l => eventually_all.mpr fun k => eventually_all.mpr (val i j l k)
    exact (sm.and bound).mono fun _ h => ⟨h.1,h.2⟩)
  obtain ⟨_,hn⟩ := h.exists
  exact ⟨s,K,hs,hK,hn⟩

theorem CompactC3.third (lim : CompactC3 Ω g G) (ho : IsOpen Ω)
    (smooth : ∀ x∈Ω, ∀ i j, ContDiffAt ℝ 3 (fun z => G z i j) x) :
    LocalThird Ω g := by
  intro o hx
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨e,he,B⟩ := lim _ (isCompact_closedBall _ _) sub
  obtain ⟨s,K,hs,hK,F⟩ := fixed_third (smooth o hx)
  refine ⟨min r s,K+1,lt_min hr hs,by positivity,?_⟩
  filter_upwards [B,he.eventually_lt_const one_pos] with n hn en
  intro x h
  have a := F x (closedBall_subset_closedBall (min_le_right _ _) h)
  have b := (hn x (closedBall_subset_closedBall (min_le_left _ _) h)).2
  have v := b.add a
  simp only [sub_add_cancel] at v
  exact ⟨v.smooth,fun i j l k u => (v.bound i j l k u).trans (by linarith)⟩

end MetricBounds
end Physical
end Ricci5.Kummer.Concentration
