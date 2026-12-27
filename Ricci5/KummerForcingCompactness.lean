import Ricci5.KummerSmoothPhysicalForms
import Ricci5.KummerForcingNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smallness in the single-background forcing norm supplies every residual
test used in the cap, flat torus and intermediate-cone exclusion results. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Annular Schauder

def physicalForcing (P : BackgroundScale) (δ : ℝ) (u : OneForm) : RowFamily :=
  fun c => c.rows P δ u

private theorem local_forcing_tail {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {B : ℕ → ℝ} {δ α h w : ℝ}
    {c : ℕ → LocalPatch} (hu : ∀ n, SmoothInCharts (u n))
    (H : ∀ n, ForcingBound (P n) δ α (physicalForcing (P n) δ (u n)) (B n))
    (lim : Tendsto B atTop (𝓝 0)) (hh : 0<h) (h1 : h≤1) (wp : 0<w) (weight : ∀ n, rowWeight δ h (c n)=w)
    (valid : ∀ᶠ n in atTop, Admissible (P n) h (c n)) :
    (∀ᶠ n in atTop, (c n).regularOn (P n) (u n) h ∧ ∀ k, HolderOn ((c n).rows (P n) δ (u n) k)
      (closedBall 0 h) α (1/(w*h^α))) ∧ ∀ k, Tendsto (fun n => (c n).rows (P n) δ (u n) k 0) atTop (𝓝 0) := by
  constructor
  · filter_upwards [valid,lim.eventually_lt_const one_pos] with n hn bn
    refine ⟨(hu n).regular hn,fun k => ?_⟩
    simpa only [physicalForcing,weight] using (((H n).mono bn.le) _ h hh h1 hn k).2
  · intro k
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [valid,lim.eventually_lt_const (mul_pos hε wp)] with n hn bn
    have v := ((H n) _ h hh h1 hn k).1 0 (mem_closedBall_self hh.le)
    rw [weight] at v
    rw [Real.dist_eq,sub_zero]
    exact v.trans_lt ((div_lt_iff₀ wp).mpr bn)

/-- All three original physical controls, including testing every
intermediate dilation after passage to any subsequence. -/
theorem forcing_controls {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {B : ℕ → ℝ} {δ α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hu : ∀ n, SmoothInCharts (u n)) (H : ∀ n, ForcingBound (P n) δ α (physicalForcing (P n) δ (u n)) (B n))
    (lim : Tendsto B atTop (𝓝 0)) :
    (∀ b s, PhysicalCapRows P δ α u b s) ∧ (∀ b s, VanishingCapRows P δ u b s) ∧
      PhysicalWindowRows P δ α u ∧ VanishingWindowRows P δ u ∧ IntermediateShellRows P δ α u := by
  have cap b s p := local_forcing_tail hu H lim (capTestRadius_pos p) (capTestRadius_le_one p)
    one_pos (fun _ => rfl)
    (admissible_core_tail ha sep b s p)
  have win t (ht : t∉range halfPeriod) : ∃ h J : ℝ, 0<h ∧ 0≤J ∧
      (∀ᶠ n in atTop, (LocalPatch.window t).regularOn (P n) (u n) h ∧ ∀ k,
        HolderOn ((LocalPatch.window t).rows (P n) δ (u n) k) (closedBall 0 h) α J) ∧
      ∀ k, Tendsto (fun n => (LocalPatch.window t).rows (P n) δ (u n) k 0) atTop (𝓝 0) := by
    obtain ⟨h,hh,h1,ok⟩ := admissible_window_tail hS ht
    have wp := rowWeight_pos δ hh (.window t)
    exact ⟨h,_,hh,one_div_nonneg.mpr (mul_pos wp (Real.rpow_pos_of_pos hh α)).le,
      local_forcing_tail hu H lim hh h1 wp (fun _ => rfl) ok⟩
  refine ⟨fun b s p => ⟨capTestRadius p,_,capTestRadius_pos p,
    one_div_nonneg.mpr (mul_pos one_pos (Real.rpow_pos_of_pos (capTestRadius_pos p) α)).le,
    (cap b s p).1⟩,fun b s p => (cap b s p).2,?_,?_,?_⟩
  · intro t ht
    obtain ⟨h,J,hh,hJ,v,_⟩ := win t ht
    exact ⟨h,J,hh,hJ,v⟩
  · intro t ht
    obtain ⟨_,_,_,_,_,v⟩ := win t ht
    exact v
  · intro φ hm r hr hp rel b s z unit hl
    obtain ⟨h,hh,h1,ok⟩ := admissible_shell_tail (P:=P ∘ φ) (ha.comp hm.tendsto_atTop) hr hp rel b s unit hl
    have v := local_forcing_tail (P:=P ∘ φ) (u:=u ∘ φ) (B:=B ∘ φ) (fun n => hu (φ n)) (fun n => H (φ n))
      (lim.comp hm.tendsto_atTop) hh h1 one_pos (fun _ => rfl) ok
    exact ⟨⟨h,_,hh,by positivity,v.1⟩,v.2⟩

end Ricci5.Kummer.Concentration
