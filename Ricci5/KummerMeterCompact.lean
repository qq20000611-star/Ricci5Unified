import Ricci5.KummerCylinderCompact

/-! # From local decay to compact parabolic Hölder control -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meter

open Kummer.AxisHeat Parametrix AtlasHeat Cylinder
variable {I : Type*} {p : Ultrafilter I} {f : I → Field} {x u : I → Y}
  {z y : Y} {T α ε : ℝ} {D : Set Y}
def Check (F : Field) (α ε : ℝ) (z y : Y) :=
  |F z| ≤ ε ∧ ∀ h, 0 < h → Near z y h → |F y - F z| ≤ ε * h^α

theorem sample (c : Decays p T α f z) (v : 0 < ε)
    (a : Tendsto x p (𝓝[slab T] z)) : ∀ᶠ i in p, |f i (x i)| ≤ ε := by
  obtain ⟨D,b,d⟩ := c.bound v
  filter_upwards [d,a.eventually b] with i h e using h.1 _ e

theorem pair (k : 0 ≤ α) (v : 0 < ε) (c : Decays p T α f z) (d : Decays p T α f y)
    (a : Tendsto x p (𝓝[slab T] z)) (b : Tendsto u p (𝓝[slab T] y)) :
    ∀ᶠ i in p, Check (f i) α ε (x i) (u i) := by
  by_cases eq : y = z
  · subst y
    obtain ⟨D,m,h⟩ := c.bound v
    filter_upwards [h,a.eventually m,b.eventually m] with i w e r
    exact ⟨w.1 _ e,fun _ t => w.2 e r t⟩
  let δ := min (dist y z/2) 1
  have j := dist_pos.mpr eq
  have w : 0 < δ := lt_min (half_pos j) one_pos
  have h : δ < dist y z := (min_le_left _ _).trans_lt (half_lt_self j)
  have q := (b.mono_right nhdsWithin_le_nhds).dist (a.mono_right nhdsWithin_le_nhds)
  have e : 0 < ε*δ^α/2 := by positivity
  filter_upwards [q.eventually (le_mem_nhds h),sample c v a,sample c e a,sample d e b]
    with i m h₀ x₀ u₀
  refine ⟨h₀,fun t r n => ?_⟩
  have g : δ ≤ t := by
    rcases le_total 1 t with v|v
    · exact (min_le_right _ _).trans v
    rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm] at m
    exact m.trans (max_le (n.time.trans (by nlinarith)) n.space)
  exact (abs_sub _ _).trans (((add_le_add u₀ x₀).trans_eq (add_halves _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow w.le g k) v.le))

theorem compact (k : 0 ≤ α) (v : 0 < ε) (c : IsCompact D) (d : D ⊆ slab T)
    (h : ∀ y ∈ D, Decays p T α f y) :
    ∀ᶠ i in p, Bdd D (f i) ε ∧ Osc D (f i) α ε := by
  have j : ∀ᶠ i in p, ∀ u ∈ D ×ˢ D, Check (f i) α ε u.1 u.2 := by
    apply sweep (c.prod c)
    intro u w m t a
    exact pair k v (h _ m.1) (h _ m.2)
      (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.comp t,a.mono fun _ j => d j.1⟩)
      (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.tendsto.comp t,a.mono fun _ j => d j.2⟩)
  exact j.mono fun _ b => ⟨fun x e => (b (x,x) ⟨e,e⟩).1,
    fun x e y g t => (b (x,y) ⟨e,g⟩).2 t⟩

end Ricci5.Meter
