import Ricci5.CapScaleReduction

/-! The contradiction argument for the moving-cap estimate. Both norms
are normalized at once, so a possible multiplier-dominated sequence is
also tested. No linear structure on the set of solutions is required. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.CapHeat

structure StripNorms (D : ℕ → Type*) (P : ∀ n, D n → Type*) where
  X : ∀ n, D n → ℝ
  Y : ∀ n, D n → ℝ
  Λ : ∀ n, D n → ℝ
  value : ∀ n d, P n d → ℝ
  value_nn : ∀ n d p, 0≤value n d p
  nonempty : ∀ n d, Nonempty (P n d)
  section_nn : ∀ n d, 0≤X n d
  data_nn : ∀ n d, 0≤Y n d
  multiplier_nn : ∀ n d, 0≤Λ n d

namespace StripNorms
variable {D : ℕ → Type*} {P : ∀ n, D n → Type*} (a : StripNorms D P)
def total (n : ℕ) (d : D n) := a.X n d+a.Λ n d

def LocalSchauder (C : ℝ) : Prop := ∀ n d V, 0≤V → (∀ p, a.value n d p≤V) →
  a.X n d≤C*(V+a.Y n d+a.Λ n d)

def MultiplierBound (K : ℝ) (ε : ℕ → ℝ) : Prop :=
  ∀ n d, a.Λ n d≤K*(a.Y n d+ε n*a.X n d)

/-- A geometric input. The relative error and multiplier vanish along
the initial sequence. Only the complete core needs model extraction.
On both flat regimes one may work with prelimit annular estimates. -/
def ModelCompactness : Prop :=
  ∀ (n : ℕ → ℕ) (d : ∀ k, D (n k)) (p : ∀ k, P (n k) (d k)),
    Tendsto n atTop atTop →
    (∀ k, 0<a.total (n k) (d k)) →
    Tendsto (fun k => a.Y (n k) (d k)/a.total (n k) (d k)) atTop (𝓝 0) →
    Tendsto (fun k => a.Λ (n k) (d k)/a.total (n k) (d k)) atTop (𝓝 0) →
    Nonempty (RescaledCharts (fun k => a.value (n k) (d k) (p k)/a.total (n k) (d k)))

theorem uniform_projected_estimate {C K : ℝ} {ε : ℕ → ℝ}
    (hc : 0<C) (hk : 0≤K) (he : ∀ n, 0≤ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (sch : a.LocalSchauder C) (mult : a.MultiplierBound K ε) (comp : a.ModelCompactness) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N, ∀ d, a.X n d+a.Λ n d≤B*a.Y n d := by
  classical
  by_contra! bad
  have chooseBad (k : ℕ) : ∃ n, ∃ d : D n, k≤n ∧ ((k:ℝ)+1)*a.Y n d<a.total n d := by
    obtain ⟨n,hn,d,h⟩ := bad (k+1) (by positivity) k
    exact ⟨n,d,hn,h⟩
  choose n d hn fail using chooseBad
  let U := fun k => a.total (n k) (d k)
  let Y := fun k => a.Y (n k) (d k)
  let L := fun k => a.Λ (n k) (d k)
  have pos (k : ℕ) : 0<U k :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (a.data_nn _ _)) (fail k)
  have nlim : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have ylim : Tendsto (fun k => Y k/U k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg (a.data_nn _ _) (pos k).le)
      (g:=fun k : ℕ => 1/((k:ℝ)+1)) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [div_le_div_iff₀ (pos k) (by positivity),one_mul,mul_comm]
    exact (fail k).le
  have llim : Tendsto (fun k => L k/U k) atTop (𝓝 0) := by
    have up : Tendsto (fun k => K*(Y k/U k+ε (n k))) atTop (𝓝 0) := by
      simpa using! (ylim.add (he0.comp nlim)).const_mul K
    apply squeeze_zero (fun k => div_nonneg (a.multiplier_nn _ _) (pos k).le) _ up
    intro k
    rw [div_le_iff₀ (pos k),mul_assoc,add_mul,div_mul_cancel₀ _ (pos k).ne']
    exact (mult _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a.multiplier_nn _ _)) (he _))) hk)
  have near (k : ℕ) : ∃ p : P (n k) (d k),
      U k≤C*(a.value (n k) (d k) p+Y k+L k)+L k+U k/2 := by
    let V := U k/(2*C)
    by_cases hv : ∀ p, a.value (n k) (d k) p≤V
    · obtain ⟨p⟩ := a.nonempty (n k) (d k)
      have hp : 0<U k := pos k
      have b := sch _ _ V (by unfold V; positivity) hv
      have e : C*V=U k/2 := by unfold V; field_simp
      refine ⟨p,?_⟩
      have vpos : 0≤a.value (n k) (d k) p := a.value_nn _ _ _
      change a.X (n k) (d k)≤C*(V+Y k+L k) at b
      have rel : U k=a.X (n k) (d k)+L k := rfl
      linarith [mul_nonneg hc.le vpos]
    · push Not at hv
      obtain ⟨p,hp⟩ := hv
      refine ⟨p,?_⟩
      have e : C*V=U k/2 := by unfold V; field_simp
      have yn : 0≤Y k := a.data_nn _ _
      have ln : 0≤L k := a.multiplier_nn _ _
      linarith [mul_lt_mul_of_pos_left hp hc,mul_nonneg hc.le yn,mul_nonneg hc.le ln]
  choose p hp using near
  obtain ⟨charts⟩ := comp n d p nlim pos ylim llim
  obtain ⟨φ,hφ,model⟩ := charts.select
  let v := fun k => a.value (n k) (d k) (p k)
  have lim : Tendsto (fun k => v (φ k)/U (φ k)) atTop (𝓝 0) :=
    model.vanish (fun k => div_nonneg (a.value_nn _ _ _) (pos (φ k)).le)
  have slim : Tendsto (fun k => C*(v (φ k)/U (φ k)+Y (φ k)/U (φ k)+L (φ k)/U (φ k))+L (φ k)/U (φ k)) atTop (𝓝 0) := by
    have ys := ylim.comp hφ.tendsto_atTop
    have ls := llim.comp hφ.tendsto_atTop
    simpa only [add_zero,mul_zero] using! (((lim.add ys).add ls).const_mul C).add ls
  have positive : (1:ℝ)/2≤0 := by
    apply ge_of_tendsto slim
    filter_upwards with j
    let k := φ j
    change (1:ℝ)/2≤C*(v k/U k+Y k/U k+L k/U k)+L k/U k
    rw [←add_div,←add_div,←mul_div_assoc,←add_div,le_div_iff₀ (pos k)]
    dsimp only [v]
    linarith [hp k]
  norm_num at positive

end StripNorms
end Ricci5.Kummer.CapHeat
