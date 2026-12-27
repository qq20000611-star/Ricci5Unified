import Ricci5.KummerA4Gauge

/-! # One set of constants for both event neighborhoods -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

/-- Three bounds at a fixed event. All are uniform over the closed unit ball. -/
structure Local (p : Params) (hz : z ∈ Ioo 0 Real.pi) (c r m D : ℝ) : Prop where
  gauge : ∀ u ∈ p.strip, p.ρ c u ≤ r → m * p.ρ c u ≤ σ p z u
  lower : ∀ e : Errors p (.pair z hz), ‖e‖ ≤ 1 →
    ∀ u ∈ p.strip, u.1 < p.T → p.ρ c u ≤ r → m * p.ρ c u ^ p.k ≤ mag (corePair e) u
  annulus : ∀ e : Errors p (.pair z hz), ‖e‖ ≤ 1 →
    ∀ u ∈ p.strip, u.1 < p.T → p.ρ c u ≤ r → D*par p u.1 ≤ |u.2-c| →
      m * p.ρ c u ^ p.n ≤ corePair e 0 .v u

theorem Local.weaken (h : Local p hz c r m D) {r' m' D' : ℝ}
    (e : r' ≤ r) (j : m' ≤ m) (k : D ≤ D') : Local p hz c r' m' D' := by
  have a (u : Point) := p.ρ_nn c u
  refine ⟨fun u x b => (mul_le_mul_of_nonneg_right j (a u)).trans (h.gauge u x (b.trans e)),
    fun f w u x l b => (mul_le_mul_of_nonneg_right j (pow_nonneg (a u) _)).trans
      (h.lower f w u x l (b.trans e)),?_⟩
  exact fun f w u x l b y => (mul_le_mul_of_nonneg_right j (pow_nonneg (a u) _)).trans
    (h.annulus f w u x l (b.trans e) ((mul_le_mul_of_nonneg_right k (par_pos l).le).trans y))

theorem at_sign (p : Params) (a : (Pattern.pair z hz).atEvent c) :
    ∃ r m D : ℝ, 0 < r ∧ 0 < m ∧ 0 < D ∧ Local p hz c r m D := by
  obtain ⟨r₁,m₁,i₁,k₁,h₁⟩ := σ_lower (p:=p) a
  obtain ⟨r₂,m₂,i₂,k₂,h₂⟩ := lower_phase a p 1
  obtain ⟨r₃,D,m₃,i₃,j,k₃,h₃⟩ := annuli a p 1
  refine ⟨min r₁ (min r₂ r₃),min m₁ (min m₂ m₃),D,by positivity,by positivity,j,?_⟩
  constructor
  · intro u h b
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (p.ρ_nn c _)).trans
      (h₁ u h ((Params.dx c h).trans (le_min_iff.mp b).1))
  · intro f w u h l b
    exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_left _ _))
      (pow_nonneg (p.ρ_nn c _) _)).trans (h₂ f w u h l (le_min_iff.mp (le_min_iff.mp b).2).1)
  intro f w u h l b y
  exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_right _ _))
    (pow_nonneg (p.ρ_nn c _) _)).trans (h₃ f w u h l (le_min_iff.mp (le_min_iff.mp b).2).2 y)

structure Neighborhoods (p : Params) (hz : z ∈ Ioo 0 Real.pi) (r m D : ℝ) : Prop where
  rad : 0 < r
  sep : r < z
  edge : r < Real.pi-z
  small : 2*r < p.R
  gap : 0 < m
  wide : 1 ≤ D
  both : ∀ c, (Pattern.pair z hz).atEvent c → Local p hz c (2*r) m D

theorem neighborhoods (p : Params) (hz : z ∈ Ioo 0 Real.pi) :
    ∃ r m D : ℝ, Neighborhoods p hz r m D := by
  obtain ⟨r₁,m₁,D₁,i₁,k₁,_,h₁⟩ := at_sign p (Pattern.pair z hz).atCenter
  obtain ⟨r₂,m₂,D₂,i₂,k₂,_,h₂⟩ := at_sign p (Pattern.pair z hz).atNegative
  obtain ⟨i,j⟩ := hz
  have h := sub_pos.mpr j
  have q := p.radius.1
  let r := min z (min (Real.pi-z) (min p.R (min r₁ r₂))) / 4
  have v : 0 < r := by unfold r; positivity
  have l : 4*r ≤ min z (min (Real.pi-z) (min p.R (min r₁ r₂))) := by unfold r; linarith
  simp only [le_min_iff] at l
  obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := l
  refine ⟨r,min m₁ m₂,max 1 (max D₁ D₂),v,by linarith,by linarith,by linarith,
    by positivity,le_max_left _ _,?_⟩
  rintro c (rfl|rfl)
  · exact h₁.weaken (by linarith) (min_le_left _ _) (le_max_of_le_right (le_max_left _ _))
  exact h₂.weaken (by linarith) (min_le_right _ _) (le_max_of_le_right (le_max_right _ _))

end Mirror

end Ricci5.Kummer.Terminal
