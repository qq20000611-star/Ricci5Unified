import Ricci5.KummerA3Boxes

/-! # The exact error εₙ and the geometry of the moving scale -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

/-- Each point names a material axial pair and its radii. The outer
Dirichlet radius is denoted by R, the cutoff radius by I. -/
structure Scales (D : ℕ → Type*) where
  a : ∀ n, D n → ℝ
  I : ∀ n, D n → ℝ
  R : ∀ n, D n → ℝ
  L : ∀ n, D n → ℝ
  p : ℝ
  σ : ℝ
  range : σ ∈ Ioo (0:ℝ) 2
  pos : ∀ n x, 0 < a n x
  inner : ∀ n x, a n x ≤ I n x
  collar : ∀ n x, 4*I n x ≤ R n x
  length : ∀ n x, R n x ≤ L n x
  ρ : ℕ → ℝ
  slow : ℕ → ℝ
  separated : ℕ → ℝ
  geo : ℕ → ℝ
  outer : ∀ n x, R n x ≤ ρ n
  short : ∀ n x, R n x/L n x ≤ slow n
  thin : ∀ n x, a n x/I n x ≤ separated n
  nonneg : ∀ n, 0 ≤ geo n
  shrinks : Tendsto ρ atTop (𝓝 0)
  freezes : Tendsto slow atTop (𝓝 0)
  separates : Tendsto separated atTop (𝓝 0)
  defect : Tendsto geo atTop (𝓝 0)

namespace Scales
variable {D : ℕ → Type*} [∀ n, Nonempty (D n)] (s : Scales D)

def A (n : ℕ) (x : D n) := s.a n x ^ s.p / s.L n x ^ 2
def ω (n : ℕ) (x : D n) (r : ℝ) := s.A n x * (s.a n x / (s.a n x + r))^s.σ

def localError (n : ℕ) (x : D n) :=
  s.a n x / s.L n x + (s.a n x / s.I n x)^(s.σ+2)
def ε (n : ℕ) := (⨆ x, s.localError n x) + s.geo n

omit [∀ n, Nonempty (D n)] in
theorem radii (n) (x) :
    0 < s.I n x ∧ s.I n x ≤ s.R n x ∧ 0 < s.R n x ∧ 0 < s.L n x := by
  have a := (s.pos n x).trans_le (s.inner n x)
  have b : s.I n x ≤ s.R n x := by linarith [s.collar n x]
  exact ⟨a,b,a.trans_le b,(a.trans_le b).trans_le (s.length n x)⟩

omit [∀ n, Nonempty (D n)] in
theorem positive (n) (x) {r} (hr : 0 ≤ r) : 0 < s.ω n x r := by
  have ha := s.pos n x
  have hl := (s.radii n x).2.2.2
  unfold ω A
  positivity

omit [∀ n, Nonempty (D n)] in
theorem bound (n) (x) :
    s.localError n x ≤ s.slow n + s.separated n ^ (s.σ+2) := by
  obtain ⟨hi,hb,_,hl⟩ := s.radii n x
  exact add_le_add ((div_le_div_of_nonneg_right ((s.inner n x).trans hb) hl.le).trans (s.short n x))
    (Real.rpow_le_rpow (div_pos (s.pos n x) hi).le (s.thin n x) (by linarith [s.range.1]))

omit [∀ n, Nonempty (D n)] in
theorem point (n) (x) : s.localError n x + s.geo n ≤ s.ε n :=
  add_le_add (le_ciSup ⟨_,forall_mem_range.mpr (s.bound n)⟩ x) le_rfl

theorem nn (n) : 0 ≤ s.ε n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (D n))
  obtain ⟨hi,_,_,hl⟩ := s.radii n x
  have h := s.pos n x
  exact (add_nonneg (by unfold localError; positivity) (s.nonneg n)).trans (s.point n x)

theorem small : Tendsto s.ε atTop (𝓝 0) := by
  have a : 0 < s.σ + 2 := by linarith [s.range.1]
  have h : Tendsto (fun n => s.slow n + s.separated n^(s.σ + 2) + s.geo n) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow a.ne',add_zero] using
      (s.freezes.add (s.separates.rpow_const (p:=s.σ+2) (Or.inr a.le))).add s.defect
  exact squeeze_zero s.nn (fun n => add_le_add (ciSup_le (s.bound n)) le_rfl) h

omit [∀ n, Nonempty (D n)] in
theorem chart (n) (x) (z t : ℝ) (S : Set Ricci5.PeriodMoments.AxialPoint) :
    ∃ b : Box, b.a = s.a n x ∧ b.L = s.L n x ∧ b.R = s.I n x ∧
      b.A = s.A n x ∧ b.axis = z ∧ b.time = t ∧ b.domain = S := by
  obtain ⟨_,h,_,hl⟩ := s.radii n x
  have ha := s.pos n x
  exact ⟨⟨S,_,_,_,_,ha,((s.inner n x).trans h).trans (s.length n x),s.inner n x,
    show 0 < s.A n x by unfold A; positivity,t,z⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Scales
end Ricci5.Kummer.MovingCap
