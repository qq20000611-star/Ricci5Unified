import Ricci5.KummerLinkPole

/-! Polar amplitudes. Only integrability of the actual energy is required, not boundedness of a quotient near either coordinate pole. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


structure Data where
  A : ℝ → ℝ
  P : ℝ → ℝ
  C : ℝ → ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  ca : ContinuousOn A polar
  cp : ContinuousOn P polar
  cc : ContinuousOn C polar
  cu : ContinuousOn U polar
  cv : ContinuousOn V polar
  dp : ∀ x ∈ polar, HasDerivAt P (U x) x
  dc : ∀ x ∈ polar, HasDerivAt C (V x) x
  pole : ∀ x ∈ ({0,π} : Set ℝ), P x = cos x * C x

variable (b : Data)
def hel (m n x : ℝ) := H m n (b.A x) (b.P x) (b.C x) (b.U x) (b.V x)
def eng (m n x : ℝ) := E m n (sin x) (cos x) (b.A x) (b.P x) (b.C x) (b.U x) (b.V x)
def horiz (x : ℝ) := b.P x - cos x * b.C x
def horizD (x : ℝ) := b.U x - (-sin x * b.C x + cos x * b.V x)
def first (m n x : ℝ) := X m n (b.P x) (b.C x)
def third (m n x : ℝ) := Z m n (cos x) (b.A x) (b.U x) (b.V x)

structure Finite (m n : ℝ) : Prop where
  poleX : ∀ x ∈ ({0,π} : Set ℝ), first b m n x = 0
  poleZ : ∀ x ∈ ({0,π} : Set ℝ), third b m n x = 0
  int : IntegrableOn (eng b m n) polar

theorem hel_int (m n : ℝ) : IntegrableOn (hel b m n) polar := by
  have h : ContinuousOn (hel b m n) polar := by
    unfold hel H X Y
    exact ((b.ca.mul ((continuousOn_const.mul b.cc).sub (continuousOn_const.mul b.cp))).add
      (b.cp.mul ((continuousOn_const.mul b.ca).sub b.cv))).add
      (b.cc.mul (b.cu.add (continuousOn_const.mul b.ca)))
  exact h.integrableOn_compact isCompact_Icc

theorem horiz_cont : ContinuousOn (horiz b) polar :=
  b.cp.sub (continuous_cos.continuousOn.mul b.cc)

theorem horiz_deriv {x : ℝ} (hx : x ∈ polar) :
    HasDerivAt (horiz b) (horizD b x) x :=
  (b.dp x hx).sub ((hasDerivAt_cos x).mul (b.dc x hx))

theorem horiz_zero {x : ℝ} (hx : x ∈ ({0,π} : Set ℝ)) : horiz b x = 0 :=
  sub_eq_zero.mpr (b.pole x hx)

theorem pole_cont (hf : Finite b 0 0) : ContinuousOn (poleTerm (horiz b)) polar := by
  apply polar_cont (horiz_cont b)
  intro x hx
  refine ⟨horiz_zero b hx, ?_⟩
  have h := hf.poleZ x hx
  have hi : x ∈ polar := by
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp [polar, pi_pos.le]
  have hs : sin x = 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp
  have e : horizD b x = 0 := by
    unfold third Z Y at h
    unfold horizD
    rw [hs]
    linarith
  exact e ▸ horiz_deriv b hi


end Ricci5.EguchiHanson.Link.Mode
