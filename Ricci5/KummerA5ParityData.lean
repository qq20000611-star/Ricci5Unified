import Ricci5.KummerA5System

/-! # Smooth fields on a closed time strip and the axial derivative at a fixed point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {f v : Fn} {t : ℝ}

theorem strip_unique (p : Params) : UniqueDiffOn ℝ p.strip := by
  have e : p.strip = p.I ×ˢ (univ : Set ℝ) := by ext; simp [Params.strip]
  rw [e]; exact (uniqueDiffOn_Icc p.span).prod uniqueDiffOn_univ

def alongAxis (p : Params) (f : Fn) : Fn :=
  fun u => fderivWithin ℝ f p.strip u (0,1)
def alongTime (p : Params) (f : Fn) : Fn :=
  fun u => fderivWithin ℝ f p.strip u (1,0)

theorem smooth_axis (a : ContDiffOn ℝ ∞ f p.strip) :
    ContDiffOn ℝ ∞ (alongAxis p f) p.strip :=
  (a.fderivWithin (strip_unique _) (m:=∞) (by simp)).clm_apply contDiffOn_const

theorem smooth_time (a : ContDiffOn ℝ ∞ f p.strip) :
    ContDiffOn ℝ ∞ (alongTime p f) p.strip :=
  (a.fderivWithin (strip_unique _) (m:=∞) (by simp)).clm_apply contDiffOn_const

theorem spatial_smooth (a : ContDiffOn ℝ ∞ f p.strip) :
    Spatial p f (alongAxis p f) := by
  intro t h x
  have u := (a.differentiableOn (by simp) (t,x) h).hasFDerivWithinAt
  apply hasDerivWithinAt_univ.mp
  exact u.comp_hasDerivWithinAt (f:=fun y => (t,y)) x
    (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).hasDerivWithinAt)
    (fun _ _ => h)

theorem temporal_smooth (a : ContDiffOn ℝ ∞ f p.strip) :
    Temporal p f (alongTime p f) := by
  intro x t h
  have u := (a.differentiableOn (by simp) (t,x) h).hasFDerivWithinAt
  exact u.comp_hasDerivWithinAt (f:=fun s => (s,x)) t
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
    (fun _ l => l)

theorem parity_zero (a : evenOn p f) (l : Spatial p f v) (h : t ∈ p.I) : v (t,0) = 0 := by
  have e : (fun y => f (t,-y)) = fun y => f (t,y) := funext fun y => a _ (show (t,y) ∈ p.strip from h)
  have d : HasDerivAt (fun y => f (t,-y)) (v (t,-0)*(-1)) 0 :=
    (l t h (-0)).comp 0 (hasDerivAt_id' 0).neg
  rw [e,neg_zero] at d
  linarith [d.unique (l t h 0)]

theorem oddOn.zero (a : oddOn p f) (h : t ∈ p.I) : f (t,0) = 0 := by
  have e := a (t,0) h
  simp only [flip,neg_zero] at e; linarith

theorem continuous_bound (a : ContinuousOn f p.strip) (c : ℝ) :
    ∃ M : ℝ, 0 < M ∧ Bdd (patch p c 2) f M := by
  let D := p.I ×ˢ Icc (c-2) (c+2)
  have z : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,l⟩ := z.exists_bound_of_continuousOn (a.mono fun _ m => m.1)
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun x h => ?_⟩
  obtain ⟨u,v⟩ := abs_le.mp h.space
  rw [←Real.norm_eq_abs]
  exact (l x ⟨h.mem,by constructor <;> linarith⟩).trans (le_max_right _ _)

end Ricci5.Kummer.Terminal
