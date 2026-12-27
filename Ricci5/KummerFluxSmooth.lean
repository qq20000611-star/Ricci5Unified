import Ricci5.KummerFluxSilent

/-! # Smoothness of rescaled Ricci tensor entries on the positive locus -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

set_option synthInstance.maxSize 6000
open Kummer Kummer.CanonicalForm Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)
open Pencil (Sheet Stroke Input Positive)
variable {G H : Input C2} {g h : Jet Room} {b : Sharp Room} {s r : ℝ}
    {u w : Stroke} {K : Sheet C2} {p : C2} {x y : Room}
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {M : Reduction.Model D} {e : D} {c : D × ℝ}
    {I : Type} {f : Filter I} {P : I → D × ℝ} {V : I → Jet Room} {ε : I → ℝ}

abbrev Factors := (Shift C2 × Jet Room) × Sharp Room

def entry (x y : Room) (v : Factors) := ricci frame (v.1.1.split v.1.2) v.2 x y

theorem entry_smooth (x y : Room) : ContDiff ℝ ∞ (entry x y) :=
  smooth_ricci frame (smooth_Shift_split contDiff_fst.fst contDiff_fst.snd)
    contDiff_snd contDiff_const contDiff_const

def point (M : Reduction.Model D) (p : ((D × ℝ) × Jet Room) × ℝ) := M.input p.1.1

def inset (p : ((D × ℝ) × Jet Room) × ℝ) := p.2 • p.1.2

def factors (M : Reduction.Model D) (p : ((D × ℝ) × Jet Room) × ℝ) : Factors :=
  (((point M p).shift,(point M p).base+inset p),(point M p).inv (inset p))

def value (M : Reduction.Model D) (x y : Room) := entry x y ∘ factors M

theorem inset_smooth : ContDiff ℝ ∞ (inset (D:=D)) := contDiff_snd.smul contDiff_fst.snd

theorem point_smooth (d : Reduction.Ready M e) :
    ContDiffAt ℝ ∞ (point M) (((e,0),h),0) :=
  d.smooth.comp (((e,0),h),0) (f:=fun p => p.1.1) contDiffAt_fst.fst

theorem total_pos (d : Reduction.Ready M e) :
    Positive ((point M (((e,0),h),0)).base + inset (((e,0),h),0)).val := by
  simpa only [point,inset,zero_smul,add_zero] using d.pos

theorem inverse_smooth (d : Reduction.Ready M e) :
    ContDiffAt ℝ ∞ (fun p => (point M p).inv (inset p)) (((e,0),h),0) :=
  Input.smooth_inv (point_smooth d) inset_smooth.contDiffAt (total_pos d)

theorem factors_smooth (d : Reduction.Ready M e) :
    ContDiffAt ℝ ∞ (factors M) (((e,0),h),0) := by
  have q := point_smooth (h:=h) d
  exact (q.snd.snd.fst.prodMk (q.fst.add inset_smooth.contDiffAt)).prodMk (inverse_smooth d)

theorem value_smooth (d : Reduction.Ready M e) (x y : Room) :
    ContDiffAt ℝ ∞ (value M x y) (((e,0),h),0) :=
  (entry_smooth x y).contDiffAt.comp _ (factors_smooth d)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem value_eq (M : Reduction.Model D) (x y : Room) (p : ((D × ℝ) × Jet Room) × ℝ) :
    value M x y p = part (point M p) (inset p) x y := by
  simp only [value,Function.comp_apply,entry,factors,part]

end Ricci5.Flux
