import Ricci5.KummerA4AnchoredLocal

/-! # Reflection-preserving localized anchoring and compatibility with the coefficient norms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

variable {φ : Motion} {ι : Type} [Fintype ι] {P : Coefficients ι}

theorem Aligned.controlled (a : Aligned p P.A P.B G M r φ) (j : p.a = 1)
    {hz : φ.z ∈ Ioo 0 Real.pi} (k : P.Compatible p (.pair φ.z hz))
    (f : Holder p P.A) (l : ∀ i j, Holder p (P.C i j)) :
    ∃ H L : ℝ, (φ.system P).Controlled p (.pair φ.z hz) H L := by
  obtain ⟨X,i,h⟩ := (a.top f).sub (Holder.const p p.a)
  obtain ⟨Y,m,g⟩ := a.transformed_drift f
  choose R _ v using fun t : ι × ι => a.comp (l t.1 t.2)
  obtain ⟨N,n,c⟩ := collect_cost R
  have o : ∀ i j, GlobalF p ((φ.system P).C i j) N :=
    fun i j => Source.mono (v (i,j)) zero_lt_one (c _)
  have s := cost_nn p a.drift.nn
  refine ⟨X+Y+N,2*cost p M+N,a.compatible k,by positivity,by positivity,?_,
    a.local_coefficients j n.le o⟩
  exact ⟨(Source.unit h 2).mono zero_lt_one (by linarith),
    (Source.unit g 1).mono zero_lt_one (by linarith),
    fun i j => Source.mono (o i j) zero_lt_one (by linarith)⟩

theorem anchor (d : Drift p B G M) (hz : z ∈ Ioo 0 Real.pi) (w : Flat p A z) (i : 0 < r) :
    ∃ b χ, Path p B z b ∧ Cutoff z r χ ∧
      ∀ K : ℝ, 0 < K → ∃ q, Short p q ∧ q.R < K ∧ q.T-q.t₀ < K ∧
        Aligned q A B G M r ⟨z,b,χ⟩ := by
  obtain ⟨b,g⟩ := d.path z
  obtain ⟨χ,a⟩ := cutoff hz i
  exact ⟨b,χ,g,a,fun K v => Motion.align (φ:=⟨z,b,χ⟩) d a g w v⟩

theorem anchored_system (d : Drift p P.B G M) (hz : z ∈ Ioo 0 Real.pi) (w : Flat p P.A z)
    (j : p.a = 1) (k : P.Compatible p (.pair z hz))
    (f : Holder p P.A) (l : ∀ i j, Holder p (P.C i j)) (i : 0 < r) :
    ∃ b χ, Path p P.B z b ∧ Cutoff z r χ ∧ ∀ K : ℝ, 0 < K →
      ∃ q H L, Short p q ∧ q.R < K ∧ q.T-q.t₀ < K ∧
        Aligned q P.A P.B G M r ⟨z,b,χ⟩ ∧
        ((Motion.mk z b χ).system P).Controlled q (.pair z hz) H L := by
  obtain ⟨b,χ,x,y,t⟩ := anchor d hz w i
  refine ⟨b,χ,x,y,fun _ v => ?_⟩
  obtain ⟨q,e,n,m,h⟩ := t _ v
  obtain ⟨H,L,g⟩ := h.controlled (hz:=hz) (e.speed.trans j) (e.compatible k)
    (e.holder_map f) (fun i j => e.holder_map (l i j))
  exact ⟨q,H,L,e,n,m,h,g⟩

end Anchor

end Ricci5.Kummer.Terminal
