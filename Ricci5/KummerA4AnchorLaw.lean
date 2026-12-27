import Ricci5.KummerA4Anchor

/-! # The local drift hypothesis after the unique, reflected terminal translation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor
variable {p : Params} {z M r : ℝ} {A B G : Fn}

/-- Exact translation on both windows, an odd diffeomorphism and the two
physical coefficient bounds. The input drift need not vanish at the events. -/
structure LocalChange (p : Params) (A B G : Fn) (M r : ℝ) (φ : Motion)
    (hz : φ.z ∈ Ioo 0 Real.pi) : Prop extends Aligned p A B G M r φ where
  diffeos : ∀ t ∈ p.I, φ.Diffeo t
  unchanged : ∀ u : Point, u.2 ∈ Mirror.away φ.z r → φ.map u = u
  plus : ∀ u : Point, |u.2-φ.z| ≤ 2*p.R → φ.map u = (u.1,φ.b u.1+(u.2-φ.z))
  minus : ∀ u ∈ p.strip, |u.2-(-φ.z)| ≤ 2*p.R → φ.map u = (u.1,-φ.b u.1+(u.2-(-φ.z)))
  top : ∀ c, (Pattern.pair φ.z hz).atEvent c → ∀ ⦃u⦄, Centre p c u →
    ∀ v ∈ window p c u, φ.top A v = 1
  order : ∀ c, (Pattern.pair φ.z hz).atEvent c →
    LocalF p c (φ.drift A B) 1 (2*cost p M)

theorem Aligned.change {φ : Motion} (h : Aligned p A B G M r φ)
    (hz : φ.z ∈ Ioo 0 Real.pi) : LocalChange p A B G M r φ hz :=
  ⟨h,fun _ => h.diffeo,fun _ => φ.original h.cut,
    fun _ l => (φ.exact_right (A:=A) (B:=B) (h.right _ l)).1,
    fun _ k l => (φ.exact_left (A:=A) (h.left _ l) h.drift.odd k).1,
    fun _ a _ d _ => h.local_top a d,fun _ a => h.local_drift a⟩

def Anchoring (p : Params) (hz : z ∈ Ioo 0 Real.pi) :=
  ∀ A B G M, Drift p B G M → Flat p A z → ∀ r, 0 < r →
    ∃ b χ, Path p B z b ∧ (∀ v, Path p B z v → EqOn b v p.I) ∧ Cutoff z r χ ∧
      ∀ K : ℝ, 0 < K → ∃ q, Short p q ∧ q.R < K ∧ q.T-q.t₀ < K ∧
        LocalChange q A B G M r ⟨z,b,χ⟩ hz

theorem anchoring (p : Params) (hz : z ∈ Ioo 0 Real.pi) : Anchoring p hz := by
  intro A B G M d f r i
  obtain ⟨b,χ,j,k,l⟩ := anchor d hz f i
  refine ⟨b,χ,j,fun _ => j.unique d,k,fun K t => ?_⟩
  obtain ⟨q,v,w,x,a⟩ := l K t
  exact ⟨q,v,w,x,a.change hz⟩
end Anchor

end Ricci5.Kummer.Terminal
