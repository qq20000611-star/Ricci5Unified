import Ricci5.KummerB4SourceBounds
import Ricci5.KummerB4Components

/-! # An order-zero regular source lift costs only epsilon -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {J I K : Type*}


theorem heat_bound (a : Frame V ι) (b : Sharp V) {d : Grid I} {ε : I → ℝ}
    {h : Points I → Jet V} {t : Points I → Form V}
    (p : H d ε h) (q : H d ε t) (x y : V) :
    H d ε (fun i => regularHeat a b (h i) (t i) x y) := by
  refine ((q.at_const x).at_const y).sub (H.sum p.nonneg ?_)
  intro j
  exact ((((p.snd.snd.at_const (a.e j)).at_const (b (a.l j))).at_const x).at_const y)

structure Pull (a : Frame V ι) (d : Grid I) (ε : I → ℝ) (L : Points I → Form V) where
  f : Form V
  b : Sharp V
  h : Points I → Jet V
  k : Points I → ℝ
  t : Points I → Form V
  r : Points I → Sharp V
  T : Points I → Lin (Form V) (Form V)
  S : Points I → Form V
  lift : ∀ i, L i = T i (S i)
  source : ∀ i x y, S i x y = regularHeat a b (h i) (t i) x y + regularQ a f b (h i) (k i) (r i) x y
  lapse : H d 1 k
  small : H d ε (fun i => k i - 1)
  spatial : H d ε h
  time : H d ε t
  inverse : H d 1 r
  bounded : H d 1 T

theorem Pull.bound {a : Frame V ι} {d : Grid I} {ε : I → ℝ} {L : Points I → Form V}
    (e : Pull a d ε L) (s : Small ε) : H d ε L := by
  have z : H d ε e.S := by
    apply H.tensor a
    intro x y
    have p := heat_bound a e.b e.spatial e.time x y
    have q := regular_bound a x y e.f e.b s e.lapse e.small e.spatial e.inverse
    exact (p.add (q.mono s.sq)).congr fun i => (e.source i x y).symm
  exact (e.bounded.apply_left z).congr fun i => (e.lift i).symm

end Ricci5.Kummer.Residual
