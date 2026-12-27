import Ricci5.KummerA2TailResult

/-! # The two forward solutions and the parity-preserving regular/weighted splitting -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- `R₀` and `U` solve the two original equations. The regular summand is
`R₀+W` and the vanishing summand is `U-W`. -/
structure Split (L : Cover) (T B a θ C N M : ℝ) (c : Parity)
    (F H : Field) (R₀ U W : Tower) : Prop where
  initialHeat : Forward L T R₀ F
  roughHeat : TailResult L T B a θ (C*M) c H U W
  forward : Forward L T ((R₀+W)+(U-W)) (F+H)
  unique : ∀ V, Forward L T V (F+H) →
    EqOn (V []) (((R₀+W)+(U-W)) []) (slab T)
  initial : Initial (R₀+W)
  regular : Par T (R₀+W) 3 a (C*(N+M))
  regularSymmetry : Component L c (R₀+W)
  tailSymmetry : Component L c (U-W)

variable {L : Cover} {s : Collar} {T B a θ M N C : ℝ} {c : Parity}
  {F H : Field} {G : Ix → Field}

theorem assemble (d : 0 < B) (k : T ≤ B^2) (j : Prices L.radius s B a θ C)
    (f : Regular T a N F G) (h : Tail L.radius s T a θ M H)
    (u : Lift L T c F) (v : Lift L T c H) :
    Split L T B a θ C N M c F H
      (regularJet B (extend T F) (fun i => extend T (G i)))
      (roughJet B (extend T H)) (whitney L.radius B (extend T H)) := by
  let A := regularJet B (extend T F) (fun i => extend T (G i))
  let U := roughJet B (extend T H)
  let W := whitney L.radius B (extend T H)
  have j₀ := regular_forward d k u f
  have q := h.result v d k j
  have y := q.reconstruction
  have e : Forward L T ((A+W)+(U-W)) (F+H) := by
    rw [show (A+W)+(U-W)=A+U by abel]
    exact j₀.add q.heat
  refine ⟨j₀,q,e,fun _ l => l.unique e,?_,?_,(u.regular d f).add y.component,
    q.symmetry.sub y.component⟩
  · intro x
    simp only [Pi.add_apply,j₀.initial x,y.past (0,x) le_rfl [],add_zero]
  have b := f.refined.heat d k
  have w := (h.weighted.rebuild d).slab T
  have g := whole_lower w.estimates f.frac.pos h.exp.gap.le
    (mul_nonneg (whitneyCost_pos B h.exp.theta).le h.weighted.nn)
  exact ⟨b.jets.add w.jets,whole_mono (whole_add b.estimates g) (j.combined h.nn f.nn)⟩

end Ricci5.Kummer.AxisHeat
