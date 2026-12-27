import Ricci5.KummerB4TraceDerivative

/-! # Physical TT conditions imply all three split identities -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

variable {p : Space X} {w : Space X → Shift X} {g : Space X → Form (Space X)}
    {r : Space X → Sharp X} {a : Frame X ι}

structure ShiftRegular (w : Space X → Shift X) (p : Space X) : Prop where
  first : HasFDerivAt (fun z => (w z).β) (w p).d p
  column : ∀ t, HasDerivAt (fun s => (w (ray p t s)).d.comp up)
    (((w p).dd t).comp up) 0
  sym : (w p).Sym

omit [FiniteDimensional ℝ X] in
theorem ShiftRegular.variation (s : ShiftRegular w p) (m : ContDiffAt ℝ 2 g p) (t : Space X) :
    Variation (fun u => w (ray p t u)) (fun u => spatial g (ray p t u)) t := by
  have dg : ContDiffAt ℝ 1 (fderiv ℝ g) p := m.fderiv_right (by norm_num)
  constructor
  · simpa only [ray_zero] using! line (m.differentiableAt (by norm_num)) t
  · simpa only [ray_zero] using! line (dg.differentiableAt one_ne_zero) t
  · have e := s.first
    conv at e => arg 3; rw [←ray_zero p t]
    simpa only [ray_zero] using! e.comp_hasDerivAt 0 (ray_diff p t)
  · simpa only [ray_zero] using s.column t

/-- Fibre divergence in the original relative chart. -/
def Shift.divergence (u : Shift X) (G : Jet (Space X)) (b : Sharp X)
    (a : Frame X ι) (z : X) :=
  ∑ i, (u.flowD G (up (b (a.l i))) (a.e i) z -
    u.flow G (christ b G.leaf.d (b (a.l i)) (a.e i)) z -
    u.flow G (a.e i) (christ b G.leaf.d (b (a.l i)) z))

theorem ShiftRegular.transverse (s : ShiftRegular w p) (m : ContDiffAt ℝ 2 g p)
    (d : (spatial g p).leaf.Metric (r p))
    (dual : ∀ᶠ z in 𝓝 p, DualAt (spatial g z).leaf.val (r z))
    (t : ∀ᶠ z in 𝓝 p, a.trace (r z) ((w z).firstForm (spatial g z)) = 0)
    (div : ∀ y, (w p).divergence (spatial g p) (r p) a y = 0) :
    ((w p).split (spatial g p)).TT (r p) a := by
  refine ⟨t.self_of_nhds,?_,?_⟩
  · intro x
    rw [Shift.trace_split _ _ _ d]
    have j := ray_tendsto p ((w p).J x)
    have e := (s.variation m ((w p).J x)).trace (r:=fun u => r (ray p ((w p).J x) u))
      a (j.eventually dual) (j.eventually t)
    simpa only [ray_zero] using e
  · intro y
    simpa only [Jet.covS,bundle3_apply,Shift.split_DS,Shift.split_leaf,Shift.split_S,
      Shift.divergence] using div y

end Ricci5.Kummer.Residual
