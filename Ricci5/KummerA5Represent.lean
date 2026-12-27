import Ricci5.KummerA5Spaces
import Ricci5.KummerA5Solves

/-! # Canonical zero extensions and restriction lemmas for the two Banach spaces -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {f g : Fn} {U V : Jet} {D : Set Point}
  {α q r L : ℝ}

theorem Source.congr (a : Source D f α q r L) (h : EqOn f g D) : Source D g α q r L :=
  ⟨a.sup.congr h,a.osc.congr h⟩

theorem Full.congr (a : Full D U α q r L) (h : ∀ i, EqOn (U i) (V i) D) : Full D V α q r L :=
  ⟨fun i => (a.sup i).congr (h _),a.hess.congr (h _),a.rate.congr (h _),a.tick.congr (h _)⟩

theorem periodic.congr (a : periodic p f) (h : EqOn f g p.strip) : periodic p g :=
  fun t s x => (h (show (t,x+2*Real.pi) ∈ p.strip from s)).symm.trans
    ((a t s x).trans (h (show (t,x) ∈ p.strip from s)))

theorem Pattern.Sym.congr (a : b.Sym p f) (h : EqOn f g p.strip) : b.Sym p g :=
  fun w x s => (h (flip_mem.mpr s)).symm.trans ((a w x s).trans (h s))

theorem Classical.congr (a : Classical p U) (h : ∀ i, EqOn (U i) (V i) p.strip) :
    Classical p V := by
  constructor
  · intro t s x
    rw [←h _ (show (t,x) ∈ p.strip from s)]
    exact (a.space t s x).congr_of_eventuallyEq (Eventually.of_forall fun y =>
      (h _ (show (t,y) ∈ p.strip from s)).symm)
  · intro t s x
    rw [←h _ (show (t,x) ∈ p.strip from s)]
    exact (a.second t s x).congr_of_eventuallyEq (Eventually.of_forall fun y =>
      (h _ (show (t,y) ∈ p.strip from s)).symm)
  intro x t s
  rw [←h _ (show (t,x) ∈ p.strip from s)]
  exact (a.time x t s).congr (fun y l => (h _ (show (y,x) ∈ p.strip from l)).symm)
    (h _ (show (t,x) ∈ p.strip from s)).symm

theorem BothF.congr (a : BothF p b f q L) (h : EqOn f g p.strip) : BothF p b g q L :=
  fun c e _ d => (a c e d).congr (h.mono fun _ x => x.1)

theorem BothU.congr (a : BothU p b U q L) (h : ∀ i, EqOn (U i) (V i) p.strip) :
    BothU p b V q L :=
  fun c e _ d => (a c e d).congr (fun i => (h i).mono fun _ x => x.1)

theorem cut_eq (p : Params) (f : Fn) : EqOn f (p.strip.indicator f) p.strip :=
  fun _ h => (indicator_of_mem h _).symm

theorem cut_out (p : Params) (f : Fn) : outside p (p.strip.indicator f) :=
  fun _ h => indicator_of_notMem h _

theorem Datum.extend (a : Datum p b f) : Datum p b (p.strip.indicator f) := by
  have e := cut_eq p f
  obtain ⟨G,d,h⟩ := a.global
  obtain ⟨A,m,t⟩ := a.localF
  exact ⟨a.circ.congr e,a.sym.congr e,⟨G,d,Source.congr h e⟩,⟨A,m,t.congr e⟩⟩

def Datum.pack (a : Datum p b f) : Y p b :=
  (⟨fun _ => p.strip.indicator f,⟨cut_out _ _,a.extend.circ,a.extend.sym⟩,
    a.extend.global,a.extend.localF⟩ : ↥(sourceSpec p b).carrier)

def clip (p : Params) (U : Jet) : Jet := fun i => p.strip.indicator (U i)
theorem clip_eq (p : Params) (U : Jet) (i : Slot) : EqOn (U i) (clip p U i) p.strip :=
  cut_eq _ _

theorem Regular.extend (a : Regular p b U q) : Regular p b (clip p U) q := by
  have e := clip_eq p U
  obtain ⟨G,d,h⟩ := a.global
  obtain ⟨A,m,t⟩ := a.localU
  exact ⟨⟨a.forward.deriv.congr e,a.forward.circ.congr (e .v),
    a.forward.cont.congr (e .v).symm⟩,a.sym.congr (e .v),⟨G,d,Full.congr h e⟩,
    ⟨A,m,t.congr e⟩⟩

def Regular.pack (a : Regular p b U p.w) : X p b :=
  (⟨clip p U,⟨fun _ => cut_out _ _,a.extend.forward.deriv,
    a.extend.forward.circ,a.extend.sym⟩,a.extend.global,a.extend.localU⟩ :
      ↥(targetSpec p b).carrier)

theorem Solves.congr (a : Solves p b f U) (v : Regular p b V p.w) (h : ∀ i, EqOn (U i) (V i) p.strip)
    (e : EqOn f g p.strip) : Solves p b g V := by
  refine ⟨v,?_,fun x s => ?_⟩
  · have z := funext fun x => h .v (show (p.t₀,x) ∈ p.strip from p.first)
    unfold Initial; rw [←z]; exact a.initial
  rw [heat,←h .t s,←h .zz s]; exact (a.pde s).trans (e s)

end Ricci5.Kummer.Terminal
