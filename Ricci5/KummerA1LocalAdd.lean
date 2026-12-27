import Ricci5.KummerA1LocalScale

/-! # Linearity and locality at a fixed order of vanishing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}


theorem AtScale.congr (h : AtScale D q F) (e : EqOn F G D) : AtScale D q G := by
  obtain ⟨C,c,u⟩ := h
  exact ⟨C,c,fun z g x l => by rw [←e (g.inside l)]; exact u z g x l⟩

theorem AH.congr (h : AH D a q F) (e : EqOn F G D) : AH D a q G := by
  obtain ⟨C,c,u⟩ := h
  refine ⟨C,c,fun z g x l y j r d t => ?_⟩
  rw [←e (g.inside l),←e (g.inside j)]
  exact u z g l j d t

theorem AT.congr (h : AT D a q F) (e : EqOn F G D) : AT D a q G := by
  obtain ⟨C,c,u⟩ := h
  refine ⟨C,c,fun z g x l y j r d t m => ?_⟩
  rw [←e (g.inside l),←e (g.inside j)]
  exact u z g l j d t m

theorem Loc0.congr (h : Loc0 D a q F) (e : EqOn F G D) : Loc0 D a q G :=
  ⟨h.b.congr e,h.osc.congr e⟩

theorem Loc1.congr [OpenD D] (h : Loc1 D a q F) (e : EqOn F G D) : Loc1 D a q G :=
  ⟨h.smooth.congr e,h.b.congr e,fun i => (h.dx i).congr (pd_congr e _),h.tick.congr e⟩

theorem AtScale.add (f : AtScale D q F) (g : AtScale D q G) : AtScale D q (F+G) := by
  obtain ⟨C,c,m⟩ := f
  obtain ⟨L,l,n⟩ := g
  refine ⟨C+L,by positivity,fun z e => ?_⟩
  rw [add_mul]
  exact (m z e).add (n z e)

theorem AH.add (f : AH D a q F) (g : AH D a q G) : AH D a q (F+G) := by
  obtain ⟨C,c,m⟩ := f
  obtain ⟨L,l,n⟩ := g
  refine ⟨C+L,by positivity,fun z e => ?_⟩
  rw [add_mul]
  exact (m z e).add (n z e)

theorem AT.add (f : AT D a q F) (g : AT D a q G) : AT D a q (F+G) := by
  obtain ⟨C,c,m⟩ := f
  obtain ⟨L,l,n⟩ := g
  refine ⟨C+L,by positivity,fun z e => ?_⟩
  rw [add_mul]
  exact (m z e).add (n z e)

theorem Loc0.add (f : Loc0 D a q F) (g : Loc0 D a q G) : Loc0 D a q (F+G) :=
  ⟨f.b.add g.b,f.osc.add g.osc⟩

theorem Loc1.add (f : Loc1 D a q F) (g : Loc1 D a q G) : Loc1 D a q (F+G) :=
  ⟨f.smooth.add g.smooth,f.b.add g.b,
    fun i => ((f.dx i).add (g.dx i)).congr (f.smooth.padd g.smooth _).symm,
    f.tick.add g.tick⟩

theorem AtScale.sub (f : AtScale D q F) (g : AtScale D q G) : AtScale D q (F-G) := by
  obtain ⟨C,c,m⟩ := f
  obtain ⟨L,l,n⟩ := g
  refine ⟨C+L,by positivity,fun z e => ?_⟩
  rw [add_mul]
  exact (m z e).sub (n z e)

theorem AH.sub (f : AH D a q F) (g : AH D a q G) : AH D a q (F-G) := by
  obtain ⟨C,c,m⟩ := f
  obtain ⟨L,l,n⟩ := g
  refine ⟨C+L,by positivity,fun z e => ?_⟩
  rw [add_mul]
  exact (m z e).sub (n z e)

theorem AT.sub (f : AT D a q F) (g : AT D a q G) : AT D a q (F-G) := by
  obtain ⟨C,c,m⟩ := f
  obtain ⟨L,l,n⟩ := g
  refine ⟨C+L,by positivity,fun z e => ?_⟩
  rw [add_mul]
  exact (m z e).sub (n z e)

theorem Loc0.sub (f : Loc0 D a q F) (g : Loc0 D a q G) : Loc0 D a q (F-G) :=
  ⟨f.b.sub g.b,f.osc.sub g.osc⟩

theorem Loc1.sub (f : Loc1 D a q F) (g : Loc1 D a q G) : Loc1 D a q (F-G) :=
  ⟨f.smooth.sub g.smooth,f.b.sub g.b,
    fun i => ((f.dx i).sub (g.dx i)).congr (f.smooth.psub g.smooth _).symm,
    f.tick.sub g.tick⟩

end Ricci5.Kummer.AxisChart
