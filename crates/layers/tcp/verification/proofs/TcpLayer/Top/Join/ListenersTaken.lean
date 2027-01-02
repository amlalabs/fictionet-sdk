import TcpLayer.Top.Join.SteadyRows

/-! # Which connections of listeners get their number in an arrival

After `arrive` a connection of a listener that is being opened was so before, with the number that it had, or it took its SYN in
this call and has the number that the clock gave then (`Taken`, `listeners_taken`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (MayListen)
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept TcpLayerListener

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow B E : Type} {mem : memory.Memory M Bf Rn Rw Ow} {key : Array U8 32#usize} {micros now : U64}

/-- Before the segment. Where the host sends cookies, a listener may have taken a connection of one. -/
private def Ready (plain : Prop) (now : U64) (old row : conn.Conn B E) : Prop :=
  Steady old → (Steady row ∧ Stays default row old ∧ (MayListen now row → MayListen now old)) ∨ ¬ plain ∧ MayListen now old

/-- A listener's connection that is being opened keeps its number, or a listener took its SYN at `now`. Where the host
sends cookies, nothing is said of a listener's place that may take a connection. -/
def Taken (plain : Prop) (key : Array U8 32#usize) (micros now : U64) (old row : conn.Conn B E) : Prop :=
  Steady old → (Settled row ∧ (Stays default row old ∨ MayListen now old ∧ TcpEffect.TookSyn key micros now row)) ∨
    ¬ plain ∧ MayListen now old

private theorem taken_of_settled {plain : Prop} {old row : conn.Conn B E} (left : StaysSettled old row) :
    Taken plain key micros now old row := fun steady => .inl ((left steady).imp_right .inl)

private theorem listeners_steps (laws : TcpStorageLaws mem) (plain : Prop) :
    ArriveSteps mem plain key micros now (fun _ => Ready plain now) (fun _ => Taken plain key micros now) where
  refl i row := .inl ∘ (steady_steps (key := key) (micros := micros) laws).refl i row
  trans first second steady := by
    obtain ⟨mid, stays, listens⟩ | seated := first steady
    · exact (second mid).imp (fun ⟨last, stays', listens'⟩ => ⟨last, stays'.trans stays, listens ∘ listens'⟩) (.imp_right listens)
    · exact .inr seated
  weaken ready steady := (ready steady).imp_left fun ⟨last, stays, _⟩ => ⟨last.settled, .inl stays⟩
  after ready taken steady := by
    obtain ⟨mid, stays, listens⟩ | seated := ready steady
    · exact (taken mid).imp (.imp_right (.imp (·.trans stays) (.imp_left listens))) (.imp_right listens)
    · exact .inr seated
  clocked later := .inl ∘ (steady_steps (key := key) (micros := micros) laws).clocked (i := 0#usize) later
  ticked run := .inl ∘ (steady_steps (key := key) (micros := micros) laws).ticked (i := 0#usize) run
  seated lone _ _ listens _ _ _ := .inr ⟨lone, .inl listens⟩
  flushed i row := .inl ∘ (steady_steps (key := key) (micros := micros) laws).flushed i row
  ended _ closed _ := .inl ∘ StaysSteady.of_closed closed
  segment _ _ _ ticked run settle steady := by
    by_cases alone : plain
    · obtain ⟨settled, stays | ⟨listens, took⟩⟩ :=
        settled_of_segment (bufLaw laws) steady.settled (fun _ taken => ⟨steady.paced taken, ticked alone taken⟩) run settle
      · exact .inl ⟨settled, .inl stays⟩
      · exact .inl ⟨settled, .inr ⟨.inl listens, took⟩⟩
    · exact (stays_of_segment (bufLaw laws) steady.settled steady.paced run settle).imp (.imp_right .inl) (.intro alone)
  predicted kept run := ((steady_steps (key := key) (micros := micros) (now := now) laws).predicted kept run).mono fun _ _ _
      => taken_of_settled
  reported same run kept gone := taken_of_settled
    ((steady_steps (key := key) (micros := micros) (now := now) laws).reported (i := 0#usize) same run kept gone)

/-- **Over an arrival** each connection of a listener that is being opened keeps its number, or its listener took the SYN in this
call. Or the host sends cookies, and the listener may have taken a connection in this call. -/
theorem listeners_taken (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow} {b answer} {plain : Prop}
    (one : plain → SoleRows mem before) (run : (tcpTakes mem).arrive before now b = ok (answer, after)) :
    RowsRel mem (fun _ => Taken plain before.key before.micros (TcpLayerStepClock.effNow before now)) before after :=
  have steps := listeners_steps laws plain
  steps.arrive laws one (.of_rows steps.refl rfl) run

end TcpLayerTopJoin
