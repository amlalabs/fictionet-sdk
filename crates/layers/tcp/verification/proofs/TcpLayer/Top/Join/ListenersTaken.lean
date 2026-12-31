import TcpLayer.Effect.RowKept.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.RowKept.Output.Tick
import TcpLayer.Lemmas.Handshake.Listen.SettledArrive
import TcpLayer.Lemmas.NoHangs.Fixed.Predicted
import TcpLayer.Top.Join.ResolutionArrival

/-! # Which connections of listeners get their number in an arrival

After `arrive` a connection of a listener that is being opened was so before, with the number that it had, or it took its SYN in
this call and has the number that the clock gave then (`Taken`, `listeners_taken`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (MayListen)
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept TcpLayerListener

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow B E : Type} {mem : memory.Memory M Bf Rn Rw Ow} {key : Array U8 32#usize} {micros now : U64}

/-- What a row of the host is at the start of a call. -/
structure Steady (row : conn.Conn B E) : Prop where
  settled : Settled row
  paced : row.incarnation.state = .SynReceived → Paced row

/-- Before the segment. -/
private def Ready (now : U64) (old row : conn.Conn B E) : Prop :=
  Steady old → Steady row ∧ Stays default row old ∧ (MayListen now row → MayListen now old)

/-- A listener's connection that is being opened keeps its number, or a listener took its SYN at `now`. -/
def Taken (key : Array U8 32#usize) (micros now : U64) (old row : conn.Conn B E) : Prop :=
  Steady old → Settled row ∧ (Stays default row old ∨ MayListen now old ∧ TcpEffect.TookSyn key micros now row)

private theorem Ready.of_closed {old row : conn.Conn B E} (closed : row.incarnation.state = .Closed) : Ready now old row := fun _ => by
  have over : ¬ Opening row := by rintro (is | is) <;> cases closed.symm.trans is
  refine ⟨⟨.of_rest fun _ => over, fun taken => nomatch closed.symm.trans taken⟩, .of_rest fun _ => over, ?_⟩
  rintro (is | ⟨is, -⟩) <;> cases closed.symm.trans is

private theorem listeners_steps (laws : TcpStorageLaws mem) :
    ArriveSteps mem True key micros now (fun _ => Ready now) (fun _ => Taken key micros now) where
  refl _ _ steady := ⟨steady, .refl, id⟩
  trans first second steady :=
    have ⟨mid, stays, listens⟩ := first steady
    have ⟨last, stays', listens'⟩ := second mid
    ⟨last, stays'.trans stays, listens ∘ listens'⟩
  weaken ready steady := have ⟨last, stays, _⟩ := ready steady; ⟨last.settled, .inl stays⟩
  after ready taken steady :=
    have ⟨mid, stays, listens⟩ := ready steady
    (taken mid).imp_right (.imp (·.trans stays) (.imp_left listens))
  clocked _ steady := ⟨⟨steady.settled, fun taken => { steady.paced taken with }⟩, .frame .refl, id⟩
  ticked {_ row next} run steady := by
    obtain ⟨settled, stays⟩ := ((TcpRowKept.«fictionet_layer_tcp.output.Conn.tick» (seat := default) run).number.settled.resolve_left id)
      steady.settled
    cases due : TcpEffect.tickWakeDue row now with
    | true =>
      have ran := TcpEffect.tick_syn_received run due
      refine ⟨⟨settled, fun taken => .of_ran (steady.paced ((ran taken).state.symm.trans taken)) (ran taken)⟩, stays, ?_⟩
      rintro (listens | ⟨taken, reached, -⟩)
      · exact TcpEffect.tick_to_listen run listens fun taken => (steady.paced taken).una
      · have paced := Paced.of_ran (steady.paced ((ran taken).state.symm.trans taken)) (ran taken)
        cases Library.ok_inj (reached.symm.trans ((ran taken).later (Nat.lt_of_lt_of_le (by decide) paced.rto)))
    | false =>
      cases TcpEffect.tick_to_run _ _ _ _ run with
      | quiet => exact ⟨⟨settled, fun taken => { steady.paced taken with }⟩, stays, id⟩
      | time_wait_close _ _ closed => exact Ready.of_closed (TcpEffect.state_of_close_row closed) steady
      | fin_wait_2_deleted _ late | idle_closed _ late | timers _ late => cases due.symm.trans late
  seated alone := (alone trivial).elim
  flushed _ _ steady := ⟨⟨steady.settled, fun taken => { steady.paced taken with }⟩, .frame .refl, id⟩
  ended _ closed _ := .of_closed closed
  segment _ _ ticked run settle steady := by
    obtain ⟨settled, stays | ⟨listens, took⟩⟩ := settled_of_segment (bufLaw laws) steady.settled steady.paced (ticked trivial) run settle
    · exact ⟨settled, .inl stays⟩
    · exact ⟨settled, .inr ⟨.inl listens, took⟩⟩
  predicted {before after _ _ _ _ _ _ _ _ _ _ _ _} kept run := by
    have one {i old row} (prior : SlotSome mem before i old) (slot : SlotSome mem after i row) : Taken key micros now old row :=
      fun steady => by
      obtain ⟨_, _, _, was⟩ := prior
      obtain ⟨_, _, _, is⟩ := slot
      obtain ⟨_, read, -, -, number⟩ :=
        (take_predicted_kept (scope := ⟨0, True, False, False⟩) laws run (.refl _)).table.rows i row is
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
      exact (number.settled.resolve_left id steady.settled).imp_right fun stays => .inl (stays.still id id)
    exact ⟨fun i row slot => (kept.back i row slot).imp fun _ held => ⟨held.1, one held.1 slot⟩,
      fun i old slot => (kept.forth i old slot).imp fun _ held => ⟨held.1, one slot held.1⟩, kept.count⟩
  reported {_ row next last message _ _ _ _ effect} _ run kept gone steady := by
    have number := (TcpRowKept.«fictionet_layer_tcp.icmp.Conn.icmp_error_with_quote» (seat := default) run).number
    cases effect with
    | Kept | Advise => exact kept nofun ▸ (number.settled.resolve_left id steady.settled).imp_right .inl
    | Abort =>
      have over : ¬ Opening last := by rintro (is | is) <;> rcases gone rfl with was | was <;> cases is.symm.trans was
      exact ⟨.of_rest fun _ => over, .inl (.of_rest fun _ => over)⟩

/-- **Over an arrival at a host that sends no cookies**, each connection of a listener that is being opened keeps its number, or
its listener took the SYN in this call. -/
theorem listeners_taken (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow} {b answer} (one : SoleRows mem before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) :
    RowsRel mem (fun _ => Taken before.key before.micros (TcpLayerStepClock.effNow before now)) before after :=
  have steps := listeners_steps laws
  steps.arrive laws (fun _ => one) (.of_rows steps.refl rfl) run

end TcpLayerTopJoin
