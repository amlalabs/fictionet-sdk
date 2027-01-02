import TcpLayer.Effect.RowKept.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.RowKept.Output.Tick
import TcpLayer.Lemmas.Handshake.Listen.SettledArrive
import TcpLayer.Lemmas.NoHangs.Fixed.Predicted
import TcpLayer.Top.Join.ResolutionArrival

/-! # Which connections of listeners stay where no row takes a segment on the general path

There a connection of a listener that is being opened was so before the step, with the number that it had (`steady_steps`). -/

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

/-- What holds of a row before a segment comes to it. -/
def StaysSteady (now : U64) (old row : conn.Conn B E) : Prop :=
  Steady old → Steady row ∧ Stays default row old ∧ (MayListen now row → MayListen now old)

/-- What holds of a row after a step in which no row takes a segment on the general path. -/
def StaysSettled (old row : conn.Conn B E) : Prop :=
  Steady old → Settled row ∧ Stays default row old

theorem StaysSteady.settled {old row : conn.Conn B E} (kept : StaysSteady now old row) : StaysSettled old row := fun steady =>
  have ⟨last, stays, _⟩ := kept steady
  ⟨last.settled, stays⟩

theorem StaysSteady.of_closed {old row : conn.Conn B E} (closed : row.incarnation.state = .Closed) :
    StaysSteady now old row := fun _ => by
  have over : ¬ Opening row := by rintro (is | is) <;> cases closed.symm.trans is
  refine ⟨⟨.of_rest fun _ => over, fun taken => nomatch closed.symm.trans taken⟩, .of_rest fun _ => over, ?_⟩
  rintro (is | ⟨is, -⟩) <;> cases closed.symm.trans is

theorem steady_steps (laws : TcpStorageLaws mem) :
    ArriveSteps mem False key micros now (fun _ => StaysSteady now) (fun _ => StaysSettled) (At := fun _ => False) where
  refl _ _ steady := ⟨steady, .refl, id⟩
  trans first second steady :=
    have ⟨mid, stays, listens⟩ := first steady
    have ⟨last, stays', listens'⟩ := second mid
    ⟨last, stays'.trans stays, listens ∘ listens'⟩
  weaken := StaysSteady.settled
  after first second steady :=
    have ⟨mid, stays, _⟩ := first steady
    (second mid).imp_right (·.trans stays)
  clocked _ steady := ⟨⟨steady.settled, fun taken => { steady.paced taken with }⟩, .frame .refl, id⟩
  ticked {_ row next} run := by
    cases due : TcpEffect.tickWakeDue row now with
    | true =>
      intro steady
      obtain ⟨settled, stays⟩ := ((TcpRowKept.«fictionet_layer_tcp.output.Conn.tick» (seat := default)
          run).number.settled.resolve_left id)
        steady.settled
      have ran := TcpEffect.tick_syn_received run due
      refine ⟨⟨settled, fun taken => .of_ran (steady.paced ((ran taken).state.symm.trans taken)) (ran taken)⟩, stays, ?_⟩
      rintro (listens | ⟨taken, -, reached, -⟩)
      · exact TcpEffect.tick_to_listen run listens fun taken => (steady.paced taken).una
      · have paced := Paced.of_ran (steady.paced ((ran taken).state.symm.trans taken)) (ran taken)
        cases Library.ok_inj (reached.symm.trans ((ran taken).later (Nat.lt_of_lt_of_le (by decide) paced.rto)))
    | false =>
      cases TcpEffect.tick_to_run _ _ _ _ run with
      | quiet => exact fun steady => ⟨⟨steady.settled, fun taken => { steady.paced taken with }⟩, .frame .refl, id⟩
      | time_wait_close _ _ closed => exact .of_closed (TcpEffect.state_of_close_row closed)
      | fin_wait_2_deleted _ late | idle_closed _ late | timers _ late => cases due.symm.trans late
  seated _ here := here.elim
  flushed _ _ steady := ⟨⟨steady.settled, fun taken => { steady.paced taken with }⟩, .frame .refl, id⟩
  ended _ closed _ := .of_closed closed
  segment here := here.elim
  predicted {before after _ _ _ _ _ _ _ _ _ _ _ _} kept run := by
    have one {i old row} (prior : SlotSome mem before i old) (slot : SlotSome mem after i row) : StaysSettled old row :=
      fun steady => by
      obtain ⟨_, _, _, was⟩ := prior
      obtain ⟨_, _, _, is⟩ := slot
      obtain ⟨_, read, -, -, number⟩ :=
        (take_predicted_kept (scope := ⟨0, True, False, False⟩) laws run (.refl _)).table.rows i row is
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
      exact (number.settled.resolve_left id steady.settled).imp_right (·.still id id)
    exact ⟨fun i row slot => (kept.back i row slot).imp fun _ held => ⟨held.1, one held.1 slot⟩,
      fun i old slot => (kept.forth i old slot).imp fun _ held => ⟨held.1, one slot held.1⟩, kept.count⟩
  reported {_ row next last message _ _ _ _ effect} _ run kept gone steady := by
    have number := (TcpRowKept.«fictionet_layer_tcp.icmp.Conn.icmp_error_with_quote» (seat := default) run).number
    cases effect with
    | Kept | Advise => exact kept nofun ▸ number.settled.resolve_left id steady.settled
    | Abort =>
      have over : ¬ Opening last := by rintro (is | is) <;> rcases gone rfl with was | was <;> cases is.symm.trans was
      exact ⟨.of_rest fun _ => over, .of_rest fun _ => over⟩

/-- The resets that go to the queue before a segment may open a connection leave each row its connection. -/
theorem steady_of_resets (laws : TcpStorageLaws mem) {s next : Tcp M Bf Rn Rw Ow} {ends bytes ready}
    (run : Tcp.resets_before_answer mem s now ends bytes = ok (ready, next)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem next i row) :
    ∃ old, SlotSome mem s i old ∧ SameHolder old row ∧ StaysSteady (TcpLayerStepClock.effNow s now) old row := by
  have steps := steady_steps (key := s.key) (micros := s.micros) (now := TcpLayerStepClock.effNow s now) laws
  obtain ⟨old, prior, kept⟩ := (ArriveSteps.kept.resets_before_answer laws (RowsKept.refl s) run).back i row slot
  obtain ⟨_, prior', steady⟩ :=
    (TransportSteps.resets_before_answer laws steps.toTransportSteps (.of_rows steps.refl rfl) run).back i row slot
  cases SlotSome.unique prior prior'
  exact ⟨old, prior, kept, steady⟩

end TcpLayerTopJoin
