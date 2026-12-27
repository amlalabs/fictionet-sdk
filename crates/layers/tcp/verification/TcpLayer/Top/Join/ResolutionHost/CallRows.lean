import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Top.Join.ResolutionHost.Frame

/-! # What a host call does to the rows

`CallRows mem before after call answer`: the call keeps the rows, moves the start of a receive ring up by no
more than it took (`takenAt`) and names no connection, and if it gives a record up and was taken it is an ABORT of
the name a row had, which left the row CLOSED with nothing unread; or it is an OPEN that took a place and gave its
row the host's next generation, with the name it answers; or it is a RELEASE that was
taken and left its row released, with its send side over. Every other place keeps its row in each case. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The call is an OPEN, the one call answered with a name. -/
def opensCall : fictionet_interface_streams.tcp.TcpHostCall → Bool
  | .OpenActive .. | .OpenPassive .. => true
  | _ => false

/-- The name whose record the call gives up. -/
def givesUpCall : fictionet_interface_streams.tcp.TcpHostCall → Option fictionet_interface_streams.tcp.TcpName
  | .Abort who | .Release who => some who
  | _ => none

/-- How many octets a call took from the place `i`: a RECEIVE says it. -/
def takenAt (call : fictionet_interface_streams.tcp.TcpHostCall)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (i : Usize) : Nat :=
  match call, answer with
  | .ReceiveRead who _, .Received count => if i = who.row then count.val else 0
  | _, _ => 0

inductive CallRows (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow)
    (call : fictionet_interface_streams.tcp.TcpHostCall)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) : Prop where
  | kept (rows : RowsTaken mem (takenAt call answer) before after)
      (unnamed : opensCall call = true → ∀ who, answer ≠ .Named who)
      (over : ∀ who, givesUpCall call = some who → answer = .Taken →
        call = .Abort who ∧ (∃ old, SlotSome mem before who.row old ∧ old.generation = who.generation) ∧ ∀ row, SlotSome mem after who.row row →
          row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize)
  | opened {at_ : Usize} {next : U64} {row : conn.Conn Bf Rn}
      (answered : answer = .Named { row := at_, generation := next })
      (later : next.val = before.generation.val + 1)
      (others : RowsKeptBut mem at_ before after)
      (slot : SlotSome mem after at_ row)
      (holder : TcpEffect.waiter row = (next.val, 0#u128, false))
      (listening : TcpEffect.ListenEmpty row)
      (front : row.recv_buffer.start = 0#usize)
  | released {who : fictionet_interface_streams.tcp.TcpName} {old row : conn.Conn Bf Rn}
      (asked : call = .Release who) (answered : answer = .Taken)
      (others : RowsKeptBut mem who.row before after)
      (prior : SlotSome mem before who.row old) (named : old.generation = who.generation)
      (slot : SlotSome mem after who.row row)
      (holder : row.orphaned = true ∧ TcpEffect.Keeps { row with orphaned := old.orphaned } old)
      (shut : TcpEffect.SendSide old → (old.orphaned = true → TcpEffect.SendShut old) →
        TcpEffect.SendShut row)

/-- A call that keeps the rows. -/
theorem CallRows.of_rowsKept {before after : Tcp M Bf Rn Rw Ow} {call answer} (rows : RowsKept mem before after)
    (unnamed : opensCall call = true → ∀ who, answer ≠ .Named who)
    (over : ∀ who, givesUpCall call = some who → answer = .Taken →
      call = .Abort who ∧ (∃ old, SlotSome mem before who.row old ∧ old.generation = who.generation) ∧
        ∀ row, SlotSome mem after who.row row → row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize) :
    CallRows mem before after call answer :=
  .kept rows.taken unnamed over

/-- A step that keeps the rows before a call. -/
theorem CallRows.after_rowsKept {before mid after : Tcp M Bf Rn Rw Ow} {call answer}
    (same : mid.rows = before.rows) (generation : mid.generation = before.generation)
    (step : CallRows mem mid after call answer) : CallRows mem before after call answer := by
  have first : RowsKept mem before mid := .of_rows same
  cases step with
  | kept rows unnamed over =>
    exact .kept (first.then_taken rows) unnamed (by simpa only [SlotSome, same] using over)
  | opened answered later others slot holder listening front =>
    exact .opened answered (generation ▸ later) ((first.but _).trans others) slot holder listening front
  | released asked answered others prior named slot holder shut =>
    exact .released asked answered ((first.but _).trans others)
      (by simpa only [SlotSome, same] using prior) named slot holder shut

/-- A record that a call gives up is that of the name a row had. -/
theorem CallRows.gave_up {before after : Tcp M Bf Rn Rw Ow} {call answer}
    {who : fictionet_interface_streams.tcp.TcpName} (step : CallRows mem before after call answer)
    (gives : givesUpCall call = some who) (taken : answer = .Taken) :
    ∃ old, SlotSome mem before who.row old ∧ old.generation = who.generation := by
  cases step with
  | kept _ _ over => exact (over who gives taken).2.1
  | opened answered => cases answered.symm.trans taken
  | released asked _ _ prior named =>
    obtain rfl := Option.some.inj ((congrArg givesUpCall asked).symm.trans gives)
    exact ⟨_, prior, named⟩

/-- An OPEN gives the host's next number. -/
theorem CallRows.next {before after : Tcp M Bf Rn Rw Ow} {call}
    {who : fictionet_interface_streams.tcp.TcpName} (step : CallRows mem before after call (.Named who))
    (opens : opensCall call = true) : who.generation.val = before.generation.val + 1 := by
  cases step with
  | kept _ unnamed => exact (unnamed opens who rfl).elim
  | opened answered later => cases answered; exact later
  | released _ answered => cases answered

/-- The waiter of each row a call leaves was there before it, or is none. -/
theorem WaiterKept.of_callRows {before after : Tcp M Bf Rn Rw Ow} {call answer}
    (step : CallRows mem before after call answer) : WaiterKept mem before after := by
  cases step with
  | kept rows _ _ => exact .of_taken rows
  | opened _ _ others slot holder _ =>
    refine .of_but others fun found present marked => ?_
    obtain rfl := SlotSome.unique present slot
    exact (marked (congrArg (·.2.1) holder)).elim
  | released _ _ others prior _ slot holder _ =>
    refine .of_but others fun found present marked => ?_
    obtain rfl := SlotSome.unique present slot
    exact ⟨_, prior, UScalar.eq_of_val_eq holder.2.generation, holder.2.same_wait marked⟩

end TcpLayerTopJoin
