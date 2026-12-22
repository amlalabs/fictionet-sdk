import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Top.Join.ResolutionHost.Frame

/-! # What a host call does to the rows

`CallRows mem before after call answer`: the call keeps the rows and names no
connection; or it is an OPEN that took a place and gave its row the host's next
generation, with the name it answers; or it is a RELEASE that was taken and left its row
released, with its send side over. Every other place keeps its row in each case. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The call is an OPEN, the one call answered with a name. -/
def opensCall : fictionet_interface_streams.tcp.TcpHostCall → Bool
  | .OpenActive .. | .OpenPassive .. => true
  | _ => false

inductive CallRows (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow)
    (call : fictionet_interface_streams.tcp.TcpHostCall)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) : Prop where
  | kept (rows : RowsKept mem before after) 
      (unnamed : opensCall call = true → ∀ who, answer ≠ .Named who)
  | opened {at_ : Usize} {next : U64} {row : conn.Conn Bf Rn}
      (answered : answer = .Named { row := at_, generation := next })
      (later : before.generation.val < next.val)
      (others : RowsKeptBut mem at_ before after)
      (slot : SlotSome mem after at_ row)
      (holder : TcpEffect.waiter row = (next.val, 0#u64, false))
  | released {who : fictionet_interface_streams.tcp.TcpName} {old row : conn.Conn Bf Rn}
      (asked : call = .Release who) (answered : answer = .Taken)
      (others : RowsKeptBut mem who.row before after)
      (prior : SlotSome mem before who.row old) (named : old.generation = who.generation)
      (slot : SlotSome mem after who.row row)
      (holder : row.orphaned = true ∧ TcpEffect.Keeps { row with orphaned := old.orphaned } old)
      (shut : TcpEffect.SendSide old → (old.orphaned = true → TcpEffect.SendShut old) →
        TcpEffect.SendShut row)

theorem SlotSome.unique {s : Tcp M Bf Rn Rw Ow} {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, one⟩ := first
  obtain ⟨_, _, _, two⟩ := second
  exact Option.some.inj (Library.ok_inj (one.symm.trans two))

/-- A step that keeps the rows before a call. -/
theorem CallRows.after_rowsKept {before mid after : Tcp M Bf Rn Rw Ow} {call answer}
    (same : mid.rows = before.rows) (generation : mid.generation = before.generation)
    (step : CallRows mem mid after call answer) : CallRows mem before after call answer := by
  have first : RowsKept mem before mid := .of_rows same
  cases step with
  | kept rows unnamed => exact .kept (first.trans rows) unnamed
  | opened answered later others slot holder =>
    exact .opened answered (generation ▸ later) ((first.but _).trans others) slot holder
  | released asked answered others prior named slot holder shut =>
    exact .released asked answered ((first.but _).trans others)
      (by simpa only [SlotSome, same] using prior) named slot holder shut

/-- The waiter of each row a call leaves was there before it, or is none. -/
theorem WaiterKept.of_callRows {before after : Tcp M Bf Rn Rw Ow} {call answer}
    (step : CallRows mem before after call answer) : WaiterKept mem before after := by
  cases step with
  | kept rows _ => exact .of_rowsKept rows
  | opened _ _ others slot holder =>
    refine .of_but others fun found present marked => ?_
    obtain rfl := SlotSome.unique present slot
    exact (marked (congrArg (·.2.1) holder)).elim
  | released _ _ others prior _ slot holder _ =>
    refine .of_but others fun found present marked => ?_
    obtain rfl := SlotSome.unique present slot
    exact ⟨_, prior, UScalar.eq_of_val_eq holder.2.generation, holder.2.same_wait marked⟩

end TcpLayerTopJoin
