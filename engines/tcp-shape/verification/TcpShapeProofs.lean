module

public import FictionetEngineTcpShape
public import Table
public import BuffersProofs
public import ReceiveBufferProofs
public import Timers

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp_shape

namespace TcpShapeProofs

/-- The real-size constructor returns normally for every buffer type and
machine. Its 64 KiB receive window and owned send queue start empty. -/
theorem new_spec {M B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (machine : M) (cfg : rtt.TcpConfig) :
    ∃ row, Connection.new inst machine cfg = ok row ∧
      row.machine = machine ∧ ReceiveBufferProofs.Valid row.receive ∧
      BuffersProofs.Represents view row.send [] ∧ row.timers.len.val = 0 := by
  obtain ⟨send, madeSend, sendFacts⟩ :=
    BuffersProofs.new_spec (N := 64#usize) inst view 65536#usize 1460#usize 65536#usize
  cases send with
  | none => exact False.elim (sendFacts (by unfold ByteStream.Ownership.Limits.Valid; decide))
  | some send =>
    obtain ⟨tcb, madeTcb⟩ : ∃ tcb, Tcb.new cfg = ok tcb := by
      simp [Tcb.new, RECEIVE_BYTES, rtt.Tcp.new, lift]
    obtain ⟨receive, madeReceive⟩ :=
      (ReceiveBufferProofs.new_spec 65536#usize 1024#usize 0#u64).1.mpr (by scalar_tac)
    have receiveFacts := (ReceiveBufferProofs.new_spec 65536#usize 1024#usize 0#u64).2
      receive madeReceive
    obtain ⟨sent, madeSent, _⟩ := QueueProofs.new_spec (Sent B) 64#usize
    obtain ⟨stamps, madeStamps, _⟩ := QueueProofs.new_spec Timestamp 64#usize
    obtain ⟨sacks, madeSacks, _⟩ := QueueProofs.new_spec Sack 4#usize
    obtain ⟨route, madeRoute, _⟩ := QueueProofs.new_spec U32 9#usize
    obtain ⟨timers, madeTimers, emptyTimers, _⟩ := TimersProofs.new_spec 12#usize 12#usize
    obtain ⟨deferred, madeDeferred, _⟩ := QueueProofs.new_spec (byte_stream.octets.Octets B) 2#usize
    simp only [Connection.new, madeSend, bind_ok, madeTcb, madeReceive,
      madeSent, madeStamps, madeSacks, madeRoute, madeTimers, madeDeferred]
    exact ⟨_, rfl, rfl, receiveFacts.1, sendFacts.1, emptyTimers⟩

/-- Forwarding a translated step calls the selected machine, returns its
exact source, and retains the full connection storage around it. -/
theorem step_row_spec {M B I S : Type} {N : Usize}
    (src : Source S I) (sm : SM M I) (rows : Connections M B N)
    (index : Usize) (now : Time) (input nextInput : S)
    (original : Connection M B) (nextMachine : M) (wake : Option Time)
    (back : Option (Connection M B) → table.Table FourTuple (Connection M B) N)
    (selected : table.Table.get_mut rows.rows index = ok (some original, back))
    (stepped : sm.step src original.machine now input = ok (wake, nextMachine, nextInput)) :
    ∃ nextRows, Connections.step_row src sm rows index now input = ok (wake, nextRows, nextInput) ∧
      table.Table.get nextRows.rows index = ok (some { original with machine := nextMachine }) ∧
      (∀ j, j ≠ index.val → nextRows.rows.rows.val[j]? = rows.rows.rows.val[j]?) ∧
      TableProofs.keys nextRows.rows.rows.val = TableProofs.keys rows.rows.rows.val := by
  let changed := { original with machine := nextMachine }
  refine ⟨⟨back (some changed)⟩, ?_,
    TableProofs.get_mut_value rows.rows index original back selected changed, ?_⟩
  · simp [Connections.step_row, selected, stepped, changed]
  · have kept := TableProofs.get_mut_only_its_row (M := Unit) rows.rows index (some changed)
      (some original) back selected
    exact ⟨kept.1, kept.2.1⟩

#print axioms new_spec
#print axioms step_row_spec

end TcpShapeProofs
