import NetProofs.Acceptance.RefusedConnect
import NetProofs.Lemmas.Calls.Between
import StackProofs.Effect.Sockets.SocketSetKept
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsOther
import StackProofs.Top.Glue.PollTcpFreeUnnamed

/-! # What calls that take only free rows leave of the network -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

/-- What `InUseKept` says of a row that only calls about other rows passed. -/
theorem in_use_kept {before after : p.TcpTable} {entries : Slice sockets.TcpEntry} {i : Usize} {e : sockets.TcpEntry}
    (kept : TcpSlotFrame p.tcp i before after)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok entries)
    (here : entries[i]? = some e) :
    (∃ entries' e', p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok entries' ∧
      entries'[i]? = some e' ∧ e'.tag = e.tag ∧ e'.opened = e.opened) ∧
    TcpRowSendKept p.tcp.fictionet_layer_tcpmemoryMemoryInst i before.host after.host :=
  have ⟨_, _, read, here, _, _, tag, opened⟩ := kept.entry _ _ read here
  ⟨⟨_, _, read, here, tag, opened⟩, kept.row⟩

/-- Calls passed that opened, asked and ended no socket on a row of `used`. -/
structure Passed (used : Usize → Prop) (one two : p.Sockets) : Prop where
  onlyTcp : two = { one with tcp := two.tcp }
  clock : two.tcp.now = one.tcp.now
  owed : two.tcp.host.owed_len = one.tcp.host.owed_len
  others : ∀ i, used i → TcpSlotFrame p.tcp i one.tcp two.tcp
  memory : MemoryStays one.tcp two.tcp

theorem Passed.refl (used : Usize → Prop) (sockets : p.Sockets) : Passed used sockets sockets :=
  ⟨rfl, rfl, rfl, fun _ _ => .refl _ _, fun _ _ row slot => ⟨⟨row, slot⟩, rfl⟩⟩

theorem Passed.trans {used : Usize → Prop} {one two three : p.Sockets} (first : Passed used one two)
    (second : Passed used two three) : Passed used one three where
  onlyTcp := by rw [second.onlyTcp, first.onlyTcp]
  clock := second.clock.trans first.clock
  owed := second.owed.trans first.owed
  others i is := (first.others i is).trans (second.others i is)
  memory := first.memory.trans second.memory

theorem Passed.mono {used also : Usize → Prop} {one two : p.Sockets} (passed : Passed used one two)
    (fewer : ∀ i, also i → used i) : Passed also one two :=
  { passed with others := fun i is => passed.others i (fewer i is) }

theorem Passed.rowsTried {ss : p.Sockets} (passed : Passed (TcpEntryInUse p.tcp n.sockets.tcp) n.sockets ss) :
    RowsTried n (withSockets n ss) :=
  ⟨rfl, passed.onlyTcp, passed.clock, fun read here used => in_use_kept
    (passed.others _ fun _ again => ⟨_, Library.ok_inj (read.symm.trans again) ▸ here, used⟩) read here⟩

end NetAccept
