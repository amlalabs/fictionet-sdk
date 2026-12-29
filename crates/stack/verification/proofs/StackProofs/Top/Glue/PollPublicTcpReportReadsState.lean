import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_icmp_error
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_abandoned

/-! # What a public read of a TCP report does to the socket table

`TcpSockets.take_icmp_error` and `TcpSockets.take_abandoned` each read one
entry. They answer from it and clear the one field they answered from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section TcpReportReads

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `handle` selects `entry`, on row `slot` of `table`: the row lookup that both
reads make, the entry there, and the tag they share. -/
structure TcpEntryAt (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks)
    (handle : sockets.TcpHandle) (slot : Usize) (entry : sockets.TcpEntry) : Prop where
  selected : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot)
  row : slot.val = handle.row.val
  read : ∃ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries ∧
    entries[slot]? = some entry
  tag : entry.tag = handle.tag

/-- `after` is `before` with `next` written over `entry` on row `slot`. No other
row and no other field of the table changes: not the TCP host, the clock, the
counts, or the `input`, `touched`, `called`, `reported` and `pending` marks. -/
structure TcpEntryWritten (tcp : sockets.TcpMemory TM TE B G C O) (before after : TcpSocks)
    (slot : Usize) (entry next : sockets.TcpEntry) : Prop where
  frame : after = { before with entries := after.entries }
  storage : ∃ entries back,
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back) ∧
    after.entries = back (entries.set_opt slot (some next))
  table : ∃ old new,
    tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok old ∧
    tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok new ∧
    old[slot]? = some entry ∧ new.val = old.val.set slot.val next

/-- What one `take_icmp_error` answered, and the table it left. -/
inductive TcpIcmpErrorRead (tcp : sockets.TcpMemory TM TE B G C O) (before : TcpSocks)
    (handle : sockets.TcpHandle) :
    core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle →
      TcpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalid (refused : sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Err ())) :
      TcpIcmpErrorRead tcp before handle (.Err ()) before
  /-- The entry held no message. It is written back as it was. -/
  | empty {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      (selected : TcpEntryAt tcp before handle slot entry) (held : entry.icmp = none)
      (written : TcpEntryWritten tcp before after slot entry entry) :
      TcpIcmpErrorRead tcp before handle (.Ok none) after
  /-- The entry held `message`, which the caller has now and the entry has not. -/
  | report {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      {message : fictionet_interface_datagrams.IcmpMessage}
      (selected : TcpEntryAt tcp before handle slot entry) (held : entry.icmp = some message)
      (written : TcpEntryWritten tcp before after slot entry { entry with icmp := none }) :
      TcpIcmpErrorRead tcp before handle (.Ok (some message)) after

/-- What one `take_abandoned` answered, and the table it left. -/
inductive TcpAbandonedRead (tcp : sockets.TcpMemory TM TE B G C O) (before : TcpSocks)
    (handle : sockets.TcpHandle) :
    core.result.Result U64 sockets.InvalidHandle → TcpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalid (refused : sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Err ())) :
      TcpAbandonedRead tcp before handle (.Err ()) before
  /-- The counter was zero. The entry is written back as it was. -/
  | zero {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      (selected : TcpEntryAt tcp before handle slot entry) (held : entry.abandoned = 0#u64)
      (written : TcpEntryWritten tcp before after slot entry entry) :
      TcpAbandonedRead tcp before handle (.Ok 0#u64) after
  /-- The counter was `octets`, which the caller has now. It starts again at zero. -/
  | count {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry} {octets : U64}
      (selected : TcpEntryAt tcp before handle slot entry) (held : entry.abandoned = octets)
      (owed : octets ≠ 0#u64)
      (written : TcpEntryWritten tcp before after slot entry { entry with abandoned := 0#u64 }) :
      TcpAbandonedRead tcp before handle (.Ok octets) after

/-- The answer to the same read made again at once: `nothing` where the first
read answered, and a refusal where it was refused. -/
def tcpReadAgain {T : Type} (nothing : T) :
    core.result.Result T sockets.InvalidHandle → core.result.Result T sockets.InvalidHandle
  | .Ok _ => .Ok nothing
  | .Err e => .Err e

end TcpReportReads

section PublicState

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr

/-- One public read of a TCP report, with its handle, its answer and the native
call that gave it. The caller holds the socket table, so the interface, the
device and the UDP sockets are not arguments of the call. -/
inductive NativeTcpReportRead (tcp : sockets.TcpMemory TM TE B G C O) (before after : State) : Type where
  | icmpError (handle : sockets.TcpHandle)
      (answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle)
      (ran : sockets.tcp_calls.TcpSockets.take_icmp_error tcp before.sockets.tcp handle =
        ok (answer, after.sockets.tcp))
      (rest : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } }) :
      NativeTcpReportRead tcp before after
  | abandoned (handle : sockets.TcpHandle) (answer : core.result.Result U64 sockets.InvalidHandle)
      (ran : sockets.tcp_calls.TcpSockets.take_abandoned tcp before.sockets.tcp handle =
        ok (answer, after.sockets.tcp))
      (rest : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } }) :
      NativeTcpReportRead tcp before after

/-- What the read consumed: the answer, the entry it came from, and the field
cleared. -/
def NativeTcpReportRead.Observation {tcp : sockets.TcpMemory TM TE B G C O} {before after : State}
    (call : NativeTcpReportRead tcp before after) : Prop :=
  match call with
  | .icmpError handle answer _ _ => TcpIcmpErrorRead tcp before.sockets.tcp handle answer after.sockets.tcp
  | .abandoned handle answer _ _ => TcpAbandonedRead tcp before.sockets.tcp handle answer after.sockets.tcp

/-- What a read keeps. The interface holds the clock, Link with ARP, and IP with its
routes. -/
structure TcpReportReadKeeps (tcp : sockets.TcpMemory TM TE B G C O) (before after : State) : Prop where
  state : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } }
  ifaceState : after.ifaceState = before.ifaceState
  dev : after.dev = before.dev
  udp : after.sockets.udp = before.sockets.udp
  host : after.sockets.tcp.host = before.sockets.tcp.host
  table : after.sockets.tcp = { before.sockets.tcp with entries := after.sockets.tcp.entries }
  handles : ∀ handle, sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp handle =
    sockets.tcp.TcpSockets.row_of tcp before.sockets.tcp handle
  entries : TcpEntriesMetaEq tcp before.sockets.tcp after.sockets.tcp

end PublicState

end StackGlue.Poll
