import StackProofs.Top.Glue.PollTcpHostRanDial
import StackProofs.Top.Glue.PollTcpHostRanShut
import StackProofs.Top.Glue.PollTcpTableGrown
import TcpLayer.Top.Calls.DialsGrown

/-! # The host calls of a call that may add a row to the table

Only `add_tcp` and `accept` add one, before their host calls. `TcpGrewRan` is what every call on the table did, and
what `TcpHostRan` says of one connection holds of it: a row that came has no name and no holder. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (TcpTableGrown)
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (HeldAs LayerEvSettle NumbersWithin TcpSettleAnswer TcpSettleCall TcpSettleEv grown_slots opensCall
  project slotSome_of_read)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpHostCall TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {one two : sockets.tcp.TcpSockets TM TE B G C O}
  {more : Bool}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Rows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp) in
/-- The way from `one` to `two`: the table may grow, and then the host calls `calls` are made. -/
def TcpGrewRan (laws : TcpStorageLaws Mem) (mtu : U32) (opens : Usize → Prop) (one : sockets.tcp.TcpSockets TM TE B G C O)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) (two : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  ∃ larger more, TcpTableGrown tcp one larger more ∧ TcpTableRanCalls tcp laws mtu opens larger calls two

variable {laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {mtu : U32} {opens : Usize → Prop} {log : List TcpSettleEv}
  {events : List LayerEvSettle} {nm : TcpName} {calls : List (TcpSettleCall × TcpSettleAnswer)}

theorem TcpTableRanCalls.grew (ran : TcpTableRanCalls tcp laws mtu opens one calls two) :
    TcpGrewRan tcp laws mtu opens one calls two := ⟨one, false, .same laws.rows one, ran⟩

theorem TcpGrewRan.now (grew : TcpGrewRan tcp laws mtu opens one calls two) : two.now = one.now :=
  have ⟨_, _, grown, ran⟩ := grew
  ran.2.2.trans (congrArg (·.now) grown.fields)

theorem _root_.StackEffect.TcpTableGrown.related (grown : TcpTableGrown tcp one two more)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events) :
    TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu two.host mtu) log events := by
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  rw [grown.host]
  exact TcpLayerTopJoin.OpenResolutionRelWithSettle.grown (s := tcpAtMtu one.host mtu) rel longer without

/-- A row of the grown table that has a name of the log was there before. -/
theorem _root_.StackEffect.TcpTableGrown.named_row (grown : TcpTableGrown tcp one two more)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) {row : fictionet_layer_tcp.conn.Conn B G}
    (slot : SlotSome Mem two.host nm.row row) (same : row.generation = nm.generation) :
    SlotSome Mem one.host nm.row row := by
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  rw [grown.host] at slot
  exact TcpTop.named_slot_grown rel named longer without slot same

theorem TcpGrewRan.nameKept (grew : TcpGrewRan tcp laws mtu opens one calls two)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) :
    TcpTop.NameKept Mem (tcpAtMtu one.host mtu) (tcpAtMtu two.host mtu) nm := by
  obtain ⟨larger, _, grown, ran⟩ := grew
  exact .trans (fun row slot same => ⟨row, grown.named_row rel named slot same, same, .of_held (.refl row)⟩)
    (ran.1.nameKept (grown.related rel) named)

theorem TcpGrewRan.marked (grew : TcpGrewRan tcp laws mtu opens one calls two)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events)
    (marked : TcpTop.DialsMarked Mem (tcpAtMtu one.host mtu)) : TcpTop.DialsMarked Mem (tcpAtMtu two.host mtu) := by
  obtain ⟨_, _, grown, ran⟩ := grew
  refine ran.1.marked (grown.related rel) ?_
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  rw [grown.host]
  exact .grown (s := tcpAtMtu one.host mtu) (related_counted rel) longer without laws marked

/-- The growth and the calls give no number to a dial that has none. -/
theorem TcpGrewRan.unnumbered (grew : TcpGrewRan tcp laws mtu opens one calls two)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events)
    (marked : TcpTop.DialsMarked Mem (tcpAtMtu one.host mtu)) {pair : Lookup.Pair AddressesRoutes.Address}
    (on : TcpTop.DialTo log nm pair) (clock : TcpTop.DialClock Mem (tcpAtMtu one.host mtu) nm none) :
    TcpTop.DialClock Mem (tcpAtMtu two.host mtu) nm none := by
  obtain ⟨larger, _, grown, ran⟩ := grew
  have counted := related_counted rel
  have later := grown.related rel
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  rw [TcpTableRanCalls, grown.host] at ran
  rw [grown.host] at later
  exact ran.1.unnumbered later (TcpTop.DialsMarked.grown (s := tcpAtMtu one.host mtu) counted longer without laws marked) on (TcpTop.DialClock.grown (s := tcpAtMtu one.host mtu) counted longer without laws clock)

/-- The row of a place where no call changes who holds it, after the calls. -/
theorem TcpGrewRan.held (grew : TcpGrewRan tcp laws mtu opens one calls two)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events) {place : Usize}
    (within : ∀ c ∈ calls, NumbersWithin (· ≠ place) c.1 c.2) {old : fictionet_layer_tcp.conn.Conn B G}
    (read : (Rows).row one.host.rows place = ok (some old)) :
    ∃ row, (Rows).row two.host.rows place = ok (some row) ∧ HeldAs old row := by
  obtain ⟨larger, _, grown, ran⟩ := grew
  refine ran.1.held (grown.related rel) within ?_
  have counted := related_counted rel
  obtain ⟨_, -, longer, -⟩ := grown.storage.rows
  exact ((grown_slots laws counted longer).1 place old (slotSome_of_read laws counted read)).choose_spec.2.2

/-- The name an OPEN of the calls gave is above the names of the log before them. -/
theorem TcpGrewRan.opened_above (grew : TcpGrewRan tcp laws mtu opens one calls two)
    {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {data : Slice U8} {out : List U8}
    (split : calls = pre ++ (.inl (call, data), .inl (.Named nm, out)) :: post) (opening : opensCall call = true)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events) :
    nm.generation ≠ 0#u64 ∧ ∀ was : TcpName, tcpNameId was ∈ names (toHostLog (project log)) →
      was.generation.val < nm.generation.val :=
  have ⟨_, _, grown, ran⟩ := grew
  ran.1.opened_above split opening (grown.related rel)

/-- No report before an OPEN of the calls is on the name the OPEN gave. -/
theorem TcpGrewRan.not_reported (grew : TcpGrewRan tcp laws mtu opens one calls two)
    {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {data : Slice U8} {out : List U8}
    (split : calls = pre ++ (.inl (call, data), .inl (.Named nm, out)) :: post) (opening : opensCall call = true)
    (rel : TcpTop.TcpRel Mem laws config key cookieKey mtu (tcpAtMtu one.host mtu) log events) :
    ∀ question report, (question, .inr (.inr (.Up (.Report report)))) ∈ pre → report.name ≠ nm :=
  have ⟨_, _, grown, ran⟩ := grew
  ran.1.not_reported split opening (grown.related rel)

end StackGlue.Poll
