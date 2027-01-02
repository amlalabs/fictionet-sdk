import StackProofs.Top.Glue.PollClosingSweep
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollTcpEnded
import StackProofs.Top.Glue.PollTcpLeavingSwept
import StackProofs.Top.Glue.PollTcpSeated

/-! # What stands between two calls of the rows that sockets left

`TcpLeavingKept`: with the mark `touched` off no such row is over, and with the mark `pending` off there is none. A poll
keeps it (`TcpTablePolled.leaving_kept`): a phase that ends a connection marks the table touched, and the sweep that
takes the mark back settles the rows. A step that lets no socket go keeps it too (`TcpLeavingStays`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)

open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O}
  {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

structure TcpLeavingKept (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O) :
    Prop where
  left : table.touched = false → TcpLeavingLeft tcp table
  gone : table.pending = false → ∀ i, sockets.tcp.TcpSockets.leaving tcp table i ≠ ok true

/-- Where no socket left a row. -/
theorem TcpLeavingKept.of_none (none_ : ∀ i, sockets.tcp.TcpSockets.leaving tcp one i ≠ ok true) :
    TcpLeavingKept tcp one :=
  ⟨fun _ i _ leaves => (none_ i leaves).elim, fun _ => none_⟩

/-- A step that lets no socket go: none leaves, no mark is taken back, and a row that leaves stands as it stood. With
`touched` off it owes a reset if it did. -/
structure TcpLeavingStays (tcp : sockets.TcpMemory TM TE B G C O) (one two : sockets.tcp.TcpSockets TM TE B G C O) :
    Prop where
  leaves : ∀ i, sockets.tcp.TcpSockets.leaving tcp two i = ok true → sockets.tcp.TcpSockets.leaving tcp one i = ok true
  pending : two.pending = false → one.pending = false
  touched : two.touched = false → one.touched = false
  rows : ∀ i row, sockets.tcp.TcpSockets.leaving tcp one i = ok true →
    SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst two.host i row →
    ∃ old, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst one.host i old ∧ TcpTop.StandsAs old row ∧
      (two.touched = false → row.reset = .None → old.reset = .None)

theorem TcpLeavingStays.refl (one : sockets.tcp.TcpSockets TM TE B G C O) : TcpLeavingStays tcp one one :=
  ⟨fun _ => id, id, id, fun _ row _ slot => ⟨row, slot, ⟨rfl, rfl⟩, fun _ => id⟩⟩

theorem TcpLeavingKept.step (kept : TcpLeavingKept tcp one) (stays : TcpLeavingStays tcp one two) :
    TcpLeavingKept tcp two where
  left off i row leaves slot is := by
    obtain ⟨old, held, stands, owed⟩ := stays.rows i row (stays.leaves i leaves) slot
    exact kept.left (stays.touched off) i old (stays.leaves i leaves) held ⟨stands.state.symm.trans is.1, owed off is.2⟩
  gone off i leaves := kept.gone (stays.pending off) i (stays.leaves i leaves)

/-- No entry leaves that the table was asked for. -/
theorem TcpSeated.none_leaving (seated : TcpSeated tcp one)
    (none_ : sockets.tcp.TcpSockets.any_leaving tcp one = ok false) (i : Usize) :
    sockets.tcp.TcpSockets.leaving tcp one i ≠ ok true := by
  intro leaves
  obtain ⟨es, e, read, here, left⟩ := leaving_entry.mp leaves
  obtain ⟨rows, count, asked⟩ := StackEffect.tcpSockets_any_leaving_iff.mp none_
  rw [StackEffect.tcpSockets_rows_eq] at count
  obtain ⟨_, _, counted, inside, _⟩ := seated.row es read i e here
  obtain rfl := Library.ok_inj (count.symm.trans counted)
  rcases asked with ⟨empty, _⟩ | ⟨_, again, all⟩
  · omega
  · obtain rfl := Library.ok_inj (read.symm.trans again)
    rw [slice_getElem?_eq_val] at here
    have member : e ∈ es.val.take rows.val :=
      List.mem_of_getElem? (i := i.val) (by rw [List.getElem?_take, ite_eq_left inside]; exact here)
    exact Bool.false_ne_true (all.trans (List.any_eq_true.mpr ⟨e, member, by rw [StackEffect.isLeaving, left]⟩))

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- Entries that make none leave. -/
theorem leaving_of_entries (rel : TcpEntriesRel tcp (fun e e' => e'.state = .Leaving → e.state = .Leaving) one two)
    {i : Usize} (leaves : sockets.tcp.TcpSockets.leaving tcp two i = ok true) :
    sockets.tcp.TcpSockets.leaving tcp one i = ok true := by
  obtain ⟨es, _, read, _⟩ := tcpEntries one.entries
  obtain ⟨_, read', length, back⟩ := rel es read
  obtain ⟨_, e', again, here', left⟩ := leaving_entry.mp leaves
  obtain rfl := Library.ok_inj (read'.symm.trans again)
  obtain ⟨e, here⟩ : ∃ e, es[i]? = some e := by
    rw [slice_getElem?_eq_val] at here' ⊢
    exact ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here').1 length)⟩
  exact leaving_entry.mpr ⟨es, e, read, here, back i e e' here here' left⟩

theorem leaving_of_meta (same : TcpEntriesMetaEq tcp one two) {i : Usize}
    (leaves : sockets.tcp.TcpSockets.leaving tcp two i = ok true) :
    sockets.tcp.TcpSockets.leaving tcp one i = ok true :=
  leaving_of_entries tcpEntries (fun es read =>
    have ⟨es', read', length, states⟩ := same es read
    ⟨es', read', length, fun i e e' here here' => ((states i e e' here here').1 ▸ ·)⟩) leaves

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

/-- A phase of a poll that ends no connection. -/
theorem TcpSocketsPolled.leaving_stays {reads : U64} (moved : TcpSocketsPolled tcp reads one two)
    (none_ : TcpTop.NoneEnds Mem one.host two.host) : TcpLeavingStays tcp one two where
  leaves _ := leaving_of_meta tcpEntries moved.entries
  pending := moved.pending
  touched off := (moved.untouched laws off).1
  rows i row _ slot := (none_ i row slot).imp fun _ ⟨held, stands, owed⟩ => ⟨held, stands, fun _ => owed⟩

theorem TcpSocketsPolled.leaving_kept {reads : U64} (moved : TcpSocketsPolled tcp reads one two)
    (kept : TcpLeavingKept tcp one) : TcpLeavingKept tcp two := by
  cases touched : two.touched with
  | false => exact kept.step (moved.leaving_stays tcpEntries laws (moved.untouched laws touched).2)
  | true =>
    exact ⟨fun off => (nomatch touched.symm.trans off), fun off i leaves =>
      kept.gone (moved.pending off) i (leaving_of_meta tcpEntries moved.entries leaves)⟩

variable {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {mtu : U32} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List TcpLayerTopJoin.LayerEvSettle}

/-- The sweep that ends a poll. -/
theorem finish_egress_poll_leaving (memory : TcpMemoryLaws tcp) {swept : Bool}
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after))
    (seated : TcpSeated tcp after.tcp)
    (rel : ∃ sized, fictionet_layer_tcp.Tcp.set_device_mtu Mem after.tcp.host mtu = ok sized ∧
      TcpTop.TcpRel Mem laws config key cookieKey mtu sized log events)
    (kept : TcpLeavingKept tcp before.tcp) : TcpLeavingKept tcp after.tcp := by
  cases finish_egress_poll_ended tcpEntries sweep with
  | untouched _ same => exact same ▸ kept
  | unasked off _ entries => exact .of_none fun i leaves => kept.gone off i (leaving_of_meta tcpEntries entries leaves)
  | settled touched pending _ _ settle =>
    have marks := finish_egress_poll_bookkeeping sweep
    obtain ⟨_, none_⟩ := tcp_settle_pending_none laws memory settle
    exact ⟨fun _ => settle_pending_left laws tcpEntries memory settle none_ rel,
      fun off => seated.none_leaving (marks.pendingWake touched pending off).1⟩

/-- A poll. -/
theorem TcpTablePolled.leaving_kept {reads : U64} (moved : TcpTablePolled tcp udp reads one after)
    (memory : TcpMemoryLaws tcp)
    (seated : TcpSeated tcp after.tcp)
    (rel : ∃ sized, fictionet_layer_tcp.Tcp.set_device_mtu Mem after.tcp.host mtu = ok sized ∧
      TcpTop.TcpRel Mem laws config key cookieKey mtu sized log events)
    (kept : TcpLeavingKept tcp one) : TcpLeavingKept tcp after.tcp := by
  cases moved with
  | polled phases => exact phases.leaving_kept tcpEntries laws kept
  | swept phases sweep same_ =>
    rw [same_] at seated rel ⊢
    exact finish_egress_poll_leaving tcpEntries laws memory sweep seated rel (phases.leaving_kept tcpEntries laws kept)

#print axioms TcpTablePolled.leaving_kept

end StackGlue.Poll
