import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative

/-! # A public UDP send from a source the caller names, on a row bound to every address

`Socket::source_of` answers `SourceCheck::Unchecked` for a nonzero local address
on a row bound to every address, whether or not the host holds that address.
So `UdpSockets.send_slice` queues the datagram unchecked, and `RetainedSendOf`
does not describe the entry. This file names the entry on its own:
- `ExplicitUdpOccurrence` is the datagram as the caller sent it;
- `ExplicitUdpAt` places it in its row's send queue, between the entries before
  and after it;
- `udp_send_slice_explicit_unchecked_of_run` reads both back from a successful
  call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- A datagram queued from a nonzero local address its caller named. -/
structure ExplicitUdpOccurrence where
  slot : Usize
  source : addresses.Address
  remote : addresses.Address
  srcPort : U16
  dstPort : U16
  hop : Option U8
  df : fictionet_interface_datagrams.DfMode
  payload : List U8
  nonzero : (toAddress source).zero = false
  sameFamily : same_family source remote = ok true
  srcPortNz : srcPort ≠ 0#u16
  dstPortNz : dstPort ≠ 0#u16

/-- The queued entry `m` is `occ` with source check `sc`. -/
structure ExplicitUdpEntry (occ : ExplicitUdpOccurrence) (sc : SourceCheck)
    (pay : List U8) (m : Meta) : Prop where
  localEq : m.local = occ.source
  remoteEq : m.remote = occ.remote
  portEq : m.port = occ.dstPort
  entryEq : m.entry = .Outbound occ.srcPort sc 0#u8 occ.hop occ.df
  octetsEq : octetsOf pay m = occ.payload
  lenEq : m.len.val = occ.payload.length

section ExplicitUdpSend

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The row `occ.slot` of `s` is `sock`, and its send queue holds `before`, then
`occ`'s entry `m`, then `after`, oldest first. -/
structure ExplicitUdpAt (mem : memory.Memory UM U P Rows Addr) (s : UdpState)
    (occ : ExplicitUdpOccurrence) (sc : SourceCheck) (sock : Socket U P)
    (before : List Meta) (m : Meta) (after : List Meta) (met : Slice Meta) (pay : Slice U8) :
    Prop where
  rowAt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows occ.slot = ok (some sock)
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (before ++ [m] ++ after) met pay
  entry : ExplicitUdpEntry occ sc pay.val m

/-- `occ` is the datagram a `send_slice` of `data` to `to_` from `source` queues
on the row `row` at `slot`, whose table entry is `entry`. -/
structure ExplicitUdpOccurrence.SentAs (occ : ExplicitUdpOccurrence) (slot : Usize)
    (row : Socket U P) (entry : sockets.UdpEntry) (to_ : sockets.udp.UdpTo)
    (source : addresses.Address) (data : Slice U8) : Prop where
  slot : occ.slot = slot
  source : occ.source = source
  remote : occ.remote = to_.remote.address
  srcPort : occ.srcPort = row.port
  dstPort : occ.dstPort = to_.remote.port
  hop : occ.hop = entry.hop_limit
  df : occ.df = entry.df_mode
  payload : occ.payload = data.val

/-- A successful public `UdpSockets.send_slice` that names a nonzero local
address on a row bound to every address: the native reads of the call, its
accepted push and writeback, and the datagram last in the row's queue, queued
from exactly that source and unchecked. Every entry queued before keeps its
place and its octets. -/
theorem udp_send_slice_explicit_unchecked_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {source : addresses.Address}
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    (hRowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
    (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
    (anyAddress : row.address = none) (named : to_.local = some source)
    (nonzero : (toAddress source).zero = false)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ entry tx' occ,
      UdpReadySendInput udp us st handle data to_ slot row entry source .Unchecked ∧
      UdpReadySendWriteback udp us us' data to_ slot row entry source .Unchecked tx' ∧
      ExplicitUdpOccurrence.SentAs occ slot row entry to_ source data ∧
      ∀ es met pay,
        View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay →
        ∃ at' waited met' pay', pay'.length = pay.length ∧
          ExplicitUdpAt (udpMemOf udp) us'.udp occ .Unchecked { row with tx := tx' } waited
            (udpReadySendMeta row to_ entry source .Unchecked data at') [] met' pay' ∧
          waited.map (waitingOf pay'.val) = es.map (waitingOf pay.val) := by
  obtain ⟨slot₁, row₁, entry, loc, sc, input⟩ := udpReadySendInput_of_send_slice storage entriesLaw hSend
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (input.rowOf.symm.trans hRowOf))
  obtain rfl := Option.some.inj (Library.ok_inj (input.rowAt.symm.trans hRow))
  obtain ⟨rfl, _, rfl, family, srcPortNz, dstPortNz⟩ :=
    ends_of_explicit_unchecked anyAddress named nonzero ((udpEndsFrom_named (.inl (by simp [named]))).symm.trans input.source)
  obtain ⟨tx', w⟩ := udpSockets_send_slice_ready_writeback storage entriesLaw inv hNz input hSend
  let occ : ExplicitUdpOccurrence :=
    ⟨slot₁, loc, to_.remote.address, row₁.port, to_.remote.port, entry.hop_limit, entry.df_mode,
      data.val, nonzero, family, srcPortNz, dstPortNz⟩
  refine ⟨entry, tx', occ, input, w, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun es met pay view => ?_⟩
  obtain ⟨b, tx₂, outRan, out⟩ := UdpLayerTop.push_joins _ _ _ _ (Lawful.of_chain storage.metas)
    (Lawful.of_chain storage.payload) view loc to_.remote.address to_.remote.port
    (.Outbound row₁.port .Unchecked 0#u8 entry.hop_limit entry.df_mode) data
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (outRan.symm.trans w.push))
  obtain ⟨at', waited, met', pay', queued⟩ := out.joined rfl
  exact ⟨at', waited, met', pay', queued.pay_len,
    ⟨w.rowAt, by rw [List.append_nil]; exact queued.view,
      ⟨rfl, rfl, rfl, rfl, queued.newest, by simp [udpReadySendMeta, UdpBuild.queueMeta, occ]⟩⟩,
    queued.older⟩

end ExplicitUdpSend

#print axioms source_of_explicit_unchecked
#print axioms ends_of_explicit_unchecked
#print axioms udp_send_slice_explicit_unchecked_of_run

end StackGlue.Poll
