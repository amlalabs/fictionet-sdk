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

private theorem usize_add_val {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

/-- An accepted push fits the queue's octets. -/
private theorem push_ok_data_le
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {q q' : Queue U P} {es : List Meta} {met : Slice Meta} {pay data : Slice U8}
    {loc rem : addresses.Address} {port : U16} {entry : Entry}
    (v : View refM refP q es met pay)
    (hPush : Queue.push refM mutM refP mutP q loc rem port entry data = ok (true, q')) :
    data.length ≤ pay.length := by
  unfold Queue.push Queue.reserve at hPush
  obtain ⟨⟨o, _⟩, hRes, hRest⟩ := Library.bind_ok_inv hPush
  obtain ⟨o', hPlace, hRes⟩ := Library.bind_ok_inv hRes
  cases o' with
  | none =>
    cases (Prod.mk.inj (Library.ok_inj hRes)).1
    cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | some at' =>
    cases (UdpEffect.queue_place_effect refM mutM refP mutP q (Slice.len data) (some at')).mp hPlace with
    | mk hViews hRun =>
      obtain ⟨hPay, hMeta⟩ := hViews
      obtain rfl := Library.ok_inj (hPay.symm.trans v.hpay)
      obtain rfl := Library.ok_inj (hMeta.symm.trans v.hmeta)
      cases hRun with
      | empty_fits _ _ hFits =>
        have hLe : (Slice.len data).val ≤ (Slice.len _).val := hFits
        simpa [Slice.len_val] using hLe
      | @nonempty first _ _ hNe hIdx hDec =>
        have hPos : 0 < es.length := by
          have hLen := v.len
          have hNz : q.len.val ≠ 0 := fun hz => hNe (UScalar.eq_of_val_eq hz)
          omega
        have hFirst : first = es[0] := by
          obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec _ q.start v.start)
          have hSlot := v.slots 0 hPos
          rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, List.getElem?_eq_getElem v.start,
            Option.some.injEq] at hSlot
          exact (Library.ok_inj (hIdx.symm.trans hx)).trans (hxv.trans hSlot)
        have hBound : first.offset.val + first.len.val ≤ _ :=
          UdpRing.layout_bounds v.layout (run first)
            (List.mem_map.mpr ⟨first, hFirst ▸ List.getElem_mem hPos, rfl⟩)
        cases hDec with
        | tail_ge_fits _ hAdd hFits =>
          have hEnd := usize_add_val hAdd
          have hLe : _ ≤ (Slice.len _).val := hFits
          rw [hEnd, Slice.len_val, Slice.len_val] at hLe
          omega
        | tail_ge_wrap _ _ _ hWrap =>
          have hLt : (Slice.len data).val < first.offset.val := hWrap
          rw [Slice.len_val] at hLt; omega
        | tail_lt_fits _ hAdd hFits =>
          have hEnd := usize_add_val hAdd
          have hLt : _ < first.offset.val := hFits
          rw [hEnd, Slice.len_val] at hLt
          omega

/-- An address with a nonzero octet reads as a nonzero number. -/
theorem explicit_address_nonzero : ∀ {source : addresses.Address},
    (toAddress source).zero = false →
    match source with
    | .V4 a => core.num.U32.from_be_bytes a ≠ 0#u32
    | .V6 a => core.num.U128.from_be_bytes a ≠ 0#u128
  | .V4 a, h => fun h0 => by
      have hBytes : a = core.num.U32.to_be_bytes 0#u32 := by rw [← h0, to_from_u32]
      have hZero : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
        rw [CodecMeaning.u32_to_be_bytes]; decide
      subst hBytes
      simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hZero] at h
  | .V6 a, h => fun h0 => by
      have hBytes : a = core.num.U128.to_be_bytes 0#u128 := by rw [← h0, to_from_u128]
      have hZero : (core.num.U128.to_be_bytes 0#u128).val = List.replicate 16 0#u8 := by
        rw [CodecMeaning.u128_to_be_bytes]; decide
      subst hBytes
      simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hZero] at h

/-- `Socket::source_of` a nonzero address on a row bound to every address is
`SourceCheck::Unchecked`. -/
theorem source_of_explicit_unchecked
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {row : Socket U P} {source : addresses.Address}
    (anyAddress : row.address = none) (nonzero : (toAddress source).zero = false) :
    Socket.source_of refM mutM refP mutP row source = ok .Unchecked := by
  have hNum := explicit_address_nonzero nonzero
  unfold Socket.source_of
  cases hBoot : row.bootstrap <;> cases source <;>
    simp_all [unspecified, lift]

/-- `ends_of` a nonzero named source on a row bound to every address gives that
source, unchecked, to a remote of its family. -/
theorem ends_of_explicit_unchecked
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize}
    {source loc rem : addresses.Address} {sc : SourceCheck}
    (anyAddress : row.address = none) (named : to_.local = some source)
    (nonzero : (toAddress source).zero = false)
    (hEnds : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits =
      ok (.Ok (loc, rem, sc))) :
    loc = source ∧ rem = to_.remote.address ∧ sc = .Unchecked ∧
      same_family source to_.remote.address = ok true ∧
      row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 := by
  have hSrc := source_of_explicit_unchecked (refM := refM) (mutM := mutM) (refP := refP)
    (mutP := mutP) anyAddress nonzero
  rcases limits with ⟨lim4, lim6⟩
  unfold sockets.udp_calls.ends_of at hEnds
  by_cases hP : (row.port = 0#u16) || (to_.remote.port = 0#u16)
  · simp only [hP, ↓reduceIte] at hEnds; cases Library.ok_inj hEnds
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hEnds
    have hPorts : row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 := by simpa using hP
    cases hRem : to_.remote.address <;> cases source <;>
      simp only [hRem, named, lift, Std.bind_ok, hSrc] at hEnds <;>
      (split at hEnds; · cases Library.ok_inj hEnds) <;>
      (first
        | change (if size > lim4 then _ else _) = _ at hEnds
        | change (if size > lim6 then _ else _) = _ at hEnds) <;>
      (split at hEnds; · cases Library.ok_inj hEnds) <;>
      first
        | (obtain ⟨rfl, hTail⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
           obtain ⟨rfl, rfl⟩ := Prod.mk.inj hTail
           exact ⟨rfl, rfl, rfl, rfl, hPorts⟩)
        | cases Library.ok_inj hEnds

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
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us handle data to_ = ok (.Ok (), us')) :
    ∃ entry tx' occ,
      UdpReadySendInput udp us handle data to_ slot row entry source .Unchecked ∧
      UdpReadySendWriteback udp us us' data to_ slot row entry source .Unchecked tx' ∧
      ExplicitUdpOccurrence.SentAs occ slot row entry to_ source data ∧
      ∀ es met pay,
        View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay →
        ∃ at' met' pay', pay'.length = pay.length ∧
          ExplicitUdpAt (udpMemOf udp) us'.udp occ .Unchecked { row with tx := tx' } es
            (udpReadySendMeta row to_ entry source .Unchecked data at') [] met' pay' ∧
          ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e := by
  obtain ⟨slot₁, row₁, entry, loc, sc, input⟩ := udpReadySendInput_of_send_slice storage entriesLaw hSend
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (input.rowOf.symm.trans hRowOf))
  obtain rfl := Option.some.inj (Library.ok_inj (input.rowAt.symm.trans hRow))
  obtain ⟨rfl, _, rfl, family, srcPortNz, dstPortNz⟩ :=
    ends_of_explicit_unchecked anyAddress named nonzero input.source
  obtain ⟨tx', w⟩ := udpSockets_send_slice_ready_writeback storage entriesLaw inv hNz input hSend
  let occ : ExplicitUdpOccurrence :=
    ⟨slot₁, loc, to_.remote.address, row₁.port, to_.remote.port, entry.hop_limit, entry.df_mode,
      data.val, nonzero, family, srcPortNz, dstPortNz⟩
  refine ⟨entry, tx', occ, input, w, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun es met pay view => ?_⟩
  have hRoom : pay.length + data.length ≤ Usize.max := by
    have hLe := push_ok_data_le view w.push
    have hMax := view.fitsP
    omega
  obtain ⟨b, tx₂, out⟩ := push_tx_view _ _ _ _ (Lawful.of_chain storage.metas)
    (Lawful.of_chain storage.payload) view loc to_.remote.address to_.remote.port
    (.Outbound row₁.port .Unchecked 0#u8 entry.hop_limit entry.df_mode) data hRoom
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (out.call.symm.trans w.push))
  obtain ⟨at', met', pay', queued⟩ := out.queued rfl
  exact ⟨at', met', pay', queued.pay_len,
    ⟨w.rowAt, by rw [List.append_nil]; exact queued.view,
      ⟨rfl, rfl, rfl, rfl, queued.reads, by simp [udpReadySendMeta, UdpBuild.queueMeta, occ]⟩⟩,
    queued.keeps⟩

end ExplicitUdpSend

#print axioms source_of_explicit_unchecked
#print axioms ends_of_explicit_unchecked
#print axioms udp_send_slice_explicit_unchecked_of_run

end StackGlue.Poll
