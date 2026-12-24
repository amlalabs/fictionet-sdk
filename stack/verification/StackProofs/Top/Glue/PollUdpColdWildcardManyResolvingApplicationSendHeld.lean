import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationSendWildcard
import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative

/-! # An accepted public wildcard send whose source check already says `Held`

After a sync with a source of the remote's family, the row's check is `.Held`,
and native `send_slice` queues the wildcard with it. The entry is the one a sync
leaves of an unchecked wildcard, so it is tracked as `.syncedHeld`. No existing
`ColdWildcardEvent` says that a wildcard was queued so: the theorem holds for
any `noted` its owner records. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- `occ` is the wildcard `send_slice` queued from `row` with these arguments. -/
structure ColdWildcardOccurrence.SentFrom {U P : Type} (occ : ColdWildcardOccurrence) (slot : Usize)
    (row : Socket U P) (entry : sockets.UdpEntry) (to_ : sockets.udp.UdpTo) (data : Slice U8) : Prop where
  slot : occ.slot = slot
  srcPort : occ.srcPort = row.port
  dstPort : occ.dstPort = to_.remote.port
  remote : occ.remote = to_.remote.address
  hop : occ.hop = entry.hop_limit
  df : occ.df = entry.df_mode
  payload : occ.payload = data.val

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The source `ends_of` gives a wildcard when the row's check says `Held`. -/
private theorem ends_of_wildcard_held {udp : sockets.UdpMemory UM UE U P Rows Addr} {row : Socket U P}
    {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize} {loc rem : addresses.Address}
    {check : SourceCheck} {s4 : U32} {s6 : U128}
    (ends : sockets.udp_calls.ends_of
      (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      row to_ size limits = ok (.Ok (loc, rem, check)))
    (everyAddress : row.address = none) (noSource : to_.local = none)
    (checked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Held ∧ coldWildcardFallbackOk .v4 s4 s6 = true) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Held ∧ coldWildcardFallbackOk .v6 s4 s6 = true)) :
    ∃ family, coldWildcardFamilyMatches family to_.remote.address ∧ loc = coldWildcardZeroAddr family ∧
      check = .Held ∧ coldWildcardFallbackOk family s4 s6 = true := by
  obtain ⟨limit4, limit6⟩ := limits
  unfold sockets.udp_calls.ends_of at ends
  split at ends
  · cases Library.ok_inj ends
  cases remote : to_.remote.address with
  | V4 r =>
    simp only [remote, noSource, everyAddress, lift, Std.bind_ok] at ends
    split at ends
    · cases Library.ok_inj ends
    rename_i nonzero
    change (if size > limit4 then _ else _) = _ at ends
    split at ends
    · cases Library.ok_inj ends
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj ends))
    exact ⟨.v4, ⟨r, rfl, nonzero⟩, rfl, checked.1 r remote⟩
  | V6 r =>
    simp only [remote, noSource, everyAddress, lift, Std.bind_ok, uncurry_apply_pair] at ends
    split at ends
    · cases Library.ok_inj ends
    rename_i nonzero
    have nonzero : core.num.U128.from_be_bytes r ≠ 0#u128 := (by simpa using nonzero : _ ∧ _).1
    change (if size > limit6 then _ else _) = _ at ends
    split at ends
    · cases Library.ok_inj ends
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj ends))
    exact ⟨.v6, ⟨r, rfl, nonzero⟩, rfl, checked.2 r remote⟩

theorem coldWildcardResolving_send_held_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (initial : history.At udp c₀ facts₀ n set)
    (table : UdpSocketTableInv udp set.udp) (tag : handle.tag ≠ 0#u64)
    (rowOf : sockets.udp.UdpSockets.row_of udp set.udp handle = ok (.Ok slot))
    (rowAt : (udpRowsOf udp).row set.udp.udp.rows slot = ok (some row))
    (everyAddress : row.address = none) (noSource : UdpNamesEvery row to_)
    (checked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Held ∧
        coldWildcardFallbackOk .v4 set.udp.udp.source4 set.udp.udp.source6 = true) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Held ∧
        coldWildcardFallbackOk .v6 set.udp.udp.source4 set.udp.udp.source6 = true))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Ok (), us')) :
    ∃ entry occ tx' es met at' waited met', ∃ pay pay' : Slice U8, occ.SentFrom slot row entry to_ data ∧
      UdpReadySendWriteback udp set.udp us' data to_ slot row entry (coldWildcardZeroAddr occ.family) .Held tx' ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx'
        (waited ++ [udpReadySendMeta row to_ entry (coldWildcardZeroAddr occ.family) .Held data at']) met' pay' ∧
      (waited.map (waitingOf pay'.val) = es.map (waitingOf pay.val)) ∧
      (∀ t ∈ history.base.tracked, t.KeptAhead (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
      (∀ t ∈ history.base.tracked, t.occ.slot = slot → t.pos < es.length) ∧
      ∀ noted : List ColdWildcardEvent, (history.next ⟨[], [], noted⟩
        (history.base.tracked ++ [⟨occ, es.length, .syncedHeld⟩]) history.base.refusal history.lookups []).At
        udp c₀ facts₀ n { set with udp := us' } := by
  -- The endpoints native code gave the push.
  obtain ⟨slot₁, row₁, entry, loc, check, input⟩ := udpReadySendInput_of_send_slice storage entriesLaw ran
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (input.rowOf.symm.trans rowOf))
  obtain rfl := Option.some.inj (Library.ok_inj (input.rowAt.symm.trans rowAt))
  obtain ⟨srcPort, dstPort, _, _⟩ := udpEndsFrom_classify input.source
  obtain ⟨family, match_, rfl, rfl, fallback⟩ := ends_of_wildcard_held
    ((udpEndsFrom_every everyAddress noSource).symm.trans input.source) everyAddress rfl checked
  obtain ⟨tx', wrote⟩ := udpSockets_send_slice_ready_writeback storage entriesLaw table tag input ran
  let occ : ColdWildcardOccurrence :=
    { slot := slot₁, family := family, srcPort := row₁.port, dstPort := to_.remote.port
      remote := to_.remote.address, hop := entry.hop_limit, df := entry.df_mode, payload := data.val
      remoteOk := match_, srcPortNz := srcPort, dstPortNz := dstPort }
  obtain ⟨es, met, pay, view⟩ := initial.send_reads storage rowAt
  obtain ⟨taken, tx₁, outRan, out⟩ := UdpLayerTop.push_joins _ _ _ _ (Lawful.of_chain storage.metas)
    (Lawful.of_chain storage.payload) view (coldWildcardZeroAddr family) to_.remote.address to_.remote.port
    (.Outbound row₁.port .Held 0#u8 entry.hop_limit entry.df_mode) data
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (outRan.symm.trans wrote.push))
  obtain ⟨at', waited, met', pay', queued⟩ := out.joined rfl
  have step := initial.wildcard_appended storage (t := ⟨occ, es.length, .syncedHeld⟩) wrote.socketCount
    ⟨wrote.udpFrame, wrote.rowCount, rowAt, wrote.rowAt, wrote.rowOther⟩ view queued.view queued.pay_len
    queued.older rfl (.inr ⟨rfl, fallback⟩) rfl
    ⟨rfl, rfl, rfl, rfl, queued.newest, by simp [occ]⟩
  exact ⟨entry, occ, tx₁, es, met, at', waited, met', pay, pay', ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, wrote, view,
    queued.view, queued.older, (step []).1, (step []).2.1, fun noted => (step noted).2.2⟩

#print axioms coldWildcardResolving_send_held_of_run

end StackGlue.Poll
