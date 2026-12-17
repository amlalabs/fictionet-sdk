import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalSyncRow

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The original acceptance of a real chronological queue removal. The stable
ordinal comes from the original reached ledger; the two cases use the separate
source projection and ordinary FIFO projection of that ledger. -/
structure PublicUdpSyncDropOrdinal
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Sockets) (c₀ : Cfg) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (history : PublicSourceHistory)
    (ledger : List PublicUdpOrdinalEntry) (slot : Usize) (k : Nat) (d : PublicSourceDrop) (id : Nat) : Prop where
  location : d.slot = slot ∧ d.pos = k
  accepted : ∃ (entry : PublicUdpOrdinalEntry) (sock : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8),
    ledger[id]? = some entry ∧ (udpRowsOf udp).row ss.udp.udp.rows slot = ok (some sock) ∧
    View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
    es[k]? = some d.entry ∧
    ((∃ (src : PublicSourceEntry), entry.sourceEntry = some src ∧ d.occ = some src.occ ∧
      src.slot = slot ∧ src.pos = k ∧ src.Match pay.val d.entry) ∨
    (∃ (packet : Udp.Host.PendingSend), d.occ = none ∧ entry.ordinaryAt slot = some packet ∧
      (pendingAtRow slot tagged)[(publicOrdinaryFrom history.entries slot 0 (es.take k)).length]? = some packet ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val d.entry packet ∧
      ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length =
        (publicOrdinaryFrom history.entries slot 0 (es.take k)).length))

/-- Every actual sync removal has an original accepted UDP ordinal and
matches its original descriptor, queue bytes, and exact slot and FIFO rank. -/
theorem PublicSourceSynced.drop_ordinal
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {k : Nat} {d : PublicSourceDrop}
    (dropped : (publicSourceDropsAt (pre ++ post) slot)[k]? = some d) :
    ∃ id, PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger slot k d id := by
  cases occ : d.occ with
  | none =>
    obtain ⟨sock, es, met, pay, _, row, view, rowEq, rankEq, atNative, packet, id, entry, read, bytes, accepted,
      plain, prefixCount⟩ := synced.ordinary_drop_on_rows state aligned dropped occ
    exact ⟨id, ⟨rowEq, rankEq⟩, entry, sock, es, met, pay, accepted, row, view, atNative,
      .inr ⟨packet, occ, plain, read, bytes, prefixCount⟩⟩
  | some source =>
    obtain ⟨rowEq, rankEq, fromHistory⟩ := synced.drop_original_position dropped
    obtain ⟨src, member, srcSlot, srcRank, srcOcc⟩ := publicSourceOccAt_some (fromHistory.symm.trans occ)
    obtain ⟨id, entry, before, tracked, _⟩ := aligned.queued_source_id state.body.ordered member
    obtain ⟨inside, sock, row⟩ := state.body.present src member
    obtain ⟨es, met, pay, tx⟩ := (state.body.fifo src.slot sock inside row).tx
    obtain ⟨m, atSource, bytes⟩ := tx.tracked src member rfl
    rw [srcSlot] at row
    rw [srcRank] at atSource
    obtain ⟨_, _, _, _, _, nativeSplit, _⟩ := synced.table.row slot sock es met pay row tx.view
    have metaList :
        (coldWildcardDropsAt ((pre ++ post).map fun d' => ⟨d'.slot, d'.entry, none, d'.report⟩) slot).map
          (·.entry) = (publicSourceDropsAt (pre ++ post) slot).map (·.entry) := by
      simp only [coldWildcardDropsAt, publicSourceDropsAt, List.filter_map, List.map_map, Function.comp_def]
    have atNative : es[k]? = some d.entry := by
      have within : k < ((publicSourceDropsAt (pre ++ post) slot).map (·.entry)).length := by
        simpa using (List.getElem?_eq_some_iff.mp dropped).1
      rw [nativeSplit, metaList, List.getElem?_append_left within, List.getElem?_map, dropped]
      rfl
    obtain rfl := Option.some.inj (atSource.symm.trans atNative)
    exact ⟨id, ⟨rowEq, rankEq⟩, entry, sock, es, met, pay, before, row, tx.view, atSource,
      .inl ⟨src, tracked, occ.trans (congrArg some srcOcc.symm), srcSlot, srcRank, bytes⟩⟩

private theorem acceptance_not_source_and_ordinary {entry : PublicUdpOrdinalEntry}
    {src : PublicSourceEntry} {slot : Usize} {pkt : Udp.Host.PendingSend}
    (source : entry.sourceEntry = some src) (ordinary : entry.ordinaryAt slot = some pkt) : False := by
  cases h : entry.queued with
  | none => simp [PublicUdpOrdinalEntry.sourceEntry, h] at source
  | some position =>
    cases position with
    | source =>
      simp [PublicUdpOrdinalEntry.ordinaryAt, PublicUdpOrdinalEntry.ordinaryEntry,
        PublicUdpOrdinalPosition.ordinaryEntry, h] at ordinary
    | ordinary | bootstrap =>
      simp [PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalPosition.sourceEntry, h] at source

/-- Sharing an original ordinal forces sharing the precise original native
slot and rank, including across the source/ordinary classification boundary. -/
theorem PublicSourceSynced.drop_ordinal_injective
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {a b : Usize} {i j id : Nat} {da db : PublicSourceDrop}
    (dropA : (publicSourceDropsAt (pre ++ post) a)[i]? = some da)
    (dropB : (publicSourceDropsAt (pre ++ post) b)[j]? = some db)
    (left : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger a i da id)
    (right : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger b j db id) :
    a = b ∧ i = j ∧ da = db := by
  obtain ⟨ea, _, _, _, _, idA, arow, aview, atA, leftClass⟩ := left.accepted
  obtain ⟨eb, _, _, _, _, idB, brow, bview, atB, rightClass⟩ := right.accepted
  obtain rfl := Option.some.inj (idA.symm.trans idB)
  rcases leftClass with ⟨srcA, srcReadA, _, slotA, posA, _⟩ | ⟨_, daPlain, packetA, _, _, countA⟩
  · rcases rightClass with ⟨srcB, srcReadB, _, slotB, posB, _⟩ | ⟨_, _, packetB, _, _, _⟩
    · obtain rfl := Option.some.inj (srcReadA.symm.trans srcReadB)
      obtain rfl := slotA.symm.trans slotB
      obtain rfl := posA.symm.trans posB
      exact ⟨rfl, rfl, Option.some.inj (dropA.symm.trans dropB)⟩
    · exact (acceptance_not_source_and_ordinary srcReadA packetB).elim
  · rcases rightClass with ⟨_, srcReadB, _⟩ | ⟨_, dbPlain, packetB, _, _, countB⟩
    · exact (acceptance_not_source_and_ordinary srcReadB packetA).elim
    · exact synced.ordinary_drop_ordinal_unique arow brow aview bview dropA dropB daPlain dbPlain
        atA atB idA idB packetA packetB countA countB

#print axioms PublicSourceSynced.drop_ordinal
#print axioms PublicSourceSynced.drop_ordinal_injective

end StackGlue.Poll
