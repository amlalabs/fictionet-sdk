import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryDistinct

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Stages

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev nativeRows (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem PublicSourceScan.drop_row {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop}
    {u next : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (scan : PublicSourceScan mem n sized u next gone entries lookups drops entries' lookups')
    {d : PublicSourceDrop} (member : d ∈ drops) :
    d.slot.val < n.val ∧ ∃ sock, (nativeRows mem).row u.rows d.slot = ok (some sock) := by
  cases scan with
  | occupied => simp at member
  | nothing => simp at member
  | took first _ chosen =>
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨sock, _, _, _, _, before, _⟩ := chosen.head
    exact ⟨chosen.inside, sock, before⟩

private theorem PublicSourceScan.row_before {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop}
    {u next : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (scan : PublicSourceScan mem n sized u next gone entries lookups drops entries' lookups')
    {slot : Usize} {sock : Socket U P} (read : (nativeRows mem).row next.rows slot = ok (some sock)) :
    ∃ before, (nativeRows mem).row u.rows slot = ok (some before) := by
  cases scan with
  | occupied _ same_ | nothing _ _ _ same_ => subst same_; exact ⟨sock, read⟩
  | took first _ chosen =>
    by_cases here : slot = first.slot
    · subst slot
      obtain ⟨before, _, _, _, _, found, _⟩ := chosen.head
      exact ⟨before, found⟩
    · exact ⟨sock, (chosen.other slot here).symm.trans read⟩

private theorem PublicSourceDrain.row_before {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64}
    {u next : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops next entries' lookups')
    {slot : Usize} {sock : Socket U P} (read : (nativeRows mem).row next.rows slot = ok (some sock)) :
    ∃ before, (nativeRows mem).row u.rows slot = ok (some before) := by
  induction drain with
  | done => exact ⟨sock, read⟩
  | pull _ _ scan _ ih =>
    obtain ⟨middle, atMiddle⟩ := ih read
    exact scan.row_before atMiddle

private theorem PublicSourceDrain.drop_row {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64}
    {u next : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops next entries' lookups')
    {d : PublicSourceDrop} (member : d ∈ drops) :
    d.slot.val < n.val ∧ ∃ sock, (nativeRows mem).row u.rows d.slot = ok (some sock) := by
  induction drain with
  | done => simp at member
  | pull _ _ scan _ ih =>
    rcases List.mem_append.mp member with first | later
    · exact scan.drop_row first
    · obtain ⟨inside, middle, read⟩ := ih later
      exact ⟨inside, scan.row_before read⟩

end Stages

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Each actual chronological removal comes from a slot within the original
native table and witnesses its occupancy before the native synchronization. -/
theorem PublicSourceSynced.original_drop_row
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {d : PublicSourceDrop} (member : d ∈ pre ++ post) :
    d.slot.val < n.val ∧ ∃ sock, (udpRowsOf udp).row ss.udp.udp.rows d.slot = ok (some sock) := by
  obtain ⟨_, _, _, _, _, _, first, later, _, _, _, _, _, before, _, _, _, sized, after, rfl, _⟩ := synced.stages
  rcases List.mem_append.mp member with failed | sizing
  · exact before.drop_row failed
  · rcases List.mem_append.mp sizing with sizeFirst | sizeLater
    · obtain ⟨inside, sock, row⟩ := sized.drop_row sizeFirst
      exact ⟨inside, before.row_before (sock := sock) row⟩
    · obtain ⟨inside, sock, row⟩ := after.drop_row sizeLater
      obtain ⟨prior, rowPrior⟩ := sized.row_before (sock := sock) row
      exact ⟨inside, before.row_before (sock := prior) rowPrior⟩

/-- The same native sync and reached source state suffice to read an ordinary
removal's exact original FIFO descriptor, bytes and acceptance ordinal. -/
theorem PublicSourceSynced.ordinary_drop_on_rows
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
    (dropped : (publicSourceDropsAt (pre ++ post) slot)[k]? = some d) (ordinary : d.occ = none) :
    ∃ (sock : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8),
      slot.val < n.val ∧ (udpRowsOf udp).row ss.udp.udp.rows slot = ok (some sock) ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
      d.slot = slot ∧ d.pos = k ∧ es[k]? = some d.entry ∧
      ∃ (packet : Udp.Host.PendingSend) (id : Nat) (entry : PublicUdpOrdinalEntry),
        (pendingAtRow slot tagged)[(publicOrdinaryFrom history.entries slot 0 (es.take k)).length]? = some packet ∧
        RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val d.entry packet ∧
        ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
        ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length =
          (publicOrdinaryFrom history.entries slot 0 (es.take k)).length := by
  have memFiltered := List.mem_of_getElem? dropped
  have member : d ∈ pre ++ post := (List.mem_filter.mp memFiltered).1
  have atSlot := (synced.drop_original_position dropped).1
  obtain ⟨inside, sock, row⟩ := synced.original_drop_row member
  rw [atSlot] at inside row
  obtain ⟨es, met, pay, tx⟩ := (state.body.fifo slot sock inside row).tx
  obtain ⟨loc, rank, atNative, packet, id, entry, read, retained, fromLedger, ordinaryEntry, prior, _⟩ :=
    synced.ordinary_drop_ordinal state aligned inside row tx.view dropped ordinary
  exact ⟨sock, es, met, pay, inside, row, tx.view, loc, rank, atNative,
    packet, id, entry, read, retained, fromLedger, ordinaryEntry, prior⟩

#print axioms PublicSourceSynced.original_drop_row
#print axioms PublicSourceSynced.ordinary_drop_on_rows

end StackGlue.Poll
