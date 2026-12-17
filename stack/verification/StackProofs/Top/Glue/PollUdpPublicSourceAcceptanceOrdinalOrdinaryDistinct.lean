import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryDrop

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem ordinary_rank_lt {entries : List PublicSourceEntry} {slot : Usize}
    {es : List Meta} {start i j : Nat} (before : i < j) (inside : i < es.length)
    (ordinary : publicSourceAt entries slot (start + i) = false) :
    (publicOrdinaryFrom entries slot start (es.take i)).length <
      (publicOrdinaryFrom entries slot start (es.take j)).length := by
  induction es generalizing start i j with
  | nil => simp at inside
  | cons head tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have headOrdinary : publicSourceAt entries slot start = false := by simpa using ordinary
        change (publicOrdinaryFrom entries slot start []).length <
          (publicOrdinaryFrom entries slot start ([head] ++ tail.take j)).length
        rw [publicOrdinaryFrom_append, publicOrdinaryFrom_one, headOrdinary]
        simp [publicOrdinaryFrom]
      | succ i =>
        have prior : i < j := Nat.lt_of_succ_lt_succ before
        have present : i < tail.length := Nat.lt_of_succ_lt_succ inside
        have own : publicSourceAt entries slot ((start + 1) + i) = false := by
          rwa [show (start + 1) + i = start + (i + 1) by omega]
        have below := ih prior present own
        change (publicOrdinaryFrom entries slot start ([head] ++ tail.take i)).length <
          (publicOrdinaryFrom entries slot start ([head] ++ tail.take j)).length
        rw [publicOrdinaryFrom_append, publicOrdinaryFrom_append]
        simpa only [List.length_append, List.length_cons, List.length_nil] using
          Nat.add_lt_add_left below (publicOrdinaryFrom entries slot start [head]).length

private theorem ordinary_row_unique {entry : PublicUdpOrdinalEntry} {i j : Usize} {a b : Udp.Host.PendingSend}
    (left : entry.ordinaryAt i = some a) (right : entry.ordinaryAt j = some b) : i = j := by
  cases read : entry.ordinaryEntry with
  | none => simp [PublicUdpOrdinalEntry.ordinaryAt, read] at left
  | some row =>
    have iRow : row.1 = i := by
      by_contra mismatch
      simp [PublicUdpOrdinalEntry.ordinaryAt, read, mismatch] at left
    have jRow : row.1 = j := by
      by_contra mismatch
      simp [PublicUdpOrdinalEntry.ordinaryAt, read, mismatch] at right
    exact iRow.symm.trans jRow

variable {UM U P Rows Addr : Type}

/-- The original ledger cannot assign its one ordinary acceptance to two
distinct positions of the actual pre-sync row table. -/
theorem publicOrdinary_native_rank_unique {mem : memory.Memory UM U P Rows Addr} {rows : Rows}
    {entries : List PublicSourceEntry} {ledger : List PublicUdpOrdinalEntry}
    {a b : Usize} {asock bsock : Socket U P} {aes bes : List Meta}
    {amet bmet : Slice Meta} {apay bpay : Slice U8} {i j id : Nat} {ma mb : Meta}
    {ea eb : PublicUdpOrdinalEntry} {pa pb : Udp.Host.PendingSend}
    (arow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows a = ok (some asock))
    (brow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows b = ok (some bsock))
    (aview : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      asock.tx aes amet apay)
    (bview : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      bsock.tx bes bmet bpay)
    (atA : aes[i]? = some ma) (atB : bes[j]? = some mb)
    (ordinaryA : publicSourceAt entries a i = false) (ordinaryB : publicSourceAt entries b j = false)
    (idA : ledger[id]? = some ea) (idB : ledger[id]? = some eb)
    (packetA : ea.ordinaryAt a = some pa) (packetB : eb.ordinaryAt b = some pb)
    (countA : ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt a)).length =
      (publicOrdinaryFrom entries a 0 (aes.take i)).length)
    (countB : ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt b)).length =
      (publicOrdinaryFrom entries b 0 (bes.take j)).length) :
    a = b ∧ i = j := by
  obtain rfl := Option.some.inj (idA.symm.trans idB)
  obtain rfl := ordinary_row_unique packetA packetB
  obtain rfl := Option.some.inj (Library.ok_inj (arow.symm.trans brow))
  obtain ⟨rfl, rfl, rfl⟩ := view_det aview bview
  have equalCount := countA.symm.trans countB
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy i j with before | sameRank | after
  · have less := ordinary_rank_lt (start := 0) before (List.getElem?_eq_some_iff.mp atA).1
      (by simpa using ordinaryA)
    exact (Nat.ne_of_lt less equalCount).elim
  · exact sameRank
  · have less := ordinary_rank_lt (start := 0) after (List.getElem?_eq_some_iff.mp atB).1
      (by simpa using ordinaryB)
    exact (Nat.ne_of_lt less equalCount.symm).elim

variable {R MB : Usize} {TM TE UE B G C O : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Two chronological ordinary removals in this exact native sync cannot
use the same acceptance ordinal at distinct native FIFO positions. -/
theorem PublicSourceSynced.ordinary_drop_ordinal_unique
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry}
    {a b : Usize} {asock bsock : Socket U P} {aes bes : List Meta}
    {amet bmet : Slice Meta} {apay bpay : Slice U8} {i j id : Nat} {da db : PublicSourceDrop}
    {ea eb : PublicUdpOrdinalEntry} {pa pb : Udp.Host.PendingSend}
    (arow : (udpRowsOf udp).row ss.udp.udp.rows a = ok (some asock))
    (brow : (udpRowsOf udp).row ss.udp.udp.rows b = ok (some bsock))
    (aview : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst asock.tx aes amet apay)
    (bview : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst bsock.tx bes bmet bpay)
    (dropA : (publicSourceDropsAt (pre ++ post) a)[i]? = some da)
    (dropB : (publicSourceDropsAt (pre ++ post) b)[j]? = some db)
    (plainA : da.occ = none) (plainB : db.occ = none)
    (atA : aes[i]? = some da.entry) (atB : bes[j]? = some db.entry)
    (idA : ledger[id]? = some ea) (idB : ledger[id]? = some eb)
    (packetA : ea.ordinaryAt a = some pa) (packetB : eb.ordinaryAt b = some pb)
    (countA : ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt a)).length =
      (publicOrdinaryFrom history.entries a 0 (aes.take i)).length)
    (countB : ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt b)).length =
      (publicOrdinaryFrom history.entries b 0 (bes.take j)).length) :
    a = b ∧ i = j ∧ da = db := by
  obtain ⟨_, _, sourceA⟩ := synced.drop_original_position dropA
  obtain ⟨_, _, sourceB⟩ := synced.drop_original_position dropB
  have ordinaryA : publicSourceAt history.entries a i = false := by
    rw [← publicSourceOccAt_isSome, ← sourceA, plainA]
    rfl
  have ordinaryB : publicSourceAt history.entries b j = false := by
    rw [← publicSourceOccAt_isSome, ← sourceB, plainB]
    rfl
  obtain ⟨rfl, rfl⟩ := publicOrdinary_native_rank_unique (mem := udpMemOf udp)
    arow brow aview bview atA atB ordinaryA ordinaryB idA idB packetA packetB countA countB
  exact ⟨rfl, rfl, Option.some.inj (dropA.symm.trans dropB)⟩

#print axioms publicOrdinary_native_rank_unique
#print axioms PublicSourceSynced.ordinary_drop_ordinal_unique

end StackGlue.Poll
