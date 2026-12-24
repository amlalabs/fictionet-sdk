import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryRank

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
distinct positions of the row table. -/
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

#print axioms publicOrdinary_native_rank_unique

end StackGlue.Poll
