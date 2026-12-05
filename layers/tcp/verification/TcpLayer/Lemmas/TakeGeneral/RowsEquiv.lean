import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SettleListenEquiv

/-! # A row's arrival in `take_general` on hosts with the same rows

`TcpRowsEquiv mem a b` says the hosts `a` and `b` agree on everything
`take_general` reads past its clock step. A segment's `AtRow` run on `b` is
then one on `a`, and the hosts the two runs end on are again `TcpRowsEquiv`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv)
open TcpLayerTopHandshakeSynRecvDue (tcpRowsEquiv_with_rows row_would_owe_reset_equiv
  listen_syn_would_owe_reset_equiv settle_listen_equiv owe_with_ts_equiv)

set_option autoImplicit false

namespace TcpLayerTakeGeneral

variable {M Bf Rn Rw Ow : Type}

/-- The parts of `TcpRowsEquiv` this file reads, named once: its conjuncts by
position live here only. -/
private theorem sameKey' {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem a b) : a.key = b.key := h.2.2.2.1

private theorem sameCount {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem a b) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count b.rows :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem sameRows {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem a b) (j : Usize) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

/-- An `Arrive` run on `b` is one on `a` when the two have the same rows. -/
theorem arrive_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b) {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    (run : Arrive mem b at_ network bytes decoded sg ce eff b') :
    ∃ a', Arrive mem a at_ network bytes decoded sg ce eff a' ∧ TcpRowsEquiv mem a' b' := by
  have sameSlot : ∀ {o : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut b.rows at_ = ok (o, back) →
      ∃ backA, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut a.rows at_ = ok (o, backA) := by
    intro o back slot
    obtain ⟨oA, backA, readA, slotA⟩ := laws.rows.1 a.rows at_
    obtain ⟨oB, _, readB, slotB⟩ := laws.rows.1 b.rows at_
    rw [slot] at slotB
    have same := sameRows hobs at_
    rw [readA, readB, ← (Prod.mk.inj (Result.ok_injective slotB)).1] at same
    rw [Result.ok_injective same] at slotA
    exact ⟨backA, slotA⟩
  cases run with
  | vacant slot =>
    obtain ⟨backA, slotA⟩ := sameSlot slot
    refine ⟨_, .vacant slotA, ?_⟩
    rw [laws.rows.2.2.2 a.rows at_ backA slotA, laws.rows.2.2.2 b.rows at_ _ slot]
    exact hobs
  | @live row row' back reply tos hop tsVal settled owed slot arrived fields settle owe =>
    obtain ⟨backA, slotA⟩ := sameSlot slot
    obtain ⟨countA, rowsA⟩ := laws.rows.2.1 a.rows at_ row backA slotA row'
    obtain ⟨countB, rowsB⟩ := laws.rows.2.1 b.rows at_ row back slot row'
    have written : TcpRowsEquiv mem { a with rows := backA (some row') }
        { b with rows := back (some row') } :=
      tcpRowsEquiv_with_rows hobs (countA.trans ((sameCount hobs).trans countB.symm))
        fun j => by
          rw [rowsA j, rowsB j]
          split
          · rfl
          · exact sameRows hobs j
    obtain ⟨settledA, settleA, settledEquiv⟩ : ∃ settledA,
        Settle mem { a with rows := backA (some row') } at_ row row' settledA ∧
          TcpRowsEquiv mem settledA settled := by
      cases settle with
      | stay notRelisten => exact ⟨_, .stay notRelisten, written⟩
      | relisten synReceived listen settle =>
        obtain ⟨settledA, settleA, equiv⟩ := settle_listen_equiv laws written settle
        exact ⟨settledA, .relisten synReceived listen settleA, equiv⟩
    have reported : TcpRowsEquiv mem
        (if row'.reports.pending then { settledA with reports_owed := true } else settledA)
        (if row'.reports.pending then { settled with reports_owed := true } else settled) := by
      cases row'.reports.pending
      · exact settledEquiv
      · obtain ⟨ho, hos, hol, hk, ht, hp, hb, _, hae, hdm, hda, hclk, hcnt, hrow⟩ := settledEquiv
        exact ⟨ho, hos, hol, hk, ht, hp, hb, rfl, hae, hdm, hda, hclk, hcnt, hrow⟩
    obtain ⟨owedA, oweA, owedEquiv⟩ : ∃ owedA,
        Owe mem (if row'.reports.pending then { settledA with reports_owed := true } else settledA)
          network decoded sg reply tos hop tsVal owedA ∧ TcpRowsEquiv mem owedA b' := by
      cases owe with
      | none noReply => exact ⟨_, .none noReply, reported⟩
      | reset replied readEnds owe =>
        obtain ⟨owedA, oweA, equiv⟩ := owe_with_ts_equiv reported _ _ _ _ _ _ _ owe
        exact ⟨owedA, .reset replied readEnds oweA, equiv⟩
    have sameKey : a.key = b.key := sameKey' hobs
    exact ⟨owedA, .live slotA (by rw [sameKey]; exact arrived) fields settleA oweA, owedEquiv⟩

/-- An `AtRow` run on `b` is one on `a` when the two have the same rows and
reset ring. -/
theorem atRow_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b) {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {r : Arrived} (run : AtRow mem b at_ network bytes decoded sg ce eff r b') :
    ∃ a', AtRow mem a at_ network bytes decoded sg ce eff r a' ∧ TcpRowsEquiv mem a' b' := by
  have sameOwed : a.owed = b.owed := hobs.1
  have sameLen : a.owed_len = b.owed_len := hobs.2.2.1
  have rowReset := row_would_owe_reset_equiv hobs at_ sg
  have synReset := listen_syn_would_owe_reset_equiv hobs at_ sg decoded.options.mss
  cases run with
  | refused view full wouldReset =>
    exact ⟨a, .refused (by rw [sameOwed]; exact view) (by rw [sameLen]; exact full)
      (rowReset.trans wouldReset), hobs⟩
  | refusedSyn view full noRowReset wouldReset =>
    exact ⟨a, .refusedSyn (by rw [sameOwed]; exact view) (by rw [sameLen]; exact full)
      (rowReset.trans noRowReset) (synReset.trans wouldReset), hobs⟩
  | taken view room arrive =>
    obtain ⟨a', arriveA, equiv⟩ := arrive_of_rowsEquiv laws hobs arrive
    refine ⟨a', .taken (by rw [sameOwed]; exact view) (fun full => ?_) arriveA, equiv⟩
    obtain ⟨noRow, noSyn⟩ := room (by rw [← sameLen]; exact full)
    exact ⟨rowReset.trans noRow, synReset.trans noSyn⟩

end TcpLayerTakeGeneral
