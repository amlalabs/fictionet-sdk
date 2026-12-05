import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps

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
  listen_syn_would_owe_reset_equiv owe_with_ts_equiv)

set_option autoImplicit false

namespace TcpLayerTakeGeneral

variable {M Bf Rn Rw Ow : Type}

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
    obtain ⟨oA, backA, readA, slotA⟩ := laws.read_row_mut a.rows at_
    obtain ⟨oB, _, readB, slotB⟩ := laws.read_row_mut b.rows at_
    rw [slot] at slotB
    have same := hobs.row at_
    rw [readA, readB, ← (Prod.mk.inj (Result.ok_injective slotB)).1] at same
    rw [Result.ok_injective same] at slotA
    exact ⟨backA, slotA⟩
  cases run with
  | vacant slot =>
    obtain ⟨backA, slotA⟩ := sameSlot slot
    refine ⟨_, .vacant slotA, ?_⟩
    rw [laws.keep_vacant_row a.rows at_ backA slotA, laws.keep_vacant_row b.rows at_ _ slot]
    exact hobs
  | @live row row' back reply tos hop tsVal owed slot arrived fields owe =>
    obtain ⟨backA, slotA⟩ := sameSlot slot
    obtain ⟨countA, rowsA⟩ := laws.write_row_mut a.rows at_ row backA slotA row'
    obtain ⟨countB, rowsB⟩ := laws.write_row_mut b.rows at_ row back slot row'
    have written : TcpRowsEquiv mem { a with rows := backA (some row') }
        { b with rows := back (some row') } :=
      tcpRowsEquiv_with_rows hobs (countA.trans (hobs.count.trans countB.symm))
        fun j => by
          rw [rowsA j, rowsB j]
          split
          · rfl
          · exact hobs.row j
    have reported : TcpRowsEquiv mem
        (if row'.reports.pending then { a with rows := backA (some row'), reports_owed := true }
          else { a with rows := backA (some row') })
        (if row'.reports.pending then { b with rows := back (some row'), reports_owed := true }
          else { b with rows := back (some row') }) := by
      cases row'.reports.pending
      · exact written
      · exact written.with_reports true
    obtain ⟨owedA, oweA, owedEquiv⟩ : ∃ owedA,
        Owe mem (if row'.reports.pending then { a with rows := backA (some row'), reports_owed := true }
          else { a with rows := backA (some row') })
          network decoded sg reply tos hop tsVal owedA ∧ TcpRowsEquiv mem owedA b' := by
      cases owe with
      | none noReply => exact ⟨_, .none noReply, reported⟩
      | reset replied readEnds owe =>
        obtain ⟨owedA, oweA, equiv⟩ := owe_with_ts_equiv reported _ _ _ _ _ _ _ owe
        exact ⟨owedA, .reset replied readEnds oweA, equiv⟩
    have sameKey : a.key = b.key := hobs.key
    exact ⟨owedA, .live slotA (by rw [sameKey]; exact arrived) fields oweA, owedEquiv⟩

/-- An `AtRow` run on `b` is one on `a` when the two have the same rows and
reset ring. -/
theorem atRow_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b) {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {r : Arrived} (run : AtRow mem b at_ network bytes decoded sg ce eff r b') :
    ∃ a', AtRow mem a at_ network bytes decoded sg ce eff r a' ∧ TcpRowsEquiv mem a' b' := by
  have sameOwed : a.owed = b.owed := hobs.owed
  have sameLen : a.owed_len = b.owed_len := hobs.owed_len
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
