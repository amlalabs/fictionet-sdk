import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.FindFor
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

/-- Applying the same host advice update preserves row equivalence. -/
theorem adviseHost_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} (row : conn.Conn Bf Rn)
    (h : TcpRowsEquiv mem a b) : TcpRowsEquiv mem (adviseHost row a) (adviseHost row b) := by
  rcases h with ⟨owed, start, len, key, turn, prepared, built, reports, advice, mask,
    deferred, clock, count, rows, generation⟩
  exact ⟨owed, start, len, key, turn, prepared, built, reports,
    congrArg (fun b => row.incarnation.retrans.negative_advice_owed || b) advice,
    mask, deferred, clock, count, rows, generation⟩

/-- The listener lookup depends on the row observations, not the storage representation. -/
theorem listener_lookup_equiv {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {a b : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for_with true mem a net sp dp = Tcp.find_for_with true mem b net sp dp := by
  cases counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count b.rows with
  | ret count =>
    obtain ⟨out, found⟩ := TcpLayerFindFor.find_for_listener_ok laws.rows b net sp dp counted
    rw [found]
    obtain ⟨n, hn, scan⟩ := (TcpLayerFindFor.find_for_listener_effect (mem := mem) b net sp dp out).mp found
    have same : ∀ i k, TcpLayerFindFor.Answers mem a.rows net sp dp i k =
        TcpLayerFindFor.Answers mem b.rows net sp dp i k := by
      intro i k
      unfold TcpLayerFindFor.Answers
      rw [hobs.row i]
    exact (TcpLayerFindFor.find_for_listener_effect (mem := mem) a net sp dp out).mpr
      ⟨n, hobs.count.trans hn, by simpa only [same] using scan⟩
  | vis e k =>
    simp only [Tcp.find_for_with, hobs.count, counted, bind_vis]
    cases e
    congr 1
    funext x
    cases x
  | div => simp [Tcp.find_for_with, hobs.count, counted]

theorem time_wait_handoff_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {a b : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    (i : Usize) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (sg : arrive.Seg) (mss : Option U16) :
    Tcp.time_wait_handoff mem a i net sp dp sg mss 0#u32 =
      Tcp.time_wait_handoff mem b i net sp dp sg mss 0#u32 := by
  simp only [TcpEffect.time_wait_handoff_eq, hobs.row, listener_lookup_equiv laws hobs]
  split
  · apply congrArg (fun next => Std.bind _ next)
    funext previous
    cases previous with
    | none => rfl
    | some row =>
      cases state : row.incarnation.state <;> simp only [state]
      apply congrArg (fun next => Std.bind _ next)
      funext selected
      cases selected with
      | none => rfl
      | some j =>
        apply congrArg (fun next => Std.bind _ next)
        funext listener
        cases listener with
        | none => rfl
        | some candidate =>
          apply congrArg (fun next => Std.bind _ next)
          funext fresh
          cases fresh <;> try rfl
          simp [Tcp.listen_syn_would_owe_reset_with_mtu,
            listen_syn_would_owe_reset_equiv hobs]
  · rfl

private theorem row_mut_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {a b : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    {at_ : Usize} {o : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut b.rows at_ = ok (o, back)) :
    ∃ backA, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut a.rows at_ = ok (o, backA) := by
  obtain ⟨oA, backA, readA, slotA⟩ := laws.read_row_mut a.rows at_
  obtain ⟨oB, _, readB, slotB⟩ := laws.read_row_mut b.rows at_
  rw [slot] at slotB
  have same := hobs.row at_
  rw [readA, readB, ← (Prod.mk.inj (Result.ok_injective slotB)).1] at same
  rw [Result.ok_injective same] at slotA
  exact ⟨backA, slotA⟩

/-- An `Arrive` run on `b` is one on `a` when the two have the same rows. -/
theorem arrive_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b) {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {twOffers : Bool} {prevMax : Option U64}
    (run : Arrive mem b at_ network bytes decoded sg ce eff twOffers prevMax b') :
    ∃ a', Arrive mem a at_ network bytes decoded sg ce eff twOffers prevMax a' ∧ TcpRowsEquiv mem a' b' := by
  cases run with
  | vacant slot =>
    obtain ⟨backA, slotA⟩ := row_mut_of_rowsEquiv laws hobs slot
    refine ⟨_, .vacant slotA, ?_⟩
    rw [laws.keep_vacant_row a.rows at_ backA slotA, laws.keep_vacant_row b.rows at_ _ slot]
    exact hobs
  | @live row row1 row' back reply tos hop tsVal owed slot arrived finish fields owe =>
    obtain ⟨backA, slotA⟩ := row_mut_of_rowsEquiv laws hobs slot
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
        Owe mem (adviseHost row' (if row'.reports.pending then
            { a with rows := backA (some row'), reports_owed := true }
          else { a with rows := backA (some row') }))
          network decoded sg reply tos hop tsVal owedA ∧ TcpRowsEquiv mem owedA b' := by
      have advised := adviseHost_rowsEquiv row' reported
      cases owe with
      | none noReply => exact ⟨_, .none noReply, advised⟩
      | reset replied readEnds owe =>
        obtain ⟨owedA, oweA, equiv⟩ := owe_with_ts_equiv advised _ _ _ _ _ _ _ owe
        exact ⟨owedA, .reset replied readEnds oweA, equiv⟩
    have sameKey : a.key = b.key := hobs.key
    exact ⟨owedA, .live slotA (by rw [sameKey]; exact arrived) finish fields oweA, owedEquiv⟩

/-- Updating the same observed donor row preserves row equivalence. -/
theorem handoff_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    {at_ : Usize} {handed : Option Usize} {prevMax : Option U64}
    (run : HandOff mem b at_ handed b' prevMax) :
    ∃ a', HandOff mem a at_ handed a' prevMax ∧ TcpRowsEquiv mem a' b' := by
  cases run with
  | none same => exact ⟨a, .none same, hobs⟩
  | vacant hand slot =>
    obtain ⟨backA, slotA⟩ := row_mut_of_rowsEquiv laws hobs slot
    refine ⟨_, .vacant hand slotA, ?_⟩
    rw [laws.keep_vacant_row a.rows at_ backA slotA, laws.keep_vacant_row b.rows at_ _ slot]
    exact hobs
  | @live listener row row' back hand slot ended =>
    obtain ⟨backA, slotA⟩ := row_mut_of_rowsEquiv laws hobs slot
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
    exact ⟨_, .live hand slotA ended, written.with_reports true⟩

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
  have handoffEq := time_wait_handoff_of_rowsEquiv laws hobs at_ network
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss
  cases run with
  | @refused offers handed owed handoff view full wouldReset =>
    have rowReset := row_would_owe_reset_equiv hobs (handoffSlot handed at_) sg
    exact ⟨a, .refused (handoffEq.trans handoff) (by rw [sameOwed]; exact view)
      (by rw [sameLen]; exact full) (rowReset.trans wouldReset), hobs⟩
  | @refusedSyn offers handed owed handoff view full noRowReset wouldReset =>
    have rowReset := row_would_owe_reset_equiv hobs (handoffSlot handed at_) sg
    have synReset := listen_syn_would_owe_reset_equiv hobs (handoffSlot handed at_) sg decoded.options.mss
    exact ⟨a, .refusedSyn (handoffEq.trans handoff) (by rw [sameOwed]; exact view)
      (by rw [sameLen]; exact full) (rowReset.trans noRowReset) (synReset.trans wouldReset), hobs⟩
  | @taken offers handed owed h1 h' prevMax handoff view room hand arrive =>
    have rowReset := row_would_owe_reset_equiv hobs (handoffSlot handed at_) sg
    have synReset := listen_syn_would_owe_reset_equiv hobs (handoffSlot handed at_) sg decoded.options.mss
    obtain ⟨a1, handA, same⟩ := handoff_of_rowsEquiv laws hobs hand
    obtain ⟨a', arriveA, equiv⟩ := arrive_of_rowsEquiv laws same arrive
    refine ⟨a', .taken (handoffEq.trans handoff) (by rw [sameOwed]; exact view)
      (fun full => ?_) handA arriveA, equiv⟩
    obtain ⟨noRow, noSyn⟩ := room (by rw [← sameLen]; exact full)
    exact ⟨rowReset.trans noRow, synReset.trans noSyn⟩

end TcpLayerTakeGeneral
