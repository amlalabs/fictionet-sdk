import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.KeptTailWhole
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.OffNext.ReceiveOffNextKeptFin
import TcpLayer.Lemmas.Data.General.Go.Text.OffNext.ReceiveOffNextKeptFinFin
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

section Slice
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # TcpLayerTopDataGeneralGo: the receive tail of the slice (open and zero window) -/

/-- **The receive side after a FIN with no text at RCV.NXT on a kept row** (`KeptFin`): the FIN-free
run's row `c0` (`ArriveTextOpenPost`, `KeptOffNextPost`), then `hold_fin` at the FIN's place with the
ACK bit set to `ao` (`TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off`): the row
keeps the old FIN, none, or the segment's FIN below the old one with every held position below it
(RFC 9293 section 3.10.7.4); the receive-side clauses follow from
`TcpLayerTopDataGeneralGoTextOffNext.receive_off_next_kept_fin_fin`. -/
theorem receive_kept_fin_hold (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false) (withFin : x.seg.header.flags.fin = true)
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (oldFin : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (liftable : 4294967296 ≤ c.recv.next.val)
    (span : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (edgeBound : c.recv.edge.val < seq.LIMIT.val)
    (queueHistory : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (sync : RcvSyncAt lwE c a p) (buffer : RecvBufAt lwB c a p dl) (early : RecvEarlyAt lwB lwE c a p)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (notAtNext : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (backing : ∃ run ∈ boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val)
    (offNext : c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)
    (finNotNext : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c.recv.next.val)
    (outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      (keptPeerFin final).toList)
    (post0 : ArriveTextOpenPost lwB lwE c c0 (TcpLayerTopCloseArriveFinTake.finFree sg) bytes)
    (koff0 : KeptOffNextPost lwE c c0 (TcpLayerTopCloseArriveFinTake.finFree sg))
    (ao : Bool) (finU : U64) (hfinv : finU.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hhold : arrive.Conn.hold_fin iR iM eR eM { c0 with incarnation.ack_owed := ao } finU = ok final)
    (urgent : final.recv_cold.urgent_signaled = true →
      final.recv_cold.consumed.val = final.recv.irs.val + 1 + dl) :
    RcvSyncAt lwE final a (p ++ [.received x]) ∧
    RecvBufAt lwB final a (p ++ [.received x]) dl ∧ RecvEarlyAt lwB lwE final a (p ++ [.received x]) := by
  obtain ⟨n0, -, -, marker0, newBelow0, -⟩ := koff0 kept
  have hpost := post0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TcpLayerTopCloseArriveFinTake.finFree] at htake
  have hlen' := htake.length
  have hruns' := htake.runs
  have hb1sub := htake.retained
  have hold := htake.old_bytes
  have hb1bytes := htake.queued_bytes
  dsimp only at hlen' hruns' hb1sub hold hb1bytes
  have edge0 : c0.recv.edge = c.recv.edge := by rw [heq]
  have fin0 : c0.recv.fin = c.recv.fin := by rw [heq]
  have irs0 : c0.recv.irs = c.recv.irs := by rw [heq]
  have len0 : c0.recv_buffer.len = c.recv_buffer.len := by
    apply UScalar.eq_of_val_eq
    rw [hlen', n0]
    simp
  have runs0 : RunsInv lwE c0.early c.recv.next.val c.recv.edge.val := by rw [← n0]; exact hruns'
  have oldCap := TcpLayerTopDataGeneralGoTextOffNext.kept_board_below lwB lwE oldFin kept span
    queueHistory sync early runs backing
  have heldCap : ∀ q, inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q →
      q < c.recv_cold.early_fin.val := by
    intro q h
    by_cases old : inBoard (boardOf (lwE.view c.early.rows) c.early.len) q
    · exact oldCap q old
    · exact newBelow0 q h old
  have hlenY : c0.early.len.val ≤ (lwE.view c0.early.rows).length := runs0.len_le
  obtain ⟨final', hhold', hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE
    { c0 with incarnation.ack_owed := ao } finU hlenY
  rw [hhold] at hhold'
  obtain rfl := TcpLayerArrive.ok_inj hhold'
  have hfar : seq.LIMIT.val ≤ seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
  have kf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have kf2 : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have n0v : c0.recv.next.val = c.recv.next.val := by rw [n0]
  have e0v : c0.recv.edge.val = c.recv.edge.val := by rw [edge0]
  -- What every case shares: the receive variables, the ring and the board's origin.
  have common : ∀ (rows : E) (len : Usize),
      (∀ q, inBoard (boardOf (lwE.view rows) len) q →
        inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q) →
      final.recv_buffer = c0.recv_buffer → final.recv = c0.recv → final.early.rows = rows →
      final.early.len = len →
      (∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
        inBoard (boardOf (lwE.view c.early.rows) c.early.len) q ∨
          (max (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧ q < min (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val)) ∧
      (∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
        ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) q → q < c.recv_cold.early_fin.val) ∧
      (∀ k, k < c.recv_buffer.len.val →
        ringByteAt lwB final.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
      (∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
        ringByteAt lwB final.recv_buffer (final.recv_buffer.len.val + (q - final.recv.next.val)) =
          if inBoard (boardOf (lwE.view c.early.rows) c.early.len) q then
            ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val))
          else UInt8.ofNat (bytes.val.getD (sg.at.val + (q - TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val)) 0#u8).val) := by
    intro rows len sub hb hr hrows hlen
    rw [hrows, hlen]
    refine ⟨fun q h => hb1sub q (sub q h), fun q h hn => newBelow0 q (sub q h) hn, ?_, ?_⟩
    · intro k hk; rw [hb]; exact hold k hk
    · intro q h
      rw [hb, hr]
      exact hb1bytes q (sub q h)
  have call := fun (h1 : final.recv.next = c.recv.next) (h2 : final.recv.edge = c.recv.edge)
      (h3 : final.recv.irs = c.recv.irs) (h4 : final.recv.fin = c.recv.fin)
      (h5 : final.recv_buffer.len = c.recv_buffer.len)
      (h6 : RunsInv lwE final.early c.recv.next.val c.recv.edge.val) =>
    TcpLayerTopDataGeneralGoTextOffNext.receive_off_next_kept_fin_fin lwB lwE hseg hdata
      noSyn withFin verdict action rxNext receiveWindow peer establishedAfter oldFin kept liftable
      span edgeBound queueHistory sync buffer early runs notAtNext backing offNext outputQueue
      h1 h2 h3 h4 h5 h6 finNotNext
  rcases hcases with ⟨hY, reason⟩ |
    ⟨hlo, hhi, hnk, index, run, hidx, hget, hend, hbefore,
      ⟨hstart, tbl, n, hn, hview, hc3⟩ | ⟨hstart, mask, -, hc3⟩⟩
  · -- the FIN ignored: the FIN-free row up to its ACK bit
    subst hY
    obtain ⟨hf1, hf2, hf3, hf4⟩ := common c0.early.rows c0.early.len (fun _ h => h) rfl rfl rfl rfl
    refine call n0 edge0 irs0 fin0 len0 runs0 ?_ ?_ hf1 hf2 hf3 hf4 urgent
    · rcases marker0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro h1 h2 q hq
      rw [hfinv] at reason
      change TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c0.recv.next.val ∨ c0.recv.edge.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∨
        (c0.recv.next.val ≤ c0.recv_cold.early_fin.val ∧
          c0.recv_cold.early_fin.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∨
        (∀ k (h : k < (lwE.view c0.early.rows).length), k < c0.early.len.val →
          ((lwE.view c0.early.rows).val[k]'h).«end».val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) at reason
      rcases reason with r | r | ⟨-, r⟩ | r
      · omega
      · omega
      · rcases marker0 with h | h
        · rw [h] at r; omega
        · rw [h] at r; omega
      · exact TcpLayerTopDataGeneralGoTextFin.inBoard_below (l := (lwE.view c0.early.rows).val)
          (len := c0.early.len.val) r hq
  · -- the FIN kept at the run reaching it, the run cut there
    subst hc3
    have sub : ∀ q, inBoard (boardOf (lwE.view tbl) n) q →
        inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q ∧ q < finU.val := by
      intro q hq
      exact TcpLayerTopDataGeneralGoTextFin.inBoard_cut (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hlenY hget rfl hview hend hbefore hn hq
    obtain ⟨hf1, hf2, hf3, hf4⟩ := common tbl n (fun q h => (sub q h).1) rfl rfl rfl rfl
    have runsF := (runsInv_cut lwE hidx hget hstart hend hn hview runs0).1
    -- the run reaching the FIN lies below the old FIN
    have hil : index.val < (lwE.view c0.early.rows).val.length := by
      change index.val < (lwE.view c0.early.rows).length
      have h1 := runs0.len_le
      have h2 : index.val < c0.early.len.val := hidx
      omega
    have hrunEq : (lwE.view c0.early.rows).val[index.val]'hil = run := by
      rw [List.getElem?_eq_getElem hil] at hget
      exact Option.some.inj hget
    have runIn : inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) (run.«end».val - 1) := by
      refine ⟨_, TcpLayerTopDataGeneralGoTextFin.getElem_mem_take_map (len := c0.early.len.val) hil
        hidx, ?_, ?_⟩ <;> rw [hrunEq] <;> dsimp only <;> omega
    have runBelow := heldCap _ runIn
    refine call n0 edge0 irs0 fin0 len0 runsF ?_ ?_ hf1 hf2 hf3 hf4 urgent
    · by_cases hlt : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv_cold.early_fin.val
      · exact Or.inr (Or.inr ⟨hfinv, by rw [← hfinv]; change c0.recv.next.val < finU.val at hlo; omega, hlt⟩)
      · left
        apply UScalar.eq_of_val_eq
        show finU.val = _
        omega
    · intro h1 h2 q hq
      have := (sub q hq).2
      omega
  · -- the runs from the FIN dropped, no FIN kept
    subst hc3
    have hlen0' : index.val ≤ c0.early.len.val := Nat.le_of_lt hidx
    have sub : ∀ q, inBoard (boardOf (lwE.view c0.early.rows) index) q →
        inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q ∧ q < finU.val := by
      intro q hq
      exact TcpLayerTopDataGeneralGoTextFin.inBoard_prefix (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hbefore hq
    obtain ⟨hf1, hf2, hf3, hf4⟩ := common c0.early.rows index (fun q h => (sub q h).1) rfl rfl rfl rfl
    refine call n0 edge0 irs0 fin0 len0 (runsInv_prefix lwE index hlen0' runs0)
      (Or.inr (Or.inl rfl)) ?_ hf1 hf2 hf3 hf4 urgent
    intro h1 h2 q hq
    have := (sub q hq).2
    omega

#print axioms receive_kept_fin_hold

/-- The end of `go_slice_recv_tail`'s run for either verdict: the text stage's row with the ACK
owed, the time of the last paced reply and `owes` the tail set. -/
theorem tail_any_frame {c c6 c' : conn.Conn B E} {s : Segment} {b : Bool}
    (hin : b = true →
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }))
    (hout : b = false → TcpLayerGoReply.AnsweredOutside c s c6 c') :
    c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } := by
  cases hb : b
  · rw [(hout hb).row]
  · by_cases hcl : c6.state = .Closed
    · rw [(hin hb).1 hcl]
    · obtain ⟨u, -, h⟩ := (hin hb).2 hcl
      rw [h]

/-- A row that keeps no FIN keeps none after the text stage of a segment without SYN and FIN:
`keptPeerFin` of the text stage's row is `none`. -/
theorem text_keeps_no_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 : conn.Conn B E} {inc : Inc Msg}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hkeep : StageKeep c c5)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false) (hfin : arv.segment.header.flags.fin = false)
    (hrfin : c.recv.fin = false) (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    keptPeerFin c6 = none := by
  have ⟨h5recv, _, _, h5st, _⟩ := hkeep
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) (by rw [← hfl]; exact hsyn)
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  obtain ⟨c6', hc6', -, noKept6⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg
    bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
    (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
    (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  exact (keptPeerFin_none_iff c6).mpr (fun h => noKept6.1 ⟨h.2.1, h.2.2⟩)

/-- A row that keeps no FIN keeps none after the open run of a segment without SYN and FIN that
reaches the text stage (`AcceptOrZeroWindow`): `keptPeerFin` of the processed row is `none`. -/
theorem go_slice_keeps_no_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) :
    keptPeerFin c' = none := by
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hpass, -⟩ := go_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  obtain ⟨hkeep, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b
  have none6 := text_keeps_no_fin lwB lwE hm hkeep hest hwf hruns hroom hle hedge hseg hsyn hfin0
    hrfin hbytes hnoKept hc6
  -- The tail after the text stage changes the ACK owed and `owes` only.
  have keptEq : keptPeerFin c' = keptPeerFin c6 := by
    by_cases hcl : c6.state = .Closed
    · cases hA : isAcc
      · rw [(htailZ hA).2.2 hcl]
      · rw [(htail hA).2.1 hcl]
    · cases hA : isAcc
      · rw [((htailZ hA).2.1 hcl).1]; rfl
      · obtain ⟨u, -, h⟩ := (htail hA).2.2 hcl
        rw [h]; rfl
  rw [keptEq, none6]

end Slice
end TcpLayerTopDataGeneralGo
