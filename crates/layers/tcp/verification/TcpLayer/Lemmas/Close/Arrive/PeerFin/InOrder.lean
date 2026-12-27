import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # A peer FIN taken in order, with or without text (`TcpLayerTopCloseArrivePeerFinInOrder`)

RFC 9293 section 3.10.7.4. On an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row that
has not taken the peer's FIN and keeps none, or keeps one at or after the
segment's (`KeptDirect`), an acceptable segment with FIN whose text reaches
RCV.NXT and fits below the window's edge is taken whole (seventh check), then
its FIN at the new RCV.NXT (eighth check). This is case (A) of
`TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`, and on a row keeping a
FIN `TcpLayerTopCloseArriveFinTakeKept.arrive_text_fin_taken_kept`; the processed
row has taken the peer's FIN (`c'.recv.fin = true`), which selects it: in (B)
and (C) the row is the FIN-free one, which has not.

`peerFin_in_order_step` is the native step of every such arrival, the shared
stage of the four state moves (ESTABLISHED -> CLOSE-WAIT, FIN-WAIT-1 ->
CLOSING or TIME-WAIT, FIN-WAIT-2 -> TIME-WAIT). The bare FIN at RCV.NXT is its
case without text.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopCloseArriveFinTake (finFree TextFrame FinTakeKeep)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep)
open TcpLayerTopCloseArriveFinStep (FinTaken)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinInOrder

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The native step of a peer FIN taken in order** (case (A) of
`arrive_text_fin_board`; see the module comment), past the ACK check: the
steps before the text stage (`open_tail_shape_fin`), the text taken whole to
`y` (RCV.NXT at the FIN, `TextFrame`, `FinTakeKeep`, the octets written),
`arrive_fin` from `y`, and the processed row: `c6` up to `owes`, with the
send side, congestion and timers state of the ACK check (`FinTailKeep c2 c'`),
RCV.NXT past the text and the FIN, the FIN taken, no run held, an ACK owed,
its close report kept (any URG) and the ring `y` wrote. -/
theorem peerFin_in_order_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true) :
    ∃ c3 c4 c5 c0 y c6 : conn.Conn Bf Rn,
      -- the steps before the text stage
      alive.Conn.heard mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now = ok c3 ∧
      (c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c3 sg = ok c4) ∧
      (c3.agreed.stamps = .Off → c4 = c3) ∧
      (ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧ ColdMaskSound c5 ∧
      c5.send = c2.send ∧ c5.now = c.now ∧ c5.reports = c.reports ∧ FinTailKeep c2 c5 ∧
      -- the text stage: the FIN-free run `c0`, the text taken whole to `y`
      (¬ TcpLayerArrive.KeptFin c → arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 (finFree sg) bytes = ok c0) ∧
      (¬ TcpLayerArrive.KeptFin c →
        ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c0 (finFree sg) bytes) ∧
      y.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
      y.recv.next.val < c.recv.edge.val ∧ y.recv.edge = c.recv.edge ∧ y.recv.fin = false ∧
      y.state = c2.state ∧ TextFrame c5 y ∧ FinTakeKeep c5 y ∧
      TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws) c5 sg bytes
        (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) y.recv.next.val y.recv_buffer ∧
      ((¬ TcpLayerArrive.KeptFin c ∧ y.recv = c0.recv ∧ y.timers = c0.timers) ∨
        (y.recv.unacknowledged = c.recv.unacknowledged ∧ y.timers = c5.timers) ∨
        (0 < y.recv.unacknowledged.val ∧
          y.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)) ∧
      -- the FIN step
      arrive.Conn.arrive_fin mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok c6 ∧
      FinTaken y c6 ∧ FinTailKeep y c6 ∧ c6.early.len = 0#usize ∧ c6.reports = y.reports ∧
      c6.recv_buffer = y.recv_buffer ∧
      -- the processed row
      c' = { c6 with owes := c'.owes } ∧ FinTailKeep c2 c' ∧
      c'.state = c6.state ∧ c'.ack_owed = true ∧ c'.owes = true ∧
      c'.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val + 1 ∧
      c'.recv.edge = c.recv.edge ∧ c'.early.len = 0#usize ∧ c'.reports.close = c.reports.close ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      c'.recv_buffer = y.recv_buffer := by
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
  obtain ⟨ack, hlift, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage :=
    TcpLayerTopCloseArrivePeerFin.open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hnow2 := ackStage.clock_kept
  have hrep2 := ackStage.reports_kept
  obtain ⟨hcms2, h2recv, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
  have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst
    · exact Or.inr (Or.inr e)
    · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
  have hverdG : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c arv.segment := Or.inl hverd
  -- A row keeping a FIN holds text (`kept_fin_backed`).
  have hne0 : TcpLayerArrive.KeptFin c → ¬ c.early.len = 0#usize := by
    intro hk h0
    obtain ⟨r, hr, -⟩ := hmatch0.kept_fin_backed hft (by
      unfold keptPeerFin
      rw [ite_eq_left ⟨hfresh, hk.1, hk.2⟩]
      rfl)
    rw [h0, TcpLayerTopDataRunsMem.boardOf_zero] at hr
    cases hr
  obtain ⟨-, c3, c4, c5, c0, c6, y, a1, a2, a3, a4, a5, h5st, h5recv, h5buf, h5early, h5fin, hcms5,
    hrun6, hrun0, hpost0, hyfin, hynext, hylt, hyedge, hyfresh, hyst, -, -, hyT, hyB, hyK, hyU, -,
    hfinal⟩ :=
    TcpLayerTopCloseArriveFinTakeKept.open_tail_shape_fin_taken (bufLaw laws) (runsLaw laws)
      env.next_lo env.next_lim env.wnd_le hwf.recv_ring hwf.early_runs hroom hle hedge' hnot hseg
      hrst hsyn hack hfin hverdG hfresh hnoKept hne0 hbytes hgo hrun h2st' h2recv hcms2 htaken
      (TcpLayerGoReplyOpen.go_ack_kept (bufLaw laws) (runsLaw laws) env hgo)
  have hin : rxInWin c arv.segment = true := rxInWin_of_accept hverd
  obtain ⟨u, -, hc'eq⟩ : ∃ u : U64, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
      c' = { c6 with owes := c6.owes || TcpLayerTopDataGeneralGo.tailOwes c6 u } := by
    rcases hfinal with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hin] at h; cases h
  have hc'shape : c' = { c6 with owes := c'.owes } := by rw [hc'eq]
  rw [h5recv] at hynext hylt hyedge hyB hyU
  obtain ⟨hc5shape, hc5rc, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
  have hsend5 : c5.send = c2.send := by rw [hc5shape]
  have hnow5 : c5.now = c.now := by rw [hc5shape]; exact hnow2
  have hrep5 : c5.reports = c.reports := by rw [hc5shape]; exact hrep2
  have hia25 : c5.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at :=
    congrArg (fun rc => rc.invalid_ack_at) hc5rc
  have hia56 : c6.incarnation.recv_cold.invalid_ack_at = c5.incarnation.recv_cold.invalid_ack_at :=
    TcpEffect.arrive_text_invalid_ack_at _ _ _ _
      (by change c5.state ≠ .SynReceived; rw [h5st]; rcases h2st' with e | e | e <;> intro h <;> rw [e] at h <;> cases h) hrun6
  have hiay6 : c6.incarnation.recv_cold.invalid_ack_at = y.incarnation.recv_cold.invalid_ack_at :=
    (TcpEffect.arrive_fin_invalid_ack_at _ _ _ _ hyfin).1
  have hia5y : y.incarnation.recv_cold.invalid_ack_at = c5.incarnation.recv_cold.invalid_ack_at :=
    hiay6.symm.trans hia56
  have hkeep25 : FinTailKeep c2 c5 := by
    rw [hc5shape]
    constructor <;> first | rfl | exact hia25
  have hkeep5y : FinTailKeep c5 y := by
    rw [hyT]
    constructor <;> first | rfl | exact hia5y
  have hyst2 : y.state = c2.state := hyst.trans h5st
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst2]; exact h2st'
  have hylim : y.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    y hylim
  rw [hyfin] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨next1, hnv, _, -, -, hestF, hfw1F, hfw2F, -⟩ := hfreshSpec hyfresh
  have h6info : FinTaken y c6 ∧ FinTailKeep y c6 ∧ c6.state ≠ .Closed ∧
      c6.early.len = 0#usize ∧ c6.reports = y.reports ∧ c6.recv_buffer = y.recv_buffer ∧
      c6.recv.edge = y.recv.edge := by
    rcases hyopen with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : y.idle with
      | Off =>
        have e := hoff hid
        exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
          by rw [e]; constructor <;> rfl,
          (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | On =>
        obtain ⟨_, _, e, -⟩ := hon hid
        exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
          by rw [e]; constructor <;> rfl,
          (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hf : y.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hf)
        cases hid : y.idle with
        | Off =>
          have e := hoff hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; constructor <;> rfl,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := hon hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; constructor <;> rfl,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hf)
        cases hid : y.idle with
        | Off =>
          have e := hoff hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; constructor <;> rfl,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := hon hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; constructor <;> rfl,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hf
        by_cases hgt : y.send.una.val > at0.val
        · obtain ⟨_, e, -⟩ := hacked hgt
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; constructor <;> rfl,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : y.idle with
          | Off =>
            have e := hoff hid
            exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
              by rw [e]; constructor <;> rfl,
              (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
          | On =>
            obtain ⟨_, _, e, -⟩ := hon hid
            exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
              by rw [e]; constructor <;> rfl,
              (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
    · obtain ⟨_, e, -⟩ := hfw2F h5
      exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
        by rw [e]; constructor <;> rfl,
        (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
  obtain ⟨htk, hkeep6, hncl6, hearly6, hrep6, hbuf6, hedge6⟩ := h6info
  have hkeep2' : FinTailKeep c2 c' := by
    have k := hkeep25
    have k2 := hkeep5y
    rw [hc'eq]
    exact k.trans (k2.trans (hkeep6.trans (by constructor <;> rfl)))
  have hnext' : c'.recv.next.val =
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val + 1 := by
    rw [hc'eq]; change c6.recv.next.val = _; rw [htk.next, hynext]
  have hlim' : c'.recv.next.val < seq.LIMIT.val := by rw [hnext']; omega
  have hack_owed' : c'.ack_owed = true := by rw [hc'eq]; exact htk.ack_owed
  have howes' : c'.owes = true := by
    rw [hc'eq]
    simp [TcpLayerTopDataGeneralGo.tailOwes, htk.ack_owed]
  -- The reports: kept on URG clear, `UrgentSet` on an urgent report (`peerFin_go_host`); the
  -- close report is kept either way.
  have hrep' : c'.reports.close = c.reports.close := by
    have hcap : c.recv_buffer.len.val ≤ Usize.max / 2 := by
      have hrw := hwf.recv_ring
      have := hrw.1
      have := hrw.2.1
      omega
    obtain ⟨-, -, -, hreports⟩ := TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_host
      (bufLaw laws) (runsLaw laws) env hopen hr' hpass hsyn' hack' hgo hrun hlim'
    obtain ⟨hnone, hsome, -⟩ := hreports hcap hfresh hst
    cases hu : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg with
    | none => rw [hnone hu]
    | some n => exact (hsome n hu).close_kept
  obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
    TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_row_fields (bufLaw laws) (runsLaw laws) env
      hopen hr' hpass hsyn' hack' hgo hrun hlim'
  refine ⟨c3, c4, c5, c0, y, c6, a1, fun h => a2 hin h, fun h => a3 (fun _ => h),
    fun h1 h2 => a4 hin h1 h2, fun h => a5 (fun _ => h), h5st, h5recv, h5buf, h5early, h5fin,
    hcms5, hsend5, hnow5, hrep5, hkeep25, hrun0, hpost0, hynext, hylt, hyedge, hyfresh, hyst2,
    hyT, hyK, hyB, hyU, hyfin, htk, hkeep6, hearly6, hrep6, hbuf6, hc'shape, hkeep2', ?_,
    hack_owed', howes', hnext', ?_, ?_, hrep', hgen, hends, hncl', hnl', hnow', hdef', hadv', ?_⟩
  · rw [hc'eq]
  · rw [hc'eq]; exact hedge6.trans hyedge
  · rw [hc'eq]; exact hearly6
  · rw [hc'eq]; exact hbuf6

/-- **The urgent report of a peer FIN taken in order** (any URG; RFC 9293 section 3.10.7.4: the
sixth check, the URG bit, runs before the seventh and eighth take the text and the FIN): the run's
report `urgentReport c c' sg` is the one the log owes (`go_urgent_report_log`; the log after the
receive is synchronized), and the row's reports follow it (`peerFin_go_host`): `none` keeps them,
`some n` sets the urgent report (`UrgentSet`). -/
theorem peerFin_in_order_urgent
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    let x := openRx c c.now.val bts arv .process ceHon q samp
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
    (optUrg = none → c'.reports.pending = c.reports.pending ∧
      rowPendingReports c' = rowPendingReports c) ∧
    (∀ n, optUrg = some n → TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n) := by
  intro x optUrg
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hwf := hRows.slot_wf at_ c hslot
  have hedge := (hwf.connected hft).edge_lt_limit
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hynext, hylt, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -,
    hnext', -⟩ :=
    peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
      hverd hbytes hpass hgo hrun htaken
  have hbound : c'.recv.next.val < seq.LIMIT.val := by
    rw [hnext']; omega
  have hcap : c.recv_buffer.len.val ≤ Usize.max / 2 := by
    have hrw := hwf.recv_ring
    have := hrw.1
    have := hrw.2.1
    omega
  obtain ⟨-, -, -, hreports⟩ := TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_host
    (bufLaw laws) (runsLaw laws) env hopen hr' hpass hsyn' hack' hgo hrun hbound
  obtain ⟨hnone, hsome, hrem⟩ := hreports hcap hfresh hst
  have hsync0 : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]
    rcases hst with e | e | e <;> simp [rowPhase, e]
  have hph : phase inc.agreed inc.proto ≠ .synSent := by
    rw [hsync0]; intro h0; cases h0
  have hsyncA : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized :=
    TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized _ _ x hsyn hsync0
  have hurgL := TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws)
    (c6 := c') (x := x) hmatch0.butKarn hft hnss hph hfresh hseg hsyncA rfl hrem
  exact ⟨hurgL.1, hurgL.2,
    fun h0 => ⟨congrArg conn.Reports.pending (hnone h0), by unfold rowPendingReports; rw [hnone h0]⟩,
    hsome⟩

#print axioms peerFin_in_order_urgent

end TcpLayerTopCloseArrivePeerFinInOrder
