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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RecvFields
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Total
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Ts.Frame
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
open TcpLayerTopCloseArrivePeerFinResidual
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinInOrder

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section InOrderTimers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Timers and row facts of a peer FIN taken in order (`TcpLayerTopCloseArrivePeerFinInOrderTimers`)

The case (A) versions (FIN taken in order, with or without text) of the bare-FIN stage lemmas
`peerFin_bare_in_order_timers`, `peerFin_bare_ts_and_probes` and
`peerFin_bare_early_and_outstanding`, from `peerFin_in_order_step`.
-/

structure PeerFinTailKept {Bf Rn : Type} (c5 y : conn.Conn Bf Rn) : Prop where
  now : y.now = c5.now
  idle : y.idle = c5.idle
  keep_alive_ms : y.keep_alive_ms = c5.keep_alive_ms
  user_timeout_ms : y.user_timeout_ms = c5.user_timeout_ms
  keep_alive_owed : y.keep_alive_owed = c5.keep_alive_owed
  keep_alive_from : y.keep_alive_from = c5.keep_alive_from
  last_heard : y.last_heard = c5.last_heard
  probes_unanswered : y.probes_unanswered = c5.probes_unanswered
  rtt : y.rtt = c5.rtt
  retrans : y.retrans = c5.retrans
  retry_since : y.retrans.retry_since = c5.retrans.retry_since
  reopen : y.reopen = c5.reopen
  send : y.send = c5.send
  agreed : y.agreed = c5.agreed
  ack_delay_ms : y.ack_delay_ms = c5.ack_delay_ms
  challenge : y.challenge = c5.challenge
  tx_base_sum : y.tx_base_sum = c5.tx_base_sum
  tx_max_len : y.tx_max_len = c5.tx_max_len
  nagle : y.nagle = c5.nagle
  opened : y.opened = c5.opened
  tos : y.tos = c5.tos
  hop_limit : y.hop_limit = c5.hop_limit
  recv_irs : y.recv.irs = c5.recv.irs
  recv_edge : y.recv.edge = c5.recv.edge

structure PeerFinTailFacts {Bf Rn : Type} (c5 c6 : conn.Conn Bf Rn) : Prop where
  cold_mask_sound : ColdMaskSound c6
  kept : PeerFinTailKept c5 c6

/-- **What a peer FIN taken in order keeps of the held runs' table and the outstanding mark**
(case (A) of `peerFin_bare_early_and_outstanding`): the run table's capacity
(`arrive_text_open_total_frame_spec`; the text may rewrite the runs, the FIN step empties them,
`early.len = 0`) and the ACK check's outstanding mark. The bare lemma's `c'.early.rows =
c.early.rows` is not claimed: text joining held runs rewrites the table. -/
theorem peerFin_in_order_early_and_outstanding {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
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
    ((runsLaw laws).view c'.early.rows).length = ((runsLaw laws).view c.early.rows).length ∧
      c'.retrans.retry_since = c2.retrans.retry_since := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  obtain ⟨c3, c4, c5, c0, y, c6, hc3, a2, a3, a4, a5, -, -, -, -, h5fin, -, -, -, -, -,
    -, -, -, hylt, -, hyfresh, hyst2, hyT, -, -, -, hyfin, -, -, -, -, -, hc'eq, -⟩ :=
    peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
      hverd hbytes hpass hgo hrun htaken
  obtain ⟨hc5shape, -⟩ :=
    pre_text_shape_any (isAcc := true) (by rw [hrecv2]; exact env.next_lim) hc3 (fun _ => a2)
      (fun h => a3 (h rfl)) (fun _ => a4) (fun h => a5 (fun hc => h rfl hc))
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst2]
    obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
      TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst
    · exact Or.inr (Or.inr e)
    · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := ((hRows.connected hslot hft)).edge_lt_limit
    omega
  have hylim : y.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    y hylim
  rw [hyfin] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ := hfreshSpec hyfresh
  have h6os : c6.retrans.retry_since = y.retrans.retry_since := by
    rcases hyopen with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : y.idle with
      | Off => rw [hoff hid]
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : y.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Sent a0 =>
        obtain ⟨hacked, hpend⟩ := hsent a0 hsf
        by_cases hgt : y.send.una.val > a0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : y.idle with
          | Off => rw [hoff hid]
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]
  refine ⟨?_, ?_⟩
  · -- The run table's capacity, over the whole receive tail (`open_tail_shape_fin`).
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected hft).next_le_edge
    have hedge := (hwf.connected hft).edge_lt_limit
    have hroom := (hwf.connected hft).window_storage
    have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
    obtain ⟨hcms2, h2recv, -, -, -, -, -, -, h2st⟩ :=
      TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
      · rw [e]; exact hst
      · exact Or.inr (Or.inr e)
      · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
    have hne0 : TcpLayerArrive.KeptFin c → ¬ c.early.len = 0#usize := by
      intro hk h0
      obtain ⟨r, hr, -⟩ := hmatch0.kept_fin_backed hft (by
        unfold keptPeerFin
        rw [ite_eq_left ⟨hfresh, hk.1, hk.2⟩]
        rfl)
      rw [h0, TcpLayerTopDataRunsMem.boardOf_zero] at hr
      cases hr
    obtain ⟨-, d3, d4, d5, d0, d6, dx, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin', hcms5,
      hrun6, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hkrows, hfinal⟩ :=
      TcpLayerTopCloseArriveFinTakeKept.open_tail_shape_fin_taken (bufLaw laws) (runsLaw laws)
        env.next_lo env.next_lim env.wnd_le hwf.recv_ring hwf.early_runs hroom hle hedge' hnot hseg
        hrst hsyn hack hfin (Or.inl hverd) hfresh hnoKept hne0 hbytes hgo hrun h2st' h2recv hcms2
        htaken
        (TcpLayerGoReplyOpen.go_ack_kept (bufLaw laws) (runsLaw laws) env hgo)
    have hin : rxInWin c arv.segment = true := rxInWin_of_accept hverd
    have hc'6 : c'.early = d6.early := by
      rcases hfinal with ⟨-, u, -, h⟩ | ⟨h, -⟩
      · rw [h]
      · rw [hin] at h; cases h
    by_cases hk : TcpLayerArrive.KeptFin c
    · rw [hc'6, hkrows hk, h5early]
    · have hnk5 : ¬ TcpLayerArrive.KeptFin d5 := by
        change ¬ (d5.recv.next.val ≤ d5.recv_cold.early_fin.val ∧
          d5.recv_cold.early_fin.val < d5.recv.edge.val)
        rw [h5recv, h5fin']; exact hk
      have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        apply Nat.pow_le_pow_right (by decide)
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      have hskip : ∀ pos : U64, seq.lift_seq d5.recv.next sg.seq = ok pos →
          d5.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
        intro pos hpos
        have hnext_lt : d5.recv.next.val < 2 ^ 62 := by
          rw [h5recv]; have := env.next_lim; omega
        obtain ⟨pos', hpos', hposv⟩ :=
          TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec d5.recv.next sg.seq hnext_lt)
        rw [hpos] at hpos'; obtain rfl := TcpLayerArrive.ok_inj hpos'
        have : d5.recv.next.val ≤ pos.val + 2147483648 := by
          rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
        omega
      obtain ⟨final, hrunF, -, -, -, -, -, hearlyLen, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_frame_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) d5 sg bytes (by rw [h5st]; exact h2st')
          (by rw [h5recv]; exact hfresh) hcms5 (by rw [h5buf]; exact hwf.recv_ring)
          (by rw [h5early, h5recv, h5buf]; exact hwf.early_runs) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact env.next_lim) (by rw [h5recv]; exact hedge') hbytes hskip hnk5
          (Nat.lt_of_le_of_lt hseg.text_le (by decide))
      rw [hrun6] at hrunF
      obtain rfl := TcpLayerArrive.ok_inj hrunF
      rw [hc'6, hearlyLen, h5early]
  · have h1 : c'.retrans.retry_since = c6.retrans.retry_since := by rw [hc'eq]
    have hy : y.retrans.retry_since = c5.retrans.retry_since := by rw [hyT]
    have h2 : c5.retrans.retry_since = c2.retrans.retry_since := by rw [hc5shape]
    rw [h1, h6os, hy, h2]

#print axioms peerFin_in_order_early_and_outstanding

/-- **`ts_sync` and the probe count after a peer FIN taken in order** (case (A) of
`peerFin_bare_ts_and_probes`): the probe count of an idle-off row is the old row's (the text
stage and `arrive_fin` keep it, `alive_heard_probes_unanswered`); `ts_sync` through
`peerFin_ts_sync`, the text stage keeping the Timestamps receive state
(`arrive_text_ts_at_synced`: from a synchronized row `reset` never restores a TIME-WAIT row), in
all four moves. -/
theorem peerFin_in_order_ts_and_probes {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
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
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  obtain ⟨c3, c4, c5, c0, y, c6, hc3, a2, a3, a4, a5, -, -, -, -, h5fin, -, -, -, -, -,
    -, -, hyn, hylt, -, hyfresh, hyst2, hyT, -, hyB, -, hyfin, -, -, -, -, -, hc'eq, -⟩ :=
    peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
      hverd hbytes hpass hgo hrun htaken
  obtain ⟨hc5shape, -⟩ :=
    pre_text_shape_any (isAcc := true) (by rw [hrecv2]; exact env.next_lim) hc3 (fun _ => a2)
      (fun h => a3 (h rfl)) (fun _ => a4) (fun h => a5 (fun hc => h rfl hc))
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst2]
    obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
      TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst
    · exact Or.inr (Or.inr e)
    · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := ((hRows.connected hslot hft)).edge_lt_limit
    omega
  have hylim : y.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    y hylim
  rw [hyfin] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ := hfreshSpec hyfresh
  have h6pr : c6.probes_unanswered = y.probes_unanswered := by
    rcases hyopen with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : y.idle with
      | Off => rw [hoff hid]
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : y.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Sent a0 =>
        obtain ⟨hacked, hpend⟩ := hsent a0 hsf
        by_cases hgt : y.send.una.val > a0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : y.idle with
          | Off => rw [hoff hid]
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]
  constructor
  · have htk : FinTailKeep c2 c' := by
      obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ :=
        peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
          hverd hbytes hpass hgo hrun htaken
      exact k
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge', -, -, -, -, -, -, hnow', -⟩ :=
      peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
        hverd hbytes hpass hgo hrun htaken
    have hnext_ge : c.recv.next.val ≤ c'.recv.next.val := by
      obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn', -⟩ :=
        peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
          hverd hbytes hpass hgo hrun htaken
      have h1 := hyB.1
      have h5r : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
      rw [h5r] at h1
      omega
    have hnss' : c'.state ≠ .SynSent := by
      rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> intro h' <;> cases h'
    refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hpass hgo
      hrun htk hnow' hedge' hnext_ge hnss' ?_ ceHon q samp hes
    intro _ c4b c5b c6b h5bst _ hc6b h54a h54b h54c hc'eqb
    have hsync5 : TcpLayerTopCloseArrivePeerFinGoRow.Synced c5b.state = true := by
      rw [h5bst, ← hyst2]
      rcases hyopen with e | e | e <;> rw [e] <;> rfl
    obtain ⟨hat, hrec6, hlas⟩ := TcpLayerTopDataGeneralGo.arrive_text_ts_at_synced
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst hc6b hsync5
    rw [hc'eqb]
    exact ⟨hrec6.trans h54a, hlas.trans h54b, hat.trans h54c⟩
  · intro hoff0
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', -, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have inRangeFacts := hin2' (TcpEffect.AckInside.of_out hout' (by intro h; cases h))
    have hidle2 := inRangeFacts.idle_kept
    have hpr2 := inRangeFacts.probes_unanswered_kept
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [a3 hs]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [a2 hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [a4 hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [a5 hoff]
    have hypr : y.probes_unanswered = c5.probes_unanswered := by rw [hyT]
    have hc'pr : c'.probes_unanswered = c6.probes_unanswered := by rw [hc'eq]
    rw [hc'pr, h6pr, hypr, h5pr, h4pr,
      (alive_heard_probes_unanswered (mem := mem) hc3).2 (hidle2.trans hoff0), hpr2]

#print axioms peerFin_in_order_ts_and_probes

end InOrderTimers
end TcpLayerTopCloseArrivePeerFinInOrder
