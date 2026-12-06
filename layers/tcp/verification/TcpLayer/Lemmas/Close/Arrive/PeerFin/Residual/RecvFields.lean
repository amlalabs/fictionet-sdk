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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopCloseArrivePeerFinResidual: Timestamps sync and the receive fields of the duplicate and bare in-order FIN -/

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
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section Infrastructure
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharges `Fld.ts_sync` across `arrive_ack_with` + `heard` + `note_timestamp` + `arrive_fin`
+ reaction entries `es` for both `CloseWait` duplicate `<FIN>` and bare in-order `<FIN>`. -/
theorem peerFin_ts_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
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
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (_hnss' : c'.state ≠ .SynSent)
    (htr_keep : ∀ _c3 c4 c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c5.ts_recent = c4.ts_recent → c5.last_ack_sent = c4.last_ack_sent →
      c5.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at →
      c' = { c6 with owes := c'.owes } →
      c'.ts_recent = c4.ts_recent ∧ c'.last_ack_sent = c4.last_ack_sent ∧
      c'.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) := by
  let x := openRx c c.now.val bts arv .process ceHon q samp
  refine TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l) (nm := slotRecordId at_ c) hes ?_
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this; exact this
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨_, _, hncl_tail⟩ := htail hA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have inRangeFacts := hin2 hrange
  have h2recv := inRangeFacts.recv_kept
  have h2now := inRangeFacts.clock_kept
  have h2agr := inRangeFacts.agreed_kept
  have h2rec := inRangeFacts.ts_recent_kept
  have h2las := inRangeFacts.last_ack_sent_kept
  have h2rc := inRangeFacts.recv_cold_kept
  have h2tsat := inRangeFacts.ts_bytes_at_kept
  have h2tsb := inRangeFacts.ts_bytes_kept
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
  rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
        cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]; exact ⟨rfl, rfl, rfl⟩
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [htk.send_cold]; exact h2tsb
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [htk.send_cold]; exact h2tsat
  have hcagr : c'.agreed = c.agreed := htk.agreed.trans h2agr
  have hproto : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received x m]).agreed = inc.agreed := rfl
  intro hft' hon'
  have hon : c.agreed.stamps = .On := by rw [← hcagr]; exact hon'
  have hncl6 : c6.state ≠ .Closed := by
    intro hcl
    have hcl' : c'.state = .Closed := by
      have ⟨_, hc6_closed, _⟩ := htail hA
      have hne_c' : c'.state ≠ .Closed := by
        cases h0 : c'.state <;> simp [HasFourTuple, h0] at hft' ⊢
      have hc'6 := hc6_closed hcl
      exact absurd (by rw [hc'6, hcl]) hne_c'
    cases h0 : c'.state <;> simp [HasFourTuple, h0] at hft' hcl'
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [h2recv]; exact env.next_lim)
    hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
  obtain ⟨u, _, hc'eq⟩ := hncl_tail hncl6
  obtain ⟨hc'rec, hc'las, hc'at⟩ := htr_keep c3 c4 c5 c6 (by rw [hc5shape]) (by rw [hc5shape]; exact h2recv)
    hc6 h54.1 h54.2.1 h54.2.2 (by rw [hc'eq])
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmatch0.ts_sync hft hon
  obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (h1 hnss)
  obtain ⟨h7a, h7b, h7c, h7d, h7e, h7f⟩ := h7 tc0 htc0
  have hle_rcv := ((hRows.slot_wf at_ c hslot).connected hft).next_le_edge
  have hsegLen : arv.segment.segLen ≤ 65537 := by
    have h1 := hseg.text
    have h2 := hseg.text_le
    unfold Segment.segLen
    cases arv.segment.header.flags.syn <;> cases arv.segment.header.flags.fin <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hrxTsOn : rxTsOn c = true := by unfold rxTsOn; rw [hon]
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_take
    inc.agreed inc.proto (c := c) (c3 := c3) (c4 := c4) (sg := sg) (x := x) (tc := tc0)
    env.peer_syn env.paws hrxTsOn (env.ts_now.trans hrxTsOn) htc0 ⟨h7a, h7b, h7c, h7d⟩
    hseg hsyn hack hrst rfl rfl rfl rfl hin hmiss rfl env.next_lo env.next_lim env.wnd_le
    hsegLen hle_rcv h7e h7f h3rec h3las h3at h3now h3nxt (hc4a hA (by rw [h3agr]; exact hon))
  have hbs : ∀ t, bytesSent (inc.proto ++ [.received x]) t = bytesSent inc.proto t := by
    intro t
    exact TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx inc.proto x t
  rw [hproto, hagr, hctsb, hctsat, hnow']
  refine ⟨fun _ => by rw [htc']; rfl, h2, h3, fun t => by rw [hbs, hbs]; exact h4 t,
    by rw [hbs, hbs]; exact h5, fun t ht => by rw [hbs, hbs]; exact h6 t ht,
    fun tc htc => ?_⟩
  rw [htc'] at htc; obtain rfl := Option.some.inj htc
  refine ⟨by rw [hc'rec]; exact hsync'.1, by rw [hc'las]; exact hsync'.2.1,
    by rw [hc'at]; exact hsync'.2.2.1,
    by rw [hc'at, ← h4now]; exact hsync'.2.2.2,
    by rw [hc'las, h4las]; omega,
    by rw [hc'las, h4las, hedge']; exact h7f⟩

/-- `Fld.ts_sync` for a segment let through by the zero-window allowance (`rxVerd = .outsideWindow`,
RFC 9293 section 3.10.7.4 first check): the segment is processed but not taken, so neither
`note_timestamp` nor the log's R3 (RFC 7323 section 4.3) records its TSval
(`tsSync_snoc_open_untaken`); the text stage `htext_keep` keeps the timestamp fields. -/
theorem peerFin_ts_sync_outside
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .outsideWindow)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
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
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (htext_keep : ∀ c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧ c6.state ≠ .Closed)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) := by
  let x := openRx c c.now.val bts arv .process ceHon q samp
  refine TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l) (nm := slotRecordId at_ c) hes ?_
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
  have hin_f : rxInWin c arv.segment = false := by
    cases h0 : rxInWin c arv.segment; rfl; simp [rxVerd, hmiss, hrej, h0] at hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, -, hc4b, -, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
  have hAf : isAcc = false := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this; exact this
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin_f
  have hc43 : c4 = c3 := hc4b (fun hA => by rw [hAf] at hA; cases hA)
  have hc54 : c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg } :=
    hc5b (fun hA => by rw [hAf] at hA; cases hA)
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have inRangeFacts := hin2 hrange
  have h2recv := inRangeFacts.recv_kept
  have h2now := inRangeFacts.clock_kept
  have h2agr := inRangeFacts.agreed_kept
  have h2rec := inRangeFacts.ts_recent_kept
  have h2las := inRangeFacts.last_ack_sent_kept
  have h2rc := inRangeFacts.recv_cold_kept
  have h2tsat := inRangeFacts.ts_bytes_at_kept
  have h2tsb := inRangeFacts.ts_bytes_kept
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
  rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h5state : c5.state = c2.state := by rw [hc54, hc43, hc3eq]
  have h5recv : c5.recv = c.recv := by rw [hc54, hc43, hc3eq]; exact h2recv
  obtain ⟨h6rec, h6las, h6at, hncl6⟩ := htext_keep c5 c6 h5state h5recv hc6
  obtain ⟨-, hshape, -⟩ := htail hncl6
  have hc'rec : c'.ts_recent = c3.ts_recent := by
    rw [hshape]; change c6.ts_recent = _; rw [h6rec, hc54, hc43]
  have hc'las : c'.last_ack_sent = c3.last_ack_sent := by
    rw [hshape]; change c6.last_ack_sent = _; rw [h6las, hc54, hc43]
  have hc'at : c'.recv_cold.ts_recent_at = c3.recv_cold.ts_recent_at := by
    rw [hshape]; change c6.recv_cold.ts_recent_at = _; rw [h6at, hc54, hc43]
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [htk.send_cold]; exact h2tsb
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [htk.send_cold]; exact h2tsat
  have hcagr : c'.agreed = c.agreed := htk.agreed.trans h2agr
  have hproto : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received x m]).agreed = inc.agreed := rfl
  intro _ hon'
  have hon : c.agreed.stamps = .On := by rw [← hcagr]; exact hon'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmatch0.ts_sync hft hon
  obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (h1 hnss)
  obtain ⟨h7a, h7b, h7c, h7d, h7e, h7f⟩ := h7 tc0 htc0
  have hrxTsOn : rxTsOn c = true := by unfold rxTsOn; rw [hon]
  obtain ⟨tc', htc', hsync'⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken
    inc.agreed inc.proto (c := c) (c3 := c3) (x := x) (tc := tc0)
    env.peer_syn env.paws hrxTsOn (env.ts_now.trans hrxTsOn) htc0 ⟨h7a, h7b, h7c, h7d⟩
    hrst rfl rfl hin_f hmiss rfl h3rec h3las h3at h3now
  have hbs : ∀ t, bytesSent (inc.proto ++ [.received x]) t = bytesSent inc.proto t := by
    intro t
    exact TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx inc.proto x t
  rw [hproto, hagr, hctsb, hctsat, hnow']
  refine ⟨fun _ => by rw [htc']; rfl, h2, h3, fun t => by rw [hbs, hbs]; exact h4 t,
    by rw [hbs, hbs]; exact h5, fun t ht => by rw [hbs, hbs]; exact h6 t ht,
    fun tc htc => ?_⟩
  rw [htc'] at htc; obtain rfl := Option.some.inj htc
  refine ⟨by rw [hc'rec]; exact hsync'.1, by rw [hc'las]; exact hsync'.2.1,
    by rw [hc'at]; exact hsync'.2.2.1,
    by rw [hc'at, ← h3now]; exact hsync'.2.2.2,
    by rw [hc'las, h3las]; omega,
    by rw [hc'las, h3las, hedge']; exact h7f⟩

/-- All 5 receive fields of `RowMatchesInc` for a `CloseWait` duplicate `<FIN>` (`c.recv.fin = true`). -/
theorem peerFin_closeWait_dup_recv_fields {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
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
    (samp : Option UInt32) (hes : ∀ e ∈ es, ReactEntry e) :
    let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
      samp
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  intro x inc'
  have hft : HasFourTuple c.state := by rw [hcw]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hcw]; intro h; cases h
  obtain ⟨_, hrecv', _, hbuf', hearly', -⟩ :=
    peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0 env offers hcw hrfin hseg hrst hsyn
      hack hfin hm hpass hgo hrun samp
  have hle_rcv := ((hRows.slot_wf at_ c hslot).connected hft).next_le_edge
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨rs1, hrs1, hrn, hrfd, -, hpf, -, hsa2, hqu⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1; obtain rfl := Option.some.inj hrs1
  have hfd : rs0.finDone = true := hrfd.trans hrfin
  have hpfs : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
  obtain ⟨_, -, -, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; simp)
  have hq0 : rs0.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.events_ok env.rcv hfd
  obtain ⟨-, hrs', hpf', hrcvd', hro', hab', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto x rs0 env.rcv hfd
      hpfs (by show ([] : List UInt32) = rs0.queued; exact hq0.symm)
  have hsa' := TcpLayerTopDataGeneralGoTextSpec.sentAcks_advance inc.agreed inc.proto x
    c.recv.next.val c.recv.next.val c.recv.edge.val env.peer_syn rfl (Nat.le_refl _) hle_rcv
    env.wnd_le hsa2
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => burstEntry_of_react (hes e he))
  have hpo' : peerOctets inc.agreed (inc.proto ++ [.received x]) = peerOctets inc.agreed inc.proto := by
    unfold peerOctets; rw [hro']
  have hrfin' : c'.recv.fin = true := by rw [hrecv']; exact hrfin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    show TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
    unfold TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt
    rw [hrecv', hearly', hproto, hagreed, o_rs, o_pfin, o_sa, hrs', hpf']
    exact ⟨rs0, rfl, hrn, hrfd, fun h => (by rw [hrfin] at h; cases h), hpf, hsa'.1, hsa'.2,
      fun y hy => hqu y hy⟩
  · intro _ _
    obtain ⟨hb1, hb2, -, hb4⟩ := hmatch0.recv_buf_bytes hft hnss
    show TcpLayerTopDataGeneralGoTextSpec.RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto
      (receivedStream (entries inc'.log)).length
    unfold TcpLayerTopDataGeneralGoTextSpec.RecvBufAt
    rw [hrecv', hbuf', hproto, hagreed, hdelivered, o_rd, o_po, o_ab, hrcvd', hpo', hab']
    exact ⟨hb1, hb2, fun _ h => (by rw [hrfin] at h; cases h), hb4⟩
  · intro _ _
    have h := hmatch0.recv_early_bytes hft hnss
    show TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
    unfold TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt at h ⊢
    rw [hrecv', hbuf', hearly', hproto, hagreed, o_ro, o_ab, hro', hab']
    exact h
  · intro _; rw [hrecv', hearly']; exact hmatch0.early_above_next hft
  · intro _ h; unfold keptPeerFin at h; rw [hrfin'] at h; simp at h

end Infrastructure

#print axioms peerFin_ts_sync

#print axioms peerFin_closeWait_dup_recv_fields


#print axioms peerFin_ts_sync_outside

end TcpLayerTopCloseArrivePeerFinResidual
