import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Data.General.Env.Acked
import TcpLayer.Lemmas.Arrive.AckReach
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveTextNoDataSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.AckTs
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Classify.TwMkStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Paws
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rej
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rst
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Tw.Spec.ArriveTextTwSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwOweTail
import TcpLayer.Lemmas.Data.General.Rx.PacedLog

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {offers : Bool}

/-! # TcpLayerTopCloseArriveTwClassify: the stay and ACK branches and tw_branch_classify (one module: they share the private eceOn_snoc_received) -/

private theorem eceOn_snoc_received (p : List Event) (x : Rx) :
    eceOn (p ++ [.received x]) =
      if x.d.ceHonored then true
      else if x.seg.header.flags.cwr && x.d.action == .process then false
      else eceOn p := by
  unfold eceOn
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  rw [hrxs, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The ordinary slot observations suffice for a stale receive that leaves the
ticked TIME-WAIT row untouched. -/
theorem timeWait_silent_stay {Bf Rn : Type}
    {row ticked : conn.Conn Bf Rn} {now : U64} {inc : Inc Msg} {x : Rx}
    (step : TwLiveStep row ticked now) (silent : x.d.action = .dropSilent)
    (quietCe : x.d.ceHonored = false) (xTime : x.t = now.val)
    (reset : row.reset = .None) (cold : ColdMaskSound row)
    (rowIdle : row.timers.idle = seq.FAR) (rowKa : row.keep_alive_at = seq.FAR)
    (rowUt : row.user_timeout_at = seq.FAR)
    (fromTime : row.keep_alive_from.val ≤ row.now.val)
    (outTime : row.retrans.retry_since.val ≤ row.now.val)
    (heardTime : row.last_heard.val ≤ row.now.val) (clock : row.now.val ≤ now.val)
    (maxWindow : row.send.max_window.val = (sndState inc.agreed inc.proto).maxWnd)
    (windowBound : row.send.max_window.val ≤ 1073725440)
    (challengeBound : row.challenge.count.val ≤ row.settings.challenge_limit.val)
    (oldWindow : (sndState inc.agreed inc.proto).iss.isSome = true)
    (noFlight : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (phase : phase inc.agreed inc.proto = .synchronized)
    (timeWait : timeWait inc.agreed inc.proto = true)
    (wait : row.timers.time_wait.val = min (twAnchor inc.agreed inc.proto + 2 * mslMs) seq.FAR.val)
    (waitAtFar : row.incarnation.tw_at_far = decide (twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val))
    (ece : row.agreed.ecn = conn.Ecn.On → eceOn inc.proto = true → row.ecn.ece_owed = true)
    (invalidate : InvalidateOk inc.agreed inc.proto x)
    (timestamp : row.agreed.stamps = .On →
      ∃ c, tsState inc.agreed inc.proto = some c ∧ c.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        c.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧ c.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (c.st.tsRecentValid = false → tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val))
    (invSync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
      | none => ticked.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => ticked.incarnation.recv_cold.invalid_ack_at.val = t) :
    TwStayRel deviceMtu row ticked now inc x := by
  have notProcess : x.d.action ≠ .process := by rw [silent]; decide
  obtain ⟨from', out', heard'⟩ := step.times_le fromTime outTime heardTime clock
  have idle' : ticked.timers.idle = seq.FAR ∧ ticked.keep_alive_at = seq.FAR ∧
      ticked.user_timeout_at = seq.FAR ∧
      (ticked.keep_alive_owed = .No ∨ ticked.keep_alive_owed = row.keep_alive_owed) := by
    rcases step.idle_eq_or_far with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a.trans rowIdle, b.trans rowKa, c.trans rowUt, Or.inr d⟩
    · exact ⟨a, b, c, Or.inl d⟩
  have window' := (sndState_snoc_tw (x := x) oldWindow noFlight (Or.inr notProcess)).2.2.2.2
  have windowEq : (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd =
      (sndState inc.agreed inc.proto).maxWnd := by
    have noProcess : (x.d.action == .process) = false := by rw [silent]; rfl
    simpa only [noProcess, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using window'
  have after := (state_snoc_tw (x := x) timeWait phase oldWindow noFlight (Or.inr notProcess)).1
  have anchor := twAnchor_snoc_received_stay inc.agreed inc.proto x timeWait after
  have anchored : twAnchor inc.agreed (inc.proto ++ [.received x]) = twAnchor inc.agreed inc.proto := by
    rw [anchor]
    simp [restartsTimeWait, silent]
  have waiting : ticked.timers.time_wait.val =
        min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
      ticked.incarnation.tw_at_far =
        decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val) := by
    rw [anchored, step.pres.time_wait]
    have flag : ticked.incarnation.tw_at_far = row.incarnation.tw_at_far := step.pres.tw_at_far
    rw [flag]
    exact ⟨wait, waitAtFar⟩
  have ready : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) → RowReadyOrDeferred ticked := by
    rw [owedReplies_snoc_tw (x := x) phase, silent]
    intro owes before
    exact (before owes).imp step.owes_mono (by rw [step.cold_def_eq]; exact id)
  have ts : ticked.agreed.stamps = .On →
      ∀ c, tsState inc.agreed (inc.proto ++ [.received x]) = some c →
        c.st.tsRecent = UInt32.ofNat ticked.ts_recent.val ∧
        c.st.lastAckSent = UInt32.ofNat ticked.last_ack_sent.val ∧
        c.lastRecordMs = ticked.recv_cold.ts_recent_at.val ∧
        (c.st.tsRecentValid = false → tsIdleLimitMs < ticked.now.val - ticked.recv_cold.ts_recent_at.val) := by
    rw [step.pres.agreed, step.pres.ts_recent, step.pres.last_ack_sent, step.pres.recv_cold, step.pres.now]
    intro enabled after seen
    obtain ⟨prior, read, recent, lastAck, recorded, age⟩ := timestamp enabled
    have old : prior.st.tsRecentValid = false → tsIdleLimitMs < x.t - prior.lastRecordMs := by
      intro invalid
      rw [xTime, recorded]
      exact (age invalid).trans_le (Nat.sub_le_sub_right clock _)
    obtain ⟨updated, readUpdated, recent', lastAck', recorded', age'⟩ :=
      timeWait_silent_timestamp silent read invalidate old
    rw [seen] at readUpdated
    obtain rfl := Option.some.inj readUpdated
    refine ⟨recent'.trans recent, lastAck'.trans lastAck, recorded'.trans recorded, fun invalid => ?_⟩
    simpa only [xTime, recorded', recorded] using age' invalid
  have eceKept : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
    rw [eceOn_snoc_received, quietCe]
    simp [silent]
  have se : ticked.settings = row.settings := step.pres.settings
  have pre := tw_mk_stay_gen (x := x) step.pres step (step.pres.reset.trans reset) step.cold_def_eq
    out' (TwCoreEq.refl ticked).toW rfl rfl (step.cold_sound cold) idle'.2.2.2 ⟨from', heard'⟩
    (by rw [step.pres.send, windowEq]; exact maxWindow)
    (by rwa [step.pres.send]) (by rwa [step.pres.challenge, se])
    (fun _ on seen => by rw [step.pres.ecn_ece]; exact ece on (eceKept ▸ seen))
    ts id ready id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) waiting
    ⟨idle'.1, idle'.2.1, idle'.2.2.1⟩ step.wake_eq
    (Or.inr ⟨notProcess, rfl, rfl⟩)
    (Or.inr ⟨fun process => (notProcess process).elim, rfl, rfl, rfl, rfl⟩)
    (fun reply => by rw [silent] at reply; cases reply)
    (fun process _ => (notProcess process).elim)
    (fun held => (notProcess (process_of_replyWithheld held)).elim)
    (Or.inr (Or.inr ⟨quietCe, fun p => notProcess p.1, rfl⟩))
    (Or.inl step.pres.challenge) invSync
  exact pre.to_rel (fun mark => by rw [quietCe] at mark; cases mark)
    (fun mark => by rw [quietCe] at mark; cases mark)

/-- ECN-Echo after the ACK `Go` path of a TIME-WAIT arrival: a processed CWR clears it on an
ECN row, then a CE mark the arrival carries sets it. RFC 3168 honors the CE mark only in the
window (`twCeHon`). -/
private theorem tw_go_ecn {Bf Rn : Type} {row c1 c4 c5 : conn.Conn Bf Rn}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {segSpec : TcpProtoSpec.Segment}
    {seg : arrive.Seg} {ce : Bool}
    (hce_of : dgCeBit dg = true → row.agreed.ecn = conn.Ecn.On → ce = true)
    (hce_to : ce = true → dgCeBit dg = true)
    (hrst : segSpec.header.flags.rst = false)
    (hcwr : segSpec.header.flags.cwr = ((seg.flags &&& arrive.CWR) != 0#u8))
    (hag4 : c4.agreed = row.agreed) (hc4e : c4.ecn.ece_owed = c1.ecn.ece_owed)
    (hece : c5.ecn.ece_owed =
      (if (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false)) = true then true
       else (if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                ((seg.flags &&& arrive.CWR) != 0#u8)
             then { c4.ecn with ece_owed := false } else c4.ecn).ece_owed)) :
    (twCeHon row dg segSpec .process = true ∧ c5.ecn.ece_owed = true) ∨
    (twCeHon row dg segSpec .process = false ∧ RxAction.process = .process ∧
      segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On ∧ c5.ecn.ece_owed = false) ∨
    (twCeHon row dg segSpec .process = false ∧
      ¬ (RxAction.process = .process ∧ segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
      c5.ecn.ece_owed = c1.ecn.ece_owed) := by
  rw [hag4] at hece
  unfold twCeHon
  rw [hrst, hcwr]
  cases hE : row.agreed.ecn <;> cases hc : ce <;> cases hw : ((seg.flags &&& arrive.CWR) != 0#u8) <;>
    cases hd : dgCeBit dg <;> cases hi : twInWin row segSpec <;> simp_all

variable {M Bf Rn Rw Ow : Type}

theorem tw_branch_ack_go
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv deviceMtu mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs offers)
    (hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) act →
      ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act))
    (hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
      finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (pawsAccepts : twPawsBool c1 seg = false)
    (hinw_or_zw : twInWin row segSpec = true ∨
      (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
        ((decide (segSpec.header.seq = twRcvNxt row) &&
            (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
          (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack))) = true)
    (hsyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack_f : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (hce_of : dgCeBit dg = true → c1.agreed.ecn = conn.Ecn.On → ce = true)
    (hce_to : ce = true → dgCeBit dg = true)
    (h2_ack : ∃ step c2a,
      arrive.Conn.arrive_ack_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c1 seg sack sack_len = ok (step, c2a) ∧
      ((step = arrive.Step.Drop ∧
        c2 = { c2a with owes := if c2a.ack_owed then true else c2a.owes }) ∨
       (step = arrive.Step.Go ∧
        ∃ c3 c4 c5 c6,
          alive.Conn.heard
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c2a c2a.now = ok c3 ∧
          (if twInWin row segSpec && (match c3.agreed.stamps with | .On => true | .Off => false)
           then arrive.Conn.note_timestamp
             mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
             mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
             c3 seg = ok c4
           else c4 = c3) ∧
          (let es := if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                        ((seg.flags &&& arrive.CWR) != 0#u8)
                     then { c4.ecn with ece_owed := false } else c4.ecn
           if ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) then
             ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
               (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               ColdMaskSound c5 ∧
               (cm5.val &&& conn.COLD_LIMITED.val) = (c4.cold_mask.val &&& conn.COLD_LIMITED.val)
           else c5 = { c4 with incarnation.ecn := es }) ∧
          arrive.Conn.arrive_text
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c5 seg bytes = ok c6 ∧
          c2 = twOweTail (twInWin row segSpec) seg c6))) :
    TwBranchResult deviceMtu config key row c1 c' now1 inc dg net bytes segSpec offers := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  have hsyn_s : segSpec.header.flags.syn = false := by rw [env.hfl_syn, hsyn_f]
  have hnsyn_seg : segSpec.isSyn = false := env.hseg_isSyn_f hsyn_f
  have hack_fl : segSpec.header.flags.ack = true := by rw [env.hfl_ack, hack_f]
  obtain ⟨step, c2a, haa, hstep_cases⟩ := h2_ack
  obtain ⟨ack, hack_lift, step', c2a', haa', hbad_sp, hgood_sp⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c1 seg sack sack_len env.hc1_st env.hc1_una env.hc1_rxl env.hc1_sh
  rw [haa] at haa'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haa')
  have hack_tn : segSpec.header.ack.toNat = seg.ack.val := by
    rw [env.hack_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.ack.hBounds)]
  have hU_lo : 4294967296 ≤ row.send.una.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have := env.hiss_lo; have := env.hiss_una; omega
  have hM_lt : row.send.max_window.val < 1073741824 := by have := env.hmaxw_le; omega
  have hack_lift_row : seq.lift_seq row.send.una seg.ack = ok ack := by
    rw [← congrArg (fun s => s.una) env.hc1_pres.send]; exact hack_lift
  have hlow_le : TcpEffect.ackLow row ≤ row.send.una.val := TcpEffect.ackLow_le_una row
  have hlow_ge : row.send.una.val - row.send.max_window.val ≤ TcpEffect.ackLow row :=
    TcpEffect.window_low_le_ackLow row
  have hlow_eq : TcpEffect.ackLow c1 = TcpEffect.ackLow row := by
    have hsend : c1.incarnation.send = row.incarnation.send := env.hc1_pres.send
    simp only [TcpEffect.ackLow, hsend,
      show row.incarnation.send.iss.val < row.incarnation.send.una.val from env.hiss_lt_una, ↓reduceIte]
  have hack_act_eq : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (row.send.una.val - TcpEffect.ackLow row) segSpec.header.ack =
      if (ack.val < TcpEffect.ackLow row ∨ ack.val > row.send.una.val)
      then .replyAck else .process := by
    rw [env.hsnd_una, env.hsnd_nxt, ← env.huna_max]
    have hmw := env.hmaxw_le
    have h := ackAction_tw_iff (M := row.send.una.val - TcpEffect.ackLow row) hU_lo env.huna_lim
      (by omega) hack_tn hack_lift_row
    rwa [Nat.sub_sub_self hlow_le] at h
  by_cases hbad_p : ack.val < TcpEffect.ackLow c1 ∨ ack.val > c1.send.max.val
  · -- Bad ACK: `arrive_ack_with` drops it and owes an ACK (or suppresses when zero-len and paced); no timestamp update.
    obtain ⟨rfl, hc2a_eq⟩ := hbad_sp (fun hin => by
      have h2 : TcpEffect.ackLow c1 ≤ ack.val := hin.low
      have h3 : ack.val ≤ c1.send.max.val := hin.high
      omega)
    have hc2_eq : c2 = { c2a with owes := if c2a.ack_owed then true else c2a.owes } := by
      rcases hstep_cases with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · cases h
    have hbad_row : ack.val < TcpEffect.ackLow row ∨ ack.val > row.send.una.val := by
      rw [hlow_eq, env.hc1_pres.send, ← env.huna_max] at hbad_p; exact hbad_p
    have hhasLen_eq : TcpEffect.segHasLen seg = !(segSpec.data.isEmpty && !segSpec.header.flags.fin) := by
      unfold TcpEffect.segHasLen
      have hdata_empty : segSpec.data.isEmpty = decide (seg.text.val = 0) := by
        cases h : segSpec.data <;> simp [env.htxt_s, h]
      rw [hdata_empty, env.hfl_fin, hsyn_f]
      cases hf : ((seg.flags &&& arrive.FIN) != 0#u8) <;> by_cases ht : seg.text.val = 0 <;>
        (simp [UScalar.lt_equiv, ht, hf]; try omega)
    set isEmpty : Bool := !TcpEffect.segHasLen seg
    set suppressed : Bool := isEmpty && TcpEffect.invalidAckWithinPace c1
    set actBad : RxAction := if suppressed then .dropSilent else .replyAck
    have hact_in : actBad = .dropSilent ∨ actBad = .replyAck ∨ actBad = .process := by
      dsimp only [actBad]; cases suppressed <;> simp
    have hact_ne_proc : actBad ≠ .process := by dsimp only [actBad]; cases suppressed <;> decide
    have hwp_cfg : TcpEffect.invalidAckWithinPace c1 =
        TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto now1.val := by
      have hrc1 : c1.incarnation.recv_cold = row.incarnation.recv_cold := env.hc1_pres.recv_cold
      have h := TcpLayerTopInv.invalidAckWithinPace_eq_paced (row := c1) (inc := inc)
        (fun _ rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
        (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
        config.receive_bytes key rfl
      rwa [env.hc1_pres.now] at h
    have hsyns_ne : (ourSyns inc.proto).isEmpty = false := by
      have h := env.hsnd_iss
      cases hs : ourSyns inc.proto with
      | nil =>
        exfalso
        have his : (sndState inc.agreed inc.proto).iss = none :=
          TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hs
        rw [his] at h; cases h
      | cons _ _ => rfl
    have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actBad) := by
      apply hgate
      unfold SyncedActionOk
      rw [env.hreach]
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      have hwp_cfg' := hwp_cfg
      dsimp only [tcpLocalConfigOf] at hwp_cfg'
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, hsyn_s, hack_fl,
        TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.hph_sync,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
        ↓reduceIte, Option.getD_none]
      rw [hack_act_eq]; simp only [hbad_row, ↓reduceIte]
      have hempty_spec : (segSpec.data.isEmpty && !segSpec.header.flags.fin) = isEmpty := by
        dsimp only [isEmpty]; rw [hhasLen_eq, Bool.not_not]
      rw [hsyns_ne]
      simp only [beq_self_eq_true, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_assoc,
        hempty_spec, ← hwp_cfg']
      cases hs : suppressed
      · simp [actBad, suppressed, hs]
      · simp [actBad, suppressed, hs]
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actBad) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]
      rw [env.hpf_eq, beq_eq_false_iff_ne.mpr hact_ne_proc]
      cases hff : segSpec.header.flags.fin
      · simp
      · have hbeq : (some (UInt32.ofNat row.recv.next.val - 1) == some (finSeqOf segSpec)) = false :=
          beq_eq_false_iff_ne.mpr (fun h => hfin_prev hsyn_s hff (Option.some.inj h).symm)
        simp [hbeq]
    have hc2a_frame := TcpEffect.dropBadAckRow_frame c1 seg
    have hc2a_ack_mono : c1.ack_owed = true → c2a.ack_owed = true := by
      rw [hc2a_eq]; exact TcpEffect.dropBadAckRow_ack_mono c1 seg
    have hc2a_ack_nsup : suppressed = false → c2a.ack_owed = true := by
      intro hnsup
      rw [hc2a_eq]
      apply TcpEffect.dropBadAckRow_ack_owed_of_unpaced c1 seg
      cases hl : TcpEffect.segHasLen seg
      · right
        cases hp : TcpEffect.invalidAckWithinPace c1
        · rfl
        · exfalso; simp [suppressed, isEmpty, hl, hp] at hnsup
      · exact Or.inl rfl
    have hc2a_core : TwCoreEq c1 c2a := by
      rw [hc2a_eq, hc2a_frame]
      exact (TwCoreEq.refl c1).with_challenge _ c1.incarnation.challenge _
    have hc2_core : TwCoreEq c1 c2 := by
      rw [hc2_eq]
      exact hc2a_core.with_owes_ack _ c2a.incarnation.ack_owed
    have hc2_owes_mono : c1.owes = true → c2.owes = true := by
      intro ho
      rw [hc2_eq]; dsimp only
      split_ifs
      · rfl
      · rw [hc2a_eq, hc2a_frame]; exact ho
    have hc2_owes_nsup : suppressed = false → c2.owes = true := by
      intro hnsup
      have ha := hc2a_ack_nsup hnsup
      rw [hc2_eq]; simp [ha]
    have hc2_owed_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actBad)]) ≠ [] →
        (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) → RowReadyOrDeferred c2 := by
      cases hs : suppressed
      · exact env.howed_of_owes_true actBad (hc2_owes_nsup hs)
      · have hact_d : actBad = .dropSilent := by simp [actBad, hs]
        rw [hact_d]
        exact env.howed_of_dropSilent (fun h => hc2_owes_mono (env.hc1_step.owes_mono h))
          (by rw [hc2_core.cold_mask]; exact env.hc1_def)
    have hc2_inv : c2.incarnation.recv_cold.invalid_ack_at =
        if isEmpty && !TcpEffect.invalidAckWithinPace c1 then c1.now
        else c1.incarnation.recv_cold.invalid_ack_at := by
      rw [hc2_eq, hc2a_eq]
      exact TcpEffect.dropBadAckRow_invalid_ack_at c1 seg
    refine env.hfinish_stay actBad hact_in (Or.inl hnsyn_seg) (fun h => absurd h hact_ne_proc) hact_ok ?_ (fun h => absurd h hact_ne_proc)
    have hc2_mw : c2.send.max_window = c1.send.max_window := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_ch : c2.challenge = c1.challenge := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_ece : c2.ecn.ece_owed = c1.ecn.ece_owed := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_tsr : c2.ts_recent = c1.ts_recent := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_tsra : c2.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_tim : c2.timers = c1.timers := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_twf : c2.incarnation.tw_at_far = c1.incarnation.tw_at_far := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_kaa : c2.keep_alive_at = c1.keep_alive_at := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    have hc2_uta : c2.user_timeout_at = c1.user_timeout_at := by rw [hc2_eq, hc2a_eq, hc2a_frame]
    exact env.hmk_stay actBad hc2_core
      (by rw [env.hmw_non_proc actBad hact_ne_proc, hc2_mw, env.hc1_pres.send])
      (by rw [hc2_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by rw [hc2_ch, hc2_core.settings, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
      hc2_ece
      (fun hce on hece => by rw [hc2_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actBad hact_ne_proc hce on hece)
      (fun hst tc htc => by
        rw [hc2_core.agreed, env.hc1_pres.agreed] at hst
        have h := env.hts_unchanged actBad hact_ne_proc hst tc htc
        rw [hc2_tsr, hc2_tsra, hc2_core.last_ack_sent, hc2_core.now,
          env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]
        exact h)
      hc2_owes_mono hc2_owed_r (fun h => by rw [hc2_eq]; exact hc2a_ack_mono h)
      (Or.inl (congrArg conn.Timers.retransmit hc2_tim))
      (Or.inl (congrArg conn.Timers.ack hc2_tim))
      (Or.inl (congrArg conn.Timers.persist hc2_tim))
      (by rw [hc2_tim, hc2_twf]; exact env.htw_unchanged actBad (Or.inl hnsyn_seg) hrtw_f)
      ⟨by rw [hc2_tim]; exact env.hc1_idle.1,
       by rw [hc2_kaa]; exact env.hc1_idle.2.1,
       by rw [hc2_uta]; exact env.hc1_idle.2.2.1⟩
      (by rw [hc2_tim]; exact env.hc1_step.wake_eq)
      hact_ne_proc (fun hrep => by
        cases hs : suppressed
        · rw [hc2_eq]; exact hc2a_ack_nsup hs
        · simp [actBad, hs] at hrep)
      (Or.inl (hc2_ch.trans env.hc1_pres.challenge))
      (by
        have hrc1 : c1.incarnation.recv_cold = row.incarnation.recv_cold := env.hc1_pres.recv_cold
        exact TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := c1) (row' := c2) (inc := inc)
          (fun _ rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
          (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
          (by simp [twMkRx, env.hc1_pres.now])
          (fun rb k => by
            have hact_p : (actBad == .process) = false := by
              dsimp only [actBad]; cases suppressed <;> rfl
            have hact_f : (actBad == .reopen || actBad == .replyRst) = false := by
              dsimp only [actBad]; cases suppressed <;> rfl
            have hempty_spec : (segSpec.data.isEmpty && !segSpec.header.flags.fin) = isEmpty := by
              dsimp only [isEmpty]; rw [hhasLen_eq, Bool.not_not]
            have hnot_oow : (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actBad)) = false := by
              rcases hinw_or_zw with h | h
              · simp [h]
              · have hzw_b : TcpProtoSpec.zeroWindowAllowed
                    (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actBad) = true := by
                  unfold TcpProtoSpec.zeroWindowAllowed
                  simpa [twMkRx, Rx.seg, dgArrival, Bool.and_eq_true, Bool.or_eq_true,
                    beq_iff_eq, decide_eq_true_eq] using h
                simp [hzw_b]
            have hvr : (twVerd row c1 seg segSpec == .rejectSendAck) = false := by
              unfold twVerd twVerdW; rw [pawsAccepts]
              cases twInWin row segSpec <;> rfl
            have hvm : (twVerd row c1 seg segSpec == .dropMissingTs) = false := by
              unfold twVerd twVerdW; rw [pawsAccepts]
              cases twInWin row segSpec <;> rfl
            have hreach_rk : ackReach (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto =
                row.send.una.val - TcpEffect.ackLow row := env.hreach
            have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actBad) = isEmpty := by
              have hinit_f : segSpec.isInitialSyn = false := env.hseg_isInitSyn_f hsyn_f
              have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
              simp only [twMkRx, Rx.seg, dgArrival] at hnot_oow
              unfold TcpProtoSpec.invalidAckPaceEligible
              rw [hreach_rk, TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.hph_sync]
              simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hph_nsr, hact_p, hact_f, hrst_s, hvm,
                hinit_f, hvr, hnot_oow, hsyn_s, hack_fl, hsyns_ne, tcpLocalConfigOf,
                Option.getD_none, beq_self_eq_true, reduceCtorEq, Bool.or_true, Bool.true_or,
                Bool.false_or, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
                Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
              rw [hack_act_eq]; simp [hbad_row, Bool.and_assoc, hempty_spec]
            rw [hel]; exact hc2_inv))
  · -- Acceptable ACK (`.process`): heard, note_timestamp, CWR/CE, arrive_text, owes.
    obtain ⟨rfl, maxw', hmaxw_v, hnt_sp, -⟩ := hgood_sp (fun hout => hout ⟨by
      show TcpEffect.ackLow c1 ≤ ack.val
      omega, (by omega : ack.val ≤ c1.send.max.val)⟩)
    rw [TcpEffect.offeredWindow_of_no_syn _ hsyn_f] at hmaxw_v
    have hncond : ¬ (c1.send.una = c1.send.iss ∧ c1.send.una.val < ack.val) := by
      rintro ⟨h, -⟩
      have hlt := env.hiss_lt_una
      rw [env.hc1_pres.send] at h; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    have hc2a_eq := hnt_sp hncond
    obtain ⟨c3, c4, c5, c6, hheard, hts_spec, hce_spec, hatxt, hc2_eq⟩ :
        ∃ c3 c4 c5 c6,
          alive.Conn.heard
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c2a c2a.now = ok c3 ∧
          (if twInWin row segSpec && (match c3.agreed.stamps with | .On => true | .Off => false)
           then arrive.Conn.note_timestamp
             mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
             mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
             c3 seg = ok c4
           else c4 = c3) ∧
          (let es := if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                        ((seg.flags &&& arrive.CWR) != 0#u8)
                     then { c4.ecn with ece_owed := false } else c4.ecn
           if ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) then
             ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
               (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               ColdMaskSound c5 ∧
               (cm5.val &&& conn.COLD_LIMITED.val) = (c4.cold_mask.val &&& conn.COLD_LIMITED.val)
           else c5 = { c4 with incarnation.ecn := es }) ∧
          arrive.Conn.arrive_text
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c5 seg bytes = ok c6 ∧
          c2 = twOweTail (twInWin row segSpec) seg c6 := by
      rcases hstep_cases with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    have hbad_row : ¬ (ack.val < TcpEffect.ackLow row ∨ ack.val > row.send.una.val) := by
      intro h; apply hbad_p
      rw [hlow_eq, env.hc1_pres.send, ← env.huna_max]; exact h
    have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process) := by
      apply hgate
      unfold SyncedActionOk
      rw [env.hreach]
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      have hpr_ne : (RxAction.process == RxAction.replyAck) = false := rfl
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, hsyn_s, hack_fl,
        TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.hph_sync,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
        ↓reduceIte, Option.getD_none]
      rw [hack_act_eq]; simp only [hbad_row, ↓reduceIte, hpr_ne, Bool.false_and, Bool.false_eq_true]
    -- `heard` on the acknowledged row
    obtain ⟨c3', hheard', hc3_form⟩ := heard_tw_go
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c2a now1 (by rw [hc2a_eq]; exact env.hc1_st)
      (by
        rw [hc2a_eq]
        change c1.send.una = c1.send.max
        rw [env.hc1_pres.send]
        exact env.huna_max)
      (by rw [hc2a_eq]; exact env.hc1_idle.1) (by rw [hc2a_eq]; exact env.hc1_step.wake_eq)
    have hc2a_now : c2a.now = now1 := by rw [hc2a_eq]; exact env.hc1_pres.now
    rw [hc2a_now, hheard'] at hheard
    obtain rfl := Result.ok_injective hheard
    subst hc2a_eq
    have hc3W : TwCoreW c1 c3' := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> rfl
    have hc3_f : c3'.agreed = c1.agreed ∧ c3'.recv = c1.recv ∧ c3'.ts_recent = c1.ts_recent ∧
        c3'.recv_cold = c1.recv_cold ∧ c3'.last_ack_sent = c1.last_ack_sent ∧ c3'.now = c1.now ∧
        c3'.send.max_window = maxw' ∧ c3'.challenge = c1.challenge ∧ c3'.ecn = c1.ecn ∧
        c3'.ack_owed = c1.ack_owed ∧ c3'.timers = c1.timers ∧ c3'.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c3'.cold_mask = c1.cold_mask := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc3_idle : c3'.keep_alive_at = seq.FAR ∧ c3'.user_timeout_at = seq.FAR ∧
        (c3'.keep_alive_owed = conn.KeepAlive.No ∨ c3'.keep_alive_owed = row.keep_alive_owed) ∧
        c3'.keep_alive_from.val ≤ now1.val ∧ c3'.last_heard.val ≤ now1.val := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨env.hc1_idle.2.1, env.hc1_idle.2.2.1, env.hc1_idle.2.2.2,
          env.hc1_times.1, env.hc1_times.2.2⟩
      · exact ⟨rfl, rfl, Or.inl rfl, le_refl _, le_refl _⟩
    have hc3_rx : c3'.has_rx_ack_window = true ∧ c3'.last_rx_ack_window = seg.window := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
    have hc3_alive : (c1.idle = conn.Idle.On ∧ c3'.probes_unanswered = 0#u8 ∧ c3'.last_heard = now1 ∧
          c3'.keep_alive_from = now1 ∧ c3'.keep_alive_owed = conn.KeepAlive.No) ∨
        (c1.idle = conn.Idle.Off ∧ c3'.probes_unanswered = c1.probes_unanswered ∧
          c3'.last_heard = c1.last_heard ∧ c3'.keep_alive_from = c1.keep_alive_from ∧
          c3'.keep_alive_owed = c1.keep_alive_owed) := by
      rcases hc3_form with ⟨hid, rfl⟩ | ⟨hid, rfl⟩
      · exact Or.inr ⟨hid, rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨hid, rfl, rfl, rfl, rfl⟩
    obtain ⟨hc3_ag, hc3_recv, hc3_tsr, hc3_rc, hc3_las, hc3_now, hc3_mw, hc3_ch, hc3_ecn, hc3_ao,
      hc3_tim, hc3_tw_far, hc3_cm⟩ := hc3_f
    -- `note_timestamp` on the heard row
    have hT := tw_branch_ack_ts env hrst_f hsyn_f hack_f hc3_ag hc3_recv hc3_tsr hc3_rc hc3_las hc3_now hts_spec
    have hc4W : TwCoreW c1 c4 := hc3W.trans hT.core.toW
    -- CWR, then CE
    dsimp only at hce_spec
    set es : conn.EcnState :=
      if (match c4.agreed.ecn with | .On => true | .Off => false) && ((seg.flags &&& arrive.CWR) != 0#u8)
      then { c4.ecn with ece_owed := false } else c4.ecn with hes_def
    have hes : es.enabled = c4.ecn.enabled ∧ es.reduced_until = c4.ecn.reduced_until ∧
        es.cwr_owed = c4.ecn.cwr_owed ∧ es.timer_hold = c4.ecn.timer_hold := by
      rw [hes_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hes_ece : es.ece_owed = true → c4.ecn.ece_owed = true := by
      rw [hes_def]; split_ifs
      · intro h; cases h
      · exact id
    have hc4_ece : c4.ecn.ece_owed = c1.ecn.ece_owed := hT.ece.trans (congrArg conn.EcnState.ece_owed hc3_ecn)
    have hc5_all : TwCoreW c1 c5 ∧ c5.send.max_window = maxw' ∧ c5.challenge = c1.challenge ∧
        c5.ts_recent = c4.ts_recent ∧ c5.recv_cold = c4.recv_cold ∧ c5.last_ack_sent = c4.last_ack_sent ∧
        c5.agreed = c4.agreed ∧ c5.now = c4.now ∧
        c5.ack_owed = c1.ack_owed ∧ c5.timers = c1.timers ∧ c5.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c5.keep_alive_at = seq.FAR ∧ c5.user_timeout_at = seq.FAR ∧
        (c5.keep_alive_owed = conn.KeepAlive.No ∨ c5.keep_alive_owed = row.keep_alive_owed) ∧
        c5.keep_alive_from.val ≤ now1.val ∧ c5.last_heard.val ≤ now1.val ∧
        (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound c5 ∧
        ((twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process).d.ceHonored = false → row.agreed.ecn = conn.Ecn.On → 
          eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process)]) = true →
          c5.ecn.ece_owed = true) ∧
        (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) = true → c5.ecn.ece_owed = true) ∧
        c5.has_rx_ack_window = c4.has_rx_ack_window ∧ c5.last_rx_ack_window = c4.last_rx_ack_window ∧
        c5.probes_unanswered = c4.probes_unanswered ∧ c5.last_heard = c4.last_heard ∧
        c5.keep_alive_from = c4.keep_alive_from ∧ c5.keep_alive_owed = c4.keep_alive_owed ∧
        c5.ecn.ece_owed = (if (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false)) = true
          then true else es.ece_owed) ∧
        (c5.cold_mask.val &&& conn.COLD_LIMITED.val) = (c1.cold_mask.val &&& conn.COLD_LIMITED.val) := by
      have hW45 : ∀ (cm : U8) (e : conn.EcnState), e.enabled = c4.ecn.enabled →
          e.reduced_until = c4.ecn.reduced_until → e.cwr_owed = c4.ecn.cwr_owed →
          e.timer_hold = c4.ecn.timer_hold →
          TwCoreW c4 ({ c4 with incarnation.cold_mask := cm, incarnation.ecn := e } : conn.Conn Bf Rn) :=
        fun _ _ h1 h2 h3 h4 => by
          constructor <;> first | rfl | assumption
      have hidle4 := hT.kaa
      have hcm4 : c4.cold_mask = c1.cold_mask := hT.core.cold_mask.trans hc3_cm
      have hrest : ∀ (cm : U8) (e : conn.EcnState), e.enabled = c4.ecn.enabled →
          e.reduced_until = c4.ecn.reduced_until → e.cwr_owed = c4.ecn.cwr_owed →
          e.timer_hold = c4.ecn.timer_hold →
          let c5' : conn.Conn Bf Rn := { c4 with incarnation.cold_mask := cm, incarnation.ecn := e }
          TwCoreW c1 c5' ∧ c5'.send.max_window = maxw' ∧ c5'.challenge = c1.challenge ∧
          c5'.ts_recent = c4.ts_recent ∧ c5'.recv_cold = c4.recv_cold ∧
          c5'.last_ack_sent = c4.last_ack_sent ∧ c5'.agreed = c4.agreed ∧ c5'.now = c4.now ∧
          c5'.ack_owed = c1.ack_owed ∧ c5'.timers = c1.timers ∧
          c5'.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
          c5'.keep_alive_at = seq.FAR ∧ c5'.user_timeout_at = seq.FAR ∧
          (c5'.keep_alive_owed = conn.KeepAlive.No ∨ c5'.keep_alive_owed = row.keep_alive_owed) ∧
          c5'.keep_alive_from.val ≤ now1.val ∧ c5'.last_heard.val ≤ now1.val := by
        intro cm e h1 h2 h3 h4
        refine ⟨hc4W.trans (hW45 cm e h1 h2 h3 h4), hT.mw.trans hc3_mw, hT.ch.trans hc3_ch,
          rfl, rfl, rfl, rfl, rfl, hT.ao.trans hc3_ao, hT.tim.trans hc3_tim,
          hT.twf.trans hc3_tw_far,
          hT.kaa.trans hc3_idle.1, hT.uta.trans hc3_idle.2.1,
          hc3_idle.2.2.1.imp ((hT.core.keep_alive_owed).trans ·) ((hT.core.keep_alive_owed).trans ·),
          by dsimp only; rw [hT.core.keep_alive_from]; exact hc3_idle.2.2.2.1,
          by dsimp only; rw [hT.core.last_heard]; exact hc3_idle.2.2.2.2⟩
      by_cases hce_on : (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false)) = true
      · simp only [hce_on, ↓reduceIte] at hce_spec
        obtain ⟨cm5, hc5_eq, hdef5, hsound5, hlim5⟩ := hce_spec
        subst hc5_eq
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ :=
          hrest cm5 { es with ece_owed := true } hes.1 hes.2.1 hes.2.2.1 hes.2.2.2
        exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
          by rw [hdef5, hcm4], hsound5, fun _ _ _ => rfl, fun _ => rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, by simp only [hce_on, ↓reduceIte], by rw [← hcm4]; exact hlim5⟩
      · simp only [hce_on, Bool.false_eq_true, ↓reduceIte] at hce_spec
        subst hce_spec
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ :=
          hrest c4.cold_mask es hes.1 hes.2.1 hes.2.2.1 hes.2.2.2
        have hmono : es.ece_owed = true → c1.ecn.ece_owed = true := fun h => hc4_ece.symm.trans (hes_ece h)
        refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
          by exact hcm4 ▸ rfl, coldMaskSound_of_coreW env.hc1_sound r1 hcm4 hmono, ?_,
          fun h => absurd h hce_on, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [hce_on, Bool.false_eq_true, ↓reduceIte],
          by rw [← hcm4]⟩
        intro hce_f on hece
        rw [eceOn_snoc_received] at hece
        dsimp only [twMkRx, Rx.seg, dgArrival] at hce_f hece
        simp only [hce_f, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true, env.hfl_cwr] at hece
        cases hcwr : ((seg.flags &&& arrive.CWR) != 0#u8)
        · simp only [hcwr, Bool.false_eq_true, ↓reduceIte] at hece
          rw [hes_def]; simp only [hcwr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hc4_ece, env.hc1_pres.ecn_ece]; exact env.hecn_ece0 on hece
        · simp only [hcwr, ↓reduceIte] at hece; cases hece
    obtain ⟨hc5W, hc5_mw, hc5_ch, hc5_tsr, hc5_rc, hc5_las, hc5_ag, hc5_now, hc5_ao, hc5_tim, hc5_twf,
      hc5_kaa, hc5_uta, hc5_kao, hc5_kf, hc5_lh, hc5_def, hc5_sound, hc5_ece_imp, hc5_ce,
      hc5_hr, hc5_lr, hc5_pr, hc5_lh', hc5_kf', hc5_ko', hc5_ece, hc5_lim⟩ := hc5_all
    have hag4 : c4.agreed = row.agreed := hT.core.agreed.trans (hc3_ag.trans env.hc1_pres.agreed)
    have hc2_rx : ∀ c2' : conn.Conn Bf Rn, c2'.has_rx_ack_window = c5.has_rx_ack_window →
        c2'.last_rx_ack_window = c5.last_rx_ack_window →
        (RxAction.process = .process ∧ segSpec.header.flags.ack = true ∧ c2'.has_rx_ack_window = true ∧
          UInt16.ofNat c2'.last_rx_ack_window.val = segSpec.header.window) ∨
        (RxAction.process ≠ .process ∧ c2'.has_rx_ack_window = c1.has_rx_ack_window ∧
          c2'.last_rx_ack_window = c1.last_rx_ack_window) := by
      intro c2' h1 h2
      refine Or.inl ⟨rfl, hack_fl, by rw [h1, hc5_hr, hT.core.has_rx_ack_window, hc3_rx.1], ?_⟩
      rw [h2, hc5_lr, hT.core.last_rx_ack_window, hc3_rx.2, env.hwin_s]
    have hc2_alive : ∀ c2' : conn.Conn Bf Rn, c2'.probes_unanswered = c5.probes_unanswered →
        c2'.last_heard = c5.last_heard → c2'.keep_alive_from = c5.keep_alive_from →
        c2'.keep_alive_owed = c5.keep_alive_owed →
        (RxAction.process = .process ∧ c1.idle = conn.Idle.On ∧ c2'.probes_unanswered = 0#u8 ∧
          c2'.last_heard = now1 ∧ c2'.keep_alive_from = now1 ∧ c2'.keep_alive_owed = conn.KeepAlive.No) ∨
        ((RxAction.process = .process → c1.idle = conn.Idle.Off) ∧
          c2'.probes_unanswered = c1.probes_unanswered ∧ c2'.last_heard = c1.last_heard ∧
          c2'.keep_alive_from = c1.keep_alive_from ∧ c2'.keep_alive_owed = c1.keep_alive_owed) := by
      intro c2' h1 h2 h3 h4
      rw [h1, h2, h3, h4, hc5_pr, hc5_lh', hc5_kf', hc5_ko', hT.core.probes_unanswered,
        hT.core.last_heard, hT.core.keep_alive_from, hT.core.keep_alive_owed]
      rcases hc3_alive with ⟨hid, a1, a2, a3, a4⟩ | ⟨hid, a1, a2, a3, a4⟩
      · exact Or.inl ⟨rfl, hid, a1, a2, a3, a4⟩
      · exact Or.inr ⟨fun _ => hid, a1, a2, a3, a4⟩
    have hc2_ecn : ∀ c2' : conn.Conn Bf Rn, c2'.ecn.ece_owed = c5.ecn.ece_owed →
        (twCeHon row dg segSpec .process = true ∧ c2'.ecn.ece_owed = true) ∨
        (twCeHon row dg segSpec .process = false ∧ RxAction.process = .process ∧
          segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On ∧ c2'.ecn.ece_owed = false) ∨
        (twCeHon row dg segSpec .process = false ∧
          ¬ (RxAction.process = .process ∧ segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
          c2'.ecn.ece_owed = c1.ecn.ece_owed) := by
      intro c2' he
      rw [he]
      exact tw_go_ecn (fun hd he' => hce_of hd (by rw [env.hc1_pres.agreed]; exact he')) hce_to hrst_s env.hfl_cwr
        hag4 hc4_ece hc5_ece
    have hc5_st : c5.state = conn.State.TimeWait := hc5W.state.trans env.hc1_st
    have hc4_inv : c4.incarnation.recv_cold.invalid_ack_at = c3'.incarnation.recv_cold.invalid_ack_at := by
      split_ifs at hts_spec
      · exact (TcpEffect.note_timestamp_invalid_ack_at _ _ _ _ hts_spec).1
      · rw [hts_spec]
    have hc5_inv : c5.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at :=
      (congrArg conn.RecvCold.invalid_ack_at hc5_rc).trans
        (hc4_inv.trans
          ((congrArg conn.RecvCold.invalid_ack_at hc3_rc).trans
            (congrArg conn.RecvCold.invalid_ack_at env.hc1_pres.recv_cold)))
    have hc5_rfin : c5.recv.fin = true := by rw [hc5W.recv]; exact env.hc1_rfin
    have hc5_rxl : c5.recv.next.val < seq.LIMIT.val := by rw [hc5W.recv]; exact env.hc1_rxl
    obtain ⟨c6', hatxt', hfin_t, hfin_f⟩ := arrive_text_tw_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 seg bytes hc5_st hc5_rfin hc5_rxl
    rw [hatxt] at hatxt'; obtain rfl := Result.ok_injective hatxt'
    have hmw_proc_eq : maxw'.val = (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process)])).maxWnd := by
      have hst := sndState_snoc_tw (x := twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process)
        (by rw [env.hsnd_iss]; rfl) env.huna_nxt_p (Or.inl (env.hseg_isInitSyn_f hsyn_f))
      rw [hst.2.2.2.2]
      dsimp only [twMkRx, Rx.seg, dgArrival]
      simp only [beq_self_eq_true, hack_fl, Bool.true_and, ↓reduceIte]
      rw [env.hsnd_mw, env.hsnd_sh_eq, env.hag_snd]
      unfold peerWindow
      have hwin_tn : segSpec.header.window.toNat = seg.window.val := by
        rw [env.hwin_s, UInt16.toNat_ofNat_of_lt' (by
          have hb := seg.window.hBounds; simp [UScalarTy.numBits] at hb; omega)]
      have rawAgreed : c1.incarnation.agreed = row.incarnation.agreed := env.hc1_pres.agreed
      have rawSend : c1.incarnation.send = row.incarnation.send := env.hc1_pres.send
      rw [hwin_tn, hmaxw_v, rawAgreed, rawSend]
      simp only [hnsyn_seg, Bool.false_eq_true, ↓reduceIte, Nat.max_comm]
    have hmw_proc_le : maxw'.val ≤ 1073725440 := by
      have rawAgreed : c1.incarnation.agreed = row.incarnation.agreed := env.hc1_pres.agreed
      have rawSend : c1.incarnation.send = row.incarnation.send := env.hc1_pres.send
      rw [hmaxw_v, rawAgreed, rawSend]
      have hw_le : seg.window.val ≤ 65535 := by
        have hb := seg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
      have hpow : 2 ^ row.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.hsh_snd
      have hprod : seg.window.val * 2 ^ row.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
        Nat.mul_le_mul hw_le hpow
      exact Nat.max_le.mpr ⟨by exact hprod, env.hmaxw_le⟩
    have hts5 : c5.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process)]) = some tc →
          tc.st.tsRecent = UInt32.ofNat c5.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat c5.last_ack_sent.val ∧
          tc.lastRecordMs = c5.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c5.now.val - c5.recv_cold.ts_recent_at.val) := by
      rw [hc5_ag, hc5_tsr, hc5_las, hc5_rc, hc5_now]; exact hT.ts
    -- `arrive_open_general_with` owes on every TIME-WAIT row (our FIN is sent); an
    -- unacceptable segment (the zero-window allowance), with length or without, also owes an ACK.
    have hc6_st : c6.state = conn.State.TimeWait := by
      cases hfb : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rw [hfin_f hfb]; exact hc5_st
      · obtain ⟨tm, hc6_eq, -⟩ := hfin_t hfb
        rw [hc6_eq]
    have hc6_fin : c6.send.fin = c1.send.fin := by
      have h5 : c5.send.fin = c1.send.fin := hc5W.send_fin
      cases hfb : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rw [hfin_f hfb]; exact h5
      · obtain ⟨tm, hc6_eq, -⟩ := hfin_t hfb
        rw [hc6_eq]; exact h5
    obtain ⟨at1, hat1⟩ := env.hc1_fin
    obtain ⟨ao7, at7, hT7, hao7, hao7b, hao7w, hat7⟩ := twOweTail_tw (twInWin row segSpec) seg hc6_st
      (hc6_fin.trans hat1)
    have hc2_eq' : c2 = { c6 with
        owes := true
        incarnation.ack_owed := ao7
        incarnation.recv_cold.invalid_ack_at := at7 } := hc2_eq.trans hT7
    have hc6_inv : c6.incarnation.recv_cold.invalid_ack_at =
          c1.incarnation.recv_cold.invalid_ack_at ∧ c6.now = c1.now := by
      have h5 : c5.incarnation.recv_cold.invalid_ack_at = c1.incarnation.recv_cold.invalid_ack_at :=
        hc5_inv.trans (congrArg conn.RecvCold.invalid_ack_at env.hc1_pres.recv_cold).symm
      cases hfb : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rw [hfin_f hfb]; exact ⟨h5, hc5W.now⟩
      · obtain ⟨tm, hc6_eq, -⟩ := hfin_t hfb
        rw [hc6_eq]; exact ⟨h5, hc5W.now⟩
    -- the log withheld the reply exactly when the native pacing did
    have hpaced := twReplyPaced_eq (row := row) pawsAccepts hsyn_f env.htext_le env.htxt_s
      env.hfl_fin hc6_inv.1 hc6_inv.2
    have hheld := twMkRx_replyWithheld row c1 now1 inc dg net bytes seg segSpec rs offers
    have hinv7 : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed
            (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process)]) with
        | none => c2.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => c2.incarnation.recv_cold.invalid_ack_at.val = t := by
      have hrc1 : c1.incarnation.recv_cold = row.incarnation.recv_cold := env.hc1_pres.recv_cold
      refine TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := c1) (row' := c2) (inc := inc)
        (fun _ rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
        (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
        (by simp [twMkRx, env.hc1_pres.now]) (fun rb k => ?_)
      rw [TcpLayerPacedLog.eligible_process (Or.inr env.hph_sync) rfl, hc2_eq']
      show at7 = _
      rw [hat7, TcpLayerReplyPaced.replyStamp_eq,
        twLen_zero hsyn_f env.htext_le env.htxt_s env.hfl_fin, hc6_inv.1, hc6_inv.2]
      have within : TcpEffect.invalidAckWithinPace c6 = TcpEffect.invalidAckWithinPace c1 := by
        unfold TcpEffect.invalidAckWithinPace
        rw [hc6_inv.1, hc6_inv.2]
      rw [within]
      have empty : zeroWindowEmptyAck (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process) =
          (!twInWin row segSpec && (segSpec.data.isEmpty && !segSpec.header.flags.fin)) := by
        show (RxAction.process == .process && twVerd row c1 seg segSpec == .outsideWindow &&
          segSpec.data.isEmpty && !segSpec.header.flags.fin) = _
        unfold twVerd twVerdW
        rw [pawsAccepts]
        cases twInWin row segSpec <;> simp
      rw [empty]
    have hhon : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process).d.ceHonored = true →
        c5.ecn.ece_owed = true := by
      intro hh
      dsimp only [twMkRx, twCeHon] at hh
      simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨⟨⟨hce_dg, -⟩, hecn⟩, -⟩, inWindow⟩ := hh
      have hecn1 : c1.agreed.ecn = conn.Ecn.On := by
        rw [env.hc1_pres.agreed]; revert hecn; cases row.agreed.ecn <;> simp
      apply hc5_ce
      have hc4_ag : c4.agreed = c1.agreed := hT.core.agreed.trans hc3_ag
      rw [hc4_ag, hecn1, hce_of hce_dg hecn1, inWindow]; rfl
    refine env.hfinish_stay .process (Or.inr (Or.inr rfl)) (Or.inl hnsyn_seg) (fun _ => hrst_s) hact_ok ?_
      (fun _ hh => by
        rw [hc2_eq']
        cases hfb : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rw [hfin_f hfb]; exact hhon hh
        · obtain ⟨tm, hc6_eq, -⟩ := hfin_t hfb
          rw [hc6_eq]; exact hhon hh)
    cases hfin_f_b : ((seg.flags &&& arrive.FIN) != 0#u8)
    · have hc6_eq : c6 = c5 := hfin_f hfin_f_b
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [env.hfl_fin, hfin_f_b]; rfl
      subst hc6_eq
      subst hc2_eq'
      have hW : TwCoreW c6 ({ c6 with
          owes := true
          incarnation.ack_owed := ao7
          incarnation.recv_cold.invalid_ack_at := at7 } : conn.Conn Bf Rn) :=
        (((TwCoreEq.refl c6).with_owes_ack true ao7).with_invalid_ack_at at7).toW
      exact tw_mk_stay_gen env.hc1_pres env.hc1_step env.hc1_reset env.hc1_def
        env.hc1_times.2.1 (hc5W.trans hW) hc5_def hc5_lim
        (coldMaskSound_of_coreW hc5_sound hW rfl id) hc5_kao ⟨hc5_kf, hc5_lh⟩
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_eq)
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_le)
        (by
          dsimp only
          rw [hc5_ch, env.hc1_pres.challenge, hc5W.settings, env.hc1_pres.settings]
          exact env.hch_le0)
        hc5_ece_imp hts5
        (fun _ => rfl) (env.howed_of_owes_true .process rfl)
        (fun h => by dsimp only; exact hao7 (hc5_ao.trans h))
        (Or.inl (congrArg conn.Timers.retransmit hc5_tim))
        (Or.inl (congrArg conn.Timers.ack hc5_tim))
        (Or.inl (congrArg conn.Timers.persist hc5_tim))
        (by dsimp only; rw [hc5_tim, hc5_twf]; exact env.htw_unchanged .process (Or.inl hnsyn_seg) hrtw_f)
        ⟨by dsimp only; rw [hc5_tim]; exact env.hc1_idle.1, hc5_kaa, hc5_uta⟩
        (by dsimp only; rw [hc5_tim]; exact env.hc1_step.wake_eq)
        (hc2_rx _ rfl rfl) (hc2_alive _ rfl rfl rfl rfl) (fun h => by cases h)
        (fun _ hv answered => hao7b (by
          have hinw : twInWin row segSpec = false := by
            change twVerd row c1 seg segSpec = .outsideWindow at hv
            unfold twVerd twVerdW at hv; split_ifs at hv
            simp_all
          exact hinw) (hpaced.trans (hheld.symm.trans answered)))
        (fun held owed => by
          have kept := hao7w (hpaced.trans (hheld.symm.trans held))
          exact hc5_ao.symm.trans (kept.symm.trans owed))
        (hc2_ecn _ rfl)
        (Or.inl (by dsimp only; rw [hc5_ch]; exact env.hc1_pres.challenge))
        hinv7
    · obtain ⟨tm, hc6_eq, htm1, htm2, htm3, htm4, htm5, htm6⟩ := hfin_t hfin_f_b
      have hc5_now1 : c5.now = now1 := hc5W.now.trans env.hc1_pres.now
      rw [hc5_now1] at htm5
      have hrtw_t : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process) = true := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [env.hfl_fin, hfin_f_b, hrst_s]; rfl
      obtain ⟨htw_ex', hwk'⟩ := env.htw_restarted .process tm (Or.inl hnsyn_seg) hrtw_t
        htm1 htm2 htm3 htm4 htm5 htm6
      have hao7_t : ao7 = true := hao7 (by rw [hc6_eq])
      have hnot_held : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process).replyWithheld = false := by
        rw [hheld]
        unfold twReplyPaced
        rw [env.hfl_fin, hfin_f_b]
        simp
      subst hao7_t
      subst hc2_eq'; subst hc6_eq
      have hW := ((((TwCoreEq.refl c5).with_tw_fin hc5_st tm
        (decide (c5.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val))).with_owes_ack true true).with_invalid_ack_at at7).toW
      exact tw_mk_stay_gen env.hc1_pres env.hc1_step env.hc1_reset env.hc1_def
        env.hc1_times.2.1 (hc5W.trans hW) hc5_def hc5_lim
        (coldMaskSound_of_coreW hc5_sound hW rfl id) hc5_kao ⟨hc5_kf, hc5_lh⟩
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_eq)
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_le)
        (by
          dsimp only
          rw [hc5_ch, env.hc1_pres.challenge, hc5W.settings, env.hc1_pres.settings]
          exact env.hch_le0)
        hc5_ece_imp hts5
        (fun _ => rfl) (env.howed_of_owes_true .process rfl) (fun _ => rfl)
        (Or.inr htm1) (Or.inr ⟨htm2, rfl, rfl⟩) (Or.inr htm3)
        (by dsimp only; rw [hc5_now1]; exact htw_ex') ⟨htm4, rfl, rfl⟩ hwk'
        (hc2_rx _ rfl rfl) (hc2_alive _ rfl rfl rfl rfl) (fun h => by cases h) (fun _ _ _ => rfl)
        (fun held => by rw [hnot_held] at held; cases held)
        (hc2_ecn _ rfl)
        (Or.inl (by dsimp only; rw [hc5_ch]; exact env.hc1_pres.challenge))
        hinv7

end TcpLayerTopCloseArriveTwClassify
