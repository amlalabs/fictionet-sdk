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
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsSnocReopen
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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveAckWith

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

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
    (outTime : row.outstanding_since.val ≤ row.now.val)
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
    (ece : eceOn inc.proto = true → row.ecn.ece_owed = true)
    (invalidate : InvalidateOk inc.agreed inc.proto x)
    (timestamp : row.agreed.stamps = .On →
      ∃ c, tsState inc.agreed inc.proto = some c ∧ c.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        c.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧ c.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (c.st.tsRecentValid = false → tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val))
    (invSync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb k) inc.agreed (inc.proto ++ [.received x]) with
      | none => ticked.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => ticked.incarnation.recv_cold.invalid_ack_at.val = t) :
    TwStayRel row ticked now inc x := by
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
    (fun _ seen => by rw [step.pres.ecn_ece]; exact ece (eceKept ▸ seen))
    ts id ready id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) waiting
    ⟨idle'.1, idle'.2.1, idle'.2.2.1⟩ step.wake_eq
    (Or.inr ⟨notProcess, rfl, rfl⟩)
    (Or.inr ⟨fun process => (notProcess process).elim, rfl, rfl, rfl, rfl⟩)
    (fun reply => by rw [silent] at reply; cases reply)
    (fun process _ => (notProcess process).elim)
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

private theorem tw_branch_ack_go
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) act →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act))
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
          c2 = twOweTail (twInWin row segSpec) c6))) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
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
    unfold TcpEffect.ackLow; rw [hsend]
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
        TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto now1.val := by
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
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actBad) := by
      apply hgate
      unfold SyncedActionOk
      rw [env.hreach]
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      have hwp_cfg' := hwp_cfg
      dsimp only [tcpLocalConfigOf] at hwp_cfg'
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, hsyn_s, hack_fl,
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
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actBad) = false := by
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
    have hc2_owed_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actBad)]) ≠ [] →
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
      (fun hce hece => by rw [hc2_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actBad hact_ne_proc hce hece)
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
            have hact_f : (actBad == .process || actBad == .reopen || actBad == .replyRst) = false := by
              dsimp only [actBad]; cases suppressed <;> rfl
            have hempty_spec : (segSpec.data.isEmpty && !segSpec.header.flags.fin) = isEmpty := by
              dsimp only [isEmpty]; rw [hhasLen_eq, Bool.not_not]
            have hnot_oow : (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actBad)) = false := by
              rcases hinw_or_zw with h | h
              · simp [h]
              · have hzw_b : TcpProtoSpec.zeroWindowAllowed
                    (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actBad) = true := by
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
            have hreach_rk : ackReach (tcpLocalConfigOf rb k) inc.agreed inc.proto =
                row.send.una.val - TcpEffect.ackLow row := env.hreach
            have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb k) inc.agreed inc.proto
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actBad) = isEmpty := by
              have hinit_f : segSpec.isInitialSyn = false := env.hseg_isInitSyn_f hsyn_f
              have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
              simp only [twMkRx, Rx.seg, dgArrival] at hnot_oow
              unfold TcpProtoSpec.invalidAckPaceEligible
              rw [hreach_rk]
              simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hph_nsr, hact_f, hrst_s, hvm,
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
          c2 = twOweTail (twInWin row segSpec) c6 := by
      rcases hstep_cases with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    have hbad_row : ¬ (ack.val < TcpEffect.ackLow row ∨ ack.val > row.send.una.val) := by
      intro h; apply hbad_p
      rw [hlow_eq, env.hc1_pres.send, ← env.huna_max]; exact h
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) := by
      apply hgate
      unfold SyncedActionOk
      rw [env.hreach]
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      have hpr_ne : (RxAction.process == RxAction.replyAck) = false := rfl
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, hsyn_s, hack_fl,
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
        ((twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process).d.ceHonored = false →
          eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)]) = true →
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
          by rw [hdef5, hcm4], hsound5, fun _ _ => rfl, fun _ => rfl,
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
        intro hce_f hece
        rw [eceOn_snoc_received] at hece
        dsimp only [twMkRx, Rx.seg, dgArrival] at hce_f hece
        simp only [hce_f, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true, env.hfl_cwr] at hece
        cases hcwr : ((seg.flags &&& arrive.CWR) != 0#u8)
        · simp only [hcwr, Bool.false_eq_true, ↓reduceIte] at hece
          rw [hes_def]; simp only [hcwr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hc4_ece, env.hc1_pres.ecn_ece]; exact env.hecn_ece0 hece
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
    have hmw_proc_eq : maxw'.val = (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)])).maxWnd := by
      have hst := sndState_snoc_tw (x := twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)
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
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)]) = some tc →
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
    obtain ⟨ao7, hT7, hao7, hao7b⟩ := twOweTail_tw (twInWin row segSpec) hc6_st
      (hc6_fin.trans hat1)
    have hc2_eq' : c2 = { c6 with owes := true, incarnation.ack_owed := ao7 } := hc2_eq.trans hT7
    have hhon : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process).d.ceHonored = true →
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
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [env.hfl_fin, hfin_f_b]; rfl
      subst hc6_eq
      subst hc2_eq'
      have hW : TwCoreW c6 ({ c6 with owes := true, incarnation.ack_owed := ao7 } : conn.Conn Bf Rn) :=
        ((TwCoreEq.refl c6).with_owes_ack true ao7).toW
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
        (fun _ hv => hao7b (by
          have hinw : twInWin row segSpec = false := by
            change twVerd row c1 seg segSpec = .outsideWindow at hv
            unfold twVerd twVerdW at hv; split_ifs at hv
            simp_all
          exact hinw))
        (hc2_ecn _ rfl)
        (Or.inl (by dsimp only; rw [hc5_ch]; exact env.hc1_pres.challenge))
        (fun rb k => by
          rw [TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
          have hel := TcpLayerTopInv.invalidAckPaceEligible_of_process (tcpLocalConfigOf rb k)
            inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) rfl
          simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte]
          change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb k) inc.agreed inc.proto with
            | none => c6.incarnation.recv_cold.invalid_ack_at = seq.FAR
            | some t => c6.incarnation.recv_cold.invalid_ack_at.val = t
          rw [hc5_inv]; exact env.hinv_sync rb k)
    · obtain ⟨tm, hc6_eq, htm1, htm2, htm3, htm4, htm5, htm6⟩ := hfin_t hfin_f_b
      have hc5_now1 : c5.now = now1 := hc5W.now.trans env.hc1_pres.now
      rw [hc5_now1] at htm5
      have hrtw_t : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) = true := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [env.hfl_fin, hfin_f_b, hrst_s]; rfl
      obtain ⟨htw_ex', hwk'⟩ := env.htw_restarted .process tm (Or.inl hnsyn_seg) hrtw_t
        htm1 htm2 htm3 htm4 htm5 htm6
      have hao7_t : ao7 = true := hao7 (by rw [hc6_eq])
      subst hao7_t
      subst hc2_eq'; subst hc6_eq
      have hW := (((TwCoreEq.refl c5).with_tw_fin hc5_st tm
        (decide (c5.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val))).with_owes_ack true true).toW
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
        (hc2_rx _ rfl rfl) (hc2_alive _ rfl rfl rfl rfl) (fun h => by cases h) (fun _ _ => rfl)
        (hc2_ecn _ rfl)
        (Or.inl (by dsimp only; rw [hc5_ch]; exact env.hc1_pres.challenge))
        (fun rb k => by
          rw [TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
          have hel := TcpLayerTopInv.invalidAckPaceEligible_of_process (tcpLocalConfigOf rb k)
            inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) rfl
          simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte]
          change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb k) inc.agreed inc.proto with
            | none => c5.incarnation.recv_cold.invalid_ack_at = seq.FAR
            | some t => c5.incarnation.recv_cold.invalid_ack_at.val = t
          rw [hc5_inv]; exact env.hinv_sync rb k)

private theorem tw_branch_ack
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) act →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act))
    (hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
      finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (pawsAccepts : twPawsBool c1 seg = false)
    (hinw_or_zw : twInWin row segSpec = true ∨
      (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
        ((decide (segSpec.header.seq = twRcvNxt row) &&
            (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
          (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack))) = true)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (hce_of : dgCeBit dg = true → c1.agreed.ecn = conn.Ecn.On → ce = true)
    (hce_to : ce = true → dgCeBit dg = true)
    (h2_syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true →
      arrive.Conn.arrive_open_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c1 seg = ok c2)
    (h2_noack : ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = false → c2 = c1)
    (h2_ack : ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2a,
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
            c2 = twOweTail (twInWin row segSpec) c6))) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  have hts_c1 : ∀ act, act ≠ .process → c1.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c1.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c1.last_ack_sent.val ∧
        tc.lastRecordMs = c1.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c1.now.val - c1.recv_cold.ts_recent_at.val) := by
    intro act hact hst tc htc
    rw [env.hc1_pres.agreed] at hst
    rw [env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]
    exact tw_ts_non_proc env act hact hst tc htc
  cases hsyn_f : ((seg.flags &&& arrive.SYN) != 0#u8)
  · have hsyn_s : segSpec.header.flags.syn = false := by rw [env.hfl_syn, hsyn_f]
    have hnsyn_seg : segSpec.isSyn = false := env.hseg_isSyn_f hsyn_f
    cases hack_f : ((seg.flags &&& arrive.ACK) != 0#u8)
    · -- `rst = false, syn = false, ack = false` → `.dropSilent`
      have hack_s : segSpec.header.flags.ack = false := by rw [env.hfl_ack, hack_f]
      have hc2_eq : c2 = c1 := h2_noack hsyn_f hack_f
      have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) := by
        apply hgate
        unfold SyncedActionOk
        simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, hsyn_s, hack_s,
          Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true, ↓reduceIte]
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx]; simp
      refine env.hfinish_stay .dropSilent (Or.inl rfl) (Or.inl hnsyn_seg) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
      subst c2
      exact env.hmk_stay .dropSilent (TwCoreEq.refl c1)
        (by rw [env.hmw_non_proc .dropSilent (by decide), env.hc1_pres.send])
        (by rw [env.hc1_pres.send]; exact env.hmaxw_le)
        (by rw [env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        rfl
        (fun hce' hece => by rw [env.hc1_pres.ecn_ece]; exact env.hece_non_proc .dropSilent (by decide) hce' hece)
        (hts_c1 .dropSilent (by decide)) id
        (env.howed_of_dropSilent (fun h => env.hc1_step.owes_mono h) env.hc1_def)
        id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (env.htw_unchanged .dropSilent (Or.inl hnsyn_seg) hrtw_f)
        ⟨env.hc1_idle.1, env.hc1_idle.2.1, env.hc1_idle.2.2.1⟩
        env.hc1_step.wake_eq
        (by decide) (fun h => by cases h)
        (Or.inl env.hc1_pres.challenge)
        (fun rb k => by
          have hnot_oow : (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
              (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent)) = false := by
            rcases hinw_or_zw with h | h
            · simp [h]
            · have hzw_b : TcpProtoSpec.zeroWindowAllowed
                  (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) = true := by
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
          have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb k) inc.agreed inc.proto
              (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) = false := by
            have hact_f : (RxAction.dropSilent == .process || RxAction.dropSilent == .reopen ||
                RxAction.dropSilent == .replyRst) = false := rfl
            have hinit_f : segSpec.isInitialSyn = false := env.hseg_isInitSyn_f hsyn_f
            unfold TcpProtoSpec.invalidAckPaceEligible
            dsimp only
            change (if !(phase inc.agreed inc.proto == Phase.synReceived || phase inc.agreed inc.proto == Phase.synchronized) then false
              else if RxAction.dropSilent == .process || RxAction.dropSilent == .reopen || RxAction.dropSilent == .replyRst then false
              else if segSpec.header.flags.rst then _
              else if twVerd row c1 seg segSpec == .dropMissingTs then false
              else if timeWait inc.agreed inc.proto && segSpec.isInitialSyn && (tcpLocalConfigOf rb k).rfc6191 &&
                  !rfc6191Honor row.settings.offer_timestamps inc.agreed inc.proto segSpec &&
                  RxAction.dropSilent == .dropSilent && !twChallengeSuppressed row c1 seg segSpec .dropSilent then false
              else if twVerd row c1 seg segSpec == .rejectSendAck ||
                  (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                    (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent)) then _
              else if segSpec.header.flags.syn then _
              else if !segSpec.header.flags.ack then false
              else _) = false
            rw [env.hph_sync, hact_f, hrst_s, hvm, hinit_f, hvr, hnot_oow, hsyn_s, hack_s]
            simp only [beq_self_eq_true, reduceCtorEq, Bool.or_true, Bool.true_or, Bool.false_or,
              Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and, Bool.true_and,
              Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
          simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte,
            env.hc1_pres.recv_cold]
          exact env.hinv_sync rb k)
    · exact tw_branch_ack_go env hgate hfin_prev hrst_f pawsAccepts hinw_or_zw hsyn_f hack_f sack sack_len ce hce_of hce_to
        (h2_ack hsyn_f hack_f)
  · -- `rst = false, syn = true` → RFC 5961 challenge ACK
    have hsyn_s : segSpec.header.flags.syn = true := by rw [env.hfl_syn, hsyn_f]
    obtain ⟨challenged, run, sent, ch, frame, _, _, hch_le', available, hpaced, hunpaced⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c1
    have native := TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_runs_challenge
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c1 seg (by
        change c1.state ≠ .SynReceived
        rw [env.hc1_st]
        exact conn.State.noConfusion)
    rw [h2_syn hsyn_f, run, bind_ok, frame] at native
    have hc2'_eq := Result.ok_injective native
    set invAt : U64 := if TcpEffect.invalidAckWithinPace c1 then c1.incarnation.recv_cold.invalid_ack_at else c1.now
    set c3_ch : conn.Conn Bf Rn :=
      { c1 with incarnation := { c1.incarnation with
          ack_owed := if sent then true else c1.ack_owed,
          challenge := ch,
          recv_cold := { c1.incarnation.recv_cold with invalid_ack_at := invAt } } } with hc3_def
    have hc2_eq : c2 = if c3_ch.ack_owed then { c3_ch with owes := true } else c3_ch := hc2'_eq
    set actCh : RxAction := if sent then .replyAck else .dropSilent
    have hact_in : actCh = .dropSilent ∨ actCh = .replyAck ∨ actCh = .process := by
      dsimp only [actCh]; cases sent <;> simp
    have hact_ne_proc : actCh ≠ .process := by dsimp only [actCh]; cases sent <;> decide
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh) := by
      apply hgate
      unfold SyncedActionOk ChallengeOk
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, hsyn_s,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
        ↓reduceIte, and_self]
      cases sent <;>
        simp [actCh, twChallengeSuppressed, hrst_s, hsyn_s, pawsAccepts, ← available,
          relistens, env.hph_sync]
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival, actCh]
      rw [hsyn_s]; cases sent <;> simp
    have hch_bound : ch.count.val ≤ c1.settings.challenge_limit.val :=
      hch_le' (by
        change c1.challenge.count.val ≤ c1.settings.challenge_limit.val
        rw [env.hc1_pres.challenge, env.hc1_pres.settings]
        exact env.hch_le0)
    have hc3_core : TwCoreEq c1 c3_ch :=
      (TwCoreEq.refl c1).with_challenge (if sent = true then true else c1.ack_owed) ch invAt
    have hc2_core_all : TwCoreEq c1 c2 ∧
        c2.send.max_window = c1.send.max_window ∧ c2.challenge = ch ∧
        c2.ts_recent = c1.ts_recent ∧ c2.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
        c2.ecn.ece_owed = c1.ecn.ece_owed ∧ c2.timers = c1.timers ∧
        c2.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c2.keep_alive_at = c1.keep_alive_at ∧ c2.user_timeout_at = c1.user_timeout_at ∧
        c2.incarnation.recv_cold.invalid_ack_at = invAt := by
      by_cases hao : c3_ch.ack_owed = true
      · have hc2_is : c2 = { c3_ch with owes := true } := by rw [hc2_eq]; simp only [hao, ↓reduceIte]
        rw [hc2_is]
        exact ⟨hc3_core.with_owes true, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hc2_is : c2 = c3_ch := by rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]
        rw [hc2_is]
        exact ⟨hc3_core, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hc2_core, hc2_mw, hc2_ch, hc2_tsr, hc2_tsra, hc2_ece, hc2_tim, hc2_twf, hc2_kaa, hc2_uta, hc2_inv⟩ := hc2_core_all
    have hc2_owes_true_of_sent : sent = true → c2.owes = true := by
      intro hs
      have ha : c3_ch.ack_owed = true := by rw [hc3_def]; simp only [hs, ↓reduceIte]
      rw [hc2_eq]; simp only [ha, ↓reduceIte]
    have hc2_owes_mono : c1.owes = true → c2.owes = true := by
      intro ho
      by_cases hao : c3_ch.ack_owed = true
      · rw [hc2_eq]; simp only [hao, ↓reduceIte]
      · rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]; exact ho
    have hc2_ack_mono : c1.ack_owed = true → c2.ack_owed = true := by
      intro ha
      have hc3_ao : c3_ch.ack_owed = true := by
        rw [hc3_def]; dsimp only
        cases sent
        · exact ha
        · rfl
      rw [hc2_eq]; simp only [hc3_ao, ↓reduceIte, conn.Conn.ack_owed]
    have hc2_owed_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh)]) ≠ [] →
        (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
        RowReadyOrDeferred c2 := by
      cases hs : sent
      · have hact_eq : actCh = .dropSilent := by simp [actCh, hs]
        rw [hact_eq]
        exact env.howed_of_dropSilent (fun h => hc2_owes_mono (env.hc1_step.owes_mono h))
          (by rw [hc2_core.cold_mask]; exact env.hc1_def)
      · exact env.howed_of_owes_true actCh (hc2_owes_true_of_sent hs)
    refine env.hfinish_stay actCh hact_in (Or.inr hact_ne_proc) (fun h => absurd h hact_ne_proc) hact_ok ?_ (fun h => absurd h hact_ne_proc)
    exact env.hmk_stay actCh hc2_core
      (by rw [env.hmw_non_proc actCh hact_ne_proc, hc2_mw, env.hc1_pres.send])
      (by rw [hc2_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by rw [hc2_ch, hc2_core.settings]; exact hch_bound)
      hc2_ece
      (fun hce hece => by rw [hc2_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actCh hact_ne_proc hce hece)
      (fun hst tc htc => by
        rw [hc2_core.agreed] at hst
        have h := hts_c1 actCh hact_ne_proc hst tc htc
        rw [hc2_tsr, hc2_tsra, hc2_core.last_ack_sent, hc2_core.now]; exact h)
      hc2_owes_mono hc2_owed_r hc2_ack_mono
      (Or.inl (congrArg conn.Timers.retransmit hc2_tim))
      (Or.inl (congrArg conn.Timers.ack hc2_tim))
      (Or.inl (congrArg conn.Timers.persist hc2_tim))
      (by rw [hc2_tim, hc2_twf]; exact env.htw_unchanged actCh (Or.inr hact_ne_proc) hrtw_f)
      ⟨by rw [hc2_tim]; exact env.hc1_idle.1, by rw [hc2_kaa]; exact env.hc1_idle.2.1, by rw [hc2_uta]; exact env.hc1_idle.2.2.1⟩
      (by rw [hc2_tim]; exact env.hc1_step.wake_eq)
      hact_ne_proc (fun hrep => by
          cases hs : sent
          · simp [actCh, hs] at hrep
          · have ha : c3_ch.ack_owed = true := by rw [hc3_def]; simp [hs]
            rw [hc2_eq]; simp only [ha, ↓reduceIte, conn.Conn.ack_owed])
      (by
        by_cases hp : TcpEffect.invalidAckWithinPace c1 = true
        · exact Or.inl (by rw [hc2_ch, hpaced hp]; exact env.hc1_pres.challenge)
        · obtain ⟨hch_start, hch_used⟩ := hunpaced (Bool.eq_false_iff.mpr hp)
          exact Or.inr ⟨c1, env.hc1_pres.challenge, env.hc1_pres.settings, env.hc1_pres.now,
            (by rw [hc2_ch]; exact hch_start), (by rw [hc2_ch, hch_used, ← available]),
            fun hav rb k => by
              have hs : sent = true := available.trans hav
              have hv1 : twVerd row c1 seg segSpec ≠ .rejectSendAck := by
                dsimp only [twVerd, twVerdW]; rw [pawsAccepts]
                cases twInWin row segSpec <;> simp
              have hv2 : twVerd row c1 seg segSpec ≠ .dropMissingTs := by
                dsimp only [twVerd, twVerdW]; rw [pawsAccepts]
                cases twInWin row segSpec <;> simp
              unfold challengeAnswered
              simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, actCh, hs, hv1, hv2, hrst_s, hsyn_s,
                tcpLocalConfigOf, relistens]⟩)
      (by
        have hrc1 : c1.incarnation.recv_cold = row.incarnation.recv_cold := env.hc1_pres.recv_cold
        exact TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := c1) (row' := c2) (inc := inc)
          (fun _ rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
          (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
          (by simp [twMkRx, env.hc1_pres.now])
          (fun rb k => by
            have hact_f : (actCh == .process || actCh == .reopen || actCh == .replyRst) = false := by
              dsimp only [actCh]; cases sent <;> rfl
            have hnot_oow : (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh)) = false := by
              rcases hinw_or_zw with h | h
              · simp [h]
              · simp [hsyn_s] at h
            have hvr : (twVerd row c1 seg segSpec == .rejectSendAck) = false := by
              unfold twVerd twVerdW; rw [pawsAccepts]
              cases twInWin row segSpec <;> rfl
            have hvm : (twVerd row c1 seg segSpec == .dropMissingTs) = false := by
              unfold twVerd twVerdW; rw [pawsAccepts]
              cases twInWin row segSpec <;> rfl
            have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb k) inc.agreed inc.proto
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh) = true := by
              have hdrop_th : (actCh == .dropSilent && !twChallengeSuppressed row c1 seg segSpec actCh) = false := by
                cases hs : sent
                · simp [actCh, hs, twChallengeSuppressed, hrst_s, hsyn_s, pawsAccepts, ← available]
                · simp [actCh, hs]
              have hkill : (timeWait inc.agreed inc.proto && segSpec.isInitialSyn &&
                  !rfc6191Honor row.settings.offer_timestamps inc.agreed inc.proto segSpec &&
                  (actCh == .dropSilent) &&
                  !twChallengeSuppressed row c1 seg segSpec actCh) = false := by
                rw [Bool.and_assoc _ (actCh == .dropSilent), hdrop_th, Bool.and_false]
              unfold TcpProtoSpec.invalidAckPaceEligible
              dsimp only
              change (if !(phase inc.agreed inc.proto == Phase.synReceived || phase inc.agreed inc.proto == Phase.synchronized) then false
                else if actCh == .process || actCh == .reopen || actCh == .replyRst then false
                else if segSpec.header.flags.rst then _
                else if twVerd row c1 seg segSpec == .dropMissingTs then false
                else if timeWait inc.agreed inc.proto && segSpec.isInitialSyn && (tcpLocalConfigOf rb k).rfc6191 &&
                    !rfc6191Honor row.settings.offer_timestamps inc.agreed inc.proto segSpec &&
                    actCh == .dropSilent && !twChallengeSuppressed row c1 seg segSpec actCh then false
                else if twVerd row c1 seg segSpec == .rejectSendAck ||
                    (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh)) then _
                else if segSpec.header.flags.syn then
                  !relistens inc.agreed inc.proto &&
                    (tcpLocalConfigOf rb k).rfc5961Syn
                else _) = true
              rw [env.hph_sync, hact_f, hrst_s, hvm, hvr, hnot_oow, hsyn_s]
              have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
              simp only [tcpLocalConfigOf, relistens, env.hph_sync, hph_nsr, Bool.true_and,
                Bool.and_true, Bool.false_or, Bool.or_true,
                Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                beq_self_eq_true, reduceCtorEq, hkill]
            rw [hel, Bool.true_and, hc2_inv]
            dsimp only [invAt]
            cases TcpEffect.invalidAckWithinPace c1 <;> rfl))

/-- Core branch classifier for `arrive_open_with` on a live `TimeWait` row with
`reopenTwScope row seg = false`. Constructs `x : Rx`, proves `RecvOk` and `AgreedOk`,
and produces either `TwStayRel` (with `action ∈ { dropSilent, replyAck, process }`)
or `TwResetRel` (with `action = .reset`). -/
theorem tw_branch_classify
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row row2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {now1 : U64} {twOffers : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hrecv_fin : row.recv.fin = true)
    (hnow_le : row.now.val ≤ now1.val)
    (hnow1_lt_far : now1.val < seq.FAR.val)
    (hst02 : TwLiveStep row row2 now1)
    (hno_reop : reopenTwScope row seg = false)
    (hrec_net : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hfl_s : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (hseq_s : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (hack_s : segSpec.header.ack = UInt32.ofNat seg.ack.val)
    (hwin_s : segSpec.header.window = UInt16.ofNat seg.window.val)
    (htxt_s : seg.text.val = segSpec.data.length)
    (hstmp_s : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (htext_le : seg.text.val ≤ 65535)
    (hdis_f : discardsSyn (dgArrival dg net segSpec) = false)
    (hloc_f : (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (haow : arrive.Conn.arrive_open_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 decoded seg bytes (dgCeBit dg) twOffers = ok (arrive.Reply.None, c'))
    (h2g : TwPre2GHyp row inc seg segSpec) :
    ∃ x : Rx,
      x.t = now1.val ∧
      x.bytes = tcpOcts bytes.val ∧
      x.arrival = dgArrival dg net segSpec ∧
      (x.seg.isSyn = false ∨ x.d.action ≠ .process) ∧
      RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
        inc.agreed inc.proto x ∧
      AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
        (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
        (inc.proto ++ [.received x]) inc.agreed ∧
      (∃ rs, receiveState inc.agreed inc.proto = some rs ∧ x.d.queued = rs.queued ∧ rs.finDone = true) ∧
      (x.d.timestampOffer = row.settings.offer_timestamps ∧ x.d.hostThrottled = false ∧
        (x.d.throttled = true → TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable row2 = false)) ∧
      (((x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process) ∧
        TwStayRel row c' now1 inc x) ∨
       (x.d.action = .reset ∧ TwResetRel row c' now1)) := by
  -- Extract baseline invariants on `row` and `inc`
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have hwf0 := hRows.slot_wf i row hslot
  have hch_le0 : row.challenge.count.val ≤ row.settings.challenge_limit.val :=
    hwf0.challenge_le
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hmaxw_le := (hwf0.connected h4t).max_window_limit
  have hsh_snd := (hwf0.connected h4t).send_shift_le
  have hirs_lo := (hwf0.connected h4t).irs_min
  have hirs_nxt := (hwf0.connected h4t).irs_le_next
  have hnxt_edge := (hwf0.connected h4t).next_le_edge
  have hW_le := (hwf0.connected h4t).window_limit
  have hedge_lim := (hwf0.connected h4t).edge_lt_limit
  have hkaf_le := (hwf0.connected h4t).keep_alive_from
  have hos_le := (hwf0.connected h4t).outstanding_since
  have hlh_le := (hwf0.connected h4t).last_heard
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    omega
  have hrx_lim : row.recv.next.val < seq.LIMIT.val := by omega
  have huna_lim : row.send.una.val < seq.LIMIT.val := by omega
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  have hsy_t : synced inc.agreed inc.proto = true := by unfold synced; rw [hph_sync]
  have hinc_mem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hact.2.2.1
  set net0 : TcpProtoSpec.Network := netSwap (TcpSegmentRfc.netOf net)
  obtain ⟨net0', hnet0_p, -, het0⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0' = net0 := by
    rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hvu0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0 inc.agreed inc.proto :=
    het0.2.2.2.2.1
  obtain ⟨rs, hrs, hrs_nxt, hrs_fd0, -, -⟩ := hrmi.rcv_sync h4t (by rw [htw]; intro h; cases h)
  have hrs_fd : rs.finDone = true := by rw [hrs_fd0, hrecv_fin]
  have hps_some : (peerSyn inc.proto).isSome = true := by
    have h := receiveState_isSome_iff_peerSyn_of_valid hvu0.2.2.2.2.2.2.2.2.2.2
    rw [hrs] at h; exact h.symm
  have hAg0 : AgreedOk net0.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      inc.proto inc.agreed := by
    cases hp : inc.proto using List.reverseRecOn with
    | nil => rw [hp] at hps_some; simp [peerSyn, rxs] at hps_some
    | append_singleton pre last =>
      have hlast := hvu0.2.2.2.2.2.2.2.2.2.2 (pre, last)
        (by rw [hp, withPrefix_snoc_local]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have h1 := hlast.1
      exact h1
  have hpf_eq : peerFinSeq inc.agreed inc.proto = some (UInt32.ofNat row.recv.next.val - 1) := by
    rw [← hrs_nxt]; exact peerFinSeq_eq_next_sub_one hvu0.2.2.2.2.2.2.2.2.2.2 hrs hrs_fd
  have hiss_lt : row.send.iss.val < row.send.max.val := by
    by_contra hge
    have heq : row.send.max.val = row.send.iss.val := by omega
    have hns := (hrmi.unsent_syn_no_syns h4t heq).1
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    exact ourFinAcked_implies_ourSyns_ne_nil hvu0 hofa hns
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, hsnd_sa, hsnd_mw, -⟩ := hrmi.snd_sync h4t hiss_lt
  have hreach : ackReach (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto =
      row.send.una.val - TcpEffect.ackLow row :=
    TcpLayerAckReach.ackReach_eq config.receive_bytes key _ _ row hsnd_mw hsnd_sa
      (TcpLayerTopDataGeneralEnvTrace.acked_of_match (bufLaw laws) (runsLaw laws) het0 hrmi h4t
        hiss_una (by omega) (hwf0.connected h4t).send_room.1 (hRows.send_max_le_buf i row hslot h4t)
        (hwf0.connected h4t).fin_sent)
      (by
        show row.send.max_window.val ≤ row.send.una.val
        have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val; omega)
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hfin_sent : ∃ at', row.send.fin = conn.Fin.Sent at' := by
    have hne : row.send.fin ≠ conn.Fin.None := hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    cases hf : row.send.fin with
    | None => exact absurd hf hne
    | Queued =>
      have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hf)
      unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
    | Sent at' => exact ⟨at', rfl⟩
  have hhs : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    have hos_ne : ourSyns inc.proto ≠ [] := by
      have hofa : ourFinAcked inc.agreed inc.proto = true := by
        have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
      exact fun h => ourFinAcked_implies_ourSyns_ne_nil hvu0 hofa h
    cases ho : ourSyns inc.proto with
    | nil => exact absurd ho hos_ne
    | cons _ _ => simp [hps_some]
  obtain ⟨hrcv_sh_eq, hsnd_sh_eq, hts_ok_eq⟩ :=
    TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled hAg0 hhs h2g.crossing_settled
  obtain ⟨-, hag_rcv, hag_snd, hag_ts, -, -⟩ := hrmi.agreed_sync h4t (by rw [htw]; intro h; cases h)
  -- Idle deadlines on a TIME-WAIT row are FAR (`idle_deadlines_exact`); the tick keeps them
  -- or clears them.
  have hid_ex := hNb.idle_deadlines_exact i row hslot
  have hkd : keepAliveDeadline row = seq.FAR.val := by unfold keepAliveDeadline; simp [htw]
  have hud : userTimeoutDeadline row = seq.FAR.val := by unfold userTimeoutDeadline; simp [htw]
  have hrow_kaa : row.keep_alive_at = seq.FAR := by
    cases hid : row.idle
    · exact (hid_ex.2.2.1 hid).1
    · exact UScalar.eq_of_val_eq ((hid_ex.2.2.2.1 hid).1.trans hkd)
  have hrow_uta : row.user_timeout_at = seq.FAR := by
    cases hid : row.idle
    · exact (hid_ex.2.2.1 hid).2.1
    · exact UScalar.eq_of_val_eq ((hid_ex.2.2.2.1 hid).2.trans hud)
  have hrow_idle : row.timers.idle = seq.FAR :=
    UScalar.eq_of_val_eq (by rw [hid_ex.1, hrow_kaa, hrow_uta, Nat.min_self])
  have hc1_idle : row2.timers.idle = seq.FAR ∧ row2.keep_alive_at = seq.FAR ∧
      row2.user_timeout_at = seq.FAR ∧
      (row2.keep_alive_owed = conn.KeepAlive.No ∨ row2.keep_alive_owed = row.keep_alive_owed) := by
    rcases hst02.idle_eq_or_far with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a.trans hrow_idle, b.trans hrow_kaa, c.trans hrow_uta, Or.inr d⟩
    · exact ⟨a, b, c, Or.inl d⟩
  have hno_reop2 : reopenTwScope row2 seg = false :=
    (hst02.pres.reopen_scope_eq htw seg).trans hno_reop
  -- The row the arrival runs on is `row2` (`c1`); its facts
  have hc1_st : row2.state = conn.State.TimeWait := hst02.pres.state
  have hc1_rfin : row2.recv.fin = true := by rw [hst02.pres.recv]; exact hrecv_fin
  have hc1_fsent : ∃ at', row2.send.fin = conn.Fin.Sent at' := by rw [hst02.pres.send]; exact hfin_sent
  have hc1_B : 4294967296 ≤ row2.recv.next.val := by rw [hst02.pres.recv]; exact hB
  have hc1_rxl : row2.recv.next.val < seq.LIMIT.val := by rw [hst02.pres.recv]; exact hrx_lim
  have hc1_W : row2.recv.edge.val - row2.recv.next.val ≤ 1073741824 := by
    rw [hst02.pres.recv]; exact hW_le
  have hc1_una : row2.send.una.val < seq.LIMIT.val := by rw [hst02.pres.send]; exact huna_lim
  have hc1_sh : row2.agreed.send_shift.val ≤ 14 := by rw [hst02.pres.agreed]; exact hsh_snd
  have hc1_pres : TwPreserved row row2 now1 := hst02.pres
  have hc1_step : TwLiveStep row row2 now1 := hst02
  have hc1_def : (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hst02.cold_def_eq
  have hc1_sound : ColdMaskSound row2 := hst02.cold_sound (hRows.cold_mask_sound i row hslot)
  have hc1_times : row2.keep_alive_from.val ≤ now1.val ∧
      row2.outstanding_since.val ≤ now1.val ∧ row2.last_heard.val ≤ now1.val :=
    hc1_step.times_le hkaf_le hos_le hlh_le hnow_le
  have hc1_reset : row2.reset = conn.Reset.None := by
    rw [hc1_pres.reset]; exact hRows.live_no_reset i row hslot (by rw [htw]; intro h; cases h)
  -- `arrive_open_with` is `arrive_open_general_with` with the effective SACK blocks and CE bit
  obtain ⟨sk', skl', ce', hred, hce_of, hce_to⟩ := tw_reduce_ce
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row2 decoded seg bytes (dgCeBit dg) twOffers hno_reop2
    (Or.inl (by rw [hc1_st]; intro h; cases h))
    (by rw [hc1_st]; exact conn.State.noConfusion)
  rw [hred] at haow
  have hns : row2.state ≠ conn.State.SynReceived := by rw [hc1_st]; intro h; cases h
  have hack_total : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2, arrive.Conn.arrive_ack_with
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row2 seg sk' skl' = ok (step, c2) ∧
        step ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
        (∀ r, step ≠ arrive.Step.Reset r) ∧
        (step = arrive.Step.Go →
          c2.recv.next.val < seq.LIMIT.val ∧
          ∀ c5 : conn.Conn Bf Rn,
            c5.state = c2.state → c5.recv = c2.recv → c5.send = c2.send →
            c5.agreed = c2.agreed → c5.now = c2.now → c5.idle = c2.idle →
            c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
            (ColdMaskSound c2 → ColdMaskSound c5) →
            ∃ c6, arrive.Conn.arrive_text
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c5 seg bytes = ok c6) := by
    intro _ _ _
    obtain ⟨ack, -, step, c2, hacw, hbad, hgood⟩ :=
      TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 seg sk' skl' hc1_st hc1_una hc1_rxl hc1_sh
    have hstep : step = arrive.Step.Drop ∨
        (step = arrive.Step.Go ∧ c2.state = row2.state ∧ c2.recv = row2.recv) := by
      by_cases hb : ¬ TcpEffect.AckInside row2 ack
      · exact Or.inl (hbad hb).1
      · obtain ⟨hs, maxw', -, hnt, ht⟩ := hgood hb
        refine Or.inr ⟨hs, ?_⟩
        by_cases hcond : row2.send.una = row2.send.iss ∧ row2.send.una.val < ack.val
        · obtain ⟨_, _, _, -, -, hc⟩ := ht hcond
          rw [hc]; exact ⟨rfl, rfl⟩
        · rw [hnt hcond]; exact ⟨rfl, rfl⟩
    refine ⟨step, c2, hacw, ?_, ?_, ?_⟩
    · rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
    · intro r; rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
    · intro hgo
      rcases hstep with h | ⟨-, hst, hrecv⟩
      · rw [h] at hgo; cases hgo
      · refine ⟨by rw [hrecv]; exact hc1_rxl, fun c5 h5st h5recv _ _ _ _ _ _ _ => ?_⟩
        obtain ⟨c6, hc6, -, -⟩ := arrive_text_tw_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 seg bytes (h5st.trans (hst.trans hc1_st))
          (by
            change c5.recv.fin = true
            rw [h5recv, hrecv]
            exact hc1_rfin)
          (by
            change c5.recv.next.val < seq.LIMIT.val
            rw [h5recv, hrecv]
            exact hc1_rxl)
        exact ⟨c6, hc6⟩
  obtain ⟨lifted, hlifted, c'', hgen, hb_rst, hb_rej, hb_pass⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 seg bytes sk' skl' ce' hns hc1_B hc1_rxl hc1_W htext_le hack_total
  rw [haow] at hgen
  obtain ⟨-, hc''⟩ := Prod.mk.inj (Result.ok_injective hgen)
  subst hc''
  -- Relate Rust's `paws`, `acc` and zero-window allowance on `row2` to the RFC's
  obtain ⟨hfl_fin, hfl_syn, hfl_rst, hfl_ack, hfl_cwr⟩ := seg_flags_eq hfl_s
  have hfl_urg : segSpec.header.flags.urg = ((seg.flags &&& arrive.URG) != 0#u8) := by
    rw [hfl_s]; exact (flags_bit_of_val seg.flags arrive.URG 5 (by rewrite [arrive.URG_eq]; decide)).symm
  have hsegLen_eq : segSpec.segLen =
      seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
    unfold Segment.segLen; rw [htxt_s, hfl_syn, hfl_fin]
  have hacc_eq :
      TcpLayerAcceptable.nativeOk row2.recv.next.val (row2.recv.edge.val - row2.recv.next.val)
        seg.seq.val (seg.text.val +
          (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
          (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)) =
      twInWin row segSpec := by
    rw [hc1_pres.recv]
    have hs_lt : seg.seq.val < 4294967296 := seg.seq.hBounds
    have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
      rw [hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using hs_lt)]
    have hL_lt : seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) < 1073741824 := by
      have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
      have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
      omega
    exact TcpLayerAcceptable.nativeOk_eq row.recv.next.val (row.recv.edge.val - row.recv.next.val)
      seg.seq.val _ hB hs_lt hW_le hL_lt segSpec hseq_tn hsegLen_eq
  have hlift_row : seq.lift_seq row.recv.next seg.seq = ok lifted := by
    rw [← hc1_pres.recv] at *; exact hlifted
  have hlim62 : row.recv.next.val < 2 ^ 62 := by
    have hl : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    omega
  have hat_next : lifted = row.recv.next ↔ segSpec.header.seq = twRcvNxt row := by
    dsimp only [twRcvNxt]; rw [hseq_s]
    exact lift_seq_eq_base_iff hB hlim62 hlift_row
  have hat_next1 : lifted.val = row.recv.next.val + 1 →
      segSpec.header.seq = twRcvNxt row + 1 := by
    intro h; dsimp only [twRcvNxt]; rw [hseq_s]
    exact lift_seq_eq_next1 hB hlim62 hlift_row h
  have hW_row : row2.recv.edge.val - row2.recv.next.val = twRcvWnd row := by
    rw [hc1_pres.recv]; rfl
  -- Common `RxDecision` facts
  have hts_ok_stamps : tsOkNow inc.agreed inc.proto =
      (match row.agreed.stamps with | .On => true | .Off => false) := by
    rw [hts_ok_eq, hag_ts]; cases row.agreed.stamps <;> rfl
  have hpaws_rxEff := fun act => tw_paws_rxEff (dg := dg) (net := net) (bytes := bytes) (rs := rs)
    hps_some hts_ok_stamps hc1_pres hnow_le hrep hstmp_s hfl_rst hseq_s
    (fun hst tc0 htc0 =>
      let h := (hrmi.ts_sync h4t hst).2.2.2.2.2.2 tc0 htc0
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) h2g act
  have hverd_ok : ∀ act,
      (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.verdict =
        (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
          (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)).1 ∨
      ((twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.verdict = .dropMissingTs ∧
        missingTs inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = true) :=
    fun act => Or.inl (hpaws_rxEff act).1.symm
  -- Shared `RecvOk` builder given `ActionOk`, `isSyn = false ∨ act ≠ .process`, and `act = .process → rst = false`
  have hmk_recvOk : ∀ act,
      (segSpec.isSyn = false ∨ act ≠ .process) →
      (act = .process → segSpec.header.flags.rst = false) →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) →
      RecvOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) := by
    intro act hnsyn hproc_nrst hact_ok
    have hnot_hs : isHandshakeSyn inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = false :=
      (peerSyns_snoc_tw_settled (x := twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) hnsyn h2g.crossing_settled).2
    refine ⟨hrec_net, ?_, ?_, hverd_ok act, ?_, ?_, trivial, ?_, ?_, ?_, ?_⟩
    · dsimp only [twMkRx, Rx.seg, dgArrival, twRstEcho]
      split
      · exact optionChoice_head_map _
      · rfl
    · rw [hnot_hs]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold PawsTsInput; dsimp only [twMkRx, Rx.seg, dgArrival, twTsVal]
      split
      · exact optionChoice_head_map _
      · rfl
    · unfold InvalidateOk
      cases hts_st : tsState inc.agreed inc.proto with
      | none =>
        have hst_off : row.agreed.stamps = conn.Stamps.Off := by
          cases h0 : row.agreed.stamps with
          | Off => rfl
          | On => have := h2g.ts_isSome h0; rw [hts_st] at this; cases this
        dsimp only [twMkRx, twInv]; rw [hst_off]
      | some tc0 =>
        cases hst0 : row.agreed.stamps with
        | Off =>
          have hts_f : tsOkNow inc.agreed inc.proto = false := by rw [hts_ok_stamps, hst0]
          simp [hts_f, twMkRx, twInv, hst0]
        | On =>
          have hts_t : tsOkNow inc.agreed inc.proto = true := by rw [hts_ok_stamps, hst0]
          obtain ⟨-, -, htc_lr, -, -, -⟩ := (hrmi.ts_sync h4t hst0).2.2.2.2.2.2 tc0 hts_st
          obtain ⟨hlr_le, -, -, -⟩ := tsState_lastRecord_le_lastSegment inc.agreed inc.proto hvu0.2.2.2.2.2.2.1 tc0 hts_st
          cases hrst_b : segSpec.header.flags.rst with
          | true =>
            simp only [twMkRx, Rx.seg, dgArrival, twInv, hst0, hrst_b, Bool.not_true, Bool.and_false,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases seg.stamps <;> rfl
          | false =>
            simp only [twMkRx, Rx.seg, dgArrival, h2g.paws_enabled, hts_t, hrst_b, Bool.not_false,
              Bool.and_true, ↓reduceIte, twInv, hst0, Bool.true_and]
            cases hsp : seg.stamps with
            | none =>
              have htsV : twTsVal inc segSpec = none := by
                dsimp only [twTsVal]; rw [hts_t]; simp only [↓reduceIte]
                rw [tsValues_head_eq hrep hstmp_s, hsp]; rfl
              refine ⟨fun ⟨_, v, hv, _⟩ => (by rw [htsV] at hv; cases hv), fun h => by cases h⟩
            | some pr =>
              refine ⟨fun ⟨hgt, _⟩ => ?_, fun h => ?_⟩
              · rw [decide_eq_true_iff]; omega
              · rw [decide_eq_true_iff] at h; omega
    · unfold ReceiveQueueOk receiveArrival
      rw [hrs]
      cases ht : (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).taken <;> simp [ht, hrs_fd, twMkRx]
    · have hg_f : (discardsSyn (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).arrival ||
          ((twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).seg.header.flags.syn && net0.localGroup)) = false := by
        change (discardsSyn (dgArrival dg net segSpec) || (segSpec.header.flags.syn && net0.localGroup)) = false
        rw [hdis_f, hloc_f]; rfl
      rw [hg_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hact_ok
    · intro hce; dsimp only [twMkRx, Rx.seg, dgArrival, twCeHon] at hce ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hce
      exact ⟨hce.1.1.1.1, hsy_t, hce.1.1.1.2⟩
    · intro h; rw [hsy_t] at h; cases h
    · intro _
      refine ⟨inWindowOk_of_sentAcksBounded h2g.sentAcks_bounded, ?_, ?_, ?_⟩
      · unfold RcvNxtOk; rw [hrs]; exact hrs_nxt.symm
      · rw [hrcv_sh_eq, hag_rcv]; exact h2g.edge_shift_bound
      · intro hce hacc hact_p _ hreq
        have hecn_on : row.agreed.ecn = conn.Ecn.On := h2g.ecn_req hreq
        have hrst_f : segSpec.header.flags.rst = false := hproc_nrst hact_p
        have hact_eq : act = .process := hact_p
        have hinw : twInWin row segSpec = true := by
          revert hacc; dsimp only [twMkRx, twVerd, twVerdW]
          cases twPawsBool row2 seg <;> cases twInWin row segSpec <;> simp
        dsimp only [twMkRx, Rx.ce, dgArrival] at hce
        dsimp only [twMkRx, twCeHon]; subst hact_eq; simp [hce, hrst_f, hecn_on, hinw]
  -- Shared RFC & state helpers
  have htw_ex0 := hNb.time_wait_exact i row inc hact htw
  have hrst_echo_acc : ∀ act,
      rstEchoAccepted (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = true := by
    intro act; unfold rstEchoAccepted
    dsimp only; split_ifs
    · rfl
    · cases (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.rstEcho <;> rfl
  have hecn_ece0 : eceOn inc.proto = true → row.ecn.ece_owed = true := ((hrmi.ecn_sync h4t).2.2.2.1).mp
  have hseg_isSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isSyn = false := by
    intro h; unfold Segment.isSyn; rw [hfl_syn, h]
  have hseg_isInitSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isInitialSyn = false := by
    intro h; unfold Segment.isInitialSyn; rw [hfl_syn, h]; rfl
  have htw_stay_proto : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      timeWait inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) = true := fun act hnsyn =>
    (state_snoc_tw htw_proto hph_sync (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn).1
  have htw_anc_stay : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) =
        if restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) then now1.val
        else twAnchor inc.agreed inc.proto := fun act hnsyn =>
    twAnchor_snoc_tw htw_proto (htw_stay_proto act hnsyn)
  have hmw_non_proc : ∀ act, act ≠ .process →
      (sndState inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)])).maxWnd =
        row.send.max_window.val := by
    intro act hnp
    have hst := sndState_snoc_tw (x := twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)
      (by rw [hsnd_iss]; rfl) huna_nxt_p (Or.inr hnp)
    have hbf : (act == .process) = false := beq_eq_false_iff_ne.mpr hnp
    rw [hst.2.2.2.2]; dsimp only [twMkRx]; simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hsnd_mw
  have hece_non_proc : ∀ act, act ≠ .process →
      (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = false →
      eceOn (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) = true →
      row.ecn.ece_owed = true := by
    intro act hnp hce_f hece
    rw [eceOn_snoc_received, hce_f] at hece
    have hbf : (act == .process) = false := beq_eq_false_iff_ne.mpr hnp
    dsimp only [twMkRx] at hece
    simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hece
    exact hecn_ece0 hece
  have hfinish_stay : ∀ act,
      (act = .dropSilent ∨ act = .replyAck ∨ act = .process) →
      (segSpec.isSyn = false ∨ act ≠ .process) →
      (act = .process → segSpec.header.flags.rst = false) →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) →
      TwStayPre row c' now1 inc (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) →
      (act = .process → (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = true →
        c'.ecn.ece_owed = true) →
      TwBranchResult config key row row2 c' now1 inc dg net bytes segSpec := by
    intro act hact_in hnsyn hproc_nrst hact_ok hpre hce
    refine ⟨twMkRx row row2 now1 inc dg net bytes seg segSpec rs act, rfl, rfl, rfl, hnsyn,
      hmk_recvOk act hnsyn hproc_nrst hact_ok,
      agreedOk_snoc_tw_settled hnsyn h2g.crossing_settled hAg0,
      ⟨rs, hrs, rfl, hrs_fd⟩,
      twMkRx_policy_read row row2 now1 inc dg net bytes seg segSpec rs act,
      Or.inl ⟨hact_in, hpre.to_rel (fun hh => ?_) (fun hh => ?_)⟩⟩
    rotate_left
    · revert hh
      dsimp only [twMkRx, twCeHon]
      cases e : row.agreed.ecn <;> simp
    cases hp : (act == .process)
    · have hf : (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = false := by
        dsimp only [twMkRx, twCeHon]; rw [hp]; simp
      rw [hf] at hh; cases hh
    · exact hce (beq_iff_eq.mp hp) hh
  have hts_unchanged : ∀ act, act ≠ .process →
      row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) := by
    intro act hnp hst tc htc
    have hts := (hpaws_rxEff act).2 hst tc htc
    cases hsp : seg.stamps with
    | none => rw [hsp] at hts; exact hts
    | some pr =>
      rcases pr with ⟨v, echo⟩
      rw [hsp] at hts
      dsimp only at hts
      split at hts
      · rename_i h; exact absurd h.2.1 hnp
      · exact hts
  have howed_of_owes_true : ∀ (act : RxAction), c'.owes = true →
      owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c' := fun _ ho _ _ => Or.inl ho
  have howed_of_dropSilent : (row.owes = true → c'.owes = true) →
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs .dropSilent)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c' := by
    intro hm hdef hne hpre
    rw [owedReplies_snoc_tw hph_sync] at hne
    rcases hpre hne with ho | hd
    · exact Or.inl (hm ho)
    · exact Or.inr (by rw [hdef]; exact hd)
  have htw_unchanged : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = false →
      row2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
      row2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val) := by
    intro act hnsyn hnr
    rw [htw_anc_stay act hnsyn, hnr, hc1_pres.time_wait]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨htw_ex0.1, hc1_pres.tw_at_far.trans htw_ex0.2⟩
  have htw_restarted : ∀ act (tm : conn.Timers), (segSpec.isSyn = false ∨ act ≠ .process) →
      restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = true →
      tm.retransmit = seq.FAR → tm.ack = seq.FAR → tm.persist = seq.FAR → tm.idle = seq.FAR →
      tm.time_wait.val = min (now1.val + 2 * mslMs) seq.FAR.val → tm.wake = tm.time_wait →
      (tm.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
       decide (now1.val + 2 * mslMs = seq.FAR.val) =
         decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val)) ∧
      tm.wake.val = min tm.retransmit.val (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) := by
    intro act tm hnsyn hrst_tw h1 h2 h3 h4 h5 h6
    rw [htw_anc_stay act hnsyn, hrst_tw]
    refine ⟨⟨h5, rfl⟩, ?_⟩
    rw [h6, h1, h2, h3, h4]
    have hle : tm.time_wait.val ≤ seq.FAR.val := by rw [h5]; exact Nat.min_le_right _ _
    simp only [Nat.min_self, Nat.min_eq_left hle, Nat.min_eq_right hle]
  let env : TwBranchEnv mem config key row row2 c' c' now1 inc dg net bytes seg segSpec rs :=
    { h2g := h2g, hB := hB, hrx_lim := hrx_lim, huna_lim := huna_lim, hW_le := hW_le,
      hnxt_edge := hnxt_edge, hmaxw_le := hmaxw_le, hsh_snd := hsh_snd, hch_le0 := hch_le0,
      huna_max := huna_max, hiss_lo := hiss_lo, hiss_una := hiss_una,
      hiss_lt_una := by rw [huna_max]; exact hiss_lt, htext_le := htext_le,
      hph_sync := hph_sync, htw_proto := htw_proto, hnow1_lt_far := hnow1_lt_far,
      hinv_sync := hrmi.invalid_ack_sync h4t, hpf_eq := hpf_eq, hsnd_iss := hsnd_iss, hsnd_una := hsnd_una,
      hsnd_nxt := hsnd_nxt, hsnd_mw := hsnd_mw, hreach := hreach, huna_nxt_p := huna_nxt_p, hsnd_sh_eq := hsnd_sh_eq,
      hag_snd := hag_snd, hseq_s := hseq_s, hack_s := hack_s, hwin_s := hwin_s, htxt_s := htxt_s,
      hfl_fin := hfl_fin, hfl_syn := hfl_syn, hfl_rst := hfl_rst, hfl_ack := hfl_ack,
      hfl_cwr := hfl_cwr, hsegLen_eq := hsegLen_eq, hc1_st := hc1_st, hc1_rfin := hc1_rfin,
      hc1_fin := hc1_fsent, hc1_rxl := hc1_rxl, hc1_una := hc1_una, hc1_sh := hc1_sh,
      hc1_pres := hc1_pres, hc1_step := hc1_step, hc1_idle := hc1_idle, hc1_def := hc1_def,
      hc1_reset := hc1_reset, hc1_sound := hc1_sound, hc1_times := hc1_times,
      hrs := hrs, hrs_fd := hrs_fd, hAg0 := hAg0, hecn_ece0 := hecn_ece0, hce_f := rfl,
      hseg_isSyn_f := hseg_isSyn_f, hseg_isInitSyn_f := hseg_isInitSyn_f,
      hts_las_sync := fun hst tc0 htc0 =>
        let h := (hrmi.ts_sync h4t hst).2.2.2.2.2.2 tc0 htc0
        ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩,
      hpaws_rxEff := hpaws_rxEff, hmk_recvOk := hmk_recvOk, hrst_echo_acc := hrst_echo_acc,
      hmw_non_proc := hmw_non_proc, hece_non_proc := hece_non_proc, hfinish_stay := hfinish_stay,
      hmk_stay := tw_mk_stay hc1_pres hc1_step hc1_reset hc1_sound hc1_def hc1_idle hc1_times,
      hts_unchanged := hts_unchanged, howed_of_owes_true := howed_of_owes_true,
      howed_of_dropSilent := howed_of_dropSilent, htw_unchanged := htw_unchanged,
      htw_restarted := htw_restarted }
  cases hrst_b : ((seg.flags &&& arrive.RST) != 0#u8)
  swap
  · exact tw_branch_rst env hrst_b (hb_rst hrst_b)
  have hrst_s : segSpec.header.flags.rst = false := by rw [hfl_rst, hrst_b]
  by_cases hrej : twPawsBool row2 seg = true ∨
      (twInWin row segSpec = false ∧
        (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))) = false)
  · obtain ⟨h1_paws, h1_oob⟩ := hb_rej hrst_b
      (by rcases hrej with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by rw [hacc_eq]; exact h1, h2⟩)
    refine tw_branch_rej env hrst_b
      (hrej.imp id (fun h => h.1)) ?_ h1_paws h1_oob
    intro hpf
    rcases hrej with h | ⟨-, hzw⟩
    · rw [hpf] at h; cases h
    cases hz : (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
      ((decide (segSpec.header.seq = twRcvNxt row) &&
          (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
        (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack)))
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
      have hsyn_b : ((seg.flags &&& arrive.SYN) != 0#u8) = false := by rw [← hfl_syn]; exact hz.1.2
      rw [hW_row, hz.1.1, hsyn_b] at hzw
      rcases hz.2 with ⟨hsq, ha | hu⟩ | ⟨hsq, ha⟩
      · have hlv : lifted.val = row2.recv.next.val := by
          rw [hc1_pres.recv]; exact congrArg UScalar.val (hat_next.mpr hsq)
        have ha_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true := by rw [← hfl_ack]; exact ha
        rw [hlv, ha_b] at hzw; simp at hzw
      · have hlv : lifted.val = row2.recv.next.val := by
          rw [hc1_pres.recv]; exact congrArg UScalar.val (hat_next.mpr hsq)
        have hu_b : ((seg.flags &&& arrive.URG) != 0#u8) = true := by rw [← hfl_urg]; exact hu
        rw [hlv, hu_b] at hzw; simp at hzw
      · have hlv : lifted.val = row2.recv.next.val + 1 := by
          have hsq1 : seg.seq.val = (row.recv.next.val + 1) % 4294967296 := by
            have := congrArg UInt32.toNat hsq
            rw [hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.seq.hBounds)] at this
            simpa [twRcvNxt, UInt32.toNat_add, UInt32.toNat_ofNat'] using this
          rw [hc1_pres.recv]
          have hdist : TcpLayerAcceptable.dist row.recv.next.val seg.seq.val = 1 := by
            unfold TcpLayerAcceptable.dist; omega
          obtain ⟨l0, hl0, hl0v⟩ := TcpLayerAcceptable.ok_of_spec
            (TcpLayerAcceptable.lift_seq_spec row2.recv.next seg.seq (by
              have := seq.LIMIT_val; have := hc1_rxl; omega))
          rw [hlifted] at hl0
          obtain rfl := Result.ok_injective hl0
          rw [hl0v, hc1_pres.recv]
          unfold TcpLayerAcceptable.lifted
          rw [hdist]
          simp
        have ha_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true := by rw [← hfl_ack]; exact ha
        rw [hlv, ha_b] at hzw; simp at hzw
  · have hpaws_f : twPawsBool row2 seg = false := by
      cases h : twPawsBool row2 seg
      · rfl
      · exact absurd (Or.inl h) hrej
    have hpass : twInWin row segSpec = true ∨
        (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))) = true := by
      cases h1 : twInWin row segSpec
      · right
        cases h2 : (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8))))
        · exact absurd (Or.inr ⟨h1, h2⟩) hrej
        · rfl
      · exact Or.inl rfl
    obtain ⟨h2_syn, h2_noack, h2_ack⟩ := hb_pass hrst_b hpaws_f
      (hpass.imp (fun h => by rw [hacc_eq]; exact h) id)
    -- The segment passed: by acceptability, or by the zero-window allowance
    have hzw_spec : twInWin row segSpec = false →
        twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
        (segSpec.header.seq = twRcvNxt row ∨
          (segSpec.header.flags.ack = true ∧ segSpec.header.seq = twRcvNxt row + 1)) ∧
        (segSpec.header.seq = twRcvNxt row →
          (segSpec.header.flags.ack = true ∨ segSpec.header.flags.urg = true)) := by
      intro hinw
      have hz := hpass.resolve_left (by rw [hinw]; decide)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
      obtain ⟨⟨hw0, hsy0⟩, hcase⟩ := hz
      refine ⟨by rw [← hW_row]; exact hw0, by rw [hfl_syn]; exact hsy0, ?_, ?_⟩
      · rcases hcase with ⟨hl, -⟩ | ⟨hl, ha⟩
        · left; exact hat_next.mp (UScalar.eq_of_val_eq (by rw [hl, hc1_pres.recv]))
        · right; exact ⟨by rw [hfl_ack]; exact ha, hat_next1 (by rw [hl, hc1_pres.recv])⟩
      · intro hsq
        rcases hcase with ⟨-, hfl⟩ | ⟨hl, -⟩
        · rcases hfl with ha | hu
          · left; rw [hfl_ack]; exact ha
          · right; rw [hfl_urg]; exact hu
        · exfalso
          have h1 := congrArg UScalar.val (hat_next.mpr hsq)
          rw [hc1_pres.recv] at hl; omega
    have hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) act →
        ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
          (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) := by
      intro act hsync
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte, twVerd, twVerdW, hpaws_f]
      refine Or.inr ?_
      cases hinw : twInWin row segSpec
      · obtain ⟨hw0, hsy0, hsq, hurg_of⟩ := hzw_spec hinw
        simp only [hinw, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, false_and, and_false]
        split
        · exact hsync
        · exact Or.inr (Or.inr ⟨hw0, hsy0, hsq, hsync⟩)
      · simp only [hinw, ↓reduceIte, reduceCtorEq]
        exact hsync
    have hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
        finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1 := by
      intro hsy hff heq
      cases hinw : twInWin row segSpec
      · obtain ⟨-, -, hsq, -⟩ := hzw_spec hinw
        rcases hsq with hsq | ⟨-, hsq⟩
        · exact fin_ne_prev_of_seq (Or.inl hsq) hff hsy (by rw [← htxt_s]; exact htext_le) heq
        · exact fin_ne_prev_of_seq (Or.inr hsq) hff hsy (by rw [← htxt_s]; exact htext_le) heq
      · have hf := acceptable_false_of_finSeq_eq_prev hff hsy
          (by rw [← htxt_s]; exact htext_le) hW_le heq
        change twInWin row segSpec = false at hf
        rw [hinw] at hf; cases hf
    have hinw_or_zw : twInWin row segSpec = true ∨
        (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
          ((decide (segSpec.header.seq = twRcvNxt row) &&
              (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
            (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack))) = true := by
      cases hinw : twInWin row segSpec
      · right
        obtain ⟨hw0, hsy0, hsq, hurg_of⟩ := hzw_spec hinw
        rcases hsq with hsq | ⟨ha, hsq⟩
        · rcases hurg_of hsq with ha | hu
          · simp [hw0, hsy0, hsq, ha]
          · simp [hw0, hsy0, hsq, hu]
        · simp [hw0, hsy0, hsq, ha]
      · exact Or.inl rfl
    refine tw_branch_ack env hgate hfin_prev hrst_b hpaws_f hinw_or_zw sk' skl' ce'
      hce_of hce_to h2_syn h2_noack ?_
    intro hsyn_f hack_f
    obtain ⟨step, c2a, haa, hcases⟩ := h2_ack hsyn_f hack_f
    refine ⟨step, c2a, haa, hcases.imp id ?_⟩
    rintro ⟨hgo, c3, c4, c5, c6, hh, hts, hce5, htxt, -, -, -, -, -, -, -, hc'⟩
    refine ⟨hgo, c3, c4, c5, c6, hh, ?_, ?_, htxt, ?_⟩
    · rw [hacc_eq] at hts; exact hts
    · rw [hacc_eq] at hce5; exact hce5
    · rw [hacc_eq] at hc'
      exact hc'

#print axioms TcpLayerTopCloseArriveTwClassify.tw_branch_classify

end TcpLayerTopCloseArriveTwClassify
