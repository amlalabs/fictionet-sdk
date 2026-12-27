import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynOffer
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.ListenFromTw
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingFlight
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuFlight
import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingCount
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveListenSyn: the new row's well-formedness and NotBeforeInv -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Part 2: Per-row well-formedness & `NotBeforeInv` for `row'` -/

abbrev AcceptedSynTimers {Bf Rn : Type} (row' : conn.Conn Bf Rn)
    (fromTimeWait : Bool := false) : Prop :=
  row'.timers.retransmit = seq.FAR ∧
  row'.timers.persist = seq.FAR ∧
  row'.timers.time_wait = seq.FAR ∧
  row'.timers.ack = seq.FAR ∧
  row'.timers.idle = seq.FAR ∧
  row'.keep_alive_at = seq.FAR ∧
  row'.user_timeout_at = seq.FAR ∧
  row'.keep_alive_owed = conn.KeepAlive.No ∧
  row'.incarnation.tw_at_far = false ∧
  row'.reopen.from_tw = fromTimeWait ∧
  keepAliveDeadline row' = seq.FAR.val ∧
  userTimeoutDeadline row' = seq.FAR.val ∧
  1000 ≤ row'.rtt_config.minimum.val ∧
  row'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
  row'.timers.wake.val =
    min row'.timers.retransmit.val
      (min row'.timers.ack.val
        (min row'.timers.time_wait.val
          (min row'.timers.persist.val row'.timers.idle.val)))

theorem AcceptedSynTimers.fromTimeWait {B E : Type} {row : conn.Conn B E} {inherited : Bool}
    (timers : AcceptedSynTimers row inherited) : row.reopen.from_tw = inherited := by
  obtain ⟨retransmit, persist, timeWait, ack, idle, keepAlive, userTimeout, keepAliveOwed,
    atFar, fromTimeWait, _⟩ := timers
  exact fromTimeWait

private theorem idle_off_of_settings (ka ut : U64) :
    (if (ka &&& ut) = seq.FAR then conn.Idle.Off else .On) = conn.Idle.Off ↔
      ka = seq.FAR ∧ ut = seq.FAR := by
  have bound (x : U64) : x.val ≤ seq.FAR.val := by
    have far : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
    have bound : x.val < 2 ^ 64 := x.hBounds
    omega
  by_cases masked : (ka &&& ut) = seq.FAR
  · have value := congrArg UScalar.val masked
    rw [UScalar.val_and] at value
    simp only [masked, ↓reduceIte, true_iff]
    exact ⟨UScalar.eq_of_val_eq (Nat.le_antisymm (bound _) (value ▸ Nat.and_le_left)),
      UScalar.eq_of_val_eq (Nat.le_antisymm (bound _) (value ▸ Nat.and_le_right))⟩
  · simp only [masked, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨keep, timeout⟩
    apply masked
    rw [keep, timeout]
    apply UScalar.eq_of_val_eq
    simp [UScalar.val_and]

variable {M Bf Rn Rw Ow : Type}

/-- Row, storage and timing facts installed by the ordinary listener SYN receipt. -/
structure AcceptedSynRowFacts {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (row row' : conn.Conn Bf Rn) (ends : conn.Ends) (clock : U64) : Prop where
  coldMask : ColdMaskSound row'
  state : row'.state = .SynReceived
  generation : row'.generation = row.generation
  reset : row'.reset = .None
  reports : row'.reports = row.reports
  closeReport : row'.reports.close = .None
  owes : row'.owes = true
  notDeferred : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  noAdvice : row'.retrans.negative_advice_owed = false
  receiveStorageShift : tcpShiftFor ((bufLaw laws).view row'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  sendWithinBuffer : row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
  recvRing : RingWf (bufLaw laws) row'.recv_buffer
  sendRing : RingWf (bufLaw laws) row'.send_buffer
  receiveCapacity : ((bufLaw laws).view row'.recv_buffer.storage).length = config.receive_bytes.val
  sendCapacity : ((bufLaw laws).view row'.send_buffer.storage).length = config.send_bytes.val
  earlyCapacity : config.early_runs.val ≤ ((runsLaw laws).view row'.early.rows).length
  sackedCapacity : config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length
  sackBoard : TcpLayerSackInv.SackBoardInv (runsLaw laws) row'
  earlyRuns : TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
      (min row'.recv.edge.val
        (row'.recv.next.val +
          (((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val)))
  ackDelay : row'.ack_delay_ms.val ≤ 200
  challengeBound : row'.challenge.count.val ≤ row'.settings.challenge_limit.val
  keepAliveBound : (row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4))
  userTimeoutBound : (row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4))
  idlePolicy : (row'.idle = conn.Idle.Off ↔
      (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR))
  liveBounds : (seq.CYCLE.val ≤ row'.send.iss.val ∧
      row'.send.iss.val ≤ row'.send.una.val ∧
      row'.send.una.val ≤ row'.send.next.val ∧
      row'.send.next.val ≤ row'.send.max.val ∧
      row'.send.max.val < seq.LIMIT.val ∧
      (row'.send.max.val - row'.send.una.val + finRoom row'.send.fin ≤ 1073741826 ∧ sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val) ∧
      row'.send.window.val ≤ 1073741824 ∧
      row'.send.max_window.val ≤ 1073725440 ∧
      row'.agreed.send_shift.val ≤ 14 ∧
      row'.agreed.receive_shift.val ≤ 14 ∧
      seq.CYCLE.val ≤ row'.recv.irs.val ∧
      row'.recv.irs.val ≤ row'.recv.next.val ∧
      row'.recv.next.val ≤ row'.recv.edge.val ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824 ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 65535 * 2 ^ row'.agreed.receive_shift.val ∧
      row'.recv.edge.val < seq.LIMIT.val - 1 ∧
      (RttProofs.config row'.rtt_config).Valid ∧
      (RttProofs.tcp row'.rtt).Bounded ∧
      1000 ≤ row'.rtt.rto.val ∧ row'.rtt.rto.val ≤ 60000 ∧
      row'.keep_alive_from.val ≤ row'.now.val ∧
      row'.retrans.una_since.val ≤ row'.now.val ∧
      row'.retrans.retry_since.val ≤ row'.now.val ∧
      row'.last_heard.val ≤ row'.now.val ∧
      TxChecksumAndMtuOk row' ∧
      CongestionWf row'.congestion row'.cc.cubic ∧
      (∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
        (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send_buffer.len.val) ∧
        (at'.val < row'.send.una.val → row'.send_buffer.len.val = 0)) ∧
      row'.recv.edge.val - row'.recv.next.val ≤
        ((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val ∧
      (row'.retrans.probe_since = seq.FAR ∨ row'.retrans.probe_since.val ≤ row'.now.val))
  timers : AcceptedSynTimers row'
  synR2 : row'.retrans.r2_syn_ms = conn.r2SynMs
  receiveShift : row'.agreed.receive_shift.val =
      (match row'.agreed.scaling with
      | .On => tcpShiftFor config.receive_bytes.val
      | .Off => 0)
  ends_eq : row'.ends = ends
  now_eq : row'.now = clock
  una_iss : row'.send.una = row'.send.iss
  receiveWindow : row'.recv.edge.val - row'.recv.next.val ≤ 1073741824
  issued : row'.incarnation.isn = .Due
  max_iss : row'.send.max = row'.send.iss
  una_max : row'.send.una = row'.send.max
  opened_eq : row'.opened = row.opened
  ecnHoldOff : row'.ecn.timer_hold = false
  iss_cycle : row'.send.iss = seq.CYCLE
  stamped : row'.send_cold.ts_bytes_at = 0#u64

theorem accept_syn_row_wf {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff deviceMtu = ok row') :
    AcceptedSynRowFacts laws config row row' ends eff := by
  obtain ⟨r1, hacc1, h1_st, h1_gen, h1_ends, -, h1_now, h1_owes, -, h1_tx, -, h1_isn, h1_rst, h1_rep,
      h1_iss, h1_una, h1_nxt, h1_max, -, h1_fin, h1_sbs, h1_sbst, h1_sbl,
      h1_irs, h1_rnxt, h1_red, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, -, h1_sr, h1_sl, h1_ss, h1_rs,
      h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    accept_syn_with_mtu_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } mss ws sack_perm sg ends eff deviceMtu
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨acceptedFacts, _, keepSettings, keepFar, _⟩ := accept_syn_with_mtu_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } row' mss ws sack_perm sg ends eff deviceMtu hlis hacc
  obtain ⟨hcms, hrtt_v, hrtt_b, hrto_lo, hrto_hi, hcg_wf, hmw, hwnd, hed_diff, hed_lim,
      hka_fr, huna_s, hout_s, hlh, hidle_f, hka_at, hut_at, hka_ow, hprb,
      hopened, hro_eq, -, hid_eq, had_eq, hka_eq, hut_eq, _, -, -, hch_eq, -,
      -, -, hhold, -, -, -, -, -, -, hrtt_min,
      hed_sh, hed_room, hps_far, hnega_f, -, -, -, hrcfg_eq,
      -, -, -, stamped, -, -, -, _, -, -, synR2Eq, receivedShift, -⟩ := acceptedFacts
  have hwf := hrows.slot_wf at_ row hslot
  have hcl_rep : row.reports.close = .None :=
    hrows.live_no_close_report at_ row hslot (by rw [hlis]; intro hc; cases hc)
  have hftw_f : row.reopen.from_tw = false := listen_from_tw_false hrows hslot hlis
  have htw_at_f : row.incarnation.tw_at_far = false :=
    (hnb.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have idlePolicy : row'.idle = conn.Idle.Off ↔
      row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR := by
    rw [hid_eq, hka_eq, hut_eq]
    exact idle_off_of_settings row.keep_alive_ms row.user_timeout_ms
  have keepReset : row'.reset = .None :=
    h1_rst.trans (hrows.live_no_reset at_ row hslot (by rw [hlis]; exact conn.State.noConfusion))
  have hring_r : RingWf (bufLaw laws) row'.recv_buffer :=
    ⟨by rw [h1_rbs]; exact hwf.recv_ring.1,
     by rw [h1_rbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_rbst]; exact hpos,
      fun _ => ⟨by rw [h1_rbst]; rfl, by rw [h1_rbl]; rfl⟩⟩⟩
  have hring_s : RingWf (bufLaw laws) row'.send_buffer :=
    ⟨by rw [h1_sbs]; exact hwf.send_ring.1,
     by rw [h1_sbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_sbst]; exact hpos,
      fun _ => ⟨by rw [h1_sbst]; rfl, by rw [h1_sbl]; rfl⟩⟩⟩
  have hlim : seq.CYCLE.val < seq.LIMIT.val := by simp [seq.CYCLE_eq, seq.LIMIT_eq]
  have hkad : keepAliveDeadline row' = seq.FAR.val := by
    unfold keepAliveDeadline; simp [h1_st]
  have hfh : row'.incarnation.retrans.first_handoff = .None := by
    match (TcpEffect.accept_syn_with_mtu_effect _ _ _ _ _ _ _ _ _ _ _ _ _).mp hacc with
    | .accepted (agree := agree) (refreshColdMask := masking) (offerSynWindow := offer) .. =>
      obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
      cases Library.ok_inj (masking.symm.trans mask)
      cases (TcpEffect.offer_syn_window_effect _ _ _ _ _ _).mp offer with
      | offer _ _ _ =>
        cases (TcpEffect.agree_effect _ _ _ _ _ _ _ _ _ _ _).mp agree with
        | agreed _ _ _ _ href =>
          obtain ⟨_, mask', -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
          cases Library.ok_inj (href.symm.trans mask')
          rfl
  have hund : TcpEffect.undelivered row' = false :=
    TcpEffect.undelivered_none (h1_max.trans h1_una.symm) hfh
  have hutd : userTimeoutDeadline row' = seq.FAR.val := by
    unfold userTimeoutDeadline; simp [h1_st, h1_una, h1_max, hprb, hund]
  refine ⟨hcms, h1_st, h1_gen, keepReset, h1_rep,
    by rw [h1_rep]; exact hcl_rep, h1_owes, h1_cd, hnega_f,
    by rw [h1_rbs]; exact hrows.rx_shift_eq at_ row hslot,
    by
      unfold textStart
      rw [h1_iss, h1_una, h1_max, h1_fin]
      exact (Nat.le_max_left _ _).trans (Nat.le_add_right _ _),
    hring_r, hring_s,
    by rw [h1_rbs]; exact hwf.recv_storage,
    by rw [h1_sbs]; exact hwf.send_storage,
    by rw [h1_er]; exact hwf.early_rows,
    by rw [h1_sr]; exact hwf.sacked_rows,
    runsInv_zero (runsLaw laws) row'.sacked _ _ h1_sl,
    runsInv_zero (runsLaw laws) row'.early _ _ h1_el,
    by rw [had_eq]; exact hwf.ack_delay_le,
    by rw [hch_eq]; simp [conn.ChallengeLimit.DEFAULT_eq],
    by rw [hka_eq]; exact hwf.keep_alive_ms_ok,
    by rw [hut_eq]; exact hwf.user_timeout_ms_ok,
    idlePolicy,
    ⟨by rw [h1_iss], by rw [h1_iss, h1_una], by rw [h1_una, h1_nxt], by rw [h1_nxt, h1_max],
      by rw [h1_max]; exact hlim,
      ⟨by rw [h1_una, h1_max, Nat.sub_self]; have := finRoom_le_one row'.send.fin; omega,
        by apply sendCeil_of_cycle; unfold sendEnd textStart; rw [h1_iss, h1_una, h1_sbl, h1_fin]; simp [seq.CYCLE_eq, seq.LIMIT_eq]⟩, hwnd, hmw, h1_ss, h1_rs,
      by rw [h1_irs]; exact Nat.le_add_right _ _,
      by rw [h1_irs, h1_rnxt]; exact Nat.le_succ _,
      h1_red, hed_diff, hed_sh, hed_lim,
      hrtt_v (hrows.next_rtt_default at_ row hslot),
      hrtt_b (hrows.next_rtt_default at_ row hslot),
      hrto_lo (hrows.next_rtt_default at_ row hslot),
      hrto_hi (hrows.next_rtt_default at_ row hslot),
      by rw [hka_fr, h1_now], by rw [huna_s, h1_now], by rw [hout_s, h1_now], by rw [hlh, h1_now],
      h1_tx, hcg_wf, (fun at' hf => by rw [h1_fin] at hf; cases hf), hed_room, Or.inl hps_far⟩,
    ⟨h1_tr, h1_tp, h1_ttw, h1_ta, hidle_f, hka_at, hut_at, hka_ow,
      keepFar.trans htw_at_f,
      by rw [hro_eq]; exact hftw_f,
      hkad, hutd,
      hrtt_min (hrows.next_rtt_default at_ row hslot),
      hrcfg_eq (hrows.next_rtt_default at_ row hslot),
      by rw [h1_tw, h1_tr, h1_ta, h1_ttw, h1_tp, hidle_f]⟩, ?_, ?_, h1_ends, h1_now, h1_una.trans h1_iss.symm, hed_diff, h1_isn,
    h1_max.trans h1_iss.symm, h1_una.trans h1_max.symm, hopened, hhold, h1_iss, stamped⟩
  · rw [synR2Eq]
    exact hrows.retrans_limits_wf at_ row hslot
  · rw [receivedShift, h1_rbs]
    rw [hrows.rx_shift_eq at_ row hslot]
    rfl

/-- The ordinary accepted SYN installs the same row clauses and storage
bounds whether the listener was selected directly or by a handoff. -/
theorem accepted_syn_row_frame {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l finalLog : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {ts_off : U32} {last : Option (Inc Msg)} {recordId : Nat}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok row')
    (offsetRun : ts_offset key ends = ok ts_off)
    (latest : last = some inc') :
    let finalRow := { row' with incarnation.send_cold.ts_offset := listenOffset row' ts_off }
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) finalLog recordId finalRow inc' →
    RowClauses laws config key finalRow ∧ RowSlotWf deviceMtu laws config last finalLog recordId finalRow := by
  intro finalRow matchedFinalRow
  have rowFacts :=
    @accept_syn_row_wf _ _ M Bf Rn Rw Ow mem laws config key s cs l at_ row row'
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff hrows hnb hslot hlis hacc
  obtain ⟨_, _, _, _, hgen_pos⟩ := (hrows.slot_wf at_ row hslot).listener hlis
  have offsetValue : ts_off.val = (tcpTsOffset key
      (match ends.network with
        | .V4 source destination => TcpProtoSpec.Network.ipv4 source.bv destination.bv
        | .V6 source destination => TcpProtoSpec.Network.ipv6 source.bv destination.bv)
      (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
    obtain ⟨computed, evaluated, value⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec key ends
    rw [offsetRun] at evaluated
    obtain rfl := ok_inj evaluated
    exact value.trans (Nat.mod_eq_of_lt (value ▸ ts_off.hBounds)).symm
  constructor
  · have sameNextRtt : finalRow.next_rtt_config = row.next_rtt_config := by
      change row'.next_rtt_config = ({ row with now := eff }).next_rtt_config
      exact TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_next_rtt_config _ _ _ _ hacc
    exact
      (hrows.rows at_ row hslot).frame [.coldMask, .coldTx, .coldRx, .state, .reset,
          .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin,
          .recvNext, .recvEdge, .recvStorage, .recvLen, .r2Syn, .ends, .tsOffset,
          .receiveShift, .scaling, .earlyLen, .offerTimestamps, .activeTsOffer, .stamps]
          (by row_same)
          (by
            row_rest
            case coldMaskSound =>
              exact rowFacts.coldMask
            case liveNoReset =>
              exact fun hne => by
                exact rowFacts.reset
            case liveNoCloseReport =>
              exact fun hne => by
                exact rowFacts.closeReport
            case estFinNone =>
              exact fun established => by
                rw [rowFacts.state] at established; cases established
            case closedFinNone =>
              exact fun closed => by rw [rowFacts.state] at closed; cases closed
            case issLt =>
              show row'.send.iss.val < _
              rw [rowFacts.iss_cycle]; have := seq.CYCLE_val; omega
            case estRecvFin =>
              exact fun established => by
                rw [rowFacts.state] at established; cases established
            case rxShiftEq =>
              exact rowFacts.receiveStorageShift
            case retransLimitsWf =>
              exact rowFacts.synR2
            case synUnaIssSync =>
              exact fun hft => by
                exact ⟨fun _ => rowFacts.una_iss, fun _ => Or.inr (Or.inl rowFacts.state)⟩
            case tsOffsetSync =>
              exact fun hft hmay => by
                have hon : row'.incarnation.agreed.stamps = .On := hmay.stamps (by
                  show row'.incarnation.state ≠ .SynSent
                  rw [show row'.incarnation.state = .SynReceived from rowFacts.state]; nofun)
                have hoffer := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_offer_of_stamps _ _ _ _ (bufLaw laws) hlis hacc hon
                dsimp only [finalRow]
                rw [rowFacts.ends_eq, show TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off = ts_off by
                  simp [TcpLayerTopHandshakeConnSpecs.listenOffset, hoffer]]
                exact offsetValue
            case receiveShiftSync =>
              exact fun hft => by
                dsimp only [finalRow]
                rw [rowFacts.state]
                cases scaling : row'.agreed.scaling <;>
                  simpa only [scaling] using rowFacts.receiveShift
            case preSyncClean =>
              refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [rowFacts.state] at h <;> cases h
            case sendMaxLeBuf =>
              exact fun hft => by
                exact rowFacts.sendWithinBuffer)
  · have noClosed : finalRow.state ≠ .Closed := fun closed => by rw [rowFacts.state] at closed; cases closed
    have noListen : finalRow.state ≠ .Listen := fun listen => by rw [rowFacts.state] at listen; cases listen
    have hr'_set : row'.settings = row.settings :=
      (accept_syn_with_mtu_estimator_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := eff } row' decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends eff deviceMtu hlis hacc).2.2.1
    refine ⟨rowFacts.recvRing, rowFacts.sendRing, rowFacts.receiveCapacity, rowFacts.sendCapacity, rowFacts.earlyCapacity, rowFacts.sackedCapacity, rowFacts.sackBoard, rowFacts.earlyRuns,
      rowFacts.ackDelay, rowFacts.challengeBound, rowFacts.keepAliveBound, rowFacts.userTimeoutBound,
      by simpa [finalRow, hr'_set] using (hrows.slot_wf at_ row hslot).keep_alive_intvl_ms_ok,
      by simpa [finalRow, hr'_set] using (hrows.slot_wf at_ row hslot).keep_alive_probes_ok,
      rowFacts.idlePolicy,
      fun hcl => (noClosed hcl).elim, fun hl => (noListen hl).elim, fun _ => ?_,
      by
        have cleared := TcpLayerListenMtu.accept_syn_with_mtu_flight hacc
        exact (FlightSlotWf.of_cleared (runsLaw laws) _ _ _ _ _).of_eq cleared.1,
      fun _ => TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_none_counted (row' := row') hacc,
      .of_live noClosed noListen, fun _ => rowFacts.una_max⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := rowFacts.liveBounds
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
      inc', latest, matchedFinalRow, by rw [rowFacts.generation]; exact hgen_pos⟩

end TcpLayerTopHandshakeArriveListenSyn
