import TcpLayerTopTimersBurstHost
import TcpLayerTopTimersBurstSentSentFacts
import TcpLayerTopTimersTickRow
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersEmitRow
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersRowEmit
import TcpLayerTopHandshakeConnOps
import TcpLayerTopTimersSendRfc
import TcpLayerTopTimersSendEndpoint
import TcpLayerTopTimersReset
import TcpLayerTopDataRing
import TcpLayerTopFrame
import TcpLayerTopFrameHost
import TcpLayerTopFrameHostDue
import TcpLayerTopDataRelOnTime
import TcpLayerTopHandshakeIcmpSpecsReading
import TcpLayerTopHandshakeIcmpSpecsFlightAbort
import TcpLayerTopHandshakeIcmpSpecsUpsert
import TcpLayerTopHandshakeIcmpSpecsHostReads
import TcpLayerTopHandshakeHostLog
import TcpLayerTopDataCong
import TcpLayerTopDataKept
import TcpLayerTopTimersProgress


/-! # TcpLayerTopTimersRowUnsent: output.Conn.sent total from a built segment: resend_waits, resent, the tail, the rearm and every step (one module: the steps restate each other's matches) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4A_SentTotal

private theorem resend_waits_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn}
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (pl : output.Plan) :
    ∃ b : Bool, output.Conn.resend_waits mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row pl = ok b := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  unfold output.Conn.resend_waits
  split
  · exact ⟨false, rfl⟩
  · split
    · exact ⟨false, rfl⟩
    · split
      · cases hs : row.incarnation.agreed.stamps
        · simp [hs]
        · simp only [hs, ↓reduceIte, bind_ok]
          cases hst : row.incarnation.state <;> simp only [hst, bind_ok]
          all_goals
            first
            | exact ⟨false, rfl⟩
            | (
                let row' : conn.Conn Bf Rn :=
                  { row with incarnation := { row.incarnation with
                      agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } }
                have hsack' : TcpLayerSackInv.SackBoardInv (runsLaw laws) row' := by
                  cases row; exact hsack
                have hp_res : ∃ o, output.Conn.plan_resend bR bM eR eM row' = ok o := by
                  unfold output.Conn.plan_resend
                  cases hres : row.incarnation.resend
                  · simp only [row', hres, bind_ok]
                    exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM (runsLaw laws) row' hsack' hmax_lt huna_le
                  · simp only [row', hres, bind_ok]
                    exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM (runsLaw laws) row' hsack' hmax_lt huna_le
                  · simp only [row', hres, bind_ok]
                    exact TcpLayerTopTimersPlan.plan_lost_total bR bM eR eM (runsLaw laws) row' hsack' hmss hmax_lt hspan
                obtain ⟨o, ho⟩ := hp_res
                have hrow_eq :
                    ({ row with incarnation := { row.incarnation with
                        state := row.incarnation.state,
                        agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } } :
                        conn.Conn Bf Rn) = row' := by
                  cases row; rfl
                change ∃ b, (do
                  let o1 ← output.Conn.plan_resend bR bM eR eM
                    { row with incarnation := { row.incarnation with
                        state := row.incarnation.state,
                        agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } }
                  match o1 with
                  | none => ok false
                  | some rs => if rs.text > 0#u64 then ok true else ok false) = ok b
                rw [hrow_eq, ho, bind_ok]
                cases o with
                | none => exact ⟨false, rfl⟩
                | some rs =>
                  dsimp only
                  by_cases h : rs.text > 0#u64
                  · simp only [h, ↓reduceIte]; exact ⟨true, rfl⟩
                  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ⟨false, rfl⟩)
      · exact ⟨false, rfl⟩

private theorem u64_add_exists {a b : U64} (hle : a.val + b.val ≤ U64.max) :
    ∃ c : U64, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by simpa using hle))
  exact ⟨c, hc, hcv⟩

private theorem resent_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (start text prev_max : U64)
    (hadd : start.val < prev_max.val → start.val + text.val ≤ U64.max) :
    ∃ c1, output.Conn.resent bR bM eR eM row start text prev_max = ok c1 ∧
      c1.incarnation.state = row.incarnation.state ∧
      c1.incarnation.send = row.incarnation.send ∧
      c1.incarnation.agreed = row.incarnation.agreed ∧
      c1.incarnation.congestion.cwnd = row.incarnation.congestion.cwnd ∧
      c1.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh ∧
      c1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      c1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      c1.incarnation.rtt = row.incarnation.rtt ∧
      c1.incarnation.recv = row.incarnation.recv ∧
      c1.incarnation.cold_mask = row.incarnation.cold_mask ∧
      c1.settings = row.settings ∧
      c1.incarnation.idle = row.incarnation.idle ∧
      c1.incarnation.last_send = row.incarnation.last_send ∧
      c1.incarnation.timers = row.incarnation.timers ∧
      c1.incarnation.keep_alive_from = row.incarnation.keep_alive_from ∧
      c1.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
      c1.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      c1.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      c1.incarnation.probes_unanswered = row.incarnation.probes_unanswered ∧
      c1.incarnation.probe_answered = row.incarnation.probe_answered ∧
      c1.incarnation.retrans = row.incarnation.retrans ∧
      c1.incarnation.ecn = row.incarnation.ecn ∧
      c1.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
      c1.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
      c1.incarnation.send_cold.ts_offset = row.incarnation.send_cold.ts_offset ∧
      c1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      c1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      c1.incarnation.send_cold.limited_credit = row.incarnation.send_cold.limited_credit ∧
      c1.incarnation.send_cold.limited_sent = row.incarnation.send_cold.limited_sent ∧
      c1.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent ∧
      c1.incarnation.send_cold.largest_flight_segment = row.incarnation.send_cold.largest_flight_segment ∧
      c1.incarnation.recv_cold = row.incarnation.recv_cold ∧
      c1.send_buffer = row.send_buffer ∧
      c1.recv_buffer = row.recv_buffer ∧
      c1.early = row.early ∧
      c1.sacked = row.sacked ∧
      c1.reset = row.reset ∧
      c1.reopen = row.reopen ∧
      c1.reports = row.reports ∧
      c1.now = row.now := by
  unfold output.Conn.resent
  by_cases hskip : ((start >= prev_max) || (text = 0#u64)) = true
  · simp only [hskip, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩; repeat (first | exact rfl | constructor)
  · have hlt : start.val < prev_max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
      have h1 : ¬ (prev_max.val ≤ start.val) := hskip.1
      omega
    obtain ⟨i, hi, _⟩ := u64_add_exists (hadd hlt)
    have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
    simp only [hskip, Bool.false_eq_true, ↓reduceIte, hi, bind_ok]
    cases hrep : row.incarnation.congestion.repair <;>
      cases hres : row.incarnation.resend <;>
      simp only [hrep, hres, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair, hsub]
    all_goals
      first
      | (refine ⟨_, rfl, ?_⟩; repeat (first | exact rfl | constructor))
      | (split <;> (refine ⟨_, rfl, ?_⟩; repeat (first | exact rfl | constructor)))

private theorem coldMaskSound_of {Bf Rn : Type} {r r' : conn.Conn Bf Rn}
    (hcm : ColdMaskSound r)
    (hmask : r'.incarnation.cold_mask = r.incarnation.cold_mask)
    (htx : coldTx r' = coldTx r)
    (hrx : coldRx r' = true → coldRx r = true) :
    ColdMaskSound r' := by
  constructor
  · intro h
    change (r'.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
    rw [hmask]; exact hcm.1 (by rwa [← htx])
  · intro h
    change (r'.incarnation.cold_mask.val &&& conn.COLD_RX.val) ≠ 0
    rw [hmask]; exact hcm.2 (hrx h)

private theorem syn_of_syn_fin_syn (flags : U8)
    (h : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) :
    (flags &&& arrive.SYN) ≠ 0#u8 := by
  intro hz
  apply h
  have h1 : arrive.SYN = 2#u8 := by simp [arrive.SYN]
  have h2 : arrive.FIN = 1#u8 := by simp [arrive.FIN]
  rw [h1] at hz
  rw [h1, h2]
  apply UScalar.eq_of_val_eq
  have hzv : (flags &&& 2#u8).val = 0 := congrArg UScalar.val hz
  have hband : (flags &&& 2#u8).val = flags.val &&& 2 := rfl
  have hband2 : ((flags &&& (2#u8 ||| 1#u8)) &&& 2#u8).val = (flags.val &&& (2 ||| 1)) &&& 2 := rfl
  rw [hband] at hzv
  rw [hband2]
  rw [Nat.and_assoc, show (2 ||| 1) &&& 2 = 2 from by decide]
  exact hzv

private theorem idle_on_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    alive.Conn.idle_on bR bM eR eM row =
      ok (match row.incarnation.idle with | .Off => false | .On => true) := by
  unfold alive.Conn.idle_on
  cases row.incarnation.idle <;> rfl

private theorem fromU64Bool_val (b : Bool) :
    (core.convert.num.FromU64Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

private theorem sent_cold_preserves_idle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} {pl : output.Plan} {prev_max endSeq now : U64}
    (h : output.Conn.sent_cold bR bM eR eM row pl prev_max endSeq now = ok row') :
    row'.incarnation.idle = row.incarnation.idle := by
  have htail : ∀ {r0 r1 : conn.Conn B E},
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM r0 pl prev_max endSeq now = ok r1 →
      r0.incarnation.idle = row.incarnation.idle →
      r1.incarnation.idle = row.incarnation.idle := by
    intro r0 r1 ht hr0
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    have hs1_id : s1.incarnation.idle = r0.incarnation.idle := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · rfl
        · dsimp only; split <;> rfl
      · obtain rfl := ok_inj hs1; rfl
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    have hs2_id : s2.incarnation.idle = s1.incarnation.idle := by
      split at hs2
      · obtain ⟨hs2_eq, _⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hs2
        rw [hs2_eq]
      · obtain rfl := ok_inj hs2; rfl
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    split at ht
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht; obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
    · obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · exact htail h rfl
  · exact htail h rfl

private theorem conn_mk_eta {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    ({
      incarnation := {
        state := c.incarnation.state,
        ack_owed := c.incarnation.ack_owed,
        idle := c.incarnation.idle,
        resend := c.incarnation.resend,
        keep_alive_owed := c.incarnation.keep_alive_owed,
        ts_recent := c.incarnation.ts_recent,
        cold_mask := c.incarnation.cold_mask,
        has_rx_ack_window := c.incarnation.has_rx_ack_window,
        last_rx_ack_window := c.incarnation.last_rx_ack_window,
        last_ack_sent := c.incarnation.last_ack_sent,
        last_send := c.incarnation.last_send,
        ends := c.incarnation.ends,
        tx_base_sum := c.incarnation.tx_base_sum,
        tx_max_len := c.incarnation.tx_max_len,
        agreed := c.incarnation.agreed,
        timers := {
          retransmit := c.incarnation.timers.retransmit,
          persist := c.incarnation.timers.persist,
          time_wait := c.incarnation.timers.time_wait,
          ack := c.incarnation.timers.ack,
          idle := c.incarnation.timers.idle,
          wake := c.incarnation.timers.wake
        },
        send := c.incarnation.send,
        recv := c.incarnation.recv,
        congestion := c.incarnation.congestion,
        rtt := c.incarnation.rtt,
        rtt_config := c.incarnation.rtt_config,
        opened := c.incarnation.opened,
        isn := c.incarnation.isn,
        probes_unanswered := c.incarnation.probes_unanswered,
        probe_answered := c.incarnation.probe_answered,
        last_heard := c.incarnation.last_heard,
        keep_alive_from := c.incarnation.keep_alive_from,
        outstanding_since := c.incarnation.outstanding_since,
        keep_alive_at := c.incarnation.keep_alive_at,
        user_timeout_at := c.incarnation.user_timeout_at,
        soft_error := c.incarnation.soft_error,
        retrans := c.incarnation.retrans,
        karn := c.incarnation.karn,
        challenge := c.incarnation.challenge,
        ecn := c.incarnation.ecn,
        send_cold := c.incarnation.send_cold,
        recv_cold := c.incarnation.recv_cold,
        cc := c.incarnation.cc,
        tw_at_far := c.incarnation.tw_at_far
      },
      recovery_exit := c.recovery_exit,
      settings := c.settings,
      owes := c.owes,
      changed := c.changed,
      now := c.now,
      bound := c.bound,
      reset := c.reset,
      generation := c.generation,
      reports := c.reports,
      reopen := c.reopen,
      sacked := c.sacked,
      send_buffer := c.send_buffer,
      recv_buffer := c.recv_buffer,
      early := c.early
    } : conn.Conn Bf Rn) = c := rfl

private theorem sent_tail_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now : U64) (self1 : conn.Conn Bf Rn) (syn_fin : U8) (end1 : U64)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∀ (self5b : conn.Conn Bf Rn) (tc2 : Bool),
    HasFourTuple self5b.incarnation.state →
    self5b.incarnation.send.iss = row.incarnation.send.iss →
    self5b.incarnation.send.una = row.incarnation.send.una →
    self5b.incarnation.idle = row.incarnation.idle →
    self5b.incarnation.agreed = row.incarnation.agreed →
    (b.plan.text = 0#u64 → ColdMaskSound self5b) →
    ∃ (after : conn.Conn Bf Rn), (do
      let self6 : conn.Conn Bf Rn ←
        if syn_fin != 0#u8 then
          if b.plan.text = 0#u64 then
            if (self5b.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan
                row.incarnation.send.max end1 now
            else ok self5b
          else ok self5b
        else ok self5b
      let unsent : U64 ← conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst self6
      let (i27, timer_changed2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc2)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 : U64 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, tc2)
      let self7 : conn.Conn Bf Rn ←
        if (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true then
          alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { self6 with incarnation := { self6.incarnation with
              timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with
            timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 : conn.Conn Bf Rn ←
        if timer_changed2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
            (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← @conn.Resend.rec
        (fun _ => Result (conn.Resend × Bool)) (ok (conn.Resend.No, true))
        (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
        self9.incarnation.resend
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
        (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false, reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok after := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set idle : Bool := match self1.incarnation.idle with | .Off => false | .On => true
  intro self5b tc2 hs6_ft hs6_iss hs6_una hs6_id hs6_ag hcm6_zero
  have hstep7 : ∃ self6, (if syn_fin != 0#u8 then
        if b.plan.text = 0#u64 then
          if (self5b.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
            output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan row.incarnation.send.max end1 now
          else ok self5b
        else ok self5b
      else ok self5b) = ok self6 ∧
      HasFourTuple self6.incarnation.state ∧
      self6.incarnation.send.iss = row.incarnation.send.iss ∧
      self6.incarnation.send.una = row.incarnation.send.una ∧
      self6.incarnation.idle = row.incarnation.idle ∧
      self6.incarnation.agreed = row.incarnation.agreed := by
    by_cases hsf_nz : (syn_fin != 0#u8) = true
    · simp only [hsf_nz, ↓reduceIte]
      by_cases htxt0 : b.plan.text = 0#u64
      · simp only [htxt0, ↓reduceIte]
        by_cases hm_nz : ((self5b.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
        · obtain ⟨self6, hsc6, _, hsc_st, _, _, _, hsc_snd, _, _, _, hsc_ag, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
            TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM self5b b.plan row.incarnation.send.max end1 now (hcm6_zero htxt0)
          change output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan row.incarnation.send.max end1 now = ok self6 at hsc6
          simp only [hm_nz, ↓reduceIte, hsc6]
          refine ⟨self6, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsc_st]; exact hs6_ft
          · rw [hsc_snd]; exact hs6_iss
          · rw [hsc_snd]; exact hs6_una
          · exact (sent_cold_preserves_idle bR bM eR eM hsc6).trans hs6_id
          · rw [hsc_ag]; exact hs6_ag
        · simp only [hm_nz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
      · simp only [htxt0, ↓reduceIte]
        exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
    · simp only [hsf_nz, Bool.false_eq_true, ↓reduceIte]
      exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
  obtain ⟨self6, hs7_eq, hs7_ft, hs7_iss, hs7_una, hs7_id, hs7_ag⟩ := hstep7
  rw [hs7_eq, bind_ok]
  obtain ⟨unsent_v, huns_eq, _⟩ := TcpLayerTopTimersTickRto.conn_unsent_spec bR bM eR eM self6
  change conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst self6 = ok unsent_v at huns_eq
  rw [huns_eq, bind_ok]
  have hpers_ex : ∃ p_t tc3, (if (unsent_v = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
        if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
        else ok (self6.incarnation.timers.persist, tc2)
      else
        if self6.incarnation.timers.persist = seq.FAR then do
          let i28 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst self6
          ok (core.num.U64.saturating_add now i28, true)
        else ok (self6.incarnation.timers.persist, tc2)) = ok (p_t, tc3) := by
    by_cases hu : ((unsent_v = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true
    · simp only [hu, ↓reduceIte]; split <;> exact ⟨_, _, rfl⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hpf : self6.incarnation.timers.persist = seq.FAR
      · obtain ⟨d, hd, _⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self6
        change output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst self6 = ok d at hd
        simp only [hpf, ↓reduceIte, hd, bind_ok]
        exact ⟨_, _, rfl⟩
      · simp only [hpf, ↓reduceIte]; exact ⟨_, _, rfl⟩
  obtain ⟨p_t, tc3, hpers_eq⟩ := hpers_ex
  rw [hpers_eq, bind_ok]; dsimp only [uncurry_apply_pair]
  set pre7 : conn.Conn Bf Rn := { self6 with
    incarnation := { self6.incarnation with
      timers := { self6.incarnation.timers with persist := p_t } } }
  have hstep8 : ∃ self7, (if idle then alive.Conn.arm_idle bR bM eR eM pre7 else ok pre7) = ok self7 := by
    cases idle
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨pre7, rfl⟩
    · obtain ⟨ka, ut, idle_t, wake_t, harm, _⟩ := TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM pre7
        (fun _ => by rw [hs7_iss, hs7_una]; exact hiss_una)
      simp only [↓reduceIte, harm]; exact ⟨_, rfl⟩
  obtain ⟨self7, hs8_eq⟩ := hstep8
  dsimp only [bR, bM, eR, eM, pre7, idle] at hs8_eq
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
    [uncurry_apply_pair]
  rw [hs8_eq, bind_ok]
  have hstep9 : ∃ self8, (if tc3 then do
      let t1 ← conn.Timers.settle self7.incarnation.timers
      ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
    else ok self7) = ok self8 := by
    cases tc3
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨self7, rfl⟩
    · obtain ⟨w, hw, _⟩ := TcpLayerTopTimersTickRow.timers_settle_spec self7.incarnation.timers
      simp only [↓reduceIte, hw, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨self8, hs9_eq⟩ := hstep9
  rw [hs9_eq, bind_ok]
  have hstep10 : ∃ self9 more_text, (if unsent_v > 0#u64 then do
        let (n, b8) ← match self8.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self8.incarnation.timers.persist self8.now
        ok ({ self8 with settings := { self8.settings with nagle := n } },
          (((unsent_v >= self8.incarnation.agreed.send_mss) || b8) ||
          (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
      else ok (self8, false)) = ok (self9, more_text) := by
    by_cases hu : unsent_v > 0#u64
    · simp only [hu, ↓reduceIte]
      have hn : ∃ n b8, (match self8.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)) = ok (n, b8) := by
        cases self8.settings.nagle <;> exact ⟨_, _, rfl⟩
      obtain ⟨n, b8, hn⟩ := hn
      rw [hn, bind_ok]
      simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
      have hrc : ∃ b9, seq.reached self8.incarnation.timers.persist self8.now = ok b9 := by
        unfold seq.reached; exact ⟨_, rfl⟩
      obtain ⟨b9, hrc⟩ := hrc
      rw [hrc, bind_ok]
      exact ⟨_, _, rfl⟩
    · simp only [hu, ↓reduceIte]; exact ⟨self8, false, rfl⟩
  obtain ⟨self9, more_text, hs10_eq⟩ := hstep10
  rw [hs10_eq, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  have hf_ex : ∃ f b8, (match self9.incarnation.send.fin with
      | conn.Fin.None => ok (conn.Fin.None, true)
      | conn.Fin.Queued => ok (conn.Fin.Queued, false)
      | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)) = ok (f, b8) := by
    cases self9.incarnation.send.fin <;> exact ⟨_, _, rfl⟩
  obtain ⟨f, b8, hf_ex⟩ := hf_ex
  have hr9_ex : ∃ r9 b9, (conn.Resend.rec (ok (conn.Resend.No, true))
      (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
      self9.incarnation.resend) = ok (r9, b9) := by
    cases self9.incarnation.resend <;> exact ⟨_, _, rfl⟩
  obtain ⟨r9, b9, hr9_ex⟩ := hr9_ex
  have hka1_ex : ∃ ka1 b10, (match self9.incarnation.keep_alive_owed with
      | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
      | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (ka1, b10) := by
    cases self9.incarnation.keep_alive_owed <;> exact ⟨_, _, rfl⟩
  obtain ⟨ka1, b10, hka1_ex⟩ := hka1_ex
  have hr10_ex : ∃ r10 b11, (match self9.reset with
      | conn.Reset.None => ok (conn.Reset.None, true)
      | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)) = ok (r10, b11) := by
    cases self9.reset <;> exact ⟨_, _, rfl⟩
  obtain ⟨r10, b11, hr10_ex⟩ := hr10_ex
  rw [hf_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hr9_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hka1_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hr10_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

private theorem sent_rearm_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now : U64) (self1 : conn.Conn Bf Rn) (syn_fin : U8) (end1 : U64)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∀ (self5 self5a : conn.Conn Bf Rn) (tc2a : Bool) (rto : U64),
    ColdMaskSound self5 →
    HasFourTuple self5a.incarnation.state →
    self5a.incarnation.send.iss = row.incarnation.send.iss →
    self5a.incarnation.send.una = row.incarnation.send.una →
    self5a.incarnation.idle = row.incarnation.idle →
    self5a.incarnation.agreed = row.incarnation.agreed →
    (b.plan.text = 0#u64 → self5a = self5) →
    ∃ (after : conn.Conn Bf Rn), (do
      let (s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a, i12, i13,
        i14, i15, i16, i17, s2, r2, c, t, tc_v, o, i18, i19, a1, i20, i21, i22, i23,
        i24, o1, rl, kr, cl, es, sc, rc, c1, b4, rexA, s3, b5, b6, i25, b7, r3, i26, r4,
        rs, r5, r6, r7, r8, timer_changed1) ← do
        let (i49, s7, rl2, es2, b14) ←
          if (end1 != b.plan.seq) &&
              ((self5.incarnation.timers.retransmit = seq.FAR) ||
               (row.incarnation.send.max = self5.incarnation.send.una)) then do
            let (fh, first_deferred) ←
              match self5a.incarnation.retrans.first_handoff with
              | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
              | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
            let (i50, i51, fh1, b15, es3) ←
              if first_deferred then do
                let fh2 : conn.FirstHandoff ← if end1 > row.incarnation.send.max
                  then ok conn.FirstHandoff.None else ok fh
                ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
                  fh2, self5a.incarnation.retrans.r1_advised, self5a.incarnation.ecn)
              else do
                let (i52, i53, b16) ←
                  if ((self5a.incarnation.timers.retransmit = seq.FAR) ||
                    self5a.incarnation.ecn.timer_hold) &&
                    (row.incarnation.send.max = self5a.incarnation.send.una)
                  then ok (now, 0#u8, false)
                  else ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
                    self5a.incarnation.retrans.r1_advised)
                ok (i52, i53, fh, b16, self5a.incarnation.ecn)
            let (es4, at1) ← if first_deferred then do
                let i52 : U64 ← if es3.timer_hold then ok self5a.incarnation.timers.retransmit
                  else ok (core.num.U64.saturating_add now rto)
                ok (es3, i52)
              else ok (es3, core.num.U64.saturating_add now rto)
            let (i52, b16) ← if ((self5a.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
                (at1 > self5a.incarnation.timers.retransmit) then ok (at1, true)
              else ok (self5a.incarnation.timers.retransmit, tc2a)
            ok (i52, self5a.incarnation.send,
              { self5a.incarnation.retrans with
                una_since := i50,
                retransmissions := i51,
                first_handoff := fh1,
                r1_advised := b15 }, es4, b16)
          else do
            let (i50, b16) ←
              if ((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
                (b.plan.seq < row.incarnation.send.max)
              then
                if core.num.U64.saturating_add now rto > self5a.incarnation.timers.retransmit
                then ok (core.num.U64.saturating_add now rto, true)
                else ok (self5a.incarnation.timers.retransmit, tc2a)
              else ok (self5a.incarnation.timers.retransmit, tc2a)
            ok (i50, self5a.incarnation.send, self5a.incarnation.retrans, self5a.incarnation.ecn, b16)
        ok (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, i49,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, s7,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          rl2, self5a.incarnation.karn, self5a.incarnation.challenge,
          es2, self5a.incarnation.send_cold,
          self5a.incarnation.recv_cold, self5a.incarnation.cc,
          self5a.incarnation.tw_at_far, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, b14)
      let self6 : conn.Conn Bf Rn ←
        if syn_fin != 0#u8 then
          if b.plan.text = 0#u64 then
            if (i6 &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                {
                  incarnation := {
                    state := s1, ack_owed := b2, idle := i4, resend := r1,
                    keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                    has_rx_ack_window := b3, last_rx_ack_window := i7,
                    last_ack_sent := i8, last_send := i9, ends := e,
                    tx_base_sum := i10, tx_max_len := i11, agreed := a,
                    timers := {
                      retransmit := i12, persist := i13,
                      time_wait := i14, ack := i15, idle := i16, wake := i17
                    },
                    send := s2, recv := r2, congestion := c, rtt := t,
                    rtt_config := tc_v, opened := o, isn := i18,
                    probes_unanswered := i19, probe_answered := a1,
                    last_heard := i20, keep_alive_from := i21,
                    outstanding_since := i22, keep_alive_at := i23,
                    user_timeout_at := i24, soft_error := o1, retrans := rl,
                    karn := kr, challenge := cl, ecn := es, send_cold := sc,
                    recv_cold := rc, cc := c1, tw_at_far := b4
                  },
                  recovery_exit := rexA,
                  settings := s3, owes := b5, changed := b6, now := i25,
                  bound := b7, reset := r3, generation := i26, reports := r4,
                  reopen := rs, sacked := r5, send_buffer := r6,
                  recv_buffer := r7, early := r8
                }
                b.plan row.incarnation.send.max end1 now
            else
              ok ({
                  incarnation := {
                    state := s1, ack_owed := b2, idle := i4, resend := r1,
                    keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                    has_rx_ack_window := b3, last_rx_ack_window := i7,
                    last_ack_sent := i8, last_send := i9, ends := e,
                    tx_base_sum := i10, tx_max_len := i11, agreed := a,
                    timers := {
                      retransmit := i12, persist := i13,
                      time_wait := i14, ack := i15, idle := i16, wake := i17
                    },
                    send := s2, recv := r2, congestion := c, rtt := t,
                    rtt_config := tc_v, opened := o, isn := i18,
                    probes_unanswered := i19, probe_answered := a1,
                    last_heard := i20, keep_alive_from := i21,
                    outstanding_since := i22, keep_alive_at := i23,
                    user_timeout_at := i24, soft_error := o1, retrans := rl,
                    karn := kr, challenge := cl, ecn := es, send_cold := sc,
                    recv_cold := rc, cc := c1, tw_at_far := b4
                  },
                  recovery_exit := rexA,
                  settings := s3, owes := b5, changed := b6, now := i25,
                  bound := b7, reset := r3, generation := i26, reports := r4,
                  reopen := rs, sacked := r5, send_buffer := r6,
                  recv_buffer := r7, early := r8
                } : conn.Conn Bf Rn)
          else
            ok ({
                incarnation := {
                  state := s1, ack_owed := b2, idle := i4, resend := r1,
                  keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                  has_rx_ack_window := b3, last_rx_ack_window := i7,
                  last_ack_sent := i8, last_send := i9, ends := e,
                  tx_base_sum := i10, tx_max_len := i11, agreed := a,
                  timers := {
                    retransmit := i12, persist := i13,
                    time_wait := i14, ack := i15, idle := i16, wake := i17
                  },
                  send := s2, recv := r2, congestion := c, rtt := t,
                  rtt_config := tc_v, opened := o, isn := i18,
                  probes_unanswered := i19, probe_answered := a1,
                  last_heard := i20, keep_alive_from := i21,
                  outstanding_since := i22, keep_alive_at := i23,
                  user_timeout_at := i24, soft_error := o1, retrans := rl,
                  karn := kr, challenge := cl, ecn := es, send_cold := sc,
                  recv_cold := rc, cc := c1, tw_at_far := b4
                },
                recovery_exit := rexA,
                settings := s3, owes := b5, changed := b6, now := i25,
                bound := b7, reset := r3, generation := i26, reports := r4,
                reopen := rs, sacked := r5, send_buffer := r6,
                recv_buffer := r7, early := r8
              } : conn.Conn Bf Rn)
        else
          ok ({
              incarnation := {
                state := s1, ack_owed := b2, idle := i4, resend := r1,
                keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                has_rx_ack_window := b3, last_rx_ack_window := i7,
                last_ack_sent := i8, last_send := i9, ends := e,
                tx_base_sum := i10, tx_max_len := i11, agreed := a,
                timers := {
                  retransmit := i12, persist := i13,
                  time_wait := i14, ack := i15, idle := i16, wake := i17
                },
                send := s2, recv := r2, congestion := c, rtt := t,
                rtt_config := tc_v, opened := o, isn := i18,
                probes_unanswered := i19, probe_answered := a1,
                last_heard := i20, keep_alive_from := i21,
                outstanding_since := i22, keep_alive_at := i23,
                user_timeout_at := i24, soft_error := o1, retrans := rl,
                karn := kr, challenge := cl, ecn := es, send_cold := sc,
                recv_cold := rc, cc := c1, tw_at_far := b4
              },
              recovery_exit := rexA,
              settings := s3, owes := b5, changed := b6, now := i25,
              bound := b7, reset := r3, generation := i26, reports := r4,
              reopen := rs, sacked := r5, send_buffer := r6,
              recv_buffer := r7, early := r8
            } : conn.Conn Bf Rn)
      let unsent : U64 ← conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst self6
      let (i27, timer_changed2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, timer_changed1)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 : U64 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, timer_changed1)
      let self7 : conn.Conn Bf Rn ←
        if (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true then
          alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { self6 with incarnation := { self6.incarnation with
              timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with
            timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 : conn.Conn Bf Rn ←
        if timer_changed2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
            (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← @conn.Resend.rec
        (fun _ => Result (conn.Resend × Bool)) (ok (conn.Resend.No, true))
        (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
        self9.incarnation.resend
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
        (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false, reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok after := by
  let htail := sent_tail_total mem row b now self1 syn_fin end1 hiss_una
  intro self5 self5a tc2a rto hcold5 h5a_ft h5a_iss h5a_una h5a_id h5a_ag h5a_zero
  by_cases hrearm : ((end1 != b.plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (row.incarnation.send.max = self5.incarnation.send.una))) = true
  · simp only [hrearm, ↓reduceIte]
    have hfh_ex : ∃ fh fd, (match self5a.incarnation.retrans.first_handoff with
        | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
        | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)) = ok (fh, fd) := by
      cases self5a.incarnation.retrans.first_handoff <;> exact ⟨_, _, rfl⟩
    obtain ⟨fh, fd, hfh_ex⟩ := hfh_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hfh_ex, bind_ok, uncurry_apply_pair]
    have hm1_ex : ∃ i50 i51 fh1 b15 es3, (if fd then do
          let fh2 ← if end1 > row.incarnation.send.max
            then ok conn.FirstHandoff.None else ok fh
          ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
            fh2, self5a.incarnation.retrans.r1_advised, self5a.incarnation.ecn)
        else do
          let (i52, i53, b16) ← if ((self5a.incarnation.timers.retransmit = seq.FAR) ||
              self5a.incarnation.ecn.timer_hold) &&
              (row.incarnation.send.max = self5a.incarnation.send.una)
            then ok (now, 0#u8, false)
            else ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
              self5a.incarnation.retrans.r1_advised)
          ok (i52, i53, fh, b16, self5a.incarnation.ecn)) = ok (i50, i51, fh1, b15, es3) ∧
        (b15 = true → self5a.incarnation.retrans.r1_advised = true) ∧
        es3 = self5a.incarnation.ecn := by
      cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> simp only [bind_ok, uncurry_apply_pair]
        · exact ⟨_, _, _, _, _, rfl, (fun h => by cases h), rfl⟩
        · exact ⟨_, _, _, _, _, rfl, id, rfl⟩
      · simp only [↓reduceIte]
        split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact ⟨_, _, _, _, _, rfl, id, rfl⟩
    obtain ⟨i50, i51, fh1, b15, es3, hm1_eq, hb15, hes3⟩ := hm1_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm1_eq, bind_ok, uncurry_apply_pair]
    have hm2_ex : ∃ es4 at1, (if fd then do
          let i52 ← if es3.timer_hold then ok self5a.incarnation.timers.retransmit
            else ok (core.num.U64.saturating_add now rto)
          ok (es3, i52)
        else ok (es3, core.num.U64.saturating_add now rto)) = ok (es4, at1) ∧
        es4 = self5a.incarnation.ecn := by
      cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨es3, _, rfl, hes3⟩
      · simp only [↓reduceIte]; split <;> simp only [bind_ok] <;> exact ⟨es3, _, rfl, hes3⟩
    obtain ⟨es4, at1, hm2_eq, hes4⟩ := hm2_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm2_eq, bind_ok, uncurry_apply_pair]
    have hm3_ex : ∃ i52 b16, (if ((self5a.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
        (at1 > self5a.incarnation.timers.retransmit) then ok (at1, true)
        else ok (self5a.incarnation.timers.retransmit, tc2a)) = ok (i52, b16) := by
      split <;> exact ⟨_, _, rfl⟩
    obtain ⟨i52, b16, hm3_eq⟩ := hm3_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm3_eq, bind_ok, uncurry_apply_pair]
    have h5b_ex : ∃ (self5b : conn.Conn Bf Rn),
        (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, i52,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, self5a.incarnation.send,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          { self5a.incarnation.retrans with
            una_since := i50, retransmissions := i51,
            first_handoff := fh1, r1_advised := b15 },
          self5a.incarnation.karn, self5a.incarnation.challenge,
          es4, self5a.incarnation.send_cold,
          self5a.incarnation.recv_cold, self5a.incarnation.cc,
          self5a.incarnation.tw_at_far, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, b16) =
        (self5b.incarnation.state, self5b.incarnation.ack_owed,
          self5b.incarnation.idle, self5b.incarnation.resend,
          self5b.incarnation.keep_alive_owed, self5b.incarnation.ts_recent,
          self5b.incarnation.cold_mask, self5b.incarnation.has_rx_ack_window,
          self5b.incarnation.last_rx_ack_window, self5b.incarnation.last_ack_sent,
          self5b.incarnation.last_send, self5b.incarnation.ends,
          self5b.incarnation.tx_base_sum, self5b.incarnation.tx_max_len,
          self5b.incarnation.agreed, self5b.incarnation.timers.retransmit,
          self5b.incarnation.timers.persist, self5b.incarnation.timers.time_wait,
          self5b.incarnation.timers.ack, self5b.incarnation.timers.idle,
          self5b.incarnation.timers.wake, self5b.incarnation.send,
          self5b.incarnation.recv, self5b.incarnation.congestion,
          self5b.incarnation.rtt, self5b.incarnation.rtt_config,
          self5b.incarnation.opened, self5b.incarnation.isn,
          self5b.incarnation.probes_unanswered, self5b.incarnation.probe_answered,
          self5b.incarnation.last_heard, self5b.incarnation.keep_alive_from,
          self5b.incarnation.outstanding_since, self5b.incarnation.keep_alive_at,
          self5b.incarnation.user_timeout_at, self5b.incarnation.soft_error,
          self5b.incarnation.retrans, self5b.incarnation.karn,
          self5b.incarnation.challenge, self5b.incarnation.ecn,
          self5b.incarnation.send_cold, self5b.incarnation.recv_cold,
          self5b.incarnation.cc, self5b.incarnation.tw_at_far, self5b.recovery_exit, self5b.settings,
          self5b.owes, self5b.changed, self5b.now, self5b.bound, self5b.reset,
          self5b.generation, self5b.reports, self5b.reopen, self5b.sacked,
          self5b.send_buffer, self5b.recv_buffer, self5b.early, b16) ∧
        HasFourTuple self5b.incarnation.state ∧
        self5b.incarnation.send.iss = row.incarnation.send.iss ∧
        self5b.incarnation.send.una = row.incarnation.send.una ∧
        self5b.incarnation.idle = row.incarnation.idle ∧
        self5b.incarnation.agreed = row.incarnation.agreed ∧
        (b.plan.text = 0#u64 → ColdMaskSound self5b) := by
      refine ⟨{ self5a with incarnation := { self5a.incarnation with
          timers := { self5a.incarnation.timers with retransmit := i52 },
          retrans := { self5a.incarnation.retrans with
            una_since := i50, retransmissions := i51,
            first_handoff := fh1, r1_advised := b15 },
          ecn := es4 } }, rfl, h5a_ft, h5a_iss, h5a_una, h5a_id, h5a_ag, fun h0 => ?_⟩
      have h5a_eq5 : self5a = self5 := h5a_zero h0
      apply coldMaskSound_of hcold5 (by simp [h5a_eq5])
      · unfold coldTx; simp [h5a_eq5, hes4]
      · intro hrx
        unfold coldRx at hrx ⊢
        simp only [h5a_eq5, hes4, Bool.or_eq_true] at hrx ⊢
        rcases hrx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h5a_eq5 ▸ hb15 h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    obtain ⟨self5b, h5b_tup, h5b_ft, h5b_iss, h5b_una, h5b_id, h5b_ag, h5b_cm⟩ := h5b_ex
    have h5b_conn :
        ({
          incarnation := {
            state := self5a.incarnation.state, ack_owed := self5a.incarnation.ack_owed,
            idle := self5a.incarnation.idle, resend := self5a.incarnation.resend,
            keep_alive_owed := self5a.incarnation.keep_alive_owed,
            ts_recent := self5a.incarnation.ts_recent, cold_mask := self5a.incarnation.cold_mask,
            has_rx_ack_window := self5a.incarnation.has_rx_ack_window,
            last_rx_ack_window := self5a.incarnation.last_rx_ack_window,
            last_ack_sent := self5a.incarnation.last_ack_sent,
            last_send := self5a.incarnation.last_send, ends := self5a.incarnation.ends,
            tx_base_sum := self5a.incarnation.tx_base_sum,
            tx_max_len := self5a.incarnation.tx_max_len, agreed := self5a.incarnation.agreed,
            timers := {
              retransmit := i52, persist := self5a.incarnation.timers.persist,
              time_wait := self5a.incarnation.timers.time_wait,
              ack := self5a.incarnation.timers.ack, idle := self5a.incarnation.timers.idle,
              wake := self5a.incarnation.timers.wake },
            send := self5a.incarnation.send, recv := self5a.incarnation.recv,
            congestion := self5a.incarnation.congestion, rtt := self5a.incarnation.rtt,
            rtt_config := self5a.incarnation.rtt_config, opened := self5a.incarnation.opened,
            isn := self5a.incarnation.isn,
            probes_unanswered := self5a.incarnation.probes_unanswered,
            probe_answered := self5a.incarnation.probe_answered,
            last_heard := self5a.incarnation.last_heard,
            keep_alive_from := self5a.incarnation.keep_alive_from,
            outstanding_since := self5a.incarnation.outstanding_since,
            keep_alive_at := self5a.incarnation.keep_alive_at,
            user_timeout_at := self5a.incarnation.user_timeout_at,
            soft_error := self5a.incarnation.soft_error,
            retrans := {
              r2_syn_ms := self5a.incarnation.retrans.r2_syn_ms, una_since := i50,
              probe_since := self5a.incarnation.retrans.probe_since, retransmissions := i51,
              first_handoff := fh1, r1_advised := b15,
              probe_seen := self5a.incarnation.retrans.probe_seen,
              negative_advice_owed := self5a.incarnation.retrans.negative_advice_owed },
            karn := self5a.incarnation.karn, challenge := self5a.incarnation.challenge,
            ecn := es4, send_cold := self5a.incarnation.send_cold,
            recv_cold := self5a.incarnation.recv_cold, cc := self5a.incarnation.cc,
            tw_at_far := self5a.incarnation.tw_at_far },
          recovery_exit := self5a.recovery_exit,
          settings := self5a.settings, owes := self5a.owes, changed := self5a.changed,
          now := self5a.now, bound := self5a.bound, reset := self5a.reset,
          generation := self5a.generation, reports := self5a.reports, reopen := self5a.reopen,
          sacked := self5a.sacked, send_buffer := self5a.send_buffer,
          recv_buffer := self5a.recv_buffer, early := self5a.early } : conn.Conn Bf Rn) = self5b :=
      (congrArg (fun (s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a,
          i12, i13, i14, i15, i16, i17, s2, r2, c, t, tc_v, o, i18, i19, a1,
          i20, i21, i22, i23, i24, o1, rl, kr, cl, es, sc, rc, c1, b4, rexA,
          s3, b5, b6, i25, b7, r3, i26, r4, rs, r5, r6, r7, r8, _b) =>
        ({
          incarnation := {
            state := s1, ack_owed := b2, idle := i4, resend := r1, keep_alive_owed := ka,
            ts_recent := i5, cold_mask := i6, has_rx_ack_window := b3,
            last_rx_ack_window := i7, last_ack_sent := i8, last_send := i9, ends := e,
            tx_base_sum := i10, tx_max_len := i11, agreed := a,
            timers := { retransmit := i12, persist := i13, time_wait := i14, ack := i15, idle := i16, wake := i17 },
            send := s2, recv := r2, congestion := c, rtt := t, rtt_config := tc_v, opened := o,
            isn := i18, probes_unanswered := i19, probe_answered := a1, last_heard := i20,
            keep_alive_from := i21, outstanding_since := i22, keep_alive_at := i23,
            user_timeout_at := i24, soft_error := o1, retrans := rl, karn := kr, challenge := cl,
            ecn := es, send_cold := sc, recv_cold := rc, cc := c1, tw_at_far := b4 },
          recovery_exit := rexA,
          settings := s3, owes := b5, changed := b6, now := i25, bound := b7, reset := r3,
          generation := i26, reports := r4, reopen := rs, sacked := r5, send_buffer := r6,
          recv_buffer := r7, early := r8 } : conn.Conn Bf Rn)) h5b_tup).trans (conn_mk_eta self5b)
    have h5b_cm_eq : self5a.incarnation.cold_mask = self5b.incarnation.cold_mask :=
      congrArg (fun p => p.2.2.2.2.2.2.1) h5b_tup
    rw [h5b_conn, h5b_cm_eq]
    exact htail self5b b16 h5b_ft h5b_iss h5b_una h5b_id h5b_ag h5b_cm
  · simp only [hrearm, Bool.false_eq_true, ↓reduceIte]
    -- no first rearm: the fast-retransmit rearm (N14) may move only the retransmit deadline
    have hm4_ex : ∃ i50 b16, (if ((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
          (b.plan.seq < row.incarnation.send.max)
        then
          if core.num.U64.saturating_add now rto > self5a.incarnation.timers.retransmit
          then ok (core.num.U64.saturating_add now rto, true)
          else ok (self5a.incarnation.timers.retransmit, tc2a)
        else ok (self5a.incarnation.timers.retransmit, tc2a)) = ok (i50, b16) := by
      split
      · split <;> exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    obtain ⟨i50, b16, hm4_eq⟩ := hm4_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm4_eq, bind_ok, uncurry_apply_pair]
    exact htail { self5a with incarnation := { self5a.incarnation with
        timers := { self5a.incarnation.timers with retransmit := i50 } } } b16
      h5a_ft h5a_iss h5a_una h5a_id h5a_ag
      (fun h0 => coldMaskSound_of (by rw [← h5a_zero h0] at hcold5; exact hcold5) rfl rfl id)

private theorem sent_step1_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (b : output.Built)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (huna_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max)
    (br_b : Bool)
    (hbr_b_eq : br_b = (match row.incarnation.resend with | .No => true | _ => false)) :
    ∃ self1,
    (if br_b then ok (row, b.plan)
    else do
      let c ← if b.plan.text > 0#u64 then
          output.Conn.resent mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row
            b.plan.seq b.plan.text row.incarnation.send.max
        else do
          let b1 ← output.Conn.resend_waits mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row b.plan
          if b1 then ok row
          else (output.Conn.resent mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row
            b.plan.seq b.plan.text row.incarnation.send.max)
      ok (c, b.plan)) = ok (self1, b.plan) ∧
    self1.incarnation.state = row.incarnation.state ∧
    self1.incarnation.send = row.incarnation.send ∧
    self1.incarnation.agreed = row.incarnation.agreed ∧
    self1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self1.incarnation.rtt = row.incarnation.rtt ∧
    self1.incarnation.recv = row.incarnation.recv ∧
    self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self1.settings = row.settings ∧
    self1.incarnation.idle = row.incarnation.idle ∧
    self1.incarnation.last_send = row.incarnation.last_send ∧
    self1.incarnation.timers = row.incarnation.timers ∧
    self1.incarnation.retrans = row.incarnation.retrans ∧
    self1.incarnation.ecn = row.incarnation.ecn ∧
    self1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self1.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self1.send_buffer = row.send_buffer ∧
    self1.recv_buffer = row.recv_buffer ∧
    self1.early = row.early ∧
    self1.sacked = row.sacked ∧
    self1.reopen = row.reopen ∧
    self1.now = row.now := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hlim_lt : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  cases hres : row.incarnation.resend
  · have hbr_t : br_b = true := by rw [hbr_b_eq, hres]
    simp only [hbr_t, ↓reduceIte]
    refine ⟨row, rfl, ?_⟩; repeat (first | exact rfl | constructor)
  all_goals
    have hbr_f : br_b = false := by rw [hbr_b_eq, hres]
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    by_cases htxt : b.plan.text > 0#u64
    · obtain ⟨c1, hc1, h1, h2, h3, _, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _,
        h21, h22, _, _, _, h26, h27, _, _, _, _, h32, h33, h34, h35, h36, _, h38, _, h40⟩ :=
        resent_total bR bM eR eM row b.plan.seq b.plan.text row.incarnation.send.max (fun _ => by omega)
      dsimp only [bR, bM, eR, eM] at hc1
      simp only [htxt, ↓reduceIte, hc1, bind_ok]
      exact ⟨c1, rfl, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h21, h22, h26, h27,
        h32, h33, h34, h35, h36, h38, h40⟩
    · obtain ⟨b1, hb1⟩ := resend_waits_total hsack hmss hmax_lt huna_max hspan b.plan
      simp only [htxt, Bool.false_eq_true, ↓reduceIte, hb1, bind_ok]
      cases b1
      · obtain ⟨c1, hc1, h1, h2, h3, _, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _,
          h21, h22, _, _, _, h26, h27, _, _, _, _, h32, h33, h34, h35, h36, _, h38, _, h40⟩ :=
          resent_total bR bM eR eM row b.plan.seq b.plan.text row.incarnation.send.max (fun _ => by omega)
        dsimp only [bR, bM, eR, eM] at hc1
        simp only [Bool.false_eq_true, ↓reduceIte, hc1, bind_ok]
        exact ⟨c1, rfl, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h21, h22, h26, h27,
          h32, h33, h34, h35, h36, h38, h40⟩
      · simp only [↓reduceIte, bind_ok]
        refine ⟨row, rfl, ?_⟩; repeat (first | exact rfl | constructor)

private theorem sent_step6_cold_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now end1 i49 : U64) (self5 : conn.Conn Bf Rn)
    (hcm5 : ColdMaskSound self5)
    (hs5_ft : HasFourTuple self5.incarnation.state)
    (hs5_iss : self5.incarnation.send.iss = row.incarnation.send.iss)
    (hs5_una : self5.incarnation.send.una = row.incarnation.send.una)
    (hs5_id : self5.incarnation.idle = row.incarnation.idle)
    (hs5_ag : self5.incarnation.agreed = row.incarnation.agreed)
    (hs5_mss : self5.incarnation.congestion.mss = row.incarnation.congestion.mss) :
    ∃ self6, (if ((self5.incarnation.cold_mask &&&
      ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true then
      output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { self5 with incarnation := { self5.incarnation with
          send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
        b.plan row.incarnation.send.max end1 now
    else ok { self5 with incarnation := { self5.incarnation with
      send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }) = ok self6 ∧
    HasFourTuple self6.incarnation.state ∧
    self6.incarnation.send.iss = row.incarnation.send.iss ∧
    self6.incarnation.send.una = row.incarnation.send.una ∧
    self6.incarnation.idle = row.incarnation.idle ∧
    self6.incarnation.agreed = row.incarnation.agreed ∧
    self6.incarnation.congestion.mss = row.incarnation.congestion.mss := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set pre6 : conn.Conn Bf Rn := { self5 with incarnation := { self5.incarnation with
    send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
  have hcm_pre6 : ColdMaskSound pre6 := coldMaskSound_of hcm5 rfl
    (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)
  by_cases hmask_nz : ((self5.incarnation.cold_mask &&&
      ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true
  · obtain ⟨self6, hsc6, _, hsc_st, _, _, _, hsc_snd, _, hsc_cg, _, hsc_ag, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM pre6 b.plan row.incarnation.send.max end1 now hcm_pre6
    dsimp only [bR, bM, eR, eM] at hsc6
    simp only [hmask_nz, ↓reduceIte, hsc6]
    refine ⟨self6, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsc_st]; exact hs5_ft
    · rw [hsc_snd]; exact hs5_iss
    · rw [hsc_snd]; exact hs5_una
    · exact (sent_cold_preserves_idle bR bM eR eM hsc6).trans hs5_id
    · rw [hsc_ag]; exact hs5_ag
    · rw [hsc_cg]; exact hs5_mss
  · simp only [hmask_nz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨pre6, rfl, hs5_ft, hs5_iss, hs5_una, hs5_id, hs5_ag, hs5_mss⟩

private theorem sent_step2_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (now : U64) (self1 : conn.Conn Bf Rn)
    (idle : Bool)
    (hcold : ColdMaskSound row)
    (h1_rest :
      self1.incarnation.state = row.incarnation.state ∧
      self1.incarnation.send = row.incarnation.send ∧
      self1.incarnation.agreed = row.incarnation.agreed ∧
      self1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self1.incarnation.rtt = row.incarnation.rtt ∧
      self1.incarnation.recv = row.incarnation.recv ∧
      self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self1.settings = row.settings ∧
      self1.incarnation.idle = row.incarnation.idle ∧
      self1.incarnation.last_send = row.incarnation.last_send ∧
      self1.incarnation.timers = row.incarnation.timers ∧
      self1.incarnation.retrans = row.incarnation.retrans ∧
      self1.incarnation.ecn = row.incarnation.ecn ∧
      self1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self1.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self1.send_buffer = row.send_buffer ∧
      self1.recv_buffer = row.recv_buffer ∧
      self1.early = row.early ∧
      self1.sacked = row.sacked ∧
      self1.reopen = row.reopen ∧
      self1.now = row.now) :
  ∃ self2, (if idle then alive.Conn.idle_sent bR bM eR eM self1 b.plan now else ok self1) = ok self2 ∧
    self2.incarnation.state = row.incarnation.state ∧
    self2.incarnation.send = row.incarnation.send ∧
    self2.incarnation.agreed = row.incarnation.agreed ∧
    self2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self2.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self2.incarnation.rtt = row.incarnation.rtt ∧
    self2.incarnation.recv = row.incarnation.recv ∧
    self2.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self2.settings = row.settings ∧
    self2.incarnation.idle = row.incarnation.idle ∧
    self2.incarnation.last_send = row.incarnation.last_send ∧
    self2.incarnation.timers = row.incarnation.timers ∧
    self2.incarnation.retrans = row.incarnation.retrans ∧
    self2.incarnation.ecn = row.incarnation.ecn ∧
    self2.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self2.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self2.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self2.send_buffer = row.send_buffer ∧
    self2.recv_buffer = row.recv_buffer ∧
    self2.early = row.early ∧
    self2.sacked = row.sacked ∧
    self2.reopen = row.reopen ∧
    self2.now = row.now ∧
    ColdMaskSound self2 := by
  rcases h1_rest with ⟨hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv,
    hs1_cm, hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_rc,
    hs1_sb, hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now⟩
  have hcm1 : ColdMaskSound self1 := coldMaskSound_of hcold hs1_cm
    (by unfold coldTx conn.Conn.tos conn.Conn.hop_limit; simp [hs1_set, hs1_ag, hs1_ecn, hs1_ua, hs1_pl, hs1_rec, hs1_st, hs1_snd, hs1_ea])
    (fun h => by unfold coldRx at h ⊢; simpa [hs1_ua, hs1_pl, hs1_rec, hs1_sk, hs1_reo, hs1_rt, hs1_ecn, hs1_ag, hs1_set, hs1_rc] using h)
  cases hi : idle
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨self1, rfl, hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv, hs1_cm,
      hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_rc, hs1_sb,
      hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now, hcm1⟩
  · simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec bR bM eR eM self1 b.plan now]
    refine ⟨_, rfl, hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv, hs1_cm,
      hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_rc, hs1_sb,
      hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now, coldMaskSound_of hcm1 rfl ?_ ?_⟩
    · unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed
        conn.Conn.send_cold conn.Conn.congestion conn.Conn.state conn.Conn.send conn.Conn.early
      simp [hs1_set, hs1_ag, hs1_ecn, hs1_ua, hs1_pl, hs1_rec, hs1_st, hs1_snd, hs1_ea]
    · intro h
      unfold coldRx conn.Conn.send_cold conn.Conn.congestion conn.Conn.sacked conn.Conn.reopen
        conn.Conn.retrans conn.Conn.ecn conn.Conn.agreed conn.Conn.recv_cold at h ⊢
      simpa [hs1_ua, hs1_pl, hs1_rec, hs1_sk, hs1_reo, hs1_rt, hs1_ecn, hs1_ag, hs1_set, hs1_rc] using h

private theorem sent_step3_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8) (self2 : conn.Conn Bf Rn)
    (hft : HasFourTuple row.state)
    (hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max)
    (h2_rest :
      self2.incarnation.state = row.incarnation.state ∧
      self2.incarnation.send = row.incarnation.send ∧
      self2.incarnation.agreed = row.incarnation.agreed ∧
      self2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self2.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self2.incarnation.rtt = row.incarnation.rtt ∧
      self2.incarnation.recv = row.incarnation.recv ∧
      self2.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self2.settings = row.settings ∧
      self2.incarnation.idle = row.incarnation.idle ∧
      self2.incarnation.last_send = row.incarnation.last_send ∧
      self2.incarnation.timers = row.incarnation.timers ∧
      self2.incarnation.retrans = row.incarnation.retrans ∧
      self2.incarnation.ecn = row.incarnation.ecn ∧
      self2.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self2.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self2.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self2.send_buffer = row.send_buffer ∧
      self2.recv_buffer = row.recv_buffer ∧
      self2.early = row.early ∧
      self2.sacked = row.sacked ∧
      self2.reopen = row.reopen ∧
      self2.now = row.now ∧
      ColdMaskSound self2) :
  ∃ (self3 : conn.Conn Bf Rn) (end1 : U64), (if syn_fin = 0#u8 then do
      let end1 ← b.plan.seq + b.plan.text
      ok (self2, end1)
    else do
      let i1 ← lift (syn_fin &&& arrive.FIN)
      let fin ← lift (core.convert.num.FromU64Bool.from (i1 != 0#u8))
      let i2 ← lift (syn_fin &&& arrive.SYN)
      let syn ← lift (core.convert.num.FromU64Bool.from (i2 != 0#u8))
      let self4 ← if fin != 0#u64 then do
          let i3 ← b.plan.seq + b.plan.text
          output.Conn.after_fin_sent bR bM eR eM { self2 with
            incarnation := { self2.incarnation with
              send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } } }
        else ok self2
      let i3 ← b.plan.seq + b.plan.text
      let i4 ← i3 + syn
      let end1 ← i4 + fin
      ok (self4, end1)) = ok (self3, end1) ∧
    end1.val ≤ b.plan.seq.val + b.plan.text.val + 2 ∧
    HasFourTuple self3.incarnation.state ∧
    self3.incarnation.send.iss = row.incarnation.send.iss ∧
    self3.incarnation.send.una = row.incarnation.send.una ∧
    self3.incarnation.send.next = row.incarnation.send.next ∧
    self3.incarnation.send.max = row.incarnation.send.max ∧
    self3.incarnation.send.window = row.incarnation.send.window ∧
    self3.incarnation.agreed = row.incarnation.agreed ∧
    self3.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self3.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self3.incarnation.rtt = row.incarnation.rtt ∧
    self3.incarnation.recv = row.incarnation.recv ∧
    self3.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self3.settings = row.settings ∧
    self3.incarnation.idle = row.incarnation.idle ∧
    self3.incarnation.last_send = row.incarnation.last_send ∧
    self3.incarnation.timers = row.incarnation.timers ∧
    self3.incarnation.retrans = row.incarnation.retrans ∧
    self3.incarnation.ecn = row.incarnation.ecn ∧
    self3.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self3.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self3.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self3.send_buffer = row.send_buffer ∧
    self3.recv_buffer = row.recv_buffer ∧
    self3.early = row.early ∧
    self3.sacked = row.sacked ∧
    self3.now = row.now ∧
    ColdMaskSound self3 := by
  rcases h2_rest with ⟨hs2_st, hs2_snd, hs2_ag, hs2_mss, hs2_rec, hs2_rtt, hs2_rcv, hs2_cm,
    hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua, hs2_pl, hs2_rc, hs2_sb, hs2_rb,
    hs2_ea, hs2_sk, _hs2_reo, hs2_now, hcm2⟩
  obtain ⟨baseEnd, hbase, hbase_v⟩ := u64_add_exists (by omega : b.plan.seq.val + b.plan.text.val ≤ U64.max)
  by_cases hsf0 : syn_fin = 0#u8
  · simp only [hsf0, ↓reduceIte, hbase, bind_ok]
    refine ⟨self2, baseEnd, rfl, by omega, by rwa [hs2_st], ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss,
      hs2_rec, hs2_rtt, hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua,
      hs2_pl, hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, hcm2⟩ <;> simp [hs2_snd]
  · set fin : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8)
    set syn : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.SYN) != 0#u8)
    have hfin_le : fin.val ≤ 1 := by simp [fin, fromU64Bool_val]; split <;> omega
    have hsyn_le : syn.val ≤ 1 := by simp [syn, fromU64Bool_val]; split <;> omega
    obtain ⟨i4, hi4, hi4_v⟩ := u64_add_exists (by omega : baseEnd.val + syn.val ≤ U64.max)
    obtain ⟨end1, hend1, hend1_v⟩ := u64_add_exists (by omega : i4.val + fin.val ≤ U64.max)
    have hs4_ex : ∃ self4, (if fin != 0#u64 then do
          let i3 ← b.plan.seq + b.plan.text
          output.Conn.after_fin_sent bR bM eR eM { self2 with
            incarnation := { self2.incarnation with
              send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } } }
        else ok self2) = ok self4 ∧
        HasFourTuple self4.incarnation.state ∧
        self4.incarnation.send.iss = row.incarnation.send.iss ∧
        self4.incarnation.send.una = row.incarnation.send.una ∧
        self4.incarnation.send.next = row.incarnation.send.next ∧
        self4.incarnation.send.max = row.incarnation.send.max ∧
        self4.incarnation.send.window = row.incarnation.send.window ∧
        self4.incarnation.agreed = row.incarnation.agreed ∧
        self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
        self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
        self4.incarnation.rtt = row.incarnation.rtt ∧
        self4.incarnation.recv = row.incarnation.recv ∧
        self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
        self4.settings = row.settings ∧
        self4.incarnation.idle = row.incarnation.idle ∧
        self4.incarnation.last_send = row.incarnation.last_send ∧
        self4.incarnation.timers = row.incarnation.timers ∧
        self4.incarnation.retrans = row.incarnation.retrans ∧
        self4.incarnation.ecn = row.incarnation.ecn ∧
        self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
        self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
        self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
        self4.send_buffer = row.send_buffer ∧
        self4.recv_buffer = row.recv_buffer ∧
        self4.early = row.early ∧
        self4.sacked = row.sacked ∧
        self4.now = row.now ∧
        ColdMaskSound self4 := by
      by_cases hfin0 : (fin != 0#u64) = true
      · simp only [hfin0, ↓reduceIte, hbase, bind_ok,
          TcpLayerTopTimersEmitSent.after_fin_sent_spec]
        have hft_after : HasFourTuple (match self2.incarnation.state with
            | .SynReceived | .Established => conn.State.FinWait1
            | .CloseWait => conn.State.LastAck
            | s => s) := by
          have hst2 : HasFourTuple self2.incarnation.state := by rwa [hs2_st]
          cases hst : self2.incarnation.state <;> simp [HasFourTuple, hst] at hst2 ⊢
        refine ⟨_, rfl, hft_after, ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss, hs2_rec, hs2_rtt,
          hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua, hs2_pl,
          hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, coldMaskSound_of hcm2 rfl ?_ ?_⟩
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · unfold coldTx
          cases hst : self2.incarnation.state <;> simp [hst, hs2_st]
        · intro h
          unfold coldRx at h ⊢
          have hreo : (match self2.incarnation.state with
              | .SynReceived => if self2.reopen.from_tw then
                  { self2.reopen with saved := none, from_tw := false } else self2.reopen
              | _ => self2.reopen).from_tw = true → self2.reopen.from_tw = true := by
            cases self2.incarnation.state <;> dsimp only
            · exact id
            · exact id
            · exact id
            · by_cases htw : self2.reopen.from_tw <;> simp [htw]
            all_goals exact id
          simpa [Bool.or_eq_true] using by
            rcases by simpa [Bool.or_eq_true] using h with
              ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hreo h4))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h5))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h6)))
            · exact Or.inl (Or.inl (Or.inr h7))
            · exact Or.inl (Or.inr h8)
            · exact Or.inr h9
      · simp only [hfin0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨self2, rfl, by rwa [hs2_st], ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss, hs2_rec,
          hs2_rtt, hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua,
          hs2_pl, hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, hcm2⟩ <;> simp [hs2_snd]
    obtain ⟨self4, hs4_eq, hs4_rest⟩ := hs4_ex
    dsimp only [fin] at hs4_eq hend1
    dsimp only [syn] at hi4
    simp only [hsf0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    rw [hs4_eq, bind_ok, hbase, bind_ok, hi4, bind_ok, hend1, bind_ok]
    exact ⟨self4, end1, rfl, by omega, hs4_rest⟩

private theorem sent_step4_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (now end1 : U64) (self3 : conn.Conn Bf Rn)
    (h3_rest :
      HasFourTuple self3.incarnation.state ∧
      self3.incarnation.send.iss = row.incarnation.send.iss ∧
      self3.incarnation.send.una = row.incarnation.send.una ∧
      self3.incarnation.send.next = row.incarnation.send.next ∧
      self3.incarnation.send.max = row.incarnation.send.max ∧
      self3.incarnation.send.window = row.incarnation.send.window ∧
      self3.incarnation.agreed = row.incarnation.agreed ∧
      self3.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self3.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self3.incarnation.rtt = row.incarnation.rtt ∧
      self3.incarnation.recv = row.incarnation.recv ∧
      self3.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self3.settings = row.settings ∧
      self3.incarnation.idle = row.incarnation.idle ∧
      self3.incarnation.last_send = row.incarnation.last_send ∧
      self3.incarnation.timers = row.incarnation.timers ∧
      self3.incarnation.retrans = row.incarnation.retrans ∧
      self3.incarnation.ecn = row.incarnation.ecn ∧
      self3.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self3.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self3.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self3.send_buffer = row.send_buffer ∧
      self3.recv_buffer = row.recv_buffer ∧
      self3.early = row.early ∧
      self3.sacked = row.sacked ∧
      self3.now = row.now ∧
      ColdMaskSound self3) :
  ∃ self4, (do
    let (s, b1) ← match self3.incarnation.agreed.stamps with
      | conn.Stamps.Off => ok (conn.Stamps.Off, true)
      | conn.Stamps.On => ok (conn.Stamps.On, false)
    if (end1 != b.plan.seq) && b1 then
      output.Conn.sent_karn bR bM eR eM { self3 with
        incarnation := { self3.incarnation with
          agreed := { self3.incarnation.agreed with stamps := s } } }
        b.plan.seq end1 row.incarnation.send.max now
    else ok { self3 with
        incarnation := { self3.incarnation with
          agreed := { self3.incarnation.agreed with stamps := s } } }) = ok self4 ∧
    HasFourTuple self4.incarnation.state ∧
    self4.incarnation.send.iss = row.incarnation.send.iss ∧
    self4.incarnation.send.una = row.incarnation.send.una ∧
    self4.incarnation.send.next = row.incarnation.send.next ∧
    self4.incarnation.send.max = row.incarnation.send.max ∧
    self4.incarnation.send.window = row.incarnation.send.window ∧
    self4.incarnation.agreed = row.incarnation.agreed ∧
    self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self4.incarnation.rtt = row.incarnation.rtt ∧
    self4.incarnation.recv = row.incarnation.recv ∧
    self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self4.settings = row.settings ∧
    self4.incarnation.idle = row.incarnation.idle ∧
    self4.incarnation.last_send = row.incarnation.last_send ∧
    self4.incarnation.timers = row.incarnation.timers ∧
    self4.incarnation.retrans = row.incarnation.retrans ∧
    self4.incarnation.ecn = row.incarnation.ecn ∧
    self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self4.send_buffer = row.send_buffer ∧
    self4.recv_buffer = row.recv_buffer ∧
    self4.early = row.early ∧
    self4.sacked = row.sacked ∧
    self4.now = row.now ∧
    ColdMaskSound self4 := by
  rcases h3_rest with ⟨hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
    hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
    hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
  have hag_id : ∀ s, s = self3.incarnation.agreed.stamps →
      ({ self3 with incarnation := { self3.incarnation with
        agreed := { self3.incarnation.agreed with stamps := s } } } : conn.Conn Bf Rn) = self3 := by
    intro s hs; cases self3; simp [hs]
  cases hst_s : self3.incarnation.agreed.stamps
  · simp only [hst_s, bind_ok, uncurry_apply_pair, hag_id _ hst_s.symm]
    by_cases hk : (end1 != b.plan.seq) = true
    · simp only [hk, Bool.and_true, ↓reduceIte,
        TcpLayerTopTimersEmitSent.sent_karn_spec bR bM eR eM self3 b.plan.seq end1 row.incarnation.send.max now]
      split
      · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
          hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
          hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now,
          coldMaskSound_of hcm3 rfl (by unfold coldTx; rfl) (fun h => h)⟩
      · split
        · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
            hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
            hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now,
            coldMaskSound_of hcm3 rfl (by unfold coldTx; rfl) (fun h => h)⟩
        · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
            hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
            hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
    · simp only [hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨self3, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
        hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
        hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
  · simp only [hst_s, bind_ok, uncurry_apply_pair, hag_id _ hst_s.symm, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨self3, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
      hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
      hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩

private theorem sent_step5_offer_window_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8)
    (hsyn_fin : syn_fin = b.plan.flags &&& (arrive.SYN ||| arrive.FIN))
    (i1_s5 i2_s5 i4 : U64) (self4 : conn.Conn Bf Rn)
    (hack : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true)
    (hsyn_f : ((syn_fin &&& arrive.SYN) != 0#u8) = true)
    (hsend_mss : ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b.plan.flags &&& arrive.SYN) ≠ 0#u8) →
      row.agreed.send_mss.val ≤ 65535)
    (hrecv_le : row.recv_buffer.len.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hedge_next : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (hs4_ag : self4.incarnation.agreed = row.incarnation.agreed)
    (hs4_rcv : self4.incarnation.recv = row.incarnation.recv)
    (hs4_rb : self4.recv_buffer = row.recv_buffer)
    (hcm_b5 : ColdMaskSound { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }) :
    ∃ edge' : U64, arrive.Conn.offer_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } =
      ok { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } ∧
      ColdMaskSound { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set base5 : conn.Conn Bf Rn := { self4 with
    incarnation := { self4.incarnation with
      ack_owed := false,
      last_ack_sent := self4.incarnation.recv.next,
      timers := { self4.incarnation.timers with ack := i4 },
      send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
      recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
  have hsmss : row.agreed.send_mss.val ≤ 65535 := by
    apply hsend_mss
    constructor
    · simpa [bne_iff_ne] using hack
    · exact syn_of_syn_fin_syn b.plan.flags (by simpa [hsyn_fin, bne_iff_ne] using hsyn_f)
  have hpow_lim : 65535 * 2 ^ 14 = 1073725440 := by decide
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  obtain ⟨edge', hoff, -, -, -⟩ := TcpLayerTopHandshakeConnOps.offer_window_spec bR bM eR eM
    (bufLaw laws) base5 (by simpa [base5, hs4_rb] using hrecv_le) (by simpa [base5, hs4_ag] using hrsh)
    (by have hsmss' : row.incarnation.agreed.send_mss.val ≤ 65535 := hsmss
        have hedge' : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824 := hedge_next
        simp [base5, conn.Conn.agreed, conn.Conn.recv, hs4_rcv, hs4_ag]; omega)
    (by have hnxt' : row.incarnation.recv.next.val < seq.LIMIT.val - 1 := hnxt_lt
        simp [base5, conn.Conn.recv, hs4_rcv]; omega)
  dsimp only [bR, bM, eR, eM] at hoff
  exact ⟨edge', hoff, coldMaskSound_of hcm_b5 rfl (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)⟩

private theorem sent_step5_offered_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (row : conn.Conn Bf Rn) (b : output.Built)
    (i1_s5 i2_s5 i4 : U64) (self4 : conn.Conn Bf Rn)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (hs4_ag : self4.incarnation.agreed = row.incarnation.agreed)
    (hs4_rcv : self4.incarnation.recv = row.incarnation.recv)
    (hcm_b5 : ColdMaskSound { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }) :
    ∃ edge' : U64, arrive.Conn.offered mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window =
      ok { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } ∧
      ColdMaskSound { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set base5 : conn.Conn Bf Rn := { self4 with
    incarnation := { self4.incarnation with
      ack_owed := false,
      last_ack_sent := self4.incarnation.recv.next,
      timers := { self4.incarnation.timers with ack := i4 },
      send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
      recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
  obtain ⟨edge', hoff, -⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM
    base5 b.window (by simpa [base5, hs4_ag] using hrsh) (by simpa [base5, hs4_rcv] using hnxt_lt)
  dsimp only [bR, bM, eR, eM] at hoff
  exact ⟨edge', hoff, coldMaskSound_of hcm_b5 rfl (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)⟩

private theorem sent_step5_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8)
    (hsyn_fin : syn_fin = b.plan.flags &&& (arrive.SYN ||| arrive.FIN))
    (idle : Bool) (i1_s5 i2_s5 : U64) (self4 : conn.Conn Bf Rn)
    (hsend_mss : ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b.plan.flags &&& arrive.SYN) ≠ 0#u8) →
      row.agreed.send_mss.val ≤ 65535)
    (hrecv_le : row.recv_buffer.len.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hedge_next : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (h4_rest :
      HasFourTuple self4.incarnation.state ∧
      self4.incarnation.send.iss = row.incarnation.send.iss ∧
      self4.incarnation.send.una = row.incarnation.send.una ∧
      self4.incarnation.send.next = row.incarnation.send.next ∧
      self4.incarnation.send.max = row.incarnation.send.max ∧
      self4.incarnation.send.window = row.incarnation.send.window ∧
      self4.incarnation.agreed = row.incarnation.agreed ∧
      self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self4.incarnation.rtt = row.incarnation.rtt ∧
      self4.incarnation.recv = row.incarnation.recv ∧
      self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self4.settings = row.settings ∧
      self4.incarnation.idle = row.incarnation.idle ∧
      self4.incarnation.last_send = row.incarnation.last_send ∧
      self4.incarnation.timers = row.incarnation.timers ∧
      self4.incarnation.retrans = row.incarnation.retrans ∧
      self4.incarnation.ecn = row.incarnation.ecn ∧
      self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self4.send_buffer = row.send_buffer ∧
      self4.recv_buffer = row.recv_buffer ∧
      self4.early = row.early ∧
      self4.sacked = row.sacked ∧
      self4.now = row.now ∧
      ColdMaskSound self4) :
  ∃ self5 tc1, (do
    let i3 ← lift (b.plan.flags &&& arrive.ACK)
    if i3 != 0#u8 then do
      let (i4, timer_changed1) ← if self4.incarnation.timers.ack != seq.FAR
        then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)
      let i5 ← lift (syn_fin &&& arrive.SYN)
      let c ← if i5 != 0#u8 then
          arrive.Conn.offer_window
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { self4 with
            incarnation := { self4.incarnation with
              ack_owed := false,
              last_ack_sent := self4.incarnation.recv.next,
              timers := { self4.incarnation.timers with ack := i4 },
              send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
              recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
        else
          arrive.Conn.offered
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { self4 with
            incarnation := { self4.incarnation with
              ack_owed := false,
              last_ack_sent := self4.incarnation.recv.next,
              timers := { self4.incarnation.timers with ack := i4 },
              send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
              recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window
      ok (c, timer_changed1)
    else ok ({ self4 with
        incarnation := { self4.incarnation with
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 } } }, idle)) = ok (self5, tc1) ∧
    HasFourTuple self5.incarnation.state ∧
    self5.incarnation.send.iss = row.incarnation.send.iss ∧
    self5.incarnation.send.una = row.incarnation.send.una ∧
    self5.incarnation.send.window = row.incarnation.send.window ∧
    self5.incarnation.agreed = row.incarnation.agreed ∧
    self5.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self5.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self5.incarnation.rtt = row.incarnation.rtt ∧
    self5.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self5.settings = row.settings ∧
    self5.incarnation.idle = row.incarnation.idle ∧
    self5.incarnation.last_send = row.incarnation.last_send ∧
    self5.incarnation.retrans = row.incarnation.retrans ∧
    self5.incarnation.ecn = row.incarnation.ecn ∧
    self5.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self5.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self5.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self5.send_buffer = row.send_buffer ∧
    self5.early = row.early ∧
    self5.sacked = row.sacked ∧
    self5.now = row.now ∧
    ColdMaskSound self5 := by
  rcases h4_rest with ⟨hs4_ft, hs4_iss, hs4_una, _hs4_nxt, _hs4_max, hs4_wnd, hs4_ag, hs4_mss,
    hs4_rec, hs4_rtt, hs4_rcv, hs4_cm, hs4_set, hs4_id, hs4_ls, _hs4_tm, hs4_rt, hs4_ecn,
    hs4_ua, hs4_pl, hs4_rc, hs4_sb, hs4_rb, hs4_ea, hs4_sk, hs4_now, hcm4⟩
  simp only [lift, bind_ok]
  by_cases hack : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [hack, ↓reduceIte]
    have htm_ok : ∃ i4 tc1, (if self4.incarnation.timers.ack != seq.FAR
        then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)) = ok (i4, tc1) := by
      split <;> exact ⟨_, _, rfl⟩
    obtain ⟨i4, tc1, htm_ok⟩ := htm_ok
    simp only [htm_ok, bind_ok, uncurry_apply_pair]
    set base5 : conn.Conn Bf Rn := { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
    have hcm_b5 : ColdMaskSound base5 := coldMaskSound_of hcm4 rfl
      (by unfold coldTx; simp [base5])
      (fun h => by unfold coldRx at h ⊢; exact h)
    by_cases hsyn_f : ((syn_fin &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨edge', hoff, hcm_e⟩ := sent_step5_offer_window_total laws row b syn_fin hsyn_fin
        i1_s5 i2_s5 i4 self4 hack hsyn_f hsend_mss hrecv_le hrsh hedge_next hnxt_lt
        hs4_ag hs4_rcv hs4_rb hcm_b5
      dsimp only [base5]
      simp only [hsyn_f, ↓reduceIte, hoff, bind_ok]
      exact ⟨_, tc1, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
        hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb,
        hs4_ea, hs4_sk, hs4_now, hcm_e⟩
    · obtain ⟨edge', hoff, hcm_e⟩ := sent_step5_offered_total (mem := mem) row b i1_s5 i2_s5 i4 self4
        hrsh hnxt_lt hs4_ag hs4_rcv hcm_b5
      dsimp only [base5]
      simp only [hsyn_f, Bool.false_eq_true, ↓reduceIte, hoff, bind_ok]
      exact ⟨_, tc1, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
        hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb,
        hs4_ea, hs4_sk, hs4_now, hcm_e⟩
  · simp only [hack, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, idle, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
      hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb, hs4_ea,
      hs4_sk, hs4_now, coldMaskSound_of hcm4 rfl (by unfold coldTx; simp [hs4_wnd]) (fun h => by unfold coldRx at h ⊢; exact h)⟩

/-- `output.Conn.sent` always succeeds on a `PreparedRowReady` row satisfying
`RowsInv.slot_wf` bounds. -/
theorem sent_total_of_built {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn} {b : output.Built} {len : Usize}
    (now : U64)
    (hready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b len)
    (_hft : HasFourTuple row.state)
    (hcold : ColdMaskSound row)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (htxt_le : b.plan.text.val ≤ 65535)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hsend_mss : ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b.plan.flags &&& arrive.SYN) ≠ 0#u8) →
      row.agreed.send_mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hrecv_le : row.recv_buffer.len.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hedge_next : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1) :
    ∃ after, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b now = ok after := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hready.iss_una
  have huna_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := hready.una_max
  have hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val := hready.max_lt
  have hlim_lt : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have hp_seq_le : b.plan.seq.val ≤ row.incarnation.send.max.val := hready.plan_facts.seq_le_max
  have hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max := by omega
  unfold output.Conn.sent
  dsimp only [bR, bM, eR, eM]
  -- Step 1: `resent` / `resend_waits`
  have hrow_res : ∀ r, r = row.incarnation.resend →
      ({ row with incarnation := { row.incarnation with resend := r } } : conn.Conn Bf Rn) = row := by
    intro r hr; cases row; simp [hr]
  have hbr_bind : ∀ (m : Result (conn.Resend × Bool))
      (k : conn.Resend → Bool → Result (conn.Conn Bf Rn)),
      (∃ r br, m = ok (r, br) ∧ r = row.incarnation.resend ∧
        br = (match row.incarnation.resend with | .No => true | _ => false)) →
      (∀ r br, r = row.incarnation.resend →
        br = (match row.incarnation.resend with | .No => true | _ => false) →
        ∃ after, k r br = ok after) →
      ∃ after, Std.bind m (Std.uncurry k) = ok after := by
    rintro m k ⟨r, br, hm, hr, hbr⟩ hk
    rw [hm, bind_ok, uncurry_apply_pair]
    exact hk r br hr hbr
  apply hbr_bind
  · cases row.incarnation.resend <;> exact ⟨_, _, rfl, rfl, rfl⟩
  intro r_b br_b hr_b_eq hbr_b_eq
  rw [hrow_res r_b hr_b_eq]
  have hstep1 := sent_step1_total mem laws row b hsack huna_max hmax_lt hmss hspan hp_add_le br_b hbr_b_eq
  obtain ⟨self1, hs1_eq, h1_rest⟩ := hstep1
  rw [hs1_eq, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  -- Step 2: `idle_on` + `idle_sent`
  set idle : Bool := match self1.incarnation.idle with | .Off => false | .On => true
  rw [idle_on_total _ _ _ _ self1]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok]
  have hstep2 := sent_step2_total bR bM eR eM row b now self1 idle hcold h1_rest
  obtain ⟨self2, hs2_eq, h2_rest⟩ := hstep2
  dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM] at hs2_eq
  rw [hs2_eq, bind_ok]
  -- Step 3: `end1` + `after_fin_sent`
  set syn_fin : U8 := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have hstep3 := sent_step3_total bR bM eR eM row b syn_fin self2 _hft hp_add_le h2_rest
  obtain ⟨self3, end1, hs3_eq, _hend1_le, h3_rest⟩ := hstep3
  simp only [lift, bind_ok] at hs3_eq
  rw [hs3_eq]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bind_ok, uncurry_apply_pair]
  -- Step 4: `sent_karn`
  have hstep4 := sent_step4_total bR bM eR eM row b now end1 self3 h3_rest
  obtain ⟨self4, hs4_eq, h4_rest⟩ := hstep4
  have hr_bind_assoc_uncurry : ∀ {α₁ α₂ β γ : Type} (x : Result (α₁ × α₂))
      (f : α₁ → α₂ → Result β) (g : β → Result γ),
      Std.bind x (Std.uncurry fun a b => Std.bind (f a b) g) =
      Std.bind (Std.bind x (Std.uncurry fun a b => f a b)) g := fun x f g =>
    (Std.bind_assoc x (Std.uncurry fun a b => f a b) g).symm ▸
      congrArg (Std.bind x) (funext fun ⟨_a, _b⟩ => rfl)
  have hstep4_bind : ∀ (m : Result (conn.Conn Bf Rn)) (k : conn.Conn Bf Rn → Result (conn.Conn Bf Rn)),
      m = ok self4 → (∃ after, k self4 = ok after) → ∃ after, Std.bind m k = ok after := by
    intro m k hm hk; rw [hm, bind_ok]; exact hk
  rw [hr_bind_assoc_uncurry]
  apply hstep4_bind
  · cases hst_s : self3.incarnation.agreed.stamps
    all_goals {
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hst_s, uncurry_apply_pair] at hs4_eq ⊢
    rw [bind_ok] at hs4_eq ⊢
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hs4_eq ⊢
    have hs4_eq' := hs4_eq
    try dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM] at hs4_eq'
    rw [hs4_eq']
    }
  -- Step 5: `send.{next, max}`, `ack` / `offer_window` / `offered`
  set i1_s5 : U64 := if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)
    then end1 else self4.incarnation.send.next
  set i2_s5 : U64 := if end1 > self4.incarnation.send.max
    then end1 else self4.incarnation.send.max
  have hi1_ok : (if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)
      then ok end1 else ok self4.incarnation.send.next) = ok i1_s5 := by
    by_cases hc : ((end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)) = true <;>
      simp only [i1_s5, hc, ↓reduceIte, Bool.false_eq_true]
  have hi2_ok : (if end1 > self4.incarnation.send.max
      then ok end1 else ok self4.incarnation.send.max) = ok i2_s5 := by
    by_cases hc : end1 > self4.incarnation.send.max <;>
      simp only [i2_s5, hc, ↓reduceIte]
  rw [hi1_ok, bind_ok, hi2_ok, bind_ok]
  have hstep5 := sent_step5_total laws row b syn_fin rfl idle i1_s5 i2_s5 self4
    hsend_mss hrecv_le hrsh hedge_next hnxt_lt h4_rest
  obtain ⟨self5, tc1, hs5_eq, hs5_ft, hs5_iss, hs5_una, _, hs5_ag, hs5_mss, _, _, _, _,
    hs5_id, _, _, _, _, _, _, _, _, _, _, hcm5⟩ := hstep5
  have hs5_eq' := hs5_eq
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok] at hs5_eq'
  dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM, idle] at hs5_eq'
  rw [hs5_eq', bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  -- Step 6: text RTO / `sent_cold` / retransmit timer arming
  have hidle_eq : idle = (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) := rfl
  have hc_unc : ∀ {α β γ : Type} {f g : α → β → γ},
      (∀ a b, f a b = g a b) → Std.uncurry f = Std.uncurry g := by
    intro α β γ f g h; funext ⟨a, b⟩; exact h a b
  have hc_bind : ∀ {α β : Type} {x y : Result α} {k₁ k₂ : α → Result β},
      x = y → (∀ a, k₁ a = k₂ a) → Std.bind x k₁ = Std.bind y k₂ := by
    intro α β x y k₁ k₂ hx hk; subst hx; exact congrArg (Std.bind x) (funext hk)
  by_cases hcond6 : (((b.plan.text > 0#u64) || ((end1 != b.plan.seq) &&
      ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (row.incarnation.send.max = self5.incarnation.send.una)))) ||
      (((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
      (b.plan.seq < row.incarnation.send.max))) = true
  · rw [ite_eq_left hcond6]
    obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec bR bM eR eM self5
    dsimp only [bR, bM, eR, eM] at hrto
    rw [hrto, bind_ok]
    have hbind_eq : ∀ {α β : Type} {x₁ x₂ : Result α} {k₁ k₂ : α → Result β},
        x₁ = x₂ → k₁ = k₂ → Std.bind x₁ k₁ = Std.bind x₂ k₂ := by
      intro α β x₁ x₂ k₁ k₂ hx hk; subst hx; subst hk; rfl
    by_cases htxt0 : b.plan.text > 0#u64
    · rw [ite_eq_left htxt0]
      obtain ⟨i49, hi49, _⟩ := TcpLayerTopTimersTickRow.seq_max64_spec
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      rw [hi49, bind_ok]
      have hs6_ex := sent_step6_cold_total mem row b now end1 i49 self5 hcm5 hs5_ft hs5_iss hs5_una hs5_id hs5_ag hs5_mss
      obtain ⟨self6, hs6_eq, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag, _⟩ := hs6_ex
      rw [hs6_eq, bind_ok]
      by_cases hpf : (self6.incarnation.timers.persist != seq.FAR) = true
      · simp only [hpf, ↓reduceIte, bind_ok, uncurry_apply_pair]
        obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5
          { self6 with incarnation := { self6.incarnation with
              last_send := now, timers := { self6.incarnation.timers with persist := seq.FAR } } }
          true rto hcm5 hs6_ft hs6_iss hs6_una hs6_id hs6_ag fun h0 => by
            have : 0#u64 < b.plan.text := htxt0
            rw [h0] at this; exact absurd this (by decide)
        refine ⟨after, Eq.trans ?_ hafter⟩
        refine hbind_eq ?_ ?_
        · rfl
        · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
          repeat (apply hc_unc; intro _ _)
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨self9, _⟩
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind (by cases self9.incarnation.resend <;> rfl)
          rintro ⟨_, _⟩; rfl
      · simp only [hpf, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
        obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5
          { self6 with incarnation := { self6.incarnation with
              last_send := now,
              timers := { self6.incarnation.timers with persist := self6.incarnation.timers.persist } } }
          tc1 rto hcm5 hs6_ft hs6_iss hs6_una hs6_id hs6_ag fun h0 => by
            have : 0#u64 < b.plan.text := htxt0
            rw [h0] at this; exact absurd this (by decide)
        refine ⟨after, Eq.trans ?_ hafter⟩
        refine hbind_eq ?_ ?_
        · rfl
        · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
          repeat (apply hc_unc; intro _ _)
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨self9, _⟩
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind (by cases self9.incarnation.resend <;> rfl)
          rintro ⟨_, _⟩; rfl
    · rw [ite_eq_right htxt0, bind_ok]
      simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
      obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5 self5 tc1 rto hcm5 hs5_ft hs5_iss hs5_una hs5_id hs5_ag (fun _ => rfl)
      refine ⟨after, Eq.trans ?_ hafter⟩
      refine hbind_eq ?_ ?_
      · rfl
      · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
        repeat (apply hc_unc; intro _ _)
        apply hc_bind rfl; intro _
        apply hc_bind rfl; intro _
        apply hc_bind rfl; rintro ⟨_, _⟩
        apply hc_bind rfl; intro _
        apply hc_bind rfl; intro _
        apply hc_bind rfl; rintro ⟨self9, _⟩
        apply hc_bind rfl; rintro ⟨_, _⟩
        apply hc_bind (by cases self9.incarnation.resend <;> rfl)
        rintro ⟨_, _⟩; rfl
  · rw [ite_eq_right hcond6, bind_ok]
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
    rw [conn_mk_eta self5]
    obtain ⟨after, hafter⟩ := sent_tail_total mem row b now self1 syn_fin end1 hiss_una self5 tc1 hs5_ft hs5_iss hs5_una hs5_id hs5_ag (fun _ => hcm5)
    refine ⟨after, Eq.trans ?_ hafter⟩
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
    apply hc_bind rfl; intro _
    apply hc_bind rfl; intro _
    apply hc_bind rfl; rintro ⟨_, _⟩
    apply hc_bind rfl; intro _
    apply hc_bind rfl; intro _
    apply hc_bind rfl; rintro ⟨self9, _⟩
    apply hc_bind rfl; rintro ⟨_, _⟩
    apply hc_bind (by cases self9.incarnation.resend <;> rfl)
    rintro ⟨_, _⟩; rfl

end Section4A_SentTotal

#print axioms sent_total_of_built

end TcpLayerTopTimersRowUnsent
