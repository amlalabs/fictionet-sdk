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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.OfferRow.HeldTextKept
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Timers.Plan.PlanKeepAlive

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped effNow_val stepped_clock)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- `seat_syn_iss` (plus bumping `now` to `eff`) preserves `RowMatchesInc` via
`TcpLayerTopFrame.rowMatchesInc_row_step` when the unsent SYN row has clean
`ecn.reduced_until` and a send-buffer length within `U64.max - seq.LIMIT`. -/
theorem rmi_seat_syn_iss {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row seated : conn.Conn Bf Rn} {inc : Inc Msg}
    {start eff chosenAt : U64} {net : Network} {cfg : LocalConfig}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hShape : ShapeOk (entries inc.log))
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hUnaIss : row.send.una = row.send.iss)
    (hMaxIss : row.send.max = row.send.iss)
    (hStartLo : seq.CYCLE.val ≤ start.val) (hStartHi : start.val < seq.LIMIT.val - 1)
    (hNow : row.now.val ≤ eff.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : lastReductionOffset inc.agreed (entries inc.log) = none)
    (hBuf : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)
    (hPassive : row.state = .SynReceived →
      row.opened = conn.Opened.Passive)
    (hEq : seated = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := chosenAt,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold }) :
    RowMatchesInc deviceMtu lwB lwE l nm seated inc := by
  subst hEq
  have four : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have hNotEst : established inc.agreed inc.proto = false := by
    have hph := hm.phase_eq
    cases he : established inc.agreed inc.proto with
    | false => rfl
    | true =>
      have hsync : phase inc.agreed inc.proto = .synchronized := by
        unfold phase; simp [he]
      have hph := hsync.symm.trans hm.phase_eq
      rcases hState with hs | hs
      · simp only [rowPhase, hs] at hph; split at hph <;> cases hph
      · simp only [rowPhase, hs] at hph; cases hph
  have hFinNotSent := fin_not_sent_of_pre_sync hm hEvOk hState hMaxIss
  have hTextBefore : textStart row = row.send.iss.val + 1 := by
    unfold textStart
    rw [hUnaIss]
    simp
  have hTextAfter : textStart
      ({ row with
        now := eff,
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.isn_chosen_at := chosenAt,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold } : conn.Conn Bf Rn) =
      start.val + 1 := by
    unfold textStart; simp
  have hSentNew0 : sentNew inc.agreed (entries inc.log) = 0 := by
    have hw := hm.written_eq four
    have hs := (hm.send_buf_bytes four).1
    cases hf : row.send.fin with
    | Sent at' => exact (hFinNotSent at' hf).elim
    | None =>
      simp only [hTextBefore, hf, Nat.sub_zero] at hs
      rw [hTextBefore, hMaxIss, written_eq_sendStream_length] at hw
      omega
    | Queued =>
      simp only [hTextBefore, hf, Nat.sub_zero] at hs
      rw [hTextBefore, hMaxIss, written_eq_sendStream_length] at hw
      omega
  refine TcpLayerTopFrame.rowMatchesInc_row_step hm
    [.sendIss, .sendUna, .sendNext, .sendMax, .sendWl, .sendColdUrgent, .congestion, .now]
    (fun p hp => by
      cases p <;> first
        | exact absurd (by decide) hp
        | (try cases row.incarnation.send_cold.urgent_active) <;>
          simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer])
    ?_
  intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hm.smss_le_send_mss (fun _ => four) rfl rfl
  case sent_le_now =>
    intro t ht
    exact (hm.sent_le_now t (hNow.trans ht)).trans (hm.sent_le_now eff.val hNow).symm
  case ka_owed_rxs_due =>
    intro _ owed _ probes r hr
    exact (hm.ka_owed_rxs_due four owed (hMaxIss.trans hUnaIss.symm) probes r hr).trans hNow
  case snd_sync =>
    intro _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case alive_sync =>
    intro hft
    obtain ⟨a1, a2, a3, a4, _⟩ := hm.alive_sync hft
    refine ⟨a1, a2, a3, a4, .of_ineligible ?_⟩
    change TcpEffect.eligibleFlag row.state = false
    rcases hState with hs | hs <;> rw [hs] <;> rfl
  case unsent_syn_no_syns =>
    -- The seat sets SND.WL2 = ISS = start; the peer's SYN, if any, is passive
    -- (`IsnDuePassive`; none in SYN-SENT), so its initial WL2 is the new ISS.
    intro hft _
    obtain ⟨h1, h2, h3⟩ := hm.unsent_syn_no_syns hft (congrArg UScalar.val hMaxIss)
    refine ⟨h1, h2, fun p hp hw => ?_⟩
    obtain ⟨w1, _, w3⟩ := h3 p hp hw
    have hact : p.d.activeOpen = false := by
      rcases hState with hs | hs
      · rw [TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hs hm] at hp; cases hp
      · have hpo := (hm.syn_recv_passive hs).2 (hPassive hs)
        unfold passiveOpen at hpo
        rw [hp] at hpo
        simpa using hpo
    refine ⟨w1, ?_, w3⟩
    simp [initialWl2, hact]
  case ts_sync =>
    intro hft hst
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hm.ts_sync hft hst
    have hts : (if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold).ts_bytes = row.incarnation.send_cold.ts_bytes ∧
        (if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold).ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
      cases row.incarnation.send_cold.urgent_active <;> exact ⟨rfl, rfl⟩
    refine ⟨p1, ?_, ?_, p4, ?_, ?_, fun tc htc => ?_⟩
    · simpa [conn.Conn.send_cold, hts.1] using p2
    · simpa [conn.Conn.send_cold, hts.2] using p3.trans hNow
    · simpa [conn.Conn.send_cold, hts.1, hts.2] using p5
    · simpa [conn.Conn.send_cold, hts.2] using p6
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
      exact ⟨q1, q2, q3, fun hv => Nat.lt_of_lt_of_le (q4 hv) (Nat.sub_le_sub_right hNow _), q5, q6⟩
  case cong_sync =>
    intro _ hest; rw [hNotEst] at hest; cases hest
  case cubic_sync =>
    intro _ _ active
    have notTimeWait : row.state ≠ .TimeWait := by
      rcases hState with state | state <;> simp [state]
    have established := (hm.cubic_sync four notTimeWait active).1
    rw [hNotEst] at established
    cases established
  case ecn_sync =>
    intro hft
    obtain ⟨e1, e2, e3, e4, e5, e6, _, e9, _⟩ := hm.ecn_sync hft
    -- No FIN is sent before the handshake: the data end is the seated SND.MAX.
    have hde : (TcpLayerTier1.eceDataEnd { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }).val = start.val := by
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }) hFinNotSent]
    refine ⟨e1, e2, e3, e4, e5, e6, ?_, e9, ?_, ?_, ?_⟩
    · intro hbad
      change start.val < row.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }).val ≤
          row.ecn.reduced_until.val at hbad
      rw [hde] at hbad
      omega
    · intro hbad
      exfalso
      change start.val < row.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }).val ≤
          row.ecn.reduced_until.val at hbad
      rw [hde] at hbad
      omega
    · change row.ecn.reduced_until.val ≤ max start.val (start.val + 1)
      exact (show row.ecn.reduced_until.val ≤ start.val by omega).trans (Nat.le_max_left _ _)
    · -- No reduction is logged before the first SYN goes out.
      intro _ off hoff
      rw [hNoRed] at hoff
      cases hoff
  case owed_sync =>
    intro hft r hr
    rcases hm.owed_sync hft r hr with h1 | ⟨-, -, -, -, -, hlt⟩ | ⟨h3, _⟩
    · exact Or.inl h1
    · exact absurd (congrArg UScalar.val hUnaIss) (by omega)
    · exact Or.inr (Or.inr ⟨h3, rfl⟩)
  case syn_unacked_no_text =>
    intro _ _ hfw
    rcases hState with hs | hs <;> rw [hs] at hfw <;> cases hfw
  case syn_unacked_fin_sent =>
    intro _ _ hfw
    rcases hState with hs | hs <;> rw [hs] at hfw <;> rcases hfw with h | h <;> cases h
  case syn_ack_peer_sync =>
    intro hft hs _; exact hm.syn_ack_peer_sync hft hs hUnaIss
  case syn_unacked_syn_acks =>
    intro hft _ hns hnc; exact hm.syn_unacked_syn_acks hft hUnaIss hns hnc
  case syn_ack_ts_offer =>
    intro hft _ hns hnc; exact hm.syn_ack_ts_offer hft hUnaIss hns hnc
  case ecn_setup_syn_ack =>
    intro hft hecn _; exact hm.ecn_setup_syn_ack hft hecn hUnaIss
  case urgent_sync =>
    intro hft
    have hu := hm.urgent_sync hft
    dsimp only [TcpLayerTopFrame.Fld.holds]
    cases hopt : urgentEndOffset (entries inc.log) with
    | none =>
      rw [hopt] at hu
      have huf : row.incarnation.send_cold.urgent_active = false := hu
      simp only [conn.Conn.send_cold, huf, Bool.false_eq_true, ↓reduceIte]
    | some off =>
      rw [hopt] at hu
      cases hact : row.incarnation.send_cold.urgent_active with
      | false =>
        simp only [conn.Conn.send_cold, hact, Bool.false_eq_true, ↓reduceIte]
        exact ⟨False.elim, by simpa [hact] using hu.2⟩
      | true =>
        have hu1 : row.incarnation.send_cold.urgent.val = row.incarnation.send.iss.val + 1 + off :=
          hu.1 hact
        have hwritten : written (entries inc.log) = row.send_buffer.len.val := by
          obtain ⟨hlen, _⟩ := hm.send_buf_bytes hft
          have htext : textStart row = row.send.iss.val + 1 := by
            unfold textStart
            rw [congrArg UScalar.val hUnaIss]
            omega
          unfold written
          rw [hlen, htext, Nat.sub_self, Nat.zero_sub, Nat.zero_add]
        have hoff_le_buf : off ≤ row.send_buffer.len.val :=
          (urgentEndOffset_le_written (entries inc.log) off hopt).trans_eq hwritten
        have hu64max : U64.max = 18446744073709551615 := by
          rw [U64.max_def]; simp [U64.numBits, UScalarTy.numBits]
        have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
        have hoff_le : seq.LIMIT.val + off ≤ U64.max := by omega
        simp only [conn.Conn.send_cold, hact, ↓reduceIte]
        refine ⟨fun _ => ?_, by simpa [hact] using hu.2⟩
        have hsat_sub : ∀ a b : U64, (core.num.U64.saturating_sub a b).val = a.val - b.val := by
          intro a b
          simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.hBounds)
        have hfar : seq.FAR.val = U64.max := by
          have h1 : seq.FAR.val = 18446744073709551615 := seq.FAR_val
          omega
        have hsub : (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
            (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)).val = off := by
          rw [hsat_sub, TcpLayerTopTimersTickRow.u64_sat_add_val, hfar]
          have h1 : row.incarnation.send.iss.val + 1 ≤ U64.max := by
            have : row.incarnation.send_cold.urgent.val ≤ U64.max := by scalar_tac
            omega
          rw [show (1#u64).val = 1 from rfl, Nat.min_eq_left h1, hu1]
          omega
        rw [TcpLayerTopTimersTickRow.u64_sat_add_val, TcpLayerTopTimersTickRow.u64_sat_add_val, hsub, hfar]
        have hs1 : start.val + 1 ≤ U64.max := by omega
        rw [show (1#u64).val = 1 from rfl, Nat.min_eq_left hs1]
        exact Nat.min_eq_left (by omega)
  case phase_eq =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    have hph := hm.phase_eq
    rcases hState with hs | hs
    · simp only [rowPhase, hs, hMaxIss, Nat.lt_irrefl, ↓reduceIte] at hph ⊢
      exact hph
    · simp only [rowPhase, hs] at hph ⊢
      exact hph
  case syn_probe_unanswered =>
    intro hft _
    exact hm.syn_probe_unanswered hft hUnaIss
  case tw_una_max =>
    intro htw
    rcases hState with hs | hs <;> rw [hs] at htw <;> cases htw
  case probe_at_sync =>
    have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync hState
    have hnoSyns : ourSyns inc.proto = [] := (hm.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss)).1
    have hsa : (sndState inc.agreed inc.proto).synAcked = false := by
      have haux : ∀ p : List Event, ourSyns p = [] →
          (sndState inc.agreed p).iss = none ∧ (sndState inc.agreed p).synAcked = false := by
        intro p
        induction p using List.reverseRecOn with
        | nil => intro _; exact ⟨rfl, rfl⟩
        | append_singleton p e ih =>
          intro hnil
          have hnil' : ourSyns p = [] := by
            unfold ourSyns txs at hnil ⊢
            simp only [List.filterMap_append, List.map_append, List.filter_append,
              List.append_eq_nil_iff] at hnil
            exact hnil.1
          obtain ⟨hi, hs⟩ := ih hnil'
          have hfold : sndState inc.agreed (p ++ [e]) = sndStep inc.agreed (sndState inc.agreed p) (p, e) := by
            unfold sndState
            rw [TcpLayerTopInv.withPrefix_snoc_latch, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hfold]
          cases e with
          | sent x =>
            have hns : x.seg.isSyn = false := by
              unfold ourSyns txs at hnil
              simp only [List.filterMap_append, List.map_append, List.filter_append,
                List.append_eq_nil_iff] at hnil
              cases hsyn : x.seg.isSyn with
              | false => rfl
              | true => simp [Event.tx?, hsyn] at hnil
            unfold sndStep; dsimp only
            simp [hi, hs, hns]
          | received x => unfold sndStep; simp [hi, hs]
          | closed _ _ => exact ⟨hi, hs⟩
          | _ => exact ⟨hi, hs⟩
      exact (haux inc.proto hnoSyns).2
    exact TcpLayerTopFrame.probeAt_far hfar (fun _ _ =>
      TcpLayerTopInv.probeLatched_eq_false_of_not_synAcked _ _ hsa)
  case retrans_sync =>
    intro _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case karn_sync =>
    intro hft
    obtain ⟨ka, _⟩ := hm.karn_sync hft
    have noAct : row.karn.active = true → False := by
      intro hact
      obtain ⟨h1, h2, _⟩ := ka hact
      have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
      omega
    exact ⟨fun hact => (noAct hact).elim,
      fun _ _ _ _ _ _ _ _ _ _ y hy1 hy2 => by exact (Nat.not_lt.mpr hy1 hy2).elim⟩
  case sent_before =>
    intro _ y hy1 _
    rw [hTextAfter] at hy1
    have hnil := sentOctets_nil_of_sentNew_zero inc.agreed (entries inc.log) hShape hSentNew0
    have hsb : sentBefore inc.agreed inc.proto (UInt32.ofNat y) = false := by
      unfold sentBefore; rw [show inc.proto = proj (entries inc.log) from rfl, hnil]; rfl
    rw [hsb]
    change false = decide (y < start.val)
    symm; exact decide_eq_false (by omega)
  case written_eq =>
    intro hft
    have hw := hm.written_eq hft
    rw [hTextBefore, hMaxIss] at hw
    rw [hTextAfter]
    change written (entries inc.log) = sentNew inc.agreed (entries inc.log) +
      (start.val + 1 + row.send_buffer.len.val - max start.val (start.val + 1))
    omega
  case send_buf_bytes =>
    intro hft
    have hs := hm.send_buf_bytes hft
    have h0 : ∀ n : Nat, max n (n + 1) - (n + 1) = 0 := fun n => by omega
    dsimp only [TcpLayerTopFrame.Fld.holds]
    unfold textStart at hs ⊢
    cases hf : row.send.fin with
    | Sent at' => exact (hFinNotSent at' hf).elim
    | None =>
      simp only [hUnaIss, hf, h0, Nat.zero_sub] at hs ⊢
      exact hs
    | Queued =>
      simp only [hUnaIss, hf, h0, Nat.zero_sub] at hs ⊢
      exact hs

variable {M Bf Rn Rw Ow : Type}

/-- Clearing `owes` and arming `persist` keeps the slot of a connected row well formed. -/
private theorem slotWf_held (mem : memory.Memory M Bf Rn Rw Ow)
    {laws : TcpStorageLaws mem} {config : memory.Config}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {persist wake : U64}
    (wf : RowSlotWf deviceMtu laws config (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row)
    (notClosed : row.state ≠ .Closed) (notListen : row.state ≠ .Listen)
    (rmiKeep : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } inc) :
    let after : conn.Conn Bf Rn :=
      { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
    RowSlotWf deviceMtu laws config (cs (slotRecordId i after)).getLast? l (slotRecordId i after) after := by
  have h1 := wf.recv_ring
  have h2 := wf.send_ring
  have bounds := wf.connected
  refine { wf with
      closed := fun hc => (notClosed hc).elim
      listener := fun hl => (notListen hl).elim
      connected := ?_ }
  intro ft
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, matched, generation⟩ := bounds ft
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, rmiKeep inc matched, generation⟩

/-- Clearing `owes` and arming `persist` on `Planned.Held` preserves `SlotInv`. -/
theorem slotInv_held (mem : memory.Memory M Bf Rn Rw Ow)
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {persist wake : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (h : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed i row)
    (slot : SlotSome mem s i row)
    (noReset : row.reset = .None)
    (held : TcpLayerTopTimersWake.planOf mem row = ok .Held)
    (settled : wake.val = min row.timers.retransmit.val
      (min row.timers.ack.val (min row.timers.time_wait.val (min persist.val row.timers.idle.val))))
    (pFloor : persist ≠ seq.FAR → ∃ armedAt, armedAt ≤ s.clock.val ∧
      min (armedAt + 1) seq.FAR.val ≤ persist.val)
    (pArmed : row.send.max = row.send.una ∧
      TcpLayerTopTimersWaits.Waits row ∧
      ¬ TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row →
      persist ≠ seq.FAR ∨ (row.ecn.timer_hold = true ∧ row.timers.retransmit = seq.FAR) ∨
        seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val)
    (pWake : PersistWake s.clock
      { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } })
    (rmiKeep : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } inc)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val)
    (atTime : row.now = s.clock) (floor : TcpLayerTopRowReads.CwndFloor row)
    (mssPos : TcpLayerTopRowReads.MssPos row)
    (spentWake : TcpLayerTopTimersPlan.StampSpent row → persist.val ≤ s.clock.val + 1) :
    SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed i
      { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } := by
  let after : conn.Conn Bf Rn :=
    { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
  obtain ⟨notClosed, notListen, notSyn, notTimeWait, four⟩ := plan_held_four_tuple mem row held
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i after inc → ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have nextBounds : row.send.una.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val := by
    have bounds := h.slot_wf.connected
    obtain ⟨_, _, una, mx, _⟩ := bounds four
    exact ⟨una, mx⟩
  have nextUna : row.send.una = row.send.max → row.send.next = row.send.una := by
    intro same
    have : row.send.una.val = row.send.max.val := congrArg UScalar.val same
    exact UScalar.eq_of_val_eq (by omega)
  have textWaits (atUna : row.send.next = row.send.una) (buffered : 0 < row.send_buffer.len.val) :
      TcpLayerTopTimersWaits.Waits row := by
    refine .of_text ?_
    have : row.incarnation.send.next.val = row.incarnation.send.una.val := congrArg UScalar.val atUna
    omega
  have retransmitProgress (outstanding : row.send.una.val < row.send.max.val) :
      RowReadyOrDeferred after ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock after s.clock := by
    cases hhold : row.ecn.timer_hold
    · exact (rto four hhold outstanding).imp Or.inr (fun armed => armed.imp id Or.inl)
    · by_cases far : row.timers.retransmit = seq.FAR
      · exact Or.inr (Or.inr (h.row_ecn_hold_clock.rto_progress four notTimeWait hhold far))
      · exact Or.inr (Or.inl far)
  -- An open-window persist timer stays stopped under an ECN hold (`arm_persist`):
  -- the hold, ended by the retransmission timer, serves the queued output.
  have persistProgress (same : row.send.max = row.send.una) (waits : TcpLayerTopTimersWaits.Waits row) :
      RowReadyOrDeferred after ∨ QueuedOutputTimer after s.clock := by
    by_cases blocked : TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row
    · unfold TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist at blocked
      exact Or.inr (Or.inl (Or.inr blocked.1))
    · rcases pArmed ⟨same, waits, blocked⟩ with p | ⟨hh, _⟩ | near
      · exact Or.inr (Or.inl (Or.inl p))
      · exact Or.inr (Or.inl (Or.inr hh))
      · exact Or.inr (Or.inr near)
  -- A zero window advertised by the peer is the native zero window, so the
  -- hold does not stop the persist timer there.
  have notBlockedOfZero {inc : Inc Msg} {b : UInt32} (live : ActiveAt deviceMtu laws cs l i row inc)
      (zero : TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0)) :
      ¬ TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row := by
    intro blocked
    unfold TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist at blocked
    have bounds := h.slot_wf.connected
    obtain ⟨_, issUna, unaNext, nextMax, _⟩ := bounds four
    by_cases issued : row.send.iss.val < row.send.max.val
    · exact blocked.2 (TcpLayerTopTimersRtoRfc.send_window_zero_of_peerAckWindow_zero
        live.2.2 four notTimeWait issued zero)
    · have unsent : row.send.max.val = row.send.iss.val := by omega
      have initial := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto
        (live.2.2.unsent_syn_no_syns four unsent).1
      unfold TcpProtoSpec.peerAckWindow at zero
      rw [initial] at zero
      simp [TcpProtoSpec.SndState.init] at zero
  have windowClosed (inc : Inc Msg) (active : ActiveAt deviceMtu laws cs l i row inc)
      (queued : row.send.fin = conn.Fin.Queued) (same : row.send.una = row.send.max)
      (empty : row.send_buffer.len = 0#usize) (free : row.ecn.timer_hold = false) :
      row.send.window = 0#u64 :=
    TcpLayerTopTimersProgress.held_fin_queued_ready mem (row := row) reads rows slot h held active
      queued same empty free
  exact
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := h.row_fresh_isn
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      closed_fin_none := h.closed_fin_none
      iss_lt := h.iss_lt
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := slotWf_held mem h.slot_wf notClosed notListen rmiKeep
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun _ _ finite => by
        obtain ⟨armedAt, _, hfl⟩ := pFloor finite
        exact ⟨min armedAt row.now.val, Nat.min_le_right _ _,
          (Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1),
            Nat.min_le_right _ _⟩).trans hfl⟩
      persist_at_una := fun _ _ => pWake
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := by
        obtain ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
        exact ⟨i1, i2, i3, i4, fun owed none => ⟨(i5 owed none).1, (i5 owed none).2.1, fun state =>
          (TcpLayerTopTimersPlan.keep_alive_owed_plan_not_held mem laws row h.slot_wf.sack_board
            h.slot_wf.flight.bounds.retry_end_le state owed none held).elim⟩⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := settled
      owed_conn_replies := fun inc ha owed =>
        (owed (TcpLayerTopTimersProgress.plan_held_no_reply mem (hback inc ha).2.2 held).2).elim
      active_open_syn_due := fun _ _ hs _ => (notSyn hs).elim
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨closed, listen, syn, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        have noAck := (TcpLayerTopTimersProgress.plan_held_no_reply mem (hback inc ha).2.2 held).1
        refine ⟨closed, listen, syn, ?_⟩
        rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
        · rw [noAck] at ack; cases ack
        · rw [noAck] at ack; cases ack
        · exact Or.inr (Or.inr timer)
      unacked_rto_armed := fun inc t0 ha ht0 => by
        have live := hback inc ha
        have outstanding := (h.unacked_rto_armed inc t0 live ht0).1
        exact ⟨outstanding, retransmitProgress outstanding⟩
      unacked_retransmit_armed := fun inc ha hlt => by
        rcases h.unacked_retransmit_armed inc (hback inc ha) hlt with a | b | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr d)
      zwp_armed := fun inc _ ha zero buffered =>
        ⟨fun same => by
            -- The persist timer runs only with nothing in flight (SND.MAX = SND.UNA);
            -- after an RTO reset (SND.NXT = SND.UNA < SND.MAX) the retransmission timer serves.
            by_cases mx : row.send.max = row.send.una
            · rcases pArmed ⟨mx, textWaits same.symm buffered,
                notBlockedOfZero (hback inc ha) zero⟩ with p | ⟨hh, far⟩ | near
              · exact Or.inr (Or.inl p)
              · exact Or.inr (Or.inr (Or.inr (h.row_ecn_hold_clock.rto_progress four notTimeWait hh far)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl near)))
            · have lt : row.send.una.val < row.send.max.val := by
                have : row.send.max.val ≠ row.send.una.val := fun e => mx (UScalar.eq_of_val_eq e)
                have := nextBounds.1
                have := nextBounds.2
                omega
              rcases retransmitProgress lt with r | r | r
              · exact Or.inl r
              · exact Or.inr (Or.inr (Or.inl ⟨lt, r⟩))
              · exact Or.inr (Or.inr (Or.inr r)),
         fun outstanding => retransmitProgress (Nat.lt_of_lt_of_le outstanding nextBounds.2)⟩
      fin_queued_progress := fun _ _ queued => by
        by_cases outstanding : row.send.una.val < row.send.max.val
        · exact Or.inr (Or.inl outstanding)
        · have same : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
          exact (persistProgress same.symm (.of_queued queued)).imp id Or.inr
      fin_queued_ready := fun inc ha queued same empty free =>
        .inr (windowClosed inc (hback inc ha) queued same empty free)
      text_kept := fun inc ha => textKept_held reads h (hback inc ha) floor mssPos held atTime spentWake
      unsent_progress := fun _ _ _ _ buffered same =>
        persistProgress same.symm (textWaits (nextUna same) buffered)
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }

section OfferDischarge

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- When every event in `prior` occurred at `r.clock l now`, asking at either
`clockAt now` or `effNow s now` leaves `r.clock (l ++ prior) asked = r.clock l now`. -/
theorem r_clock_append_of_at
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l prior : List (CallsEv Msg)} {h : List LayerEv}
    (now asked : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hAsked : asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) prior) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ prior) asked =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  set r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  obtain ⟨hlo, hhi⟩ := latest_append_le r (r.clock l now) l prior priorAt
  have hEff : (effNow s now).val = r.clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hLatLe : r.latest l ≤ r.clock l now := Nat.le_max_right _ _
  have hhi' : r.latest (l ++ prior) ≤ r.clock l now := by omega
  rcases hAsked with rfl | rfl
  · unfold Rfc.clock at *
    rw [TcpLayerStepClock.callTime_clockAt]
    omega
  · unfold Rfc.clock at *
    rw [TcpLayerStepClock.callTime_of_lt
      (TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far), hEff]
    omega

end OfferDischarge

#print axioms rmi_seat_syn_iss
#print axioms slotInv_held
#print axioms r_clock_append_of_at

end TcpLayerTopTimersOfferRow
