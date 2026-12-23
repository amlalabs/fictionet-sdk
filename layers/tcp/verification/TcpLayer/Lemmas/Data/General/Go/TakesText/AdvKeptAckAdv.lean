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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoTakesText

section stage
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerTopCloseArriveAckSyncSpec

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The ACK check's non-advancing frame on a row that takes text -/

/-- **A non-advancing ACK on a row that takes text** keeps what
`arrive_ack_with_sync_total_detail_spec`'s same-ACK clauses state outside
FIN-WAIT-1, CLOSING and LAST-ACK: in ESTABLISHED and FIN-WAIT-2 by those
clauses; in FIN-WAIT-1, where the ACK leaves our FIN unacknowledged
(`TextAckKept`), `after_ack` leaves the ACK stage's row as it is
(`arrive_ack_with_stage_detail_spec`). -/
theorem takesText_ack_same (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hkf1 : TextAckKept c sg) {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hna : ¬ c.send.una.val < ack.val) :
    (c2.rtt = c.rtt ∧ c2.reopen = c.reopen ∧
        (c2.send_cold.urgent = c.send_cold.urgent ∧
          c2.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((c2.timers.retransmit = c.timers.retransmit ∨
           c2.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ c2.timers.retransmit.val)) ∧
        (c2.retrans.una_since = c.retrans.una_since ∨ c2.retrans.una_since = c.now) ∧
        (c2.retrans.probe_since = c.retrans.probe_since ∨ c2.retrans.probe_since = seq.FAR) ∧
        (c2.outstanding_since = c.outstanding_since ∨ c2.outstanding_since = c.now) ∧
        (c.idle = .Off → c2.timers.idle = c.timers.idle ∧ c2.keep_alive_at = c.keep_alive_at ∧
          c2.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → c2.keep_alive_at = keepAliveVal c2 ∧ c2.user_timeout_at = userTimeoutVal c2 ∧
          c2.timers.idle.val = min (keepAliveVal c2).val (userTimeoutVal c2).val)) ∧
    (∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift sg) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  (((c.send.una ≤ ack) && (ack ≤ c.send.max)) &&
                    ((!(match c.congestion.recovery with | .Fast => true | _ => false)) ||
                      (ack > c.congestion.recover))) ack
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((sg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before c2 sg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((sg.flags &&& arrive.ECE) != 0#u8))) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  by_cases h1 : c.state = .FinWait1
  · obtain ⟨step, c', r, hrun, -, -, -, -, -, -, -, -, -, -, same, dup, -, -, -, fa⟩ :=
      arrive_ack_with_stage_detail_spec iR iM eR eM lwB lwE c sg sack sack_len ack hlift (TcpEffect.inside_of_go iR iM eR eM hgo hlift)
        env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨-, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    have hr : c' = r :=
      (fa.1 (((hkf1 (by rw [h1]; intro h; cases h)) ack hlift).1 h1 hna)).2
    subst hc' hr
    obtain ⟨rtt, reopen, urgent, timer, times, probe, outstanding, idleOff, idleOn⟩ := same hna
    exact ⟨⟨rtt, reopen, urgent, timer,
      times.imp (congrArg Prod.fst) (congrArg Prod.fst), probe, outstanding, idleOff, idleOn⟩, dup hna⟩
  · obtain ⟨ack', step, c', hrun, hlift', -, -, -, -, -, -, -, same, dup, -⟩ :=
      arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
        c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨-, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    subst hc'
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    obtain ⟨rtt, reopen, urgent, timer, times, probe, outstanding, idleOff, idleOn⟩ :=
      same h1 hest.ne_closing hest.ne_lastAck (TcpEffect.inside_of_go iR iM eR eM hgo hlift) hna
    exact ⟨⟨rtt, reopen, urgent, timer,
      times.imp (congrArg Prod.fst) (congrArg Prod.fst), probe, outstanding, idleOff, idleOn⟩,
      dup h1 hest.ne_closing hest.ne_lastAck (TcpEffect.inside_of_go iR iM eR eM hgo hlift) hna⟩

#print axioms takesText_ack_same

/-- **An ACK on an `AdvKept` row**: the ACK check's advancing clauses (Karn and the RTT
observation, the retransmission deadline at SND.MAX, the advancing timers) and the persist timer
hold of the row it leaves, on FIN-WAIT-1 as on ESTABLISHED: `after_ack` leaves the ACK stage's
row as it is when our FIN is not acknowledged (`arrive_ack_with_stage_detail_spec`). -/
theorem advKept_ack_adv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hk : (c.state = .Established ∨ c.state = .FinWait1) ∧ TextAckKept c sg) {ack : U64}
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hiu : c.state = .Established → c.send.iss.val < c.send.una.val) :
    (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
      AckAdvancingKarn c c2 ack ∧ AckRttObservation iR iM eR eM c sg.stamps ack c2.rtt env.rtt_valid) ∧
    (c.send.una.val < ack.val → ack = c.send.max →
      ((((match c.agreed.ecn with | .Off => false | .On => true) &&
        ((sg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
        c2.ecn.timer_hold = true) →
      (core.num.U64.saturating_add c2.now (TcpEffect.rtoMs c2)).val ≤ c2.timers.retransmit.val) ∧
    (c.send.una.val < ack.val →
      AckAdvancingTimers c c2 ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
        ((sg.flags &&& arrive.ECE) != 0#u8))) ∧
    c2.timers.persist = c.timers.persist := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  rcases hk.1 with h1 | h1
  · obtain ⟨ack', step, c', hrun, hlift', -, -, -, -, -, -, -, -, -, obs, persist, -⟩ :=
      arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
        c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨hstep, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    subst hc' hstep
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    refine ⟨fun hsa hadv => obs h1 hsa hadv rfl, fun hadv full hold => ?_, fun hadv => ?_,
      persist h1⟩
    · exact arrive_ack_with_full_held_deadline iR iM eR eM lwB lwE c sg sack sack_len ack (TcpEffect.inside_of_go iR iM eR eM hgo hlift)
        env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 h1 (hiu h1) hadv full hlift hgo hold
    · exact arrive_ack_with_advancing_timers iR iM eR eM lwB lwE c sg sack sack_len ack
        env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 h1 (hiu h1) hadv hir.2 hlift hgo
  · obtain ⟨step, c', r, hrun, -, -, -, -, -, -, -, -, persist, -, -, -, obs, held, advT, fa⟩ :=
      arrive_ack_with_stage_detail_spec iR iM eR eM lwB lwE c sg sack sack_len ack hlift (TcpEffect.inside_of_go iR iM eR eM hgo hlift)
        env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨-, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    cases hfa : finAckedBy c ack
    · have hr : c' = r := (fa.1 hfa).2
      subst hc' hr
      exact ⟨obs, held, advT, persist⟩
    · -- Our FIN acknowledged: `after_ack` moves the stage row to FIN-WAIT-2 and re-arms the idle
      -- timers; the fields read here are the stage row's.
      obtain ⟨ack', step', c2', hrun', hlift', hout', hin', -⟩ :=
        arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
          c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight
      rw [hgo] at hrun'
      obtain ⟨-, hc2'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun')
      rw [hlift] at hlift'
      obtain rfl := TcpLayerArrive.ok_inj hlift'
      have a_idle := (hin' (TcpEffect.inside_of_go iR iM eR eM hgo hlift)).idle_kept
      subst hc' hc2'
      obtain ⟨-, hoff, hon⟩ := fa.2.1 hfa h1
      cases hid : r.idle with
      | Off =>
        rw [hoff hid]
        unfold TcpEffect.armedFinWait2
        split <;> exact ⟨obs, held, advT, persist⟩
      | On =>
        obtain ⟨idl, w, hc, -, -⟩ := hon hid
        rw [hc] at a_idle ⊢
        unfold TcpEffect.armedFinWait2 at a_idle ⊢
        by_cases armed : r.orphaned = true
        all_goals
          simp only [armed, ↓reduceIte] at a_idle ⊢
          exact ⟨obs, held, fun hadv =>
            ⟨(advT hadv).1, fun hcoff => absurd (a_idle.trans hcoff) (by simp [hid]),
              (advT hadv).2.2.1, (advT hadv).2.2.2⟩, persist⟩

#print axioms advKept_ack_adv

/-- **The state the ACK check leaves on a row that takes text**: `ackedState` (RFC 9293 section
3.10.7.4, FIN-WAIT-1 STATE), from the `after_ack` clauses of
`arrive_ack_with_sync_total_detail_spec` (`takesText_after_ack`). -/
theorem ack_go_state (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack) :
    c2.state = ackedState c ack := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hrun', hlift', hout', hin', -⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun'
  obtain ⟨hs1, hc2'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun')
  subst hs1 hc2'
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout' (by intro h; cases h)
  have inRangeFacts := hin' hrangeInside
  have afterFin := inRangeFacts.fin_transition
  exact (takesText_after_ack (ack := ack) hest afterFin).state

/-- `ack_go_state` as a state move, without naming the ACK. -/
theorem ack_go_move (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    AckMove c.state c2.state := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, -, -, -, hlift, -⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  exact AckMove.of_ackedState (ack_go_state lwB lwE env hest hgo hlift)

/-- `ack_go_state` when the ACK leaves our FIN unacknowledged on FIN-WAIT-1 (`FinKept`). -/
theorem ack_go_state_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hfk : FinKept c sg) :
    c2.state = c.state :=
  (ack_go_state lwB lwE env hest hgo hlift).trans (AdvKept.state_kept hfk hlift)

#print axioms ack_go_state
#print axioms ack_go_state_kept
#print axioms ack_go_move

end stage
end TcpLayerTopDataGeneralGoTakesText
