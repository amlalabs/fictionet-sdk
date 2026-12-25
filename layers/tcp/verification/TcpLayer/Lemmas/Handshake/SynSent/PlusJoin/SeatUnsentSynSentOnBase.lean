import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentUnsentIdleFar
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Seat
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Lemmas.PathRetry.Empty
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 2: Virtual seating on `base` and `arrive_row_with` for unsent bare `<SYN>` -/

variable {M Bf Rn Rw Ow : Type}

private theorem rel_invs_of_slot_update_in_cs
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hro : s'.reports_owed = s.reports_owed)
    (hao : s'.advice_owed = s.advice_owed)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreopen : row'.reopen = row.reopen)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrmi : ∀ inc, inc ∈ cs (slotRecordId at_ row) →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed
      s.advice_owed at_ row →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed
        s'.advice_owed at_ row')
    (hdtw : ∀ da, TcpLayerTopInv.TimersPast da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast da row' := by dtw_step) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l h ∧ RowsInv mem laws config key cookieKey deviceMtu s' cs l ∧
      NotBeforeInv deviceMtu mem laws s' cs l ∧ DueInv deviceMtu mem laws s' cs l := by
  have hall : ∀ j r, SlotSome mem s' j r →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed
        s'.advice_owed j r := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact hnew (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue
        hRows hnb hdue hslot)
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      have hs0 : SlotSome mem s j r := ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩
      exact TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue
          hRows hnb hdue hs0) hup.clock
        (fun hr => by rw [hro]; exact hr) (fun ha => by rw [hao]; exact ha)
  have hback : ∀ j r, SlotSome mem s' j r →
      ∃ r0, SlotSome mem s j r0 ∧ r.generation = r0.generation ∧ r.state = r0.state ∧
        r.ends = r0.ends ∧ r.bound = r0.bound ∧ r.reset = r0.reset ∧
        r.reports.pending = r0.reports.pending ∧ rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ da, TcpLayerTopInv.TimersPast da r0 → r.state ≠ .Closed →
          (r.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val → TcpLayerTopInv.TimersPast da r) := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row, hslot, hgen, hstate, hends, hbound, hreset, hpend, hpendR, hdef, hdtw⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      exact ⟨r, ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ h _ _ _ => h⟩
  have hfwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ r, SlotSome mem s' j r ∧ slotRecordId j r = slotRecordId j r0 ∧ r.state = r0.state ∧
        r.reset = r0.reset ∧ r.reports.pending = r0.reports.pending ∧
        rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ inc, inc ∈ cs (slotRecordId j r0) →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r inc) := by
    intro j r0 hs0
    by_cases hji : j = at_
    · subst hji
      obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      obtain ⟨_, _, _, hread0⟩ := hslot
      rw [hread0] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row', ⟨cnt, hup.count.trans hcnt, hlt, hup.at_row⟩,
        by simp [slotRecordId, hgen], hstate, hreset, hpend, hpendR, hdef, hrmi⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      exact ⟨r0, ⟨cnt, hup.count.trans hcnt, hlt, (hup.other j hji).trans hread⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ hm => hm⟩
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l := by
    refine hci.frame [.rows, .cookieSentAt] ?_ ?_
    · clock_same
      case key => exact hup.key_eq
      case cookies => exact hup.cookies
      case cookieAckMtu => exact hup.cookie_ack_mtu
      case deviceMtu => exact hup.device_mtu
      case clock => exact hup.clock
      case clockLe => rw [hup.clock]
      case owed => exact hup.owed
      case owedLen => exact hup.owed_len
      case owedStart => exact hup.owed_start
      case turn => exact hup.turn
      case count => exact hup.count
      case deferredMask => exact hup.deferred_mask
      case deferredAt => exact hup.deferred_at
    · clock_rest
      case row_now_le => exact fun j r hs => (hall j r hs).row_now_le
      case row_ecn_hold_clock => exact fun j r hs => (hall j r hs).row_ecn_hold_clock
      case row_fresh_isn => exact fun j r hs => (hall j r hs).row_fresh_isn
  have hQ' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, h1, h2, h3, h4, h5⟩ := hq.owed_match
        refine ⟨ost, host, by rw [hup.owed_len]; exact h1,
          fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact h2 k hk,
          h3, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hs0, hidr, hrs, hm⟩ := h4 nm entry hmem
          obtain ⟨r, hs, hid', _, hreset', _⟩ := hfwd j r0 hs0
          exact ⟨j, r, ends, sq, tos, hop, tp, tv, te, hs, by rw [hid']; exact hidr,
            by rw [hreset']; exact hrs, hm⟩
        · intro j r ends sq tos hop tp tv te hs hrs
          obtain ⟨r0, hs0, hgen', _, _, _, hreset', _⟩ := hback j r hs
          rw [hreset'] at hrs
          have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
          rw [hid']
          exact h5 j r0 ends sq tos hop tp tv te hs0 hrs
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        obtain ⟨r0, hs0, _, hst', _, _, _, _, _, hdef', _⟩ := hback j r hs
        rw [hup.deferred_mask]
        exact hq.deferred_rows_sync ⟨j, r0, hs0, by rw [← hst']; exact hst,
          by rw [← hdef']; exact hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, hgen', hst', _, _, _, _, _, hdef', _⟩ := hback j r hs
        have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
        rw [hup.deferred_at, hid']
        exact hq.deferred_row_logged j r0 hs0 (by rw [← hst']; exact hst)
          (by rw [← hdef']; exact hbit)
      deferred_timers := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, -, hst', _, _, _, _, _, hdef', hdtw'⟩ := hback j r hs
        rw [hup.deferred_at]
        exact hdtw' _ (hq.deferred_timers j r0 hs0 (by rw [← hst']; exact hst)
          (by rw [← hdef']; exact hbit)) hst hbit
          (hq.put_off_le hci hs0 (by rw [← hst']; exact hst) (by rw [← hdef']; exact hbit))
      deferred_owed_imp := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.owed_len]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hup.deferred_mask]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at]; exact hq.deferred_at_far hm
      reports_owed_sound := fun h0 j r hs => (hall j r hs).reports_owed_sound h0
      advice_owed_sound := fun h0 j r hs => (hall j r hs).advice_owed_sound h0
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hp2, hp3⟩ := hq.pending_reports_match
        refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rp => ?_⟩
        · obtain ⟨r0, hs0, _, _, _, _, _, hp', hpr', _⟩ := hback j r hs
          rw [hp', hpr']; exact hp2 j r0 hs0
        · rw [hp3 nm rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            obtain ⟨r, hs, hid', _, _, _, hpr', _⟩ := hfwd j r0 hs0
            exact ⟨j, r, hs, by rw [hid']; exact hidr, by rw [hpr']; exact hr⟩
          · rintro ⟨j, r, hs, hidr, hr⟩
            obtain ⟨r0, hs0, hgen', _, _, _, _, _, hpr', _⟩ := hback j r hs
            have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
            exact ⟨j, r0, hs0, by rw [← hid']; exact hidr, by rw [← hpr']; exact hr⟩ }
  have activeBack : ∀ j r inc, ActiveRowInc deviceMtu mem laws s' cs l j r inc →
      ∃ old, ActiveRowInc deviceMtu mem laws s cs l j old inc ∧
        slotRecordId j r = slotRecordId j old ∧ r.reopen = old.reopen := by
    rintro j r inc ⟨hs, active⟩
    by_cases selected : j = at_
    · subst j
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread
      obtain rfl := Option.some.inj (ok_inj hread)
      have oldInv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue
        hRows hnb hdue hslot
      exact ⟨row, ⟨hslot, TcpLayerTopTimersTickNow.activeAt_back oldInv hstate hgen active⟩,
        by simp [slotRecordId, hgen], hreopen⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j selected] at hread
      exact ⟨r, ⟨⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩, active⟩, rfl, rfl⟩
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs l :=
    (hRows.keep_same_history (gen := hup.generation)
    { count_ok := by rw [hup.count]; exact hRows.count_ok
      rows := fun j r hs => (hall j r hs).toRowClauses
      reopen_no_syn_data := hRows.reopen_no_syn_data
      listen_start_clean := hRows.listen_start_clean
      all_syns_ws := hRows.all_syns_ws
      slot_wf := fun j r hs => (hall j r hs).slot_wf
      closed_inc_ended := fun nm hnm inc hinc hno => by
        apply hRows.closed_inc_ended nm hnm inc hinc
        rintro ⟨j, r0, hs0, hst0, hidr, hm⟩
        obtain ⟨r, hs, hid', hst', _, _, _, _, hrm⟩ := hfwd j r0 hs0
        subst hidr
        exact hno ⟨j, r, hs, by rw [hst']; exact hst0, hid', hrm inc hinc hm⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, _, hst1, he1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, _⟩ := hback j r2 hs2
        rw [he1, he2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hf1)
          (by rw [← hst2]; exact hf2)
      reopen_saved_sync := fun j r inc ha => (hall j r ha.1).reopen_saved_sync inc ha.2 } activeBack)
  have hnb' : NotBeforeInv deviceMtu mem laws s' cs l :=
    { rto_floor := fun j r inc ha => (hall j r ha.1).rto_floor inc ha.2
      persist_floor := fun j r inc ha => (hall j r ha.1).persist_floor inc ha.2
      persist_at_una := fun j r inc ha => (hall j r ha.1).persist_at_una inc ha.2
      time_wait_exact := fun j r inc ha => (hall j r ha.1).time_wait_exact inc ha.2
      time_wait_only := fun j r hs => (hall j r hs).time_wait_only
      user_timeout_valid := fun j r hs => (hall j r hs).user_timeout_valid
      idle_positive_and_eligible := fun j r hs => (hall j r hs).idle_positive_and_eligible
      idle_deadlines_exact := fun j r hs => (hall j r hs).idle_deadlines_exact
      rtt_min_floor := fun j r hs => (hall j r hs).rtt_min_floor
      timers_wake_eq := fun j r hs => (hall j r hs).timers_wake_eq }
  have hdue' : DueInv deviceMtu mem laws s' cs l :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha =>
        (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      unacked_retransmit_armed := fun j r inc ha => (hall j r ha.1).unacked_retransmit_armed inc ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      text_kept := fun j r inc ha => (hall j r ha.1).text_kept inc ha.2
      resend_kept := fun j r inc ha => (hall j r ha.1).resend_kept inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha =>
        (hall j r ha.1).pending_report_pullable inc ha.2 }
  exact ⟨⟨hRel.kept, hClk', hQ', ⟨cs, hR, hRows', hnb', hdue'⟩, hRel.only_logged,
    hRel.opened⟩, hRows', hnb', hdue'⟩

theorem seat_unsent_synSent_on_base
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
    {net : fictionet_proto_tcp.segment.Network} {ce : Bool} {nativeClock : U64}
    (baseRel : TcpTopRel mem laws config key cookieKey deviceMtu base l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu base cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws base cs l)
    (due : DueInv deviceMtu mem laws base cs l)
    (slot : SlotSome mem base at_ row)
    (state : row.state = .SynSent)
    (maxIss : row.send.max = row.send.iss)
    (quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (hRed : row.isn = .Due → row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : row.isn = .Due → ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      lastReductionOffset inc.agreed (entries inc.log) = none)
    (clockAt : nativeClock.val ≤ base.clock.val) :
    ∃ baseSeated rowSeat,
      SeatedUnsentBase mem laws config key cookieKey deviceMtu base baseSeated cs l h at_ row rowSeat
        decoded sg bytes net ce nativeClock := by
  let stepped : conn.Conn Bf Rn := { row with now := nativeClock }
  have hwakeFalse : seq.reached stepped.incarnation.timers.wake nativeClock = ok false :=
    reached_false quietAtClock
  have hng : ¬ (nativeClock > nativeClock) := fun hlt => Nat.lt_irrefl _ hlt
  have hnowStep : stepped.now = nativeClock := rfl
  have hrow1Step : { stepped with now := nativeClock } = stepped := rfl
  cases hisn : row.incarnation.isn with
  | Seated =>
    have harrEq : ∀ (offer : Bool), arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped base.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce offer nativeClock =
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift := by
      intro offer
      have hunsent : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst stepped = ok false := by
        rw [TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec _ _ _ _ stepped state]
        simp [stepped, hisn]
      have hstInc : stepped.incarnation.state = .SynSent := state
      simp only [TcpEffect.arrive_row_with_eq]
      rw [hnowStep]
      simp only [hng, ↓reduceIte, bind_ok]
      rw [hwakeFalse, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hrow1Step]
      rw [hstInc]
      dsimp only
      rw [hunsent, bind_ok]
      simp only [TcpLayerHas.has_eq, bind_ok, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    exact ⟨base, row, {
      rel := baseRel, rows := rows, notBefore := notBefore, due := due, slot := slot,
      clock_eq := rfl, owed_eq := rfl, owed_start_eq := rfl, owed_len_eq := rfl, key_eq := rfl,
      turn_eq := rfl, reports_owed_eq := rfl, advice_owed_eq := rfl,
      deferred_mask_eq := rfl, deferred_at_eq := rfl, count_eq := rfl, other_eq := fun _ _ => rfl,
      state_eq := state, max_iss := maxIss,
      now_eq := rfl, gen_eq := rfl, ends_eq := rfl, timers_eq := rfl, recv_eq := rfl,
      recv_cold_eq := rfl, agreed_eq := rfl, ecn_eq := rfl, retrans_eq := rfl, opened_eq := rfl,
      settings_eq := rfl, tos_eq := rfl, hop_eq := rfl, reports_eq := rfl,
      ts_bytes_eq := rfl, ts_bytes_at_eq := rfl, path_mss_eq := rfl, active_ts_offer_eq := rfl,
      rxRcvNxt_eq := rfl, rxRcvWnd_eq := rfl, rxRcvNxt_clk_eq := rfl, rxRcvWnd_clk_eq := rfl,
      send_mss_eq := fun _ _ hv => hv, arrive_row_eq := harrEq,
      records := fun _ old => old, isn_seated := hisn, fresh_iss := fun _ prior => prior hisn }⟩
  | Due =>
    obtain ⟨iss1, start, row2, hSeatRun, hStartEq, hStartLo, hStartHi, _, _, hRow2Eq⟩ :=
      TcpLayerTopTimersEmitRow.seat_syn_iss_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        stepped base.key nativeClock
    let rowSeat : conn.Conn Bf Rn :=
      { row with
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.isn_chosen_at := nativeClock,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold }
    have hRow2AsSeat : row2 = { rowSeat with now := nativeClock } := by
      rw [hRow2Eq]
    have freshIss : row.reopen.from_tw = false →
        TcpLayerTopTimersEmitRow.FreshIssSelected base.key rowSeat ∧
          rowSeat.incarnation.isn_chosen_at.val ≤ nativeClock.val := by
      intro fresh
      obtain ⟨selected, chosenAt⟩ := TcpLayerTopTimersEmitRow.freshIssSelected_of_seat
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (row := stepped) fresh hSeatRun
      rw [hRow2AsSeat] at selected chosenAt
      exact ⟨selected.frame rfl rfl rfl,
        Nat.le_of_eq (congrArg UScalar.val chosenAt)⟩
    have ⟨cnt, hcnt, hlt, hread⟩ := slot
    obtain ⟨_, back, erow, emut⟩ := laws.rows.1 base.rows at_
    rw [hread] at erow
    obtain rfl := ok_inj erow
    obtain ⟨ecount, eread⟩ := laws.rows.2.1 base.rows at_ row back emut rowSeat
    let baseSeated : Tcp M Bf Rn Rw Ow := { base with rows := back (some rowSeat) }
    have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem base baseSeated at_ rowSeat :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
        key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
        count := ecount,
        other := fun j hj => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some rowSeat)) j = _
          rw [eread, ite_eq_right hj]
        at_row := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some rowSeat)) at_ = _
          rw [eread, ite_eq_left rfl] }
    have four : HasFourTuple row.state := by rw [state]; trivial
    have hUnaIss : row.send.una = row.send.iss :=
      (rows.syn_una_iss_sync at_ row slot four).1 (Or.inl state)
    have hFinUnsent : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
      obtain ⟨inc0, hlast0, hm0, _⟩ := ((rows.slot_wf at_ row slot).connected four).matched
      obtain ⟨_, _, _, trace0⟩ :=
        (reads.1 _ hm0.in_names).2.2.2.2.2.2.2.2 inc0 (List.mem_of_getLast? hlast0)
      exact TcpLayerTopRowsInvPlusPrepare.fin_unsent_of_seat hm0 (Or.inl state) maxIss
        trace0.events_ok
    have hUrg : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val :=
      send_buf_len_le_u64_sub_limit (rows.slot_wf at_ row slot).send_ring
    have hRedVal : row.ecn.reduced_until.val < seq.CYCLE.val := hRed hisn
    obtain ⟨relS, rowsS, nbS, dueS⟩ :=
      rel_invs_of_slot_update_in_cs baseRel reads rows notBefore due slot hup rfl rfl
        rfl rfl rfl rfl rfl rfl rfl (by simp [rowPendingReports, rowSeat]) rfl
        (fun inc hmem matched => by
          obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
          exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss matched trace.1
            trace.events_ok (Or.inl state) hUnaIss maxIss hStartLo hStartHi
            (Nat.le_refl _) hRedVal
            (hNoRed hisn inc (TcpLayerTopTimersOfferRow.last_of_matched reads matched hmem)) hUrg
            (fun hs => absurd (state.symm.trans hs) (fun h => conn.State.noConfusion h)) rfl)
        (fun inv => slotInv_seat_syn_iss_unsent_synSent (row := row) (seated := rowSeat)
          reads inv state maxIss hStartLo hStartHi hisn
          (by
            have hi : iss1.val < 4294967296 := by have := iss1.hBounds; simpa using this
            have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
            omega)
          hRedVal (hNoRed hisn) rfl
          (fun fresh => by
            obtain ⟨selected, before⟩ := freshIss fresh
            rw [baseRel.clock_inv.key_eq] at selected
            exact ⟨selected, Nat.le_trans before clockAt⟩))
    have slotS : SlotSome mem baseSeated at_ rowSeat :=
      ⟨cnt, ecount.trans hcnt, hlt, hup.at_row⟩
    have records : (row.isn = .Due → row.retrans.first_handoff = .None) →
        RecordsInv deviceMtu laws base cs → RecordsInv deviceMtu laws baseSeated cs := fun noHandoff old =>
      TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate old hup slot (fun _ _ => rfl)
        (fun last => by
          rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (at_ := at_) (row := row)
            (row' := rowSeat) rfl]
          exact last.of_kept (fun _ lastInc hr0 =>
            TcpLayerTopRowsInvPlusPrepare.seat_syn_iss_rowRecords (eff := row.now) (start := start)
              hr0 (Or.inl state) maxIss hUnaIss (noHandoff hisn) hisn (Nat.le_refl _) rfl hFinUnsent
              (TcpLayerTopRowsInvPlusPrepare.earliestOutstanding_none_of_unsent
                (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rows slot four
                  lastInc).2.2.2 four maxIss))
            (retry := fun retry fourSeat inc0 lastInc0 =>
              have before := ((rows.slot_wf at_ row slot).flight.beforeSyn maxIss)
              (retry fourSeat inc0 lastInc0).seat rfl before.1 before.2 rfl
                (fun at_ sent => hFinUnsent at_ sent)))
    have scEq : rowSeat.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        rowSeat.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
        rowSeat.send_cold.path_mss = row.send_cold.path_mss ∧
        rowSeat.send_cold.active_ts_offer = row.send_cold.active_ts_offer := by
      dsimp only [rowSeat, conn.Conn.send_cold]
      cases row.incarnation.send_cold.urgent_active <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have smssEq : ∀ b v,
        arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss b = ok v →
        arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst rowSeat decoded.options.mss b = ok v := by
      intro b v hv
      obtain ⟨vS, hvS⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        rowSeat decoded.options.mss b
      have valR := TcpLayerTier1.send_mss_for_val _ _ _ _ row decoded.options.mss b v hv
      have valS := TcpLayerTier1.send_mss_for_val _ _ _ _ rowSeat decoded.options.mss b vS hvS
      have offerEq : TcpLayerUser.connSynTimestampOffer rowSeat =
          TcpLayerUser.connSynTimestampOffer row := by
        unfold TcpLayerUser.connSynTimestampOffer
        have hactEq : rowSeat.incarnation.send_cold.active_ts_offer =
            row.incarnation.send_cold.active_ts_offer := scEq.2.2.2
        rw [hactEq]
      have eqVal : vS = v := UScalar.eq_of_val_eq (by
        rw [valS, valR]
        have hpEq : rowSeat.incarnation.send_cold.path_mss =
            row.incarnation.send_cold.path_mss := scEq.2.2.1
        rw [hpEq, offerEq])
      rwa [eqVal] at hvS
    have harrEq : ∀ (offer : Bool), arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped base.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce offer nativeClock =
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock }
        decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift := by
      intro offer
      have hunsent : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst stepped = ok true := by
        rw [TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec _ _ _ _ stepped state]
        have hm : stepped.send.max = stepped.send.iss := maxIss
        simp [stepped, hisn, hm]
      have hstInc : stepped.incarnation.state = .SynSent := state
      simp only [TcpEffect.arrive_row_with_eq]
      rw [hnowStep]
      simp only [hng, ↓reduceIte, bind_ok]
      rw [hwakeFalse, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hrow1Step]
      rw [hstInc]
      dsimp only
      rw [hunsent, bind_ok]
      simp only [TcpLayerHas.has_eq, bind_ok, noAck, noRst, synSet]
      rw [ite_eq_left (by decide), hSeatRun, bind_ok, hRow2AsSeat]
    exact ⟨baseSeated, rowSeat, {
      rel := relS, rows := rowsS, notBefore := nbS, due := dueS, slot := slotS,
      clock_eq := rfl, owed_eq := rfl, owed_start_eq := rfl, owed_len_eq := rfl, key_eq := rfl,
      turn_eq := rfl, reports_owed_eq := rfl, advice_owed_eq := rfl,
      deferred_mask_eq := rfl, deferred_at_eq := rfl, count_eq := ecount, other_eq := hup.other,
      state_eq := state, max_iss := rfl,
      now_eq := rfl, gen_eq := rfl, ends_eq := rfl, timers_eq := rfl, recv_eq := rfl,
      recv_cold_eq := rfl, agreed_eq := rfl, ecn_eq := rfl, retrans_eq := rfl, opened_eq := rfl,
      settings_eq := rfl, tos_eq := rfl, hop_eq := rfl, reports_eq := rfl,
      ts_bytes_eq := scEq.1, ts_bytes_at_eq := scEq.2.1,
      path_mss_eq := scEq.2.2.1, active_ts_offer_eq := scEq.2.2.2,
      rxRcvNxt_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvNxt, rowSeat, state],
      rxRcvWnd_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvWnd, rowSeat, state],
      rxRcvNxt_clk_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvNxt, rowSeat, state],
      rxRcvWnd_clk_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvWnd, rowSeat, state],
      send_mss_eq := smssEq, arrive_row_eq := harrEq,
      records := records, isn_seated := rfl, fresh_iss := fun fresh _ => freshIss fresh }⟩

end TcpLayerTopHandshakeSynSentPlusJoin
