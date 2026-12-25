import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickNow`): the row clock moves forward

`tick_row_for_take` and `Conn::tick` first set `row.now := max row.now now`. This file
carries a slot's facts across that step:
* `rmi_last_of_slot`: a live slot matches the last incarnation of its record;
* `activeAt_back`: an updated row that keeps state and generation is active only where
  the old row was;
* `slotInv_now_bump`: `SlotInv` holds for `{ row with now := n' }` when
  `row.now ≤ n' ≤ clk`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickNow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A live slot matches the last incarnation of its record. -/
theorem rmi_last_of_slot {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hne : row.state ≠ .Closed)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc := by
  have hli := h.slot_wf.listener
  have hft := h.slot_wf.connected
  by_cases hl : row.state = .Listen
  · obtain ⟨_, inc0, hlast0, hm, _⟩ := hli hl
    rw [hlast] at hlast0
    obtain rfl := Option.some.inj hlast0
    exact hm
  · have h4 : HasFourTuple row.state := by
      cases hs : row.state <;> simp_all [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc0, hlast0, hm, _⟩ := hft h4
    rw [hlast] at hlast0
    obtain rfl := Option.some.inj hlast0
    exact hm

/-- An updated row that keeps state and generation is active only where the old row
was. -/
theorem activeAt_back {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hst : row'.state = row.state) (hgen : row'.generation = row.generation)
    (ha : ActiveAt deviceMtu laws cs l i row' inc) :
    ActiveAt deviceMtu laws cs l i row inc := by
  have hid : slotRecordId i row' = slotRecordId i row := by unfold slotRecordId; rw [hgen]
  obtain ⟨hne, hlast, _⟩ := ha
  rw [hst] at hne
  rw [hid] at hlast
  exact ⟨hne, hlast, rmi_last_of_slot h hne hlast⟩

/-- The slot facts hold after `row.now := n'` with `row.now ≤ n' ≤ clk`. -/
theorem slotInv_now_bump {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hle : row.now.val ≤ n'.val) (hclk : n'.val ≤ clk.val) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i { row with now := n' } := by
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i { row with now := n' } inc →
      ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    activeAt_back (row' := { row with now := n' }) h rfl rfl ha
  refine
    { row_now_le := hclk
      row_ecn_hold_clock :=
        h.row_ecn_hold_clock.of_frame rfl id rfl (Nat.le_refl _) (now := hle)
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
      slot_wf := ?_
      reopen_saved_sync := fun inc ha htw => h.reopen_saved_sync inc (hback inc ha) htw
      rto_floor := fun inc ha hne => by
        obtain ⟨t, ht, hm⟩ := h.rto_floor inc (hback inc ha) hne
        exact ⟨t, le_trans ht hle, hm⟩
      persist_floor := fun inc ha hne => by
        obtain ⟨t, ht, hm⟩ := h.persist_floor inc (hback inc ha) hne
        exact ⟨t, le_trans ht hle, hm⟩
      persist_at_una := fun inc ha => h.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := fun hne => by
        obtain ⟨he, t, ht, hm⟩ := h.idle_positive_and_eligible hne
        exact ⟨he, t, le_trans ht hle, hm⟩
      idle_deadlines_exact := ⟨h.idle_deadlines_exact.1, h.idle_deadlines_exact.2.1,
        h.idle_deadlines_exact.2.2.1, h.idle_deadlines_exact.2.2.2.1,
        KaOwedDue.frame h.idle_deadlines_exact.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl hle⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun inc ha => h.owed_conn_replies inc (hback inc ha)
      active_open_syn_due := fun inc ha => h.active_open_syn_due inc (hback inc ha)
      ack_deadline_armed := fun inc idx rx ha => h.ack_deadline_armed inc idx rx (hback inc ha)
      unacked_rto_armed := fun inc t0 ha => h.unacked_rto_armed inc t0 (hback inc ha)
      unacked_retransmit_armed := fun inc ha => h.unacked_retransmit_armed inc (hback inc ha)
      zwp_armed := fun inc b ha => h.zwp_armed inc b (hback inc ha)
      window_waits := fun inc ha => (h.window_waits inc (hback inc ha)).of_frame id (now := hle)
      fin_queued_progress := fun inc ha => h.fin_queued_progress inc (hback inc ha)
      fin_queued_ready := fun inc ha => h.fin_queued_ready inc (hback inc ha)
      text_kept := fun inc ha => (h.text_kept inc (hback inc ha)).of_frame id
      resend_kept := fun inc ha => (h.resend_kept inc (hback inc ha)).of_frame id
      unsent_progress := fun inc ha => h.unsent_progress inc (hback inc ha)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have hli := h.slot_wf.listener
  have hft := h.slot_wf.connected
  refine { h.slot_wf with
      listener := fun hl => ?_
      connected := fun hf => ?_ }
  · obtain ⟨a, inc, b, hm, c⟩ := hli hl
    exact ⟨a, inc, b, TcpLayerTopTimersTickRfc.rmi_now_bump hm hle, c⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, le_trans a21 hle, le_trans a22 hle, le_trans a23 hle, le_trans a24 hle, a25,
      a26, a27, a28, a29.imp_right (fun hp => le_trans hp hle), inc, b,
      TcpLayerTopTimersTickRfc.rmi_now_bump hm hle, c⟩

end

end TcpLayerTopTimersTickNow
