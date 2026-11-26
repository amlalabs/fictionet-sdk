import TcpLayerTopTimersTickReturnTwLog
import TcpLayerTopTimersTickReturnRows
import TcpLayerTopTimersTickSlot

/-! # Phase 4 (`TcpLayerTopTimersTickReturnTwSlot`): the slot facts of the restored TIME-WAIT row

An R2 return of a SYN-RECEIVED row reopened from TIME-WAIT leaves in the slot
`restoredRow X tws mask w` (`TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow`): the row
`restore_time_wait` makes from the row `X` with the R1 marks, `X` being the row `idle_due`
kept (`rI`) with R1 advised, negative advice owed and the R1 reports (`twOf`).

* `restored_match`: the restored row matches the resumed TIME-WAIT log (`RowMatchesInc`),
  from `rI`'s match (`restoredRow_match`, then `rmi_r1` for the R1 marks).
* `slotInv_restored`: its slot facts (`SlotInv`), from `rI`'s and the saved TIME-WAIT state
  (`SavedTw`), through `TcpLayerTopHandshakeSynRecvEndNextRestoreSlot`'s per-field lemmas.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickReturnRows (r1Reports)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw restoredRow restoredRow_match)
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot (restoredRow_slotWf restoredRow_timers
  restoredRow_due restoredRow_rows restoredRow_receive_shift)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwSlot

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The row an R2 return leaves in TIME-WAIT: `restore_time_wait` of `rI` with the R1 marks. -/
abbrev twOf (rI : conn.Conn Bf Rn) (cm : U8) (tws : conn.TimeWaitSaved) (mask : U8) (w : U64) :
    conn.Conn Bf Rn :=
  restoredRow { rI with
    retrans := { rI.retrans with r1_advised := true, negative_advice_owed := true },
    reports := r1Reports rI, cold_mask := cm } tws mask w

/-- The restored row matches the resumed TIME-WAIT log. -/
theorem restored_match {l l' : List (CallsEv Msg)} {nm : Nat} {rI : conn.Conn Bf Rn}
    {inc prev : Inc Msg} (cm : U8) (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hsv : SavedTw laws config key rI inc prev)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm rI inc)
    (hst : rI.state = .SynReceived)
    (hr1 : rI.retrans.r1_ms.val = 3000)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hnames : nm ∈ names (toHostLog l'))
    (hpath : ∀ e ∈ prev.proto.dropLast, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → TcpProtoSpec.fixedHeaderLen + 12 ≤ n)
    (hrx_t : ∀ r ∈ rxs prev.proto.dropLast, r.t ≤ rI.now.val)
    (hka_t : ∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 → t0 ≤ rI.now.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (twOf rI cm tws mask w)
      (resumedNext prev inc) := by
  have h0 := restoredRow_match (l' := l') tws mask w hsv hm hst hr1 y my hlast hnames hpath hrx_t
    hka_t
  exact TcpLayerTopTimersTickReturnRows.rmi_r1 h0 (fun _ h => Nat.lt_irrefl _ h) true true
    { r1Reports rI with enabled := rI.reopen.saved.reports_enabled }
    rfl mask

/-- **The slot facts of the restored TIME-WAIT row.** -/
theorem slotInv_restored {s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {clk : U64} {ro ao ro' ao' : Bool} {i : Usize}
    {rI : conn.Conn Bf Rn} {inc prev : Inc Msg} {cm : U8} {tws : conn.TimeWaitSaved} {mask : U8}
    {w : U64}
    (hI : SlotInv laws config key cs l clk ro ao i rI)
    (hst : rI.state = .SynReceived)
    (pending : rI.reopen.from_tw = true)
    (hsv : SavedTw laws config key rI inc prev)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hw : w.val = rI.reopen.saved.time_wait_at.val)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) = (rI.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold : ColdMaskSound (twOf rI cm tws mask w))
    (hnow : rI.now.val ≤ s'.clock.val)
    (hro : ro' = false → (twOf rI cm tws mask w).reports.pending = false)
    (hao : ao' = false → (twOf rI cm tws mask w).retrans.negative_advice_owed = false)
    (hlastN : (cs' (slotRecordId i rI)).getLast? = some (resumedNext prev inc))
    (hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i rI)
      (twOf rI cm tws mask w) (resumedNext prev inc)) :
    SlotInv laws config key cs' l' s'.clock ro' ao' i (twOf rI cm tws mask w) := by
  set X := twOf rI cm tws mask w with hX_def
  have hid : slotRecordId i X = slotRecordId i rI := rfl
  have hft : HasFourTuple rI.state := by rw [hst]; trivial
  have hsv' := hsv
  unfold SavedTw at hsv'
  dsimp only at hsv'
  obtain ⟨_, _, _, _, _, _, howedR, _, _, _, _, _, _, _, s15, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s77, _, _, _, _, _, _, _, s85, s86, _, _,
    hnoack, _, _, hsh1, hsh2, hka, hut, _⟩ := hsv'
  obtain ⟨at', hfin, _, _⟩ := s15
  obtain ⟨hrt, hpe, hid0, hutR, htwe, hidle, hwake⟩ := restoredRow_timers tws mask w hsv y my hlast hw
  obtain ⟨dOwed, dAck, dRto, dFin⟩ := restoredRow_due (s' := s') (l := l') (nm := slotRecordId i rI)
    tws mask w hsv y my hlast howedR hnoack
  obtain ⟨rNC, rNS, rNL, rTW, rDef, rSyn, rPre, rSmb, rLen⟩ := restoredRow_rows tws mask w hsv hmask
  have hwf := restoredRow_slotWf (last := (cs (slotRecordId i rI)).getLast?) (l := l) (l' := l')
    (nm := slotRecordId i rI) tws mask w hsv hst hI.slot_wf
    (TcpLayerTopTimersTickReturnRows.rmi_r1 (r := X) hm' (fun _ h => Nat.lt_irrefl _ h)
      rI.retrans.r1_advised rI.retrans.negative_advice_owed
      { rI.reports with enabled := rI.reopen.saved.reports_enabled } rfl mask)
    ⟨hsh1, hsh2⟩ hka hut (TcpLayerTopHandshakeSynRecvEndNextListenSlot.runsInv_empty _ _ _ _)
  have hact : ∀ inc', ActiveAt laws cs' l' i X inc' → inc' = resumedNext prev inc := by
    intro inc' ha
    have h2 := ha.2.1
    rw [hid, hlastN] at h2
    exact (Option.some.inj h2).symm
  have hreset : X.reset = conn.Reset.None :=
    hI.live_no_reset (by rw [hst]; exact fun h0 => by cases h0)
  refine
    { row_now_le := hnow
      reports_owed_sound := hro
      advice_owed_sound := hao
      cold_mask_sound := hcold
      live_no_reset := fun _ => hreset
      live_no_close_report := fun _ => by
        show (r1Reports rI).close = conn.CloseReport.None
        rw [TcpLayerTopTimersTickReturnRows.r1Reports_close]
        exact hI.live_no_close_report (by rw [hst]; exact fun h0 => by cases h0)
      est_fin_none := fun established => by cases established
      echo_negotiated := ⟨hI.echo_negotiated.2 pending, SavedEcho.inactive rfl⟩
      rx_shift_eq := hI.rx_shift_eq
      retrans_limits_wf := ⟨hI.retrans_limits_wf.1, hI.retrans_limits_wf.2.1, s77⟩
      syn_una_iss_sync := fun _ => rSyn
      ts_offset_sync := fun _ => s85
      receive_shift_sync := fun _ => restoredRow_receive_shift tws mask w s86
      pre_sync_clean := rPre
      send_max_le_buf := fun _ => rSmb
      slot_wf := ?_
      reopen_saved_sync := fun _ _ h => by cases h
      rto_floor := fun _ _ h => absurd hrt h
      persist_floor := fun _ _ h => absurd hpe h
      persist_at_una := fun _ _ h => absurd hpe h
      time_wait_exact := fun inc' ha _ => by
        obtain rfl := hact inc' ha
        exact htwe
      time_wait_only := fun h => (rTW h).elim
      user_timeout_valid := fun h => absurd hutR h
      idle_positive_and_eligible := fun h => absurd hid0 h
      idle_deadlines_exact := hidle
      rtt_min_floor := hI.rtt_min_floor
      timers_wake_eq := hwake
      owed_conn_replies := fun inc' ha h => by
        obtain rfl := hact inc' ha
        exact dOwed h
      active_open_syn_due := fun _ _ h => absurd h rNS
      ack_deadline_armed := fun inc' idx rx ha => by
        obtain rfl := hact inc' ha
        exact dAck idx rx
      unacked_rto_armed := fun inc' t0 ha => by
        obtain rfl := hact inc' ha
        exact dRto t0
      zwp_armed := fun _ _ _ _ h => absurd h rLen
      fin_queued_progress := fun inc' ha => by
        obtain rfl := hact inc' ha
        exact dFin
      fin_queued_ready := fun _ _ h => by
        have h' : rI.reopen.saved.send_fin = conn.Fin.Queued := h
        rw [hfin] at h'
        cases h'
      unsent_progress := fun _ _ _ _ h => absurd h rLen
      pending_reset_tracked := fun h => absurd hreset h
      pending_report_pullable := fun inc' ha h => by
        obtain rfl := hact inc' ha
        exact absurd hm'.no_pending_obl h }
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, _, hF⟩ := hwf
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun h => absurd h rNC,
    fun h => absurd h rNL, fun hft' => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, _, _, _, hg⟩ := hF hft'
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, resumedNext prev inc, hlastN, hm', hg⟩

end

end TcpLayerTopTimersTickReturnTwSlot
