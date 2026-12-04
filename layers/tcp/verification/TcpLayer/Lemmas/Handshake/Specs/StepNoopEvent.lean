import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-- Step `Kept`, `TcpTopRel`, `At`, and `OnTime` across any single event `ev`
timed at `r.clock l now` that leaves `toHostLog`, `owedState`, and `pendingReports`
unchanged. The appended ICMP demultiplexing condition is explicit,
while advancing `s.clock` to `eff` (`eff.val = max s.clock.val (callTime now)`). -/
theorem step_noop_event_with {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (ev : CallsEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (htime : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hthl : toHostLog [ev] = [])
    (howed : ∀ st, HostCalls.owedStep st ev = some st)
    (hrep : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (l ++ [ev]))
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key { s with clock := eff } cs (l ++ [ev]) ∧
    NotBeforeInv mem laws { s with clock := eff } cs (l ++ [ev]) ∧
    DueInv mem laws { s with clock := eff } cs (l ++ [ev]) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have htohl_eq : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append, hthl, List.append_nil]
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState
    rw [owedFrom_append]
    cases hoq : owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp [owedFrom, howed st]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases hpr : pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp [pendingReportsFrom, hrep prs]
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing htime ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := by
    have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
      intro a b
      induction a with
      | nil => simp [Rfc.latest]
      | cons x rest ih =>
        simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
    rw [hlat_app]
    have hsing : r.latest [ev] = t := by
      have ht_ev : r.time ev = some t := htime
      simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
    rw [hsing, Nat.max_eq_right ht_ge]
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l)
    exact Nat.max_comm _ _
  have hrec_back : r.Recoverable (l ++ [ev]) (r.latest (l ++ [ev])) → r.Recoverable l (r.latest l) := by
    rintro ⟨tail, hown, hfrom, ⟨cs_t, hreads_t, hack_t, hfin_t⟩, hf2, hf3, hf4⟩
    have hth_eq : toHostLog ((l ++ [ev]) ++ tail) = toHostLog (l ++ tail) := by
      rw [toHostLog_append, htohl_eq, toHostLog_append]
    have hdef_back : ∀ nm rx, AckDeferredBelow ((l ++ [ev]) ++ tail) nm rx → AckDeferredBelow (l ++ tail) nm rx := by
      rintro nm rx ⟨td, hmem, h1, h2⟩
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hl | heq) | ht
      · exact ⟨td, List.mem_append_left _ hl, h1, h2⟩
      · exact absurd heq.symm (hne_def td nm)
      · exact ⟨td, List.mem_append_right _ ht, h1, h2⟩
    refine ⟨tail, hown, fun e he ta hta => Nat.le_trans (by rw [hlat_eq]; exact ht_ge) (hfrom e he ta hta),
      ⟨cs_t, by rwa [← hth_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro nm hnm c hc i j rx hij hi hna hj
      rcases hack_t nm (by rwa [hth_eq]) c hc i j rx hij hi hna hj with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hdef_back nm rx h2)
    · intro nm hnm
      refine incLive_mono (fun c hc => ?_) _ (hfin_t nm (by rwa [hth_eq]))
      obtain ⟨net, hnet, het, hack, how, hpa, hfa, htw, hnp, hcl, hab, hre, hao⟩ := hc
      refine ⟨net, hnet, het, fun i j rx hij hi hna hj => ?_, how, hpa, fun i rx hi hna => ?_, htw, hnp, hcl, hab, hre, hao⟩
      · rcases hack i j rx hij hi hna hj with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef_back nm rx h2)
      · rcases hfa i rx hi hna with ⟨k, tx, hik, hk, hcond, hacks⟩ | ⟨k, e, hik, hk, hcond, hend⟩
        · exact Or.inl ⟨k, tx, hik, hk, hcond.imp id (hdef_back nm rx), hacks⟩
        · exact Or.inr ⟨k, e, hik, hk, hcond.imp id (hdef_back nm rx), hend⟩
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append] at hf2
      rw [owedFrom_append]
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some, List.singleton_append, owedFrom, howed st] at hf2
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append] at hf3
      rw [pendingReportsFrom_append]
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some, List.singleton_append, pendingReportsFrom, hrep prs] at hf3
        exact hf3
    · obtain ⟨times, unmatched, throttle⟩ := hf4
      refine ⟨?_, (unmatchedIcmpOk_insert_empty_host ev hthl).mp unmatched |>.1, ?_⟩
      · unfold NonDecreasing at times ⊢
        rw [List.pairwise_append] at times
        rw [List.pairwise_append]
        exact ⟨hRel.clock_inv.non_decreasing, times.2.1,
          fun a ha b hb ta tb hta htb => times.2.2 a (List.mem_append_left _ ha) b hb ta tb hta htb⟩
      · simpa only [HostChallengeThrottleOk, hth_eq] using throttle
  have hall' : r.Allowed (l ++ [ev]) := by
    obtain ⟨ha1, ha2, ha3, _, _, throttle⟩ := hRel.kept.allowed
    refine ⟨?_, ?_, ?_, hnd', icmp, ?_⟩
    · rwa [htohl_eq]
    · rwa [howed_eq]
    · rwa [hrep_eq]
    · simpa only [HostChallengeThrottleOk, htohl_eq] using throttle
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hall', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simpa using hbelow
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simpa using hdown)
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hclock' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine hRel.clock_inv.frame [.log, .clock] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => show eff.val < seq.FAR.val; rw [heff]; exact hRel.clock_inv.max_call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => exact hclk_eq
      case host_time_le =>
        exact fun e he ta hta =>
          Nat.le_trans (hRel.clock_inv.host_time_le e (by rwa [htohl_eq] at he) ta hta) hclk_le
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) :=
    { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
      deferred_rows_sync := hRel.host_queue.deferred_rows_sync
      deferred_row_logged := fun i row hslot hne hcm =>
        List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot hne hcm)
      deferred_tw_live := fun i row hslot hne hcm =>
        (hRel.host_queue.deferred_tw_live i row hslot hne hcm)
      deferred_owed_imp := hRel.host_queue.deferred_owed_imp
      deferred_mask_bits := hRel.host_queue.deferred_mask_bits
      deferred_at_far := hRel.host_queue.deferred_at_far
      reports_owed_sound := hRel.host_queue.reports_owed_sound
      advice_owed_sound := hRel.host_queue.advice_owed_sound
      pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
  have hwit' :
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs ∧
      RowsInv mem laws config key s' cs (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs (l ++ [ev]) ∧
      DueInv mem laws s' cs (l ++ [ev]) := by
    have hact_mp : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row inc →
        ActiveRowInc mem laws s cs l i row inc := by
      rintro i row inc ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, rowMatchesInc_of_toHostLog_eq htohl_eq.symm h4⟩
    have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
        ActiveRowOwns mem laws s' (l ++ [ev]) nm inc := by
      rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
      exact ⟨i, row, h1, h2, h3, rowMatchesInc_of_toHostLog_eq htohl_eq h4⟩
    refine ⟨by rwa [htohl_eq], ?_, ?_, ?_⟩
    · exact
        { count_ok := hrows.count_ok
          gen_mono := fun i row g hslot hmem => hrows.gen_mono i row g hslot (by rwa [htohl_eq] at hmem)
          cold_mask_sound := hrows.cold_mask_sound
          live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report
          est_fin_none := hrows.est_fin_none
          est_recv_fin := hrows.est_recv_fin
          rx_shift_eq := hrows.rx_shift_eq
          retrans_limits_wf := hrows.retrans_limits_wf
          syn_una_iss_sync := hrows.syn_una_iss_sync
          ts_offset_sync := hrows.ts_offset_sync
          receive_shift_sync := hrows.receive_shift_sync
          pre_sync_clean := hrows.pre_sync_clean
          send_max_le_buf := hrows.send_max_le_buf
          reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [htohl_eq] at hnm)
          listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [htohl_eq] at hnm)
          all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [htohl_eq] at hnm)
          slot_wf := fun i row hslot => by
            have hwf := hrows.slot_wf i row hslot
            refine { hwf with
                listener := ?_
                connected := ?_ }
            · intro hlis
              obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
              exact ⟨hwk, inc, hlast, rowMatchesInc_of_toHostLog_eq htohl_eq hrm, hpos⟩
            · intro hft
              obtain ⟨inc, hlast, hrm, hpos⟩ := (hwf.connected hft).matched
              exact { (hwf.connected hft) with
                  matched := ⟨inc, hlast, rowMatchesInc_of_toHostLog_eq htohl_eq hrm, hpos⟩ }
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, ⟨net, hnet, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩, hack⟩ :=
              hrows.closed_inc_ended nm (by rwa [htohl_eq] at hnm) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, ⟨net, hnet, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩,
              fun hrec =>
                let ⟨h1, h2⟩ := hack (hrec_back hrec)
                ⟨ackDeadlinesOkCalls_mono (fun e he => List.mem_append_left _ he) h1,
                 finishedAckOkCalls_mono (fun e he => List.mem_append_left _ he) h2⟩⟩
          unique_tcb := hrows.unique_tcb
          unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
          active_open_syn_due := fun i row inc ha hss hnx =>
            (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; omega)⟩)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b, hdef.elim
                (fun d => Or.inl (ackDeferredBelow_mono (fun e he => List.mem_append_left _ he) d))
                (fun hle => Or.inr (Nat.le_trans hle hclk_le))⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (h3.of_frame (le_refl _) id hclk_le))
          unacked_retransmit_armed := fun i row inc ha hlt => by
            rcases hdue.unacked_retransmit_armed i row inc (hact_mp i row inc ha) hlt with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (h2.of_frame (le_refl _) id hclk_le))
            · exact Or.inr (Or.inr h3)
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | hrt_zwp | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (a3.of_frame (le_refl _) id hclk_le)))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (a3.of_frame (le_refl _) id hclk_le))
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hfq =>
            (hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hfq).imp id
              (fun h1 => h1.imp id (fun h2 => h2.imp id (fun hle => by dsimp only [s']; omega)))
          unsent_progress := fun i row inc ha hft hns hlen heq =>
            (hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen heq).imp id
              (fun h1 => h1.imp id (fun hle => by dsimp only [s']; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i row inc ha => hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  refine ⟨⟨hkept', hclock', hqueue', ⟨cs, hwit'⟩, htohl_eq.symm ▸ hRel.no_wire_close, htohl_eq.symm ▸ hRel.no_rtt_cleared,
    htohl_eq.symm ▸ hRel.open_first⟩, ?_, ?_, hwit'⟩
  · intro e he t' ht'
    rw [List.mem_singleton] at he; subst he
    change e.time = some t' at ht'
    rw [htime] at ht'; exact (Option.some.inj ht').symm
  · intro ⟨tail, hown, hfrom, hfin⟩
    refine ⟨tail, hown, hfrom, ?_⟩
    obtain ⟨⟨cs_t, hreads_t, hack_t, hfin_t⟩, hf2, hf3, hf4⟩ := hfin
    have hsub : ∀ e, e ∈ l ++ tail → e ∈ (l ++ [ev]) ++ tail := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    have hth_eq : toHostLog ((l ++ [ev]) ++ tail) = toHostLog (l ++ tail) := by
      rw [toHostLog_append, htohl_eq, toHostLog_append]
    refine ⟨⟨cs_t, by rwa [hth_eq], fun nm hnm c hc =>
        ackDeadlinesOkCalls_mono hsub (hack_t nm (by rwa [hth_eq] at hnm) c hc),
      fun nm hnm => incLive_mono (fun c => incFinishedCalls_mono hsub) _
        (hfin_t nm (by rwa [hth_eq] at hnm))⟩, ?_, ?_, ?_⟩
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append]
      rw [owedFrom_append] at hf2
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some] at hf2 ⊢
        rw [List.singleton_append, owedFrom, howed st]
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append]
      rw [pendingReportsFrom_append] at hf3
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some] at hf3 ⊢
        rw [List.singleton_append, pendingReportsFrom, hrep prs]
        exact hf3
    · obtain ⟨times, unmatched, throttle⟩ := hf4
      refine ⟨?_, (unmatchedIcmpOk_insert_empty_host ev hthl).mpr ⟨unmatched, icmp⟩, ?_⟩
      · unfold NonDecreasing at times ⊢
        rw [List.pairwise_append] at times
        rw [List.pairwise_append]
        refine ⟨hnd', times.2.1, fun a ha b hb ta tb hta htb => ?_⟩
        rcases List.mem_append.mp ha with ha' | ha'
        · exact times.2.2 a ha' b hb ta tb hta htb
        · rw [List.mem_singleton] at ha'; subst ha'
          rw [htime] at hta; cases hta
          exact hfrom b hb tb htb
      · simpa only [HostChallengeThrottleOk, hth_eq] using throttle

/-- `step_noop_event_with` at the relation's own witness. -/
theorem step_noop_event {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (ev : CallsEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (htime : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hthl : toHostLog [ev] = [])
    (howed : ∀ st, HostCalls.owedStep st ev = some st)
    (hrep : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (l ++ [ev]))
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  obtain ⟨rel, at_, on, -⟩ := step_noop_event_with now eff ev hRel heff htime hthl howed hrep
    hne_def icmp hbelow habove hup hdown hreads hrows hnb hdue
  exact ⟨rel, at_, on⟩

end TcpLayerTopHandshakeSpecs
