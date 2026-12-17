import RfcFormTcpCalls.PathAndReceive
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (deferRow deferred_chosen_reset deferred_chosen_row)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock clockAt clockAt_val)
open TcpLayerTopRecoverable (onTime_of_rel_same_host ackDeferredBelow_append_right)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Helpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem rmi_same_host {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hsame : toHostLog l' = toHostLog l)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    RowMatchesInc deviceMtu lwB lwE l' nm row inc :=
  { hm with
    in_names := by rw [hsame]; exact hm.in_names
    listen_sync := fun hlis => by
      have ⟨h1, h2, h3⟩ := hm.listen_sync hlis
      exact ⟨h1, h2, by rw [hsame]; exact h3⟩
    passive_binding_sync := by rw [hsame]; exact hm.passive_binding_sync
    syn_recv_listen_carried := fun h1 h2 => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hm.syn_recv_listen_carried h1 h2
      exact ⟨c1, c2, c3, c4, by rw [hsame]; exact c5, c6⟩ }

theorem recoverable_back_of_equiv_own {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {ev ev' : CallsEv Msg} {t : Nat}
    (hown' : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Own ev')
    (ht : ev.time = some t) (ht' : ev'.time = some t)
    (hle : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (hhost : toHostLog [ev'] = toHostLog [ev])
    (howed : ∀ st, owedState l = some st → owedStep st ev' = owedStep st ev)
    (hrep : ∀ prs, reportsStep prs ev' = reportsStep prs ev)
    (hnodef : ∀ t0 nm, ev ≠ .deferred t0 nm ∧ ev' ≠ .deferred t0 nm)
    (hrec : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [ev])
      ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]))) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l) := by
  obtain ⟨ext, hex_own, hex_from, ⟨cs, hR, hack, hlive⟩, howed_fin, hprs_fin, hnd_fin, icmp_fin, challenge_fin, path_fin⟩ := hrec
  have hlat : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) = t := by
    rw [latest_append, latest_singleton _ _ t ht]; omega
  have hdef_iff : ∀ nm rx, AckDeferredBelow (l ++ ev' :: ext) nm rx ↔
      AckDeferredBelow ((l ++ [ev]) ++ ext) nm rx := by
    intro nm rx
    simp only [AckDeferredBelow, List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
    constructor <;> rintro ⟨td, hmem, h1, h2⟩ <;> refine ⟨td, ?_, h1, h2⟩
    · rcases hmem with h | h | h
      · exact Or.inl h
      · exact absurd h.symm (hnodef td nm).2
      · exact Or.inr (Or.inr h)
    · rcases hmem with h | h | h
      · exact Or.inl h
      · exact absurd h.symm (hnodef td nm).1
      · exact Or.inr (Or.inr h)
  have hhost_eq : toHostLog (l ++ ev' :: ext) = toHostLog ((l ++ [ev]) ++ ext) := by
    have : l ++ ev' :: ext = l ++ [ev'] ++ ext := by simp
    rw [this, toHostLog_append, toHostLog_append, toHostLog_append, toHostLog_append, hhost]
  have howed_eq : owedState (l ++ ev' :: ext) = owedState ((l ++ [ev]) ++ ext) := by
    have : l ++ ev' :: ext = l ++ [ev'] ++ ext := by simp
    rw [this]; unfold owedState
    rw [owedFrom_append, owedFrom_append, owedFrom_append, owedFrom_append]
    cases hl : owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp only [Option.bind_some, owedFrom, howed st hl]
  have hprs_eq : pendingReports (l ++ ev' :: ext) = pendingReports ((l ++ [ev]) ++ ext) := by
    have : l ++ ev' :: ext = l ++ [ev'] ++ ext := by simp
    rw [this]; unfold pendingReports
    rw [pendingReportsFrom_append, pendingReportsFrom_append,
        pendingReportsFrom_append, pendingReportsFrom_append]
    cases pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp only [Option.bind_some, pendingReportsFrom, hrep prs]
  refine ⟨ev' :: ext, ?_, ?_, ?_, by rw [howed_eq]; exact howed_fin,
    by rw [hprs_eq]; exact hprs_fin, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | hmem
    · exact hown'
    · exact hex_own e hmem
  · intro e he t0 ht0
    rcases List.mem_cons.1 he with rfl | hmem
    · change e.time = some t0 at ht0
      rw [ht'] at ht0; obtain rfl := Option.some.inj ht0; exact hle
    · exact le_trans hle (hlat ▸ hex_from e hmem t0 ht0)
  · refine ⟨cs, by rw [hhost_eq]; exact hR, ?_, ?_⟩
    · intro nm hnm c hc i j r hij hri hna hge
      rw [hhost_eq] at hnm
      exact (hack nm hnm c hc i j r hij hri hna hge).imp id (fun h => (hdef_iff nm r).2 h)
    · intro nm hnm
      rw [hhost_eq] at hnm
      rw [hhost_eq]
      have hmap : ∀ xs : List (Inc Msg),
          IncLive (fun c => IncFinishedCalls (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig
            ((l ++ [ev]) ++ ext) nm c
            (hostStaleOffer (toHostLog ((l ++ [ev]) ++ ext)) cs nm c)
            (hostHandedOff (toHostLog ((l ++ [ev]) ++ ext)) cs nm c)) xs →
          IncLive (fun c => IncFinishedCalls (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig
            (l ++ ev' :: ext) nm c
            (hostStaleOffer (toHostLog ((l ++ [ev]) ++ ext)) cs nm c)
            (hostHandedOff (toHostLog ((l ++ [ev]) ++ ext)) cs nm c)) xs := by
        intro xs
        induction xs with
        | nil => intro _; trivial
        | cons c rest ih =>
          rintro ⟨hc, hrest⟩
          refine ⟨fun hns => ?_, ih hrest⟩
          obtain ⟨net, hnet, hunt, ha, ho, hp, hfa, htw, hnp, hcl, hab, hrt, hact⟩ := hc hns
          exact ⟨net, hnet, hunt,
            fun i j r hij hri hna hge => (ha i j r hij hri hna hge).imp id (fun h => (hdef_iff nm r).2 h),
            ho, hp,
            fun i r hri hna => (hfa i r hri hna).imp
              (fun ⟨k, tx, hik, hk, htm, hacks⟩ => ⟨k, tx, hik, hk, htm.imp id (fun h => (hdef_iff nm r).2 h), hacks⟩)
              (fun ⟨k, e, hik, hk, htm, hend⟩ => ⟨k, e, hik, hk, htm.imp id (fun h => (hdef_iff nm r).2 h), hend⟩),
            htw, hnp, hcl, hab, hrt, hact⟩
      exact hmap _ (hlive nm hnm)
  · have hnd' : NonDecreasing (l ++ ev :: ext) := by simpa [List.append_assoc] using hnd_fin
    refine ⟨nonDecreasing_swap_same_time (ht.trans ht'.symm) hnd', ?_, ?_, ?_⟩
    · have prefixSafe : UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey) := by
        intro i t feedback atEvent protocol pair quote reading reads
        have before := (List.getElem?_eq_some_iff.mp atEvent).1
        have history : (l ++ [ev] ++ ext).take i = l.take i := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt before)]
        have safeAt := icmp_fin i t feedback (by
          rwa [List.getElem?_append_left (by simp; omega), List.getElem?_append_left before])
          protocol pair quote reading
        rw [history] at safeAt
        exact safeAt reads
      apply unmatchedIcmpOk_append prefixSafe
      intro e mem t feedback he
      have owned : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Own e := by
        rcases List.mem_cons.mp mem with rfl | tail
        · exact hown'
        · exact hex_own e tail
      subst e
      cases owned.1
    · simpa only [HostChallengeThrottleOk, hhost_eq] using challenge_fin
    · have prefixPath := pathAndReceiveOk_prefix (l := l) (d := [ev] ++ ext) (by simpa [List.append_assoc] using path_fin)
      have joined := pathAndReceiveOk_append prefixPath (d := ev' :: ext) (by
        intro e mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact CallsEv.sizeQuiet_of_below_nil hown'.1
        · exact CallsEv.sizeQuiet_of_below_nil (hex_own e tail).1) (by
        intro e mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact CallsEv.receiveQuiet_of_above_nil hown'.2
        · exact CallsEv.receiveQuiet_of_above_nil (hex_own e tail).2)
      exact joined

variable {M Bf Rn Rw Ow : Type}

theorem rowsInv_same_host_same_rows
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    (hrows_eq : s'.rows = s.rows)
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hrec_back : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption) :
    RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ es) := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  refine
    TcpLayerTopFrameRows.rowsInv_same_slots (gen := hhost_gen) hRows (by rw [hrows_eq]) (fun i r hs => (hslot_iff i r).1 hs)
      (fun nm h => by rw [hsame] at h; exact h) (fun _ _ _ hm => rmi_same_host _ _ hsame hm)
      (fun i row inc ha => ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host _ _ hsame.symm ha.2.2.2⟩)
      (fun nm inc ⟨i, row, hs, hst, hid, hm⟩ => ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host _ _ hsame hm⟩)
      (fun _ _ _ _ _ he3 hrec' =>
        let ⟨ha, hf⟩ := he3 (hrec_back hrec')
        ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
          TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩)

theorem notBeforeInv_same_host_same_rows
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    (hrows_eq : s'.rows = s.rows)
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hsame : toHostLog l' = toHostLog l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) :
    NotBeforeInv deviceMtu mem laws s' cs l' := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  have hact_back : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs l' i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host _ _ hsame.symm ha.2.2.2⟩
  exact
    { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_back i row inc ha)
      persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_back i row inc ha)
      persist_at_una := fun i row inc ha =>
        (hnb.persist_at_una i row inc (hact_back i row inc ha)).clock_mono hclk_le
      time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_back i row inc ha)
      time_wait_only := fun i row hs => hnb.time_wait_only i row ((hslot_iff i row).1 hs)
      user_timeout_valid := fun i row hs => hnb.user_timeout_valid i row ((hslot_iff i row).1 hs)
      idle_positive_and_eligible := fun i row hs =>
        hnb.idle_positive_and_eligible i row ((hslot_iff i row).1 hs)
      idle_deadlines_exact := fun i row hs =>
        hnb.idle_deadlines_exact i row ((hslot_iff i row).1 hs)
      rtt_min_floor := fun i row hs =>
        hnb.rtt_min_floor i row ((hslot_iff i row).1 hs)
      timers_wake_eq := fun i row hs => hnb.timers_wake_eq i row ((hslot_iff i row).1 hs) }

theorem dueInv_same_host_same_rows
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    (hrows_eq : s'.rows = s.rows)
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hrep_eq : s'.reports_owed = s.reports_owed)
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hdue : DueInv deviceMtu mem laws s cs l) :
    DueInv deviceMtu mem laws s' cs (l ++ es) := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  have hact_back : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs (l ++ es) i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host _ _ hsame.symm ha.2.2.2⟩
  exact
    { owed_conn_replies := fun i row inc ha owed =>
        owedHeld_mono (hdue.owed_conn_replies i row inc (hact_back i row inc ha) owed) hclk_le
      active_open_syn_due := fun i row inc ha hss hnx =>
        (hdue.active_open_syn_due i row inc (hact_back i row inc ha) hss hnx).imp id
          (fun h => ⟨h.1, h.2.imp id (fun hfar => by omega)⟩)
      ack_deadline_armed := fun i row inc idx rx ha hrx hneed hnot => by
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_back i row inc ha) hrx hneed hnot
        refine ⟨h1, h2, h3, ?_⟩
        rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
        · exact Or.inl ha1
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (ackDeferredBelow_append_right hdef)⟩)
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by omega)⟩)
        · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun i row inc t0 ha ht0 => by
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed i row inc t0 (hact_back i row inc ha) ht0
        exact ⟨hlt, hr.imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun i row inc ha hlt =>
        (hdue.unacked_retransmit_armed i row inc (hact_back i row inc ha) hlt).imp id
          (fun h => h.imp (fun bound => bound.clock_mono hclk_le) id)
      zwp_armed := fun i row inc bb ha hpw hlen => by
        obtain ⟨hz1, hz2⟩ := hdue.zwp_armed i row inc bb (hact_back i row inc ha) hpw hlen
        exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun bound => bound.clock_mono hclk_le))),
               fun hl => (hz2 hl).imp id (fun h => h.imp id (fun bound => bound.clock_mono hclk_le))⟩
      fin_queued_progress := fun i row inc ha hfin =>
        (hdue.fin_queued_progress i row inc (hact_back i row inc ha) hfin).imp id
          (fun h => h.imp id (fun h2 => h2.imp id (fun hfar => by omega)))
      fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_back i row inc ha)
      unsent_progress := fun i row inc ha hft hns hbuf huna =>
        (hdue.unsent_progress i row inc (hact_back i row inc ha) hft hns hbuf huna).imp id
          (fun h => h.imp id (fun hfar => by omega))
      pending_reset_tracked := fun i row hs => hdue.pending_reset_tracked i row ((hslot_iff i row).1 hs)
      pending_report_pullable := fun i row inc ha hnp => by
        rw [hrep_eq]; exact hdue.pending_report_pullable i row inc (hact_back i row inc ha) hnp }

end Helpers

section StepClock

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `Tcp.step_clock` preserves `TcpTopRel` -/

theorem step_clock_rel_with_reads {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (now : U64) (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    let es : List (CallsEv Msg) := if clockAt now > s.clock then [.clockTick (clockAt now).val] else []
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) ∧
    (stepped s now).rows = s.rows ∧
    (stepped s now).clock = effNow s now ∧
    (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
    TcpTopRel mem laws config key cookieKey deviceMtu (stepped s now) (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu (stepped s now) cs (l ++ es) ∧
    NotBeforeInv deviceMtu mem laws (stepped s now) cs (l ++ es) ∧
    DueInv deviceMtu mem laws (stepped s now) cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  dsimp only
  refine ⟨step_clock_eq mem s now, (by unfold stepped; split <;> rfl),
    stepped_clock s now, effNow_eq_clock now hRel.clock_inv, ?_⟩
  by_cases hgt : clockAt now > s.clock
  · have hgtv : s.clock.val < (clockAt now).val := hgt
    have hstep : stepped s now = { s with clock := clockAt now } := by unfold stepped; simp [hgt]
    simp only [hgt, ↓reduceIte]
    rw [hstep]
    have hci := hRel.clock_inv
    have hq := hRel.host_queue
    have hsame : toHostLog (l ++ [.clockTick (clockAt now).val]) = toHostLog l := by
      rw [toHostLog_append]; simp [toHostLog]
    have hnd : NonDecreasing (l ++ [.clockTick (clockAt now).val]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) (Nat.le_of_lt hgtv)) rfl
    obtain ⟨ost, host, host_rest⟩ := hq.owed_match
    have host' : owedState (l ++ [.clockTick (clockAt now).val]) = some ost := by
      unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
    obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
    have hprs' : pendingReports (l ++ [.clockTick (clockAt now).val]) = some prs := by
      unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [.clockTick (clockAt now).val]) h :=
      kept_append_same_host_silent hRel.kept (by simp [toHostLog]) rfl rfl rfl rfl
        ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd
    have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu { s with clock := clockAt now } (l ++ [.clockTick (clockAt now).val]) := by
      refine hci.frame [.log, .clock] ?_ ?_
      · clock_same
        case clockLe => exact Nat.le_of_lt hgtv
      · clock_rest
        case clock_lt_far => rw [clockAt_val]; exact TcpLayerStepClock.callTime_lt_far now
        case non_decreasing => exact hnd
        case clock_eq =>
          change (clockAt now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [.clockTick (clockAt now).val])
          rw [latest_append, latest_singleton _ _ (clockAt now).val rfl, ← hci.clock_eq]
          omega
        case host_time_le =>
          intro e he ta hta
          rw [hsame] at he; exact le_trans (hci.host_time_le e he ta hta) (Nat.le_of_lt hgtv)
    have hQ' : HostQueueInv mem laws { s with clock := clockAt now } (l ++ [.clockTick (clockAt now).val]) :=
      { owed_match := ⟨ost, host', host_rest⟩
        deferred_rows_sync := hq.deferred_rows_sync
        deferred_row_logged := fun i row hs hst hbit =>
          List.mem_append_left _ (hq.deferred_row_logged i row hs hst hbit)
        deferred_tw_live := fun i row hs hst hbit =>
          (hq.deferred_tw_live i row hs hst hbit)
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := hq.reports_owed_sound
        advice_owed_sound := hq.advice_owed_sound
        pending_reports_match := ⟨prs, hprs', hprs_rest⟩ }
    have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.clockTick (clockAt now).val])) cs (tcpCookieTags cookieKey) := by rw [hsame]; exact hR
    have hRows' := rowsInv_same_host_same_rows (s := s) (s' := { s with clock := clockAt now })
      rfl hsame
      (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact Nat.le_of_lt hgtv))
      hRows
    have hnb' := notBeforeInv_same_host_same_rows (s := s) (s' := { s with clock := clockAt now })
      rfl (Nat.le_of_lt hgtv) hsame hnb
    have hdue' := dueInv_same_host_same_rows (s := s) (s' := { s with clock := clockAt now }) rfl
      (Nat.le_of_lt hgtv) rfl hsame hdue
    have hclk_eq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = (clockAt now).val := by
      change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = (clockAt now).val
      have ahead := hgtv
      rw [clockAt_val] at ahead ⊢
      rw [← hci.clock_eq]; omega
    have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [.clockTick (clockAt now).val] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [hclk_eq]; exact (Option.some.inj ht').symm
    have hOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [.clockTick (clockAt now).val]
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
      rw [hclk_eq]
      exact onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame
        (Nat.le_of_lt hgtv) (le_refl (clockAt now).val) hKept'.allowed.2.2.2.2.1
    exact ⟨⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
    hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.no_rtt_cleared,
    hsame.symm ▸ hRel.open_first⟩, hR', hRows', hnb', hdue', hAt, hOnTime⟩
  · have hstep : stepped s now = s := by unfold stepped; simp [hgt]
    simp only [hgt, ↓reduceIte, List.append_nil]
    rw [hstep]
    exact ⟨hRel, hR, hRows, hnb, hdue, (fun _ hm => by cases hm), fun hrec => by rw [List.append_nil]; exact hrec⟩

theorem step_clock_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    let es : List (CallsEv Msg) := if clockAt now > s.clock then [.clockTick (clockAt now).val] else []
    TcpTopRel mem laws config key cookieKey deviceMtu (stepped s now) (l ++ es) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  dsimp only
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel.witness
  obtain ⟨_, _, _, _, hRel', _, _, _, _, hAt, hOnTime⟩ :=
    step_clock_rel_with_reads now hRel hR hRows hnb hdue
  exact ⟨hRel', hAt, hOnTime⟩

end StepClock

section Deferred

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem deferRow_cold_mask_sound {Bf Rn : Type} (r : conn.Conn Bf Rn)
    (h : ColdMaskSound r) : ColdMaskSound (deferRow r) := by
  have htx_eq : ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) =
      (r.cold_mask.val &&& conn.COLD_TX.val) := by
    rw [← UScalar.val_and, ← UScalar.val_and]
    have hd : (conn.COLD_DEFERRED &&& conn.COLD_TX).bv = 0#8 := by
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq]; decide
    have hbv : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
        (r.cold_mask &&& conn.COLD_TX).bv := by
      rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
        ← UScalar.bv_and, hd]; simp
    exact congrArg BitVec.toNat hbv
  have hrx_eq : ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) =
      (r.cold_mask.val &&& conn.COLD_RX.val) := by
    rw [← UScalar.val_and, ← UScalar.val_and]
    have hd : (conn.COLD_DEFERRED &&& conn.COLD_RX).bv = 0#8 := by
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq]; decide
    have hbv : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
        (r.cold_mask &&& conn.COLD_RX).bv := by
      rw [UScalar.bv_and, UScalar.bv_or, bv8_or_and_right, ← UScalar.bv_and,
        ← UScalar.bv_and, hd]; simp
    exact congrArg BitVec.toNat hbv
  exact ⟨fun ht => by change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
                      rw [htx_eq]; exact h.1 ht,
         fun hr => by change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
                      rw [hrx_eq]; exact h.2 hr⟩

/-- Starting an empty-flight retransmission timer preserves the current incarnation history. -/
theorem rowMatches_first_arm {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (empty : row.send.una = row.send.max)
    (notTw : row.state ≠ .TimeWait) (now probe deadline wake : U64)
    (kept : row.ecn.timer_hold = true → deadline.val = seq.FAR.val) :
    RowMatchesInc deviceMtu lwB lwE l nm { row with incarnation := { row.incarnation with
      retrans := { row.incarnation.retrans with
        retry_since := now
        probe_since := probe
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred }
      timers := { row.incarnation.timers with retransmit := deadline, wake := wake } } } inc := by
  have noFlight : ¬ row.send.una.val < row.send.max.val := by
    rw [empty]
    exact Nat.lt_irrefl _
  refine { old with
    ecn_sync := ?_
    retrans_sync := fun _ flight => (noFlight flight).elim
    retrans_timer_ge_lastSend := fun _ _ flight => (noFlight flight).elim
    tw_retransmit_clear := fun tw => (notTw tw).elim }
  intro tuple
  obtain ⟨ever, mark, req, echo, cwr, cwrBack, reduced, delayed, window⟩ := old.ecn_sync tuple
  refine ⟨ever, mark, req, echo, cwr, cwrBack, reduced, ?_, window⟩
  intro live
  dsimp only
  intro i x m read process ece eligible window c current below noTimer
  have held := (delayed live i x m read process ece eligible window c current below noTimer).1
  refine ⟨held, ?_⟩
  rw [kept held]
  exact min_le_right _ _

end Deferred

section EmitUnsentReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Shared state/invariant builder for popping the front owed reset (`emit` or `unsent`). -/
theorem pop_owed_rel_core {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h h' : List LayerEv}
    (now : U64) (a d : Usize) (ev : CallsEv Msg)
    (ost : OwedState) (entry : QueuedReply) (rest : List QueuedReply)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hpos : 0 < s.owed_len.val)
    (hav : a.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length)
    (hdv : d.val = s.owed_len.val - 1)
    (halt : a.val < ((owedLaw laws).view s.owed).length)
    (host_eq : owedState l = some ost)
    (hrep_eq : ost.replies = entry :: rest)
    (host_step : owedStep ost ev = some { ost with replies := rest })
    (hev_time : ev.time = some (effNow s now).val)
    (hev_host : toHostLog [ev] = [])
    (hev_rep : ∀ prs, reportsStep prs ev = some prs)
    (hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev]) h')
    (hrec_back : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [ev])
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev])) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l))
    (quiet : ev.receiveQuiet = true := by rfl) :
    let s'' : Tcp M Bf Rn Rw Ow :=
      { stepped s now with
        owed_start := a, owed_len := d,
        deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
        deferred_at := popDeferredAt s,
        prepared := Prepared.Nothing }
    TcpTopRel mem laws config key cookieKey deviceMtu s'' (l ++ [ev]) h' ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [ev]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  dsimp only
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel.witness
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      owed_start := a, owed_len := d,
      deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
      deferred_at := popDeferredAt s,
      prepared := Prepared.Nothing }
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  have hs1_gen : s1.generation = s.generation := by unfold s1 stepped; split <;> rfl
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append, hev_host, List.append_nil]
  have hnd : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) hev_time
  obtain ⟨ost0, host0, host_len, host_rep, host_nd, host_ab1, host_ab2⟩ := hq.owed_match
  rw [host_eq] at host0; obtain rfl := Option.some.inj host0
  have host' : owedState (l ++ [ev]) = some { ost with replies := rest } := by
    unfold owedState at host_eq ⊢
    rw [owedFrom_append, host_eq]
    simp only [Option.bind_some, owedFrom, host_step]
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp only [Option.bind_some, pendingReportsFrom, hev_rep prs]
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s'' (l ++ [ev]) := by
    refine hci.frame [.log, .clock, .owedLen, .owedStart, .deferredMask, .deferredAt, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => change s.clock.val ≤ s1.clock.val; rw [hs1_clk]; exact hclk_le
      case count =>
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = _; rw [hs1_rows]
      case cookies => show (stepped s now).cookies = s.cookies; simp only [TcpLayerStepClock.stepped_eq]
      case cookieAckMtu => show (stepped s now).cookie_ack_mtu = s.cookie_ack_mtu; simp only [TcpLayerStepClock.stepped_eq]
      case deviceMtu => show (stepped s now).device_mtu = s.device_mtu; simp only [TcpLayerStepClock.stepped_eq]
    · clock_rest
      case clock_lt_far => change s1.clock.val < seq.FAR.val; rw [hs1_clk]; exact TcpLayerStepClock.effNow_lt_far s now hci.clock_lt_far
      case owed_len_le =>
        change d.val ≤ ((owedLaw laws).view s1.owed).length
        rw [hs1_ow, hdv]; have := hci.owed_len_le; omega
      case non_decreasing => exact hnd
      case clock_eq =>
        change s1.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev])
        rw [hs1_clk, latest_append, latest_singleton _ _ (effNow s now).val hev_time, ← hci.clock_eq]
        omega
      case host_time_le =>
        intro e he ta hta
        rw [hsame] at he
        change ta ≤ s1.clock.val; rw [hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      case owed_start_lt => change a.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow]; exact halt
      case deferred_clock =>
        intro hne
        change (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 at hne
        have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
          apply hne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        change (popDeferredAt s).val ≤ s1.clock.val
        unfold popDeferredAt; simp only [hne, ↓reduceIte]; rw [hs1_clk]
        exact le_trans (hci.deferred_clock hdm_ne) hclk_le
  have hslot_eq : s''.rows = s.rows := hs1_rows
  have hQ' : HostQueueInv mem laws s'' (l ++ [ev]) :=
    { owed_match := by
        refine ⟨{ ost with replies := rest }, host', ?_, ?_, host_nd, ?_, ?_⟩
        · change rest.length = d.val
          rw [hrep_eq, List.length_cons] at host_len; omega
        · intro k hk
          change k < d.val at hk
          change ∃ item ent,
            ((owedLaw laws).view s1.owed).val[(a.val + k) % ((owedLaw laws).view s1.owed).length]? = some item ∧
            rest[k]? = some ent ∧ OwedItemMatches item ent
          rw [hs1_ow, hav, mod_shift_succ _ _ _ hci.owed_cap_pos]
          obtain ⟨item, ent, hitem, hent, hm⟩ := host_rep (k + 1) (by omega)
          rw [hrep_eq] at hent
          exact ⟨item, ent, hitem, hent, hm⟩
        · intro nm' ent hmem
          obtain ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', hs0, hid, hrs0, hm⟩ := host_ab1 nm' ent hmem
          exact ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e',
            by unfold SlotSome at hs0 ⊢; rwa [hslot_eq], hid, hrs0, hm⟩
        · intro j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs' hrs'
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
          exact host_ab2 j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs0 hrs'
      deferred_rows_sync := fun ⟨j, r', hs', hst, hbit⟩ => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        change ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8
        rw [mask_clear_owed_preserves_rows]
        exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
      deferred_row_logged := fun j r' hs' hst hbit => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        have hrows_ne : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
          rw [mask_clear_owed_preserves_rows]
          exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
        have hdm_ne : (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 := fun h0 => by
          apply hrows_ne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        change CallsEv.deferred (popDeferredAt s).val (slotRecordId j r') ∈ l ++ [ev]
        unfold popDeferredAt; simp only [hdm_ne, ↓reduceIte]
        exact List.mem_append_left _ (hq.deferred_row_logged j r' hs0 hst hbit)
      deferred_tw_live := fun j r' hs' hst hbit => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        have hrows_ne : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
          rw [mask_clear_owed_preserves_rows]
          exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
        have hdm_ne : (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 := fun h0 => by
          apply hrows_ne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        change TcpLayerTopInv.DeferredTwLive (popDeferredAt s) r'
        unfold popDeferredAt; simp only [hdm_ne, ↓reduceIte]
        deferred_tw (hq.deferred_tw_live j r' hs0 hst hbit)
      deferred_owed_imp := fun hne => absurd (mask_clear_owed_and_owed_zero s.deferred_mask) hne
      deferred_mask_bits := mask_clear_owed_bits s.deferred_mask hq.deferred_mask_bits
      deferred_at_far := fun h0 => by
        change (s.deferred_mask &&& ~~~DEFERRED_OWED) = 0#u8 at h0
        change popDeferredAt s = seq.FAR
        unfold popDeferredAt; simp only [h0, ↓reduceIte]
      reports_owed_sound := fun hr j r' hs' => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        change s1.reports_owed = false at hr; rw [hs1_ro] at hr
        exact hq.reports_owed_sound hr j r' hs0
      advice_owed_sound := fun ha j r' hs' => by
        have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
        change s1.advice_owed = false at ha; rw [hs1_ao] at ha
        exact hq.advice_owed_sound ha j r' hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
            exact hp2 j r' hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              exact ⟨j, r0, by unfold SlotSome at hs0 ⊢; rwa [hslot_eq], hid, hr⟩
            · rintro ⟨j, r', hs', hid, hr⟩
              have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hslot_eq] at hs'
              exact ⟨j, r', hs0, hid, hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) := by rw [hsame]; exact hR
  have hRows' := rowsInv_same_host_same_rows (s := s) (s' := s'') hslot_eq hsame hrec_back hRows hs1_gen
  have hnb' := notBeforeInv_same_host_same_rows (s := s) (s' := s'') hslot_eq
    (by change s.clock.val ≤ s1.clock.val; rw [hs1_clk]; exact hclk_le) hsame hnb
  have hdue' := dueInv_same_host_same_rows (s := s) (s' := s'') hslot_eq
    (by change s.clock.val ≤ s1.clock.val; rw [hs1_clk]; exact hclk_le) hs1_ro hsame hdue
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← effNow_eq_clock now hci]; exact (Option.some.inj (hev_time.symm.trans ht')).symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [ev]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← effNow_eq_clock now hci]
    exact onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s1.clock.val ≤ (effNow s now).val; rw [hs1_clk]) hKept'.allowed.2.2.2.2.1
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact quiet)
  exact ⟨⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
    hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.no_rtt_cleared,
    hsame.symm ▸ hRel.open_first⟩, hAt, hOnTime⟩

#print axioms step_clock_rel_with_reads
#print axioms step_clock_rel
end EmitUnsentReset
end TcpLayerTopTimersReset
