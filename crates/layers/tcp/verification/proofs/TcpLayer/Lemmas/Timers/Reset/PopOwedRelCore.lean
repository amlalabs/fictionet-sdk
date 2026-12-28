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
import TcpLayer.Lemmas.Frame.Host.Due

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
  exact TcpLayerTopFrameHostDue.notBefore_after_slots hclk_le hnb
    (fun i row inc ha => Or.inr (hact_back i row inc ha))
    (fun i row hs => Or.inr ((hslot_iff i row).1 hs))

theorem dueInv_same_host_same_rows
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    (hrows_eq : s'.rows = s.rows)
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hdue : DueInv deviceMtu mem laws s cs l) :
    DueInv deviceMtu mem laws s' cs (l ++ es) := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  have hact_back : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs (l ++ es) i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host _ _ hsame.symm ha.2.2.2⟩
  exact TcpLayerTopFrameHostDue.due_after_slots hclk_le
    (fun _ h => List.mem_append_left _ h) hdue
    (fun i row inc ha => Or.inr (hact_back i row inc ha))
    (fun i row hs => Or.inr ((hslot_iff i row).1 hs))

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
    have hClk' : ClockInv mem laws config key cookieKey deviceMtu { s with clock := clockAt now } (l ++ [.clockTick (clockAt now).val]) := by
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
        deferred_timers := fun i row hs hst hbit =>
          (hq.deferred_timers i row hs hst hbit)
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
      (Nat.le_of_lt hgtv) hsame hdue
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
    hsame.symm ▸ hRel.only_logged,
    hsame.symm ▸ hRel.opened⟩, hR', hRows', hnb', hdue', hAt, hOnTime⟩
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
    (notTw : row.state ≠ .TimeWait) (now probe persist deadline wake : U64)
    (kept : row.ecn.timer_hold = true → deadline.val = seq.FAR.val) :
    RowMatchesInc deviceMtu lwB lwE l nm { row with incarnation := { row.incarnation with
      retrans := { row.incarnation.retrans with
        retry_since := now
        probe_since := probe
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred }
      timers := { row.incarnation.timers with
        persist := persist, retransmit := deadline, wake := wake } } } inc := by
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
  obtain ⟨held, _, holdEnd⟩ := delayed live i x m read process ece eligible window c current below noTimer
  refine ⟨held, ?_, holdEnd⟩
  rw [kept held]
  exact min_le_right _ _

end Deferred

#print axioms step_clock_rel_with_reads
#print axioms step_clock_rel
end TcpLayerTopTimersReset
