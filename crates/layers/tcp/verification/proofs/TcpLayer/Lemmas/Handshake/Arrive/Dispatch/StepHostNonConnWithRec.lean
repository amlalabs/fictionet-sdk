import RfcFormTcpCalls.LastRules
import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.Handshake.Recovery
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

private theorem latest_append_eq_clock {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  let r := tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have ht_ev : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
  rw [hsing]
  show max (r.latest l) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l)
  omega

/-! ## Shared stepper for `.closedOwe` / `.listenOwe` against `Tcp.owe_with` -/

variable {M Bf Rn Rw Ow : Type}

theorem step_host_reply_owe {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (arr : HostForm.Arriving) {diffserv : Nat} (r_seg : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes)
    (item : Owed)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (howed_ev : ∀ st, HostCalls.owedStep st ev = some { st with replies := st.replies ++ [.reply arr diffserv r_seg bs] })
    (hrep_ev : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (hevok : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he true
        ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsR,
            tcpEndpointConfig.diffserv⟩))
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down)
    -- `s'` vs `{ s with clock := eff }` after `owe_with`
    (hs'_rows : s'.rows = s.rows) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dmask : s'.deferred_mask = s.deferred_mask) (hs'_dat : s'.deferred_at = s.deferred_at)
    (hs'_clk : s'.clock = eff)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length]? = some item)
    (hmatch : OwedItemMatches item (.reply arr diffserv r_seg bs))
    (owes : LogOwes l → LogOwes (l ++ [ev]) := by log_owes_kept)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [ev]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append, hthl_ev]
  have hnames : HostForm.names (toHostLog (l ++ [ev])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing htime_ev hle_lat
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now htime_ev
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l); exact Nat.max_comm _ _
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) := by
    rw [hthl]
    exact hostReads_snoc_non_conn hreads hrows.handOffs_complete hnc htime_he hhost_le
      (hevok cs hreads hrows) hnot_ref
  obtain ⟨ost, host, host_len, host_get, host_nd, host_ab1, host_ab2⟩ := hRel.host_queue.owed_match
  have howed' : owedState (l ++ [ev]) = some { ost with replies := ost.replies ++ [.reply arr diffserv r_seg bs] } := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp [owedFrom, howed_ev]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp [pendingReportsFrom, hrep_ev]
  have unmatched : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ [ev]) (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
    intro e member ti err equal
    rw [List.mem_singleton] at member
    subst e
    rw [equal] at hthl_ev
    simp [toHostLog] at hthl_ev
  have sized : ∀ e ∈ [ev], e.sizeQuiet = true :=
    List.forall_mem_singleton.mpr (CallsEv.sizeQuiet_of_hostLog_nonConn hthl_ev hnc)
  have timers := hrows.timers_kept.append (quiet_keeps_none sized)
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads', timers⟩, ⟨_, howed'⟩, by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      lastRulesOk_append hRel.kept.allowed.2.2.2.2.2.2
        sized
        (fun x hx => List.mem_singleton.mp hx ▸ CallsEv.callQuiet_of_hostLog_nonConn hthl_ev hnc)⟩,
      ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]; simpa using hbelow
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]; simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]; exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]; exact forall₂_append hRel.kept.down (by simpa using hdown)
  have hslot_iff : ∀ j rj, SlotSome mem s' j rj ↔ SlotSome mem s j rj := fun j rj => by
    simp [SlotSome, hs'_rows]
  have hrow_match_mp : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrow_match_mpr : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs (l ++ [ev]) i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := by
    rintro i row inc ⟨h1, h2, h3, h4⟩
    exact ⟨(hslot_iff i row).mp h1, h2, h3, hrow_match_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns deviceMtu mem laws s l nm inc →
      ActiveRowOwns deviceMtu mem laws s' (l ++ [ev]) nm inc := by
    rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
    exact ⟨i, row, (hslot_iff i row).mpr h1, h2, h3, hrow_match_mp _ _ _ h4⟩
  have assembled : RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ [ev]) ∧
      NotBeforeInv deviceMtu mem laws s' cs (l ++ [ev]) ∧ DueInv deviceMtu mem laws s' cs (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        TcpLayerTopFrameRows.rowsInv_same_slots (gen := hs'_gen) hrows (by rw [hs'_rows]) (fun i r hs => (hslot_iff i r).mp hs)
          (fun nm h => by rwa [hnames] at h) hrow_match_mp hact_mp hown_mpr
          (fun nm hnm inc hinc hend _ => TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
            hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat))
          (suffix := [he]) (appended := hthl)
          (noHandoff := fun nm x _ present => (hnc nm x (List.mem_singleton.mp present).symm).elim)
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono
              (by rw [hs'_clk]; exact hclk_le)
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := fun i row hslot => hnb.time_wait_only i row ((hslot_iff i row).mp hslot)
          user_timeout_valid := fun i row hslot => hnb.user_timeout_valid i row ((hslot_iff i row).mp hslot)
          idle_positive_and_eligible := fun i row hslot =>
            hnb.idle_positive_and_eligible i row ((hslot_iff i row).mp hslot)
          idle_deadlines_exact := fun i row hslot =>
            hnb.idle_deadlines_exact i row ((hslot_iff i row).mp hslot)
          rtt_min_floor := fun i row hslot =>
            hnb.rtt_min_floor i row ((hslot_iff i row).mp hslot)
          timers_wake_eq := fun i row hslot =>
            hnb.timers_wake_eq i row ((hslot_iff i row).mp hslot) }
    · exact
        TcpLayerTopFrameHostDue.due_after_slots (by rw [hs'_clk]; exact hclk_le)
          (fun _ h => List.mem_append_left _ h) hdue
          (fun i r inc ha => Or.inr (hact_mp i r inc ha))
          (fun i r hs => Or.inr ((hslot_iff i r).mp hs))
  have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        only_logged := by
          rw [hthl]
          exact hRel.only_logged.append (OnlyLogged.nonConn hnc)
        opened := by
          rw [hthl]
          exact hRel.opened.append (NoOpenOrTimer.nonConn hnc)
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock, .owed, .owedLen, .cookieSentAt] ?_ ?_
          · clock_same
            case clockLe => rw [hs'_clk]; exact hclk_le
            case count => rw [hs'_rows]
          · clock_rest
            case clock_lt_far => rw [hs'_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
            case owed_cap_pos => rw [hs'_cap]; exact hRel.clock_inv.owed_cap_pos
            case owed_cap_ok => rw [hs'_cap]; exact hRel.clock_inv.owed_cap_ok
            case owed_room => rw [hs'_cap]; exact hRel.clock_inv.owed_room
            case owed_start_lt => rw [hs'_cap, hs'_start]; exact hRel.clock_inv.owed_start_lt
            case non_decreasing => exact hnd'
            case clock_eq => rw [hs'_clk]; exact hclk_eq
            case host_time_le =>
              intro e he' ta hta
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · rw [hs'_clk]; exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · rw [htime_he] at hta; cases hta
                rw [hs'_clk, hclk_eq, hlat_eq]
            case owed_len_le => rw [hs'_cap, hs'_len]; omega
        host_queue :=
          { owed_match := by
              refine ⟨{ ost with replies := ost.replies ++ [.reply arr diffserv r_seg bs] }, howed',
                by simp [host_len, hs'_len], ?_, host_nd, ?_, ?_⟩
              · intro k hk
                rw [hs'_cap, hs'_start]
                by_cases hlt : k < s.owed_len.val
                · obtain ⟨it, ent, h1, h2, h3⟩ := host_get k hlt
                  refine ⟨it, ent, ?_, ?_, h3⟩
                  · rw [hs'_old k hlt]; exact h1
                  · rw [List.getElem?_append_left (by omega)]; exact h2
                · have hkeq : k = s.owed_len.val := by omega
                  subst hkeq
                  refine ⟨item, .reply arr diffserv r_seg bs, hs'_new, ?_, hmatch⟩
                  rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
              · intro nm entry hmem
                obtain ⟨i, row, ends0, sq0, tos0, hop0, tp0, tv0, te0, hslot, hid, hrst, hm⟩ :=
                  host_ab1 nm entry hmem
                exact ⟨i, row, ends0, sq0, tos0, hop0, tp0, tv0, te0, (hslot_iff i row).mpr hslot, hid, hrst, hm⟩
              · intro i row ends0 sq0 tos0 hop0 tp0 tv0 te0 hslot hrst
                exact host_ab2 i row ends0 sq0 tos0 hop0 tp0 tv0 te0 ((hslot_iff i row).mp hslot) hrst
            deferred_rows_sync := fun ⟨i, row, hslot, hne, hcd⟩ => by
              rw [hs'_dmask]
              exact hRel.host_queue.deferred_rows_sync ⟨i, row, (hslot_iff i row).mp hslot, hne, hcd⟩
            deferred_row_logged := fun i row hslot hne hcd => by
              rw [hs'_dat]
              exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row ((hslot_iff i row).mp hslot) hne hcd)
            deferred_timers := fun i row hslot hne hcd => by
              rw [hs'_dat]
              deferred_tw (hRel.host_queue.deferred_timers i row ((hslot_iff i row).mp hslot) hne hcd)
            deferred_owed_imp := fun hne => ⟨by rw [hs'_len]; omega, by
              rw [hs'_dat]; exact (hRel.host_queue.deferred_owed_imp (by rwa [hs'_dmask] at hne)).2⟩
            deferred_mask_bits := by rw [hs'_dmask]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun h0 => by
              rw [hs'_dat]; exact hRel.host_queue.deferred_at_far (by rwa [hs'_dmask] at h0)
            reports_owed_sound := fun h0 i row hslot =>
              hRel.host_queue.reports_owed_sound (by rwa [hs'_rep] at h0) i row ((hslot_iff i row).mp hslot)
            advice_owed_sound := fun h0 i row hslot =>
              hRel.host_queue.advice_owed_sound (by rwa [hs'_adv] at h0) i row ((hslot_iff i row).mp hslot)
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, hprs, hnd, hiff1, hiff2⟩ := hRel.host_queue.pending_reports_match
              exact ⟨prs, hprs, hnd,
                fun i row hslot => hiff1 i row ((hslot_iff i row).mp hslot),
                fun nm rep => (hiff2 nm rep).trans ⟨fun ⟨i, row, h1, h2, h3⟩ =>
                  ⟨i, row, (hslot_iff i row).mpr h1, h2, h3⟩,
                  fun ⟨i, row, h1, h2, h3⟩ => ⟨i, row, (hslot_iff i row).mp h1, h2, h3⟩⟩⟩ }
        witness := ⟨cs, hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [htime_ev] at ht'; exact (Option.some.inj ht').symm
  have hOT : OnTime r l [ev] t t :=
    TcpLayerTopHandshakeRecovery.onTime_of_rel_names hRel.clock_inv hRel'.clock_inv hRel'.host_queue
      hreads hreads' hrows assembled.1 hnames
      (by rw [hRel.clock_inv.clock_eq]; exact hle_lat) (by rw [hs'_clk, hclk_eq, hlat_eq])
      hRel'.kept.allowed.2.2.2.2.1
      hRel'.kept.allowed.2.2.2.2.2.2
  exact ⟨hRel', hAt, hOT⟩

/-! ## Shared helper: step `.host he` (no deferred reply) -/

theorem step_host_non_conn_with_rec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (hevok : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he true
        ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsR,
            tcpEndpointConfig.diffserv⟩))
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down) :
    TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [.host he]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames : HostForm.names (toHostLog (l ++ [.host he])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hnd' : NonDecreasing (l ++ [.host he]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing (by simpa [CallsEv.time] using htime) hle_lat
  have hlat_eq : r.latest (l ++ [.host he]) = t :=
    latest_append_eq_clock l (.host he) now (by simpa [CallsEv.time] using htime)
  have hclk_eq : eff.val = r.latest (l ++ [.host he]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l); exact Nat.max_comm _ _
  have howed_eq : owedState (l ++ [.host he]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp [owedFrom, HostCalls.owedStep, hnorep]
  have hrep_eq : pendingReports (l ++ [.host he]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> rfl
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs (tcpCookieTags cookieKey) := by
    rw [hthl]
    exact hostReads_snoc_non_conn hreads hrows.handOffs_complete hnc htime hhost_le
      (hevok cs hreads hrows) hnot_ref
  have unmatched : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ [CallsEv.host he]) (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
    intro e member ti err equal
    rw [List.mem_singleton] at member
    subst e
    cases equal
  have hKept' : Kept r tcpReading (l ++ [CallsEv.host he]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads', hrows.timers_kept.append⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      lastRulesOk_append hRel.kept.allowed.2.2.2.2.2.2
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; rfl)
        (fun x hx => List.mem_singleton.mp hx ▸ CallsEv.callQuiet_of_hostLog_nonConn rfl hnc)⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]; simpa using hbelow
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]; simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]; exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]; exact forall₂_append hRel.kept.down (by simpa using hdown)
  have hrm_mp : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrm_mpr : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc deviceMtu mem laws s1 cs (l ++ [.host he]) i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := fun i row inc ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns deviceMtu mem laws s l nm inc →
      ActiveRowOwns deviceMtu mem laws s1 (l ++ [.host he]) nm inc := fun nm inc ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, h1, h2, h3, hrm_mp _ _ _ h4⟩
  have assembled : RowsInv mem laws config key cookieKey deviceMtu s1 cs (l ++ [.host he]) ∧
      NotBeforeInv deviceMtu mem laws s1 cs (l ++ [.host he]) ∧ DueInv deviceMtu mem laws s1 cs (l ++ [.host he]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        TcpLayerTopFrameRows.rowsInv_same_slots hrows rfl (fun _ _ h => h)
          (fun nm h => by rwa [hnames] at h) hrm_mp hact_mp hown_mpr
          (fun nm hnm inc hinc hend _ => TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
            hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat))
          (suffix := [he]) (appended := hthl)
          (noHandoff := fun nm x _ present => (hnc nm x (List.mem_singleton.mp present).symm).elim)
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        TcpLayerTopFrameHostDue.due_after_slots hclk_le
          (fun _ h => List.mem_append_left _ h) hdue
          (fun i r inc ha => Or.inr (hact_mp i r inc ha))
          (fun _ _ hs => Or.inr hs)
  have hRel1 : TcpTopRel mem laws config key cookieKey deviceMtu s1 (l ++ [.host he]) (h ++ xs) := by
    refine
      { kept := hKept'
        only_logged := by
          rw [hthl]
          exact hRel.only_logged.append (OnlyLogged.nonConn hnc)
        opened := by
          rw [hthl]
          exact hRel.opened.append (NoOpenOrTimer.nonConn hnc)
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock] ?_ ?_
          · clock_same
            case resets => exact (·.append (.of_none rfl (by cases he <;> first | rfl | exact absurd rfl (hnc _ _))))
          · clock_rest
            case clock_lt_far => show eff.val < seq.FAR.val; rw [heff]; exact hRel.clock_inv.max_call_lt_far now
            case non_decreasing => exact hnd'
            case clock_eq => exact hclk_eq
            case host_time_le =>
              intro e he' ta hta
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · rw [htime] at hta; cases hta; dsimp only [s1]; rw [hclk_eq, hlat_eq]
        host_queue :=
          { owed_match := by rw [HostOwedMatch, howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_row_logged := fun i row hslot hne hcd =>
              List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot hne hcd)
            deferred_timers := fun i row hslot hne hcd =>
              (hRel.host_queue.deferred_timers i row hslot hne hcd)
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound
            advice_owed_sound := hRel.host_queue.advice_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have hAt : r.At t [.host he] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change (CallsEv.host he).time = some t' at ht'
    simp only [CallsEv.time] at ht'; rw [htime] at ht'; exact (Option.some.inj ht').symm
  have hOT : OnTime r l [.host he] t t :=
    TcpLayerTopHandshakeRecovery.onTime_of_rel_names hRel.clock_inv hRel1.clock_inv hRel1.host_queue
      hreads hreads' hrows assembled.1 hnames
      (by rw [hRel.clock_inv.clock_eq]; exact hle_lat) (by show eff.val ≤ t; rw [hclk_eq, hlat_eq])
      hRel1.kept.allowed.2.2.2.2.1
      hRel1.kept.allowed.2.2.2.2.2.2
  exact ⟨hRel1, hAt, hOT⟩

end TcpLayerTopHandshakeArriveDispatch
