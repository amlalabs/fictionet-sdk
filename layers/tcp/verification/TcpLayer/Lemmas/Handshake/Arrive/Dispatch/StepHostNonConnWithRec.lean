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
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Recovery
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

open TcpLayerScoreboard (ok_inj bind_ok_inv)

private theorem latest_append_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes key).clock l now)) :
    (tcpHostForm receiveBytes key).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes key).clock l now := by
  let r := tcpHostForm receiveBytes key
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
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (arr : HostForm.Arriving) (r_seg : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes)
    (item : Owed)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (howed_ev : ∀ st, HostCalls.owedStep st ev = some { st with replies := st.replies ++ [.reply arr r_seg bs] })
    (hrep_ev : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he)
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
    (hmatch : OwedItemMatches item (.reply arr r_seg bs))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  let r := tcpHostForm config.receive_bytes key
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
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]
      exact hrec_r nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          simp at hle; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi
        rw [List.take_left]
        exact hevok cs ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ hrows
    · constructor
      · intro i nm x hi hop j hj x'
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle
          have heq : i = (toHostLog l).length := by omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnc nm x hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj hlt)]
        exact hopen_ok.1 i nm x hi hop j hj x'
      · intro i t0 aw la hi
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle
          have heq : i = (toHostLog l).length := by omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnot_ref t0 aw la hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hopen_ok.2 i t0 aw la hi
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]
        exact huniq_tcb i nm₁ nm₂ p hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc nm₁, recordAt_snoc_non_conn cs _ he hnc nm₂]
        have h1 := huniq_tcb (toHostLog l).length nm₁ nm₂ p hne
        rwa [List.take_length] at h1
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      have hlt : i < (toHostLog l).length := by
        by_contra hge
        have hle : i < (toHostLog l ++ [he]).length := by
          by_contra hge2
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
        simp at hle
        have heq : i = (toHostLog l).length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; exact hnc nm x hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      exact hact_open i nm x t0 la b0 r0 p hi hx hp nm' hne
    · intro i n1 n2 aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]
        exact hlisU i n1 n2 aw1 aw2 hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc n1, recordAt_snoc_non_conn cs _ he hnc n2]
        have h1 := hlisU (toHostLog l).length n1 n2 aw1 aw2 hne
        rwa [List.take_length] at h1
    · intro n hn idx c hget hend hns
      rw [names_snoc_non_conn _ he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at hbe
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      rw [htime_he] at htb; cases htb
      exact hhost_le a ha ta hta
  obtain ⟨ost, host, host_len, host_get, host_nd, host_ab1, host_ab2⟩ := hRel.host_queue.owed_match
  have howed' : owedState (l ++ [ev]) = some { ost with replies := ost.replies ++ [.reply arr r_seg bs] } := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp [owedFrom, howed_ev]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp [pendingReportsFrom, hrep_ev]
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [ev]) := by
    apply unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
    intro e member ti err equal
    rw [List.mem_singleton] at member
    subst e
    rw [equal] at hthl_ev
    simp [toHostLog] at hthl_ev
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads'⟩, ⟨_, howed'⟩, by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩,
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
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrow_match_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := by
    rintro i row inc ⟨h1, h2, h3, h4⟩
    exact ⟨(hslot_iff i row).mp h1, h2, h3, hrow_match_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s' (l ++ [ev]) nm inc := by
    rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
    exact ⟨i, row, (hslot_iff i row).mpr h1, h2, h3, hrow_match_mp _ _ _ h4⟩
  have assembled : RowsInv mem laws config key s' cs (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs (l ++ [ev]) ∧ DueInv mem laws s' cs (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        (hrows.keep (gen := hs'_gen) (fun i g hmem => by exact (by rwa [hnames] at hmem))
        { count_ok := by rw [hs'_rows]; exact hrows.count_ok
          cold_mask_sound := fun i row hslot => hrows.cold_mask_sound i row ((hslot_iff i row).mp hslot)
          live_no_reset := fun i row hslot => hrows.live_no_reset i row ((hslot_iff i row).mp hslot)
          live_no_close_report := fun i row hslot => hrows.live_no_close_report i row ((hslot_iff i row).mp hslot)
          est_fin_none := fun i row hslot => hrows.est_fin_none i row ((hslot_iff i row).mp hslot)
          est_recv_fin := fun i row hslot => hrows.est_recv_fin i row ((hslot_iff i row).mp hslot)
          rx_shift_eq := fun i row hslot => hrows.rx_shift_eq i row ((hslot_iff i row).mp hslot)
          retrans_limits_wf := fun i row hslot => hrows.retrans_limits_wf i row ((hslot_iff i row).mp hslot)
          syn_una_iss_sync := fun i row hslot => hrows.syn_una_iss_sync i row ((hslot_iff i row).mp hslot)
          ts_offset_sync := fun i row hslot => hrows.ts_offset_sync i row ((hslot_iff i row).mp hslot)
          receive_shift_sync := fun i row hslot => hrows.receive_shift_sync i row ((hslot_iff i row).mp hslot)
          pre_sync_clean := fun i row hslot => hrows.pre_sync_clean i row ((hslot_iff i row).mp hslot)
          send_max_le_buf := fun i row hslot => hrows.send_max_le_buf i row ((hslot_iff i row).mp hslot)
          listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [← hnames])
          reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [← hnames])
          all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [← hnames])
          slot_wf := fun i row hslot => by
            have hwf := hrows.slot_wf i row ((hslot_iff i row).mp hslot)
            refine { hwf with
                listener := ?_
                connected := ?_ }
            · intro hlis
              obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
              exact ⟨hwk, inc, hlast, hrow_match_mp _ _ _ hrm, hpos⟩
            · intro hft
              obtain ⟨inc, hlast, hrm, hpos⟩ := (hwf.connected hft).matched
              exact { (hwf.connected hft) with
                  matched := ⟨inc, hlast, hrow_match_mp _ _ _ hrm, hpos⟩ }
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, hrest, -⟩ :=
              hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, hrest, TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
              hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat)⟩
          unique_tcb := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          unique_listen := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) })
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
        { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
          active_open_syn_due := fun i row inc ha hss hnx =>
            (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hs'_clk]; omega)⟩)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b,
                hdef.imp (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he'))
                  (fun hle => by rw [hs'_clk]; omega)⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (h3.of_frame (le_refl _) id (by rw [hs'_clk]; omega)))
          unacked_retransmit_armed := fun i row inc ha hlt => by
            rcases hdue.unacked_retransmit_armed i row inc (hact_mp i row inc ha) hlt with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (h2.of_frame (le_refl _) id (by rw [hs'_clk]; omega)))
            · exact Or.inr (Or.inr h3)
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | hrt_zwp | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (a3.of_frame (le_refl _) id (by rw [hs'_clk]; omega))))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (a3.of_frame (le_refl _) id (by rw [hs'_clk]; omega)))
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hq => by
            rcases hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hq with a1 | a2 | a3 | a4
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (Or.inl a3))
            · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
          unsent_progress := fun i row inc ha hft hns hlen hum => by
            rcases hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen hum with a1 | a2 | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
          pending_reset_tracked := fun i row hslot =>
            hdue.pending_reset_tracked i row ((hslot_iff i row).mp hslot)
          pending_report_pullable := fun i row inc ha => by
            rw [hs'_rep]; exact hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn hnc)
        no_rtt_cleared := by
          rw [hthl]
          exact hRel.no_rtt_cleared.append (NoRttClearLog.nonConn hnc)
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.nonConn hnc)
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock, .owed, .owedLen] ?_ ?_
          · clock_same
            case clockLe => rw [hs'_clk]; exact hclk_le
            case count => rw [hs'_rows]
          · clock_rest
            case clock_lt_far => rw [hs'_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
            case owed_cap_pos => rw [hs'_cap]; exact hRel.clock_inv.owed_cap_pos
            case owed_cap_ok => rw [hs'_cap]; exact hRel.clock_inv.owed_cap_ok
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
              refine ⟨{ ost with replies := ost.replies ++ [.reply arr r_seg bs] }, howed',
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
                  refine ⟨item, .reply arr r_seg bs, hs'_new, ?_, hmatch⟩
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
            deferred_tw_live := fun i row hslot hne hcd => by
              rw [hs'_dat]
              deferred_tw (hRel.host_queue.deferred_tw_live i row ((hslot_iff i row).mp hslot) hne hcd)
            deferred_owed_imp := fun _ => by rw [hs'_len]; omega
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
  exact ⟨hRel', hAt, hOT⟩

/-! ## Shared helper: step `.host he` (no deferred reply) -/

theorem step_host_non_conn_with_rec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he)
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [.host he]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  let r := tcpHostForm config.receive_bytes key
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
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs := by
    rw [hthl]
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]; exact hrec_r nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          simp at hle; omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi; rw [List.take_left]
        exact hevok cs ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ hrows
    · constructor
      · intro i nm x hi hop j hj x'
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnc nm x hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj hlt)]
        exact hopen_ok.1 i nm x hi hop j hj x'
      · intro i t0 aw la hi
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnot_ref t0 aw la hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hopen_ok.2 i t0 aw la hi
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]; exact huniq_tcb i nm₁ nm₂ p hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc nm₁, recordAt_snoc_non_conn cs _ he hnc nm₂]
        have h1 := huniq_tcb (toHostLog l).length nm₁ nm₂ p hne; rwa [List.take_length] at h1
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      have hlt : i < (toHostLog l).length := by
        by_contra hge
        have hle : i < (toHostLog l ++ [he]).length := by
          by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
        simp at hle; have heq : i = (toHostLog l).length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; exact hnc nm x hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      exact hact_open i nm x t0 la b0 r0 p hi hx hp nm' hne
    · intro i n1 n2 aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]
        exact hlisU i n1 n2 aw1 aw2 hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc n1, recordAt_snoc_non_conn cs _ he hnc n2]
        have h1 := hlisU (toHostLog l).length n1 n2 aw1 aw2 hne
        rwa [List.take_length] at h1
    · intro n hn idx c hget hend hns
      rw [names_snoc_non_conn _ he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at hbe
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; rw [htime] at htb; cases htb
      exact hhost_le a ha ta hta
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [CallsEv.host he]) := by
    apply unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
    intro e member ti err equal
    rw [List.mem_singleton] at member
    subst e
    cases equal
  have hKept' : Kept r tcpReading (l ++ [CallsEv.host he]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]; simpa using hbelow
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]; simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]; exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]; exact forall₂_append hRel.kept.down (by simpa using hdown)
  have hrm_mp : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrm_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s1 cs (l ++ [.host he]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s1 (l ++ [.host he]) nm inc := fun nm inc ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, h1, h2, h3, hrm_mp _ _ _ h4⟩
  have assembled : RowsInv mem laws config key s1 cs (l ++ [.host he]) ∧
      NotBeforeInv mem laws s1 cs (l ++ [.host he]) ∧ DueInv mem laws s1 cs (l ++ [.host he]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        (hrows.keep (fun i g hmem => (by rwa [hnames] at hmem))
        { count_ok := hrows.count_ok
          cold_mask_sound := hrows.cold_mask_sound, live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report, est_fin_none := hrows.est_fin_none, est_recv_fin := hrows.est_recv_fin
          rx_shift_eq := hrows.rx_shift_eq
          retrans_limits_wf := hrows.retrans_limits_wf, syn_una_iss_sync := hrows.syn_una_iss_sync
          ts_offset_sync := hrows.ts_offset_sync, receive_shift_sync := hrows.receive_shift_sync
          pre_sync_clean := hrows.pre_sync_clean, send_max_le_buf := hrows.send_max_le_buf
          listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [← hnames])
          reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [← hnames])
          all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [← hnames])
          slot_wf := fun i row hslot => by
            have hwf := hrows.slot_wf i row hslot
            refine { hwf with
                listener := ?_
                connected := ?_ }
            · intro hlis; obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
              exact ⟨hwk, inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
            · intro hft
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrm, hpos⟩ := hwf.connected hft
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, hrest, -⟩ :=
              hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, hrest, TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
              hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat)⟩
          unique_tcb := hrows.unique_tcb, unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) })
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
        { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
          active_open_syn_due := fun i row inc ha hss hnx =>
            (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s1]; omega)⟩)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b,
                hdef.imp (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he'))
                  (fun hle => by dsimp only [s1]; omega)⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (h3.of_frame (le_refl _) id (by dsimp only [s1]; omega)))
          unacked_retransmit_armed := fun i row inc ha hlt => by
            rcases hdue.unacked_retransmit_armed i row inc (hact_mp i row inc ha) hlt with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (h2.of_frame (le_refl _) id (by dsimp only [s1]; omega)))
            · exact Or.inr (Or.inr h3)
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | hrt_zwp | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (a3.of_frame (le_refl _) id (by dsimp only [s1]; omega))))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (a3.of_frame (le_refl _) id (by dsimp only [s1]; omega)))
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hq => by
            rcases hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hq with a1 | a2 | a3 | a4
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (Or.inl a3))
            · exact Or.inr (Or.inr (Or.inr (by dsimp only [s1]; omega)))
          unsent_progress := fun i row inc ha hft hns hlen hum => by
            rcases hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen hum with a1 | a2 | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i row inc ha => hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hRel1 : TcpTopRel mem laws config key s1 (l ++ [.host he]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn hnc)
        no_rtt_cleared := by
          rw [hthl]
          exact hRel.no_rtt_cleared.append (NoRttClearLog.nonConn hnc)
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.nonConn hnc)
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock] ?_ ?_
          · clock_same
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
          { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_row_logged := fun i row hslot hne hcd =>
              List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot hne hcd)
            deferred_tw_live := fun i row hslot hne hcd =>
              (hRel.host_queue.deferred_tw_live i row hslot hne hcd)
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
  exact ⟨hRel1, hAt, hOT⟩

end TcpLayerTopHandshakeArriveDispatch
