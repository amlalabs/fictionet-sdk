import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.HostReadsSnocConnDataUser
import TcpLayer.Lemmas.Data.User.Helpers.IdleLater
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Late.AnsweredKept
import TcpLayer.Lemmas.Late.Window.RowShut

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataRfc
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Shared host-step preservation for live `call_send` and `call_receive`
(both `Ok` and `Refused` branches), returning `Allowed`, all 4 `TcpTopInv`
components (`ClockInv`, `HostQueueInv`, `HostReads`, `RowsInv`, `NotBeforeInv`,
`DueInv`), and `OnTime`. -/
theorem live_dataUser_step_invs
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (hclock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hqueue : HostQueueInv mem laws s l)
    (unmatched : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (pathOk : LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    (now now1 : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (row row' : conn.Conn Bf Rn) (init : List (Inc Msg)) (last : Inc Msg)
    (e : Entry Msg)
    (he : IsDataUserEntry e)
    (hnow1 : now1.val = max (callTime now) s.clock.val)
    (ht_e : e.time = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hslot : SlotSome mem s nm.row row)
    (hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hcs_nm : cs (tcpNameId nm) = init ++ [last])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row last)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row'))
    (hr_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hr_hold_end : row'.ecn.hold_end = row.ecn.hold_end := by first | rfl | assumption)
    (hr_state : row'.state = row.state)
    (hr_owner : row'.orphaned = row.orphaned)
    (hr_gen : row'.generation = row.generation)
    (hr_ends : row'.ends = row.ends)
    (hr_bound : row'.bound = row.bound)
    (hr_agreed : row'.agreed = row.agreed)
    (hr_ts_offset : row'.send_cold.ts_offset = row.send_cold.ts_offset)
    (hr_timers : row'.timers = { row.timers with idle := row'.timers.idle, wake := row'.timers.wake })
    (hr_tw_at_far : row'.tw_at_far = row.tw_at_far)
    (hr_settings : row'.settings = row.settings)
    (hr_reset : row'.reset = row.reset)
    (hr_reports : row'.reports = row.reports)
    (hr_retrans : row'.retrans = row.retrans)
    (hr_reopen : row'.reopen = row.reopen)
    (hr_idle : TcpLayerTopDataUser.IdleLater row row')
    (hr_ut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hr_ka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hr_probes : row'.probes_unanswered = row.probes_unanswered)
    (hr_now : row.now.val ≤ row'.now.val) (hr_now_le : row'.now.val ≤ now1.val)
    (hr_def : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hr_owes : row.owes = true → row'.owes = true)
    (hr_ack : row.ack_owed = true → row'.ack_owed = true)
    (hr_iss : row'.send.iss = row.send.iss)
    (hr_una : row'.send.una = row.send.una)
    (hr_next : row'.send.next = row.send.next)
    (hr_max : row'.send.max = row.send.max)
    (hr_taken : row'.send.taken = row.send.taken)
    (hr_edge : row'.send.edge = row.send.edge)
    (hr_isn : row'.incarnation.isn = row.incarnation.isn)
    (hr_chosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at)
    (hr_fin : row'.send.fin = row.send.fin)
    (hr_rto : row'.rtt.rto = row.rtt.rto)
    (hr_idle_exact :
      row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
      (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
      (row'.idle = conn.Idle.Off →
        row'.keep_alive_at = seq.FAR ∧
        row'.user_timeout_at = seq.FAR ∧
        row'.keep_alive_owed = conn.KeepAlive.No) ∧
      (row'.idle = conn.Idle.On →
        row'.keep_alive_at.val = keepAliveDeadline row' ∧
        row'.user_timeout_at.val = userTimeoutDeadline row'))
    (hr_ka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hr_ka_from : row'.keep_alive_from = row.keep_alive_from)
    (hr_lka : row'.last_keep_alive = row.last_keep_alive)
    (hr_active : row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer)
    (hr_lh : row'.last_heard = row.last_heard := by rfl)
    (hr_rtt_min : 1000 ≤ row'.rtt_config.minimum.val ∧
      row'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 })
    (hr_sbuf_le : row.send_buffer.len.val ≤ row'.send_buffer.len.val)
    (hr_text : row'.send_buffer.len = row.send_buffer.len ∨ row'.owes = true)
    (hr_sent : WaitQuiet e ∨ row'.owes = true)
    (hr_max_window : row'.send.max_window = row.send.max_window)
    (hr_ts_bytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (hr_ts_bytes_at : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (hr_window : row'.send.window = row.send.window)
    (hr_answered : row'.probe_answered = row.probe_answered)
    (hr_rxt : row'.send_cold.rxt = row.send_cold.rxt)
    (hr_resend : row'.resend = row.resend)
    (hr_room : row'.send_buffer.len = row.send_buffer.len ∨ (HasFourTuple row.state ∧ row.send.fin = .None))
    (hr_zwp : 0 < row'.send_buffer.len.val → 0 < row.send_buffer.len.val ∨ row'.owes = true)
    (hr_cold : ColdMaskSound row')
    (hr_rxsh : tcpShiftFor row'.recv_buffer.size.val =
      tcpShiftFor (config.places (slotRecordId nm.row row)).receive_bytes.val)
    (hr_rbuf_cap : row'.recv_buffer.size.val =
      row.recv_buffer.size.val)
    (hr_presync :
      (row'.state = .Closed →
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .Listen →
        row'.send.fin = conn.Fin.None ∧ row'.recv.fin = false ∧
        row'.recv_buffer.len = 0#usize ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .SynSent →
        row'.recv.fin = false ∧ row'.recv_buffer.len = 0#usize ∧
        row'.send.max.val ≤ row'.send.iss.val + 1 ∧
        row'.agreed.receive_shift.val = tcpShiftFor (config.places (slotRecordId nm.row row)).receive_bytes.val ∧
        row'.early.len = 0#usize))
    (hr_estfin : row'.state = .Established → row'.recv.fin = false)
    (hr_maxbuf : HasFourTuple row'.state →
      row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
        (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened
        (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
        (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (cookie := last.own.any Ev.isRebuilt))
    (hr_match' :
      let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row'
        { last with own := last.own ++ [.entry e] })
    (hr_slot_wf' :
      RowSlotWfWith laws (config.places (slotRecordId nm.row row)) (row'.generation.val > 0) row')
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hr_places : TcpLayerTopStart.placesOf laws row' = TcpLayerTopStart.placesOf laws row := by first | rfl | assumption)
    (hr_next_rtt : row'.next_rtt_config = row.next_rtt_config := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption)
    (hr_first : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by
      first | rfl | assumption)
    (hr_ack_syn : row.state = .SynReceived → row'.ack_owed = row.ack_owed := by
      first | exact fun _ => rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)
    let cs' : Nat → List (Inc Msg) := fun n =>
      if n = tcpNameId nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    r.Allowed (l ++ [ev]) ∧
    ClockInv mem laws config key cookieKey deviceMtu s' (l ++ [ev]) ∧
    HostQueueInv mem laws s' (l ++ [ev]) ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) ∧
    NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
    DueInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
    OnTime r l [ev] t t := by
  intro r t ev cs'
  let hev : HostEv Msg := .conn (tcpNameId nm) ⟨none, none, .entry e⟩
  let last' : Inc Msg := { last with own := last.own ++ [.entry e] }
  have ht_eq : now1.val = t := by rw [hnow1, hclock.clock_eq]; rfl
  have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [hev] := by
    rw [toHostLog_append]; rfl
  have hr_probing (on : TcpEffect.probing row = true) : TcpEffect.probing row' = true := by
    obtain ⟨shut, idle, acked, waits⟩ := TcpEffect.probing_iff_waits.mp on
    refine TcpEffect.probing_iff_waits.mpr ⟨hr_window.trans shut, hr_max.trans (idle.trans hr_una.symm), ?_,
      waits.mono hr_sbuf_le ?_ hr_fin fun at_ _ before => ?_⟩
    · change row'.send.iss.val < row'.send.una.val
      rw [hr_iss, hr_una]
      exact acked
    · change row'.send.next.val - row'.send.una.val ≤ _
      rw [hr_next, hr_una]
    · change row'.send.next.val ≤ _
      rw [hr_next]
      exact before
  have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId; rw [hgen]
  have hrec_id' : slotRecordId nm.row row' = tcpNameId nm := by
    unfold slotRecordId; rw [hr_gen, hgen]
  have place := hrec_id'.trans hrec_id.symm
  have hproto_last' : last'.proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]; exact proj_snoc_dataUser _ he
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [hto_snoc, names_append]
    simp only [hev, names, List.mem_append, List.mem_singleton]
    exact ⟨fun hor => hor.elim id (fun heq => heq ▸ hmatch0.in_names), Or.inl⟩
  have hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [hto_snoc]
    have hlast_inc_ok : last'.Ok (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
        (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) := by
      obtain ⟨net, hnet, hsh, _⟩ :=
        (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hcs_nm]; simp)
      refine ⟨net, hnet, fun ev0 hev0 => ?_, ?_⟩
      · simp only [last', List.mem_append, List.mem_singleton] at hev0
        rcases hev0 with h0 | rfl
        · exact hsh ev0 h0
        · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · show EndpointTraceUntimed _ _ _ _ _ last.agreed
          (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last)
          ((last.own ++ [Ev.entry e]).any Ev.isRebuilt)
        rw [← List.append_assoc, entries_snoc_entry]
        exact (hlast_ok net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
    refine hostReads_snoc_conn_dataUser he hreads hmatch0.in_names hcs_nm ?_ ?_ hlast_inc_ok hrows.handOffs_complete
    · intro e0 he0 te hte
      have h1 := hclock.host_time_le e0 he0 te hte
      have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
      rw [h2, hnow1]; omega
    · intro hend
      rw [hmatch0.not_ended] at hend
      cases hend
  have hnd' : NonDecreasing (l ++ [ev]) := by
    refine nonDecreasing_snoc (t := t) hclock.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte) ?_
    intro te hte
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Option.some.injEq] at hte
    exact hte.symm.trans ht_e
  have hlat' : r.latest (l ++ [ev]) = t :=
    latest_snoc_at (latest_le_clock l now) (by simp only [ev, CallsEv.time, HostEv.time, Ev.time, ht_e]; rfl)
  have hnod_hev : noDeferredReply hev = true := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hqueue.owed_match
  obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hqueue.pending_reports_match
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 →
      (i = nm.row ∧ row' = r0) ∨ (i ≠ nm.row ∧ SlotSome mem s i r0) := by
    intro i r0 hs'
    rw [slotSome_update_iff hcnt hother hat] at hs'
    rcases hs' with ⟨rfl, rfl, _⟩ | ⟨hne, hs⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne, hs⟩
  have hslot_at' : SlotSome mem s' nm.row row' := by
    obtain ⟨n, hc, hlt, _⟩ := hslot
    exact ⟨n, by rw [hcnt]; exact hc, hlt, hat⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 →
      (i = nm.row ∧ r0 = row ∧ SlotSome mem s' nm.row row') ∨
      (i ≠ nm.row ∧ SlotSome mem s' i r0) := by
    intro i r0 hs
    by_cases heq : i = nm.row
    · subst heq
      obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
      rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, hslot_at'⟩
    · obtain ⟨n, hc, hlt, hr⟩ := hs
      exact Or.inr ⟨heq, n, by rw [hcnt]; exact hc, hlt, by rw [hother i heq]; exact hr⟩
  have hnow_le' := hr_now_le
  have hnow_mono := hr_now
  have clockLe : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hnow1]
    exact Nat.le_max_right _ _
  have blocked {clock : U64} (held : TcpLayerTopStreamResendGate.R2Blocked row clock) :
      TcpLayerTopStreamResendGate.R2Blocked row' clock :=
    held.frame_fields hr_una hr_iss hr_window hr_answered
      hr_max (congrArg (·.probe_since) hr_retrans) (congrArg (·.retry_since) hr_retrans)
      (congrArg (·.r2_syn_ms) hr_retrans) (congrArg (·.retransmissions) hr_retrans) (congrArg (·.r2_ms) hr_settings)
  have carryRto (old : RtoProgressClock row s.clock) : RtoProgressClock row' s'.clock :=
    old.of_frame (by rw [hr_rto]) (fun hold => hr_hold.trans hold) clockLe
  have hclock' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ [ev]) := by
    refine hclock.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case resets =>
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> log_owes_kept
    · clock_rest
      case non_decreasing => exact hnd'
      case clock_eq => rw [hclk, ht_eq, hlat']
      case clock_lt_far => rw [hclk, hnow1]; exact hclock.call_max_lt_far now
      case host_time_le =>
        intro e0 he0 ta hta
        rw [hto_snoc, List.mem_append, List.mem_singleton] at he0
        rcases he0 with he0 | rfl
        · have := hclock.host_time_le e0 he0 ta hta; rw [hclk, hnow1]; omega
        · simp only [hev, HostEv.time, Ev.time, Option.some.injEq] at hta
          have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
          rw [← hta, h2, hclk]
      case row_now_le =>
        intro i r0 hs'
        rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
        · rw [hclk]; exact hnow_le'
        · have := hclock.row_now_le i r0 hs; rw [hclk, hnow1]; omega
      case row_ecn_hold_clock =>
        intro i r0 hs'
        rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
        · exact (hclock.row_ecn_hold_clock nm.row row hslot).of_frame hr_state
            (fun hold => hr_hold ▸ hold) (congrArg (·.retransmit) hr_timers) clockLe
            (fun _ => hr_hold_end) hr_now
        · exact (hclock.row_ecn_hold_clock i r0 hs).clock_mono clockLe
      case row_fresh_isn =>
        intro i r0 hs'
        rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
        · exact (hclock.row_fresh_isn nm.row row hslot).of_parts
            (congrArg conn.ReopenState.from_tw hr_reopen) hr_isn hr_state hr_max hr_iss hr_ends hr_chosen clockLe
        · exact (hclock.row_fresh_isn i r0 hs).clock_mono clockLe
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) := by
    refine ⟨⟨ost, owedState_snoc_host host hnod_hev, by rw [hlen]; exact hlen_o,
        by rw [howed, hlen, hstart]; exact hrep_o, hnod_o, ?_, ?_⟩,
      ?_, ?_, ?_, by rw [hdm, hlen, hda]; exact hqueue.deferred_owed_imp,
      by rw [hdm]; exact hqueue.deferred_mask_bits,
      fun h0 => by rw [hda]; exact hqueue.deferred_at_far (hdm ▸ h0),
      ?_, ?_, ⟨prs, pendingReports_snoc_host hprs, hnod_p, ?_, ?_⟩⟩
    · intro nm' entry hmem
      obtain ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hnm, hrst, hmat⟩ := hab_l nm' entry hmem
      rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
      · subst hieq; subst hreq
        exact ⟨nm.row, row', ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs',
          by rw [hrec_id', ← hrec_id]; exact hnm,
          by rw [hr_reset]; exact hrst, hmat⟩
      · exact ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
    · intro i r0 ends seqNo tos hop ts_p ts_v ts_e hs' hrst
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact hab_r nm.row row ends seqNo tos hop ts_p ts_v ts_e hslot (hr_reset ▸ hrst)
      · exact hab_r i r0 ends seqNo tos hop ts_p ts_v ts_e hs hrst
    · rintro ⟨i, r0, hs', hne, hdef⟩
      rw [hdm]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        exact hqueue.deferred_rows_sync ⟨nm.row, row, hslot, hr_state ▸ hne, hr_def ▸ hdef⟩
      · exact hqueue.deferred_rows_sync ⟨i, r0, hs, hne, hdef⟩
    · intro i r0 hs' hne hdef
      rw [hda]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact List.mem_append_left _ (hqueue.deferred_row_logged nm.row row hslot (hr_state ▸ hne) (hr_def ▸ hdef))
      · exact List.mem_append_left _ (hqueue.deferred_row_logged i r0 hs hne hdef)
    · intro i r0 hs' hne hdef
      rw [hda]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        exact (hqueue.deferred_timers nm.row row hslot (hr_state ▸ hne) (hr_def ▸ hdef)).frame
          hr_state (by rw [hr_timers]) hr_tw_at_far (by rw [hr_timers])
          (by rw [hr_una, hr_max, hr_retrans]; exact id)
          fun past => TcpLayerLate.probePast_queued past hreads (hcs_nm ▸ List.mem_append_right _ List.mem_cons_self)
            hmatch0 (hrows.slot_wf nm.row row hslot).connected
            (hdue.window_waits nm.row row last ⟨hslot, hne_cl, by rw [hrec_id, hcs_nm, List.getLast?_concat], hrec_id ▸ hmatch0⟩)
            hr_state hr_window hr_max hr_una hr_iss hr_retrans (by simp only [TcpEffect.rtoMs]; rw [hr_rto]) (by rw [hr_timers])
      · exact hqueue.deferred_timers i r0 hs hne hdef
    · intro hrf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_reports]; exact hqueue.reports_owed_sound (hrep ▸ hrf) nm.row row hslot
      · exact hqueue.reports_owed_sound (hrep ▸ hrf) i r0 hs
    · intro hadvf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_retrans]; exact hqueue.advice_owed_sound (hadv ▸ hadvf) nm.row row hslot
      · exact hqueue.advice_owed_sound (hadv ▸ hadvf) i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports],
            hr_reports]
        exact hpend_p nm.row row hslot
      · exact hpend_p i r0 hs
    · intro nm' rep
      rw [hmem_p nm' rep]
      constructor
      · rintro ⟨i, r0, hs, hnm, hmem⟩
        rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
        · rw [hieq, hreq] at hnm; rw [hreq] at hmem
          exact ⟨nm.row, row', hs', by rw [hrec_id', ← hrec_id]; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]]; exact hmem⟩
        · exact ⟨i, r0, hs', hnm, hmem⟩
      · rintro ⟨i, r0, hs', hnm, hmem⟩
        rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
        · rw [hieq, ← hreq] at hnm; rw [← hreq] at hmem
          exact ⟨nm.row, row, hslot, by rw [hrec_id, ← hrec_id']; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]] at hmem; exact hmem⟩
        · exact ⟨i, r0, hs, hnm, hmem⟩
  -- Helper: `RowMatchesInc` preservation for untouched slots `i ≠ nm.row`
  have hother_id_ne : ∀ (i : Usize) (r0 : conn.Conn Bf Rn), i ≠ nm.row → slotRecordId i r0 ≠ tcpNameId nm := by
    intro i r0 hne heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) = nm :=
      tcpNameId_inj heq
    exact hne (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  have hmatch_other : ∀ i r0 inc, i ≠ nm.row →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i r0) r0 inc := by
    intro i r0 inc hne hm
    refine { hm with
      in_names := (hnames_eq _).mpr hm.in_names
      listen_sync := fun hst => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hst
        have hsub_eq : subLog (slotRecordId i r0) (toHostLog (l ++ [ev])) = subLog (slotRecordId i r0) (toHostLog l) := by
          rw [hto_snoc, TcpLayerTopRecoverable.subLog_append]
          have hne_id : tcpNameId nm ≠ slotRecordId i r0 := (hother_id_ne i r0 hne).symm
          simp [subLog, hev, hne_id]
        refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
        rw [hto_snoc, awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
          ⟨none, none, .entry e⟩
          (by rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)]
        exact h4
      passive_binding_sync := by
        have hno : (Ev.entry e).isOpen = false := by
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simpa only [hto_snoc, hev,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry e⟩ hno] using hm.passive_binding_sync
      syn_recv_listen_carried := fun hst hop => by
        have hno : (Ev.entry e).isOpen = false := by
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simpa only [hto_snoc, hev,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry e⟩ hno] using hm.syn_recv_listen_carried hst hop }
  have hreop_clean' : ∀ nm' ∈ names (toHostLog (l ++ [ev])), ∀ inc ∈ cs' nm',
      ∀ y m, (inc.start = .reopened ∧
        inc.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm' hnm' inc hinc y m hcar
    have hnm_l := (hnames_eq nm').mp hnm'
    by_cases heq : nm' = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.reopen_no_syn_data _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m hcar
      · exact hrows.reopen_no_syn_data _ hnm_l last (by rw [hcs_nm]; simp) y m hcar
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.reopen_no_syn_data _ hnm_l inc hinc y m hcar
  have hlisten_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])),
      Uniq.AllListenStartClean (cs' n) := by
    intro n hn inc hinc hx
    have hn_old := (hnames_eq n).mp hn
    by_cases heq : n = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.listen_start_clean _ hn_old inc
          (by rw [hcs_nm]; exact List.mem_append_left _ hp) hx
      · have hstart : nextStart last'.toConn = nextStart last.toConn := by
          have hproto : last'.toConn.proto = last.toConn.proto := hproto_last'
          unfold nextStart
          rw [hproto]
        have hprefix := Uniq.startPrefix_proj_protoRel (a₁ := last'.agreed) (a₂ := last.agreed)
          (l₁ := last'.log) (l₂ := last.log) (Or.inl hproto_last')
        rw [hprefix]
        exact hrows.listen_start_clean _ hn_old last (by rw [hcs_nm]; simp) (hstart ▸ hx)
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.listen_start_clean _ hn_old inc hinc hx
  have hact_back : ∀ i r0 inc', ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) i r0 inc' →
      (i = nm.row ∧ r0 = row' ∧ inc' = last' ∧ ActiveRowInc deviceMtu mem laws s cs l nm.row row last) ∨
      (i ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc') := by
    intro i r0 inc' ⟨hs', hne0, hgl', hm'⟩
    rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
    · have hinc_eq : inc' = last' := by
        rw [hrec_id'] at hgl'; simp [cs', last'] at hgl'; exact hgl'.symm
      subst hinc_eq
      left
      refine ⟨rfl, rfl, rfl, hslot, hne_cl, by rw [hrec_id, hcs_nm]; simp, by rw [hrec_id]; exact hmatch0⟩
    · right
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
        simp [cs', hother_id_ne i r0 hne]
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc' := by rw [← hcs_eq]; exact hgl'
      -- Recover `RowMatchesInc` at `l` from `hrows.slot_wf`
      have hwf := hrows.slot_wf i r0 hs
      have hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc' := by
        cases hst : r0.state with
        | Closed => exact absurd hst hne0
        | Listen =>
          obtain ⟨_, inc0, hgl0, hm0, _⟩ := hwf.listener hst
          rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst]
          obtain ⟨inc0, hgl0, hm0, _⟩ := (hrows.connected hs hft).matched
          rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
      exact ⟨hne, hs, hne0, hgl, hm⟩
  have hrec := hreads.1 (tcpNameId nm) hmatch0.in_names
  have length : (subLog (tcpNameId nm) (toHostLog l)).length =
      TcpLayerTopRecoverable.total init + last.own.length := by
    have flattened := congrArg List.length hrec.ownEvents
    rw [hcs_nm] at flattened
    simpa [TcpLayerTopRecoverable.total] using flattened
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key :=
    TcpLayerTopRecoverable.current_key_csSnoc_prefix hcs_nm length (.entry e) i n
  have ordinary : ∀ n x u, HostEv.conn n x ∈ [hev] → x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    exact fun same => isDataUserEntry_not_wire he (.closed u .handOff) (Ev.entry.inj same)
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ [ev])) :=
    hto_snoc.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows.handOffs_complete ordinary
  have priorEnded : ∀ c ∈ init, ended c.proto = true :=
    Uniq.ended_of_mem_init_linked init last (by rw [← hcs_nm]; exact hrec.2.1)
  have onlyOld : last ∉ init := fun member =>
    Bool.false_ne_true (hmatch0.not_ended.symm.trans (priorEnded last member))
  have onlyNew : last' ∉ init := fun member =>
    Bool.false_ne_true ((show ended last'.proto = false by rw [hproto_last']; exact hmatch0.not_ended).symm.trans
      (priorEnded last' member))
  have recipient : ∀ i r0 c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) i r0 c →
      r0.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ [ev])) cs' (slotRecordId i r0) c = true := by
    intro i r0 c active reopen
    rw [hto_snoc]
    rcases hact_back i r0 c active with ⟨rfl, rfl, rfl, old⟩ | ⟨different, old⟩
    · rw [hrec_id']
      apply TcpLayerTopRecoverable.hostHandedOff_append_extend_last hcs_nm (by simp [cs', last'])
        onlyOld onlyNew rfl rfl rfl (show last'.own = last.own ++ [.entry e] from rfl) currentFrame
        (fun i n => TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take i)) (currentFrame i n))
      rw [← hrec_id]
      exact hrows.handoff_recipient nm.row row last old (hr_reopen ▸ reopen)
    · have same : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
        simp [cs', hother_id_ne i r0 different]
      rw [hostHandedOff_append_same same
        (fun j donor close t _ got closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hrows.handOffs_complete ordinary j donor close t got closes)
        (fun j n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame j n))
        (fun j _ n _ => congrArg (·.listening)
          (TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take j)) (currentFrame j n)))
        c (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
      exact hrows.handoff_recipient i r0 c old reopen
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ [ev]) := by
    apply TcpLayerTopRecoverable.handoffIsnFloor_append hrows.handoff_isn_floor
      hrows.handOffs_complete hto_snoc ordinary currentFrame
    intro i r0 c active k bound chosen
    rcases hact_back i r0 c active with ⟨rfl, rfl, rfl, old⟩ | ⟨different, old⟩
    · rw [hrec_id', length] at bound
      rw [hrec_id', show cs' (tcpNameId nm) = init ++ [last'] by simp [cs', last'],
        TcpLayerTopRecoverable.incAt_snoc_of_lt init last' k (by simp [last']; omega)] at chosen
      have beyond : ¬ k < TcpLayerTopRecoverable.total init := by
        intro early
        rw [ite_eq_left early] at chosen
        exact onlyNew (incAt_mem init k last' chosen)
      have oldRead : incAt (cs (tcpNameId nm)) k = some last := by
        rw [hcs_nm, TcpLayerTopRecoverable.incAt_snoc_of_lt init last k bound, ite_eq_right beyond]
      exact ⟨nm.row, row, last, old, hrec_id'.trans hrec_id.symm, hr_reopen,
        by rw [hproto_last']; exact id, hrec_id.symm ▸ oldRead⟩
    · rw [show cs' (slotRecordId i r0) = cs (slotRecordId i r0) by
        simp [cs', hother_id_ne i r0 different]] at chosen
      exact ⟨i, r0, c, old, rfl, rfl, id, chosen⟩
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) := by
    refine hrows.keep (gen := hhost_gen) (complete := complete) (recipient := recipient) (floor := floor)
      (paws := hrows.paws_used.last (inc' := last') (fun n => (hnames_eq n).mp) hcs_nm (by simp [cs', last'])
        (fun n ne _ => by simp [cs', ne]) rfl)
      (sends := hrows.sends_covered.quiet (inc' := last') (added := []) (fun n => (hnames_eq n).mp) hcs_nm
        (by simp [cs', last']) (fun n ne _ => by simp [cs', ne]) rfl
        (by rw [hproto_last', List.append_nil]))
      (kept := hrows.timers_kept.records_key currentFrame |>.append)
      (firsts := hrows.first_values.sends (inc' := last') (added := []) (fun n => (hnames_eq n).mp) hcs_nm
        (by simp [cs', last']) (fun n ne _ => by simp [cs', ne]) rfl
        (by rw [hproto_last', List.append_nil])) (fun _ hnm => (hnames_eq _).mp hnm)
      ⟨?_, ?_, hreop_clean', hlisten_clean', ?_, ?_, ?_, hrows.ungiven_places.of_slot hslot hr_places
        (fun i r0 hs' => (hslot_rel i r0 hs').imp_left (.imp_left .symm)), ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hrows.count_ok; exact ⟨n, by rw [hcnt]; exact hc, hle⟩
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [place]
        refine (hrows.rows nm.row row hslot).frame
          [.coldMask, .coldTx, .coldRx, .sendMax, .sendLen, .recvFin, .recvNext, .recvEdge,
            .recvSize, .recvLen, .earlyLen] ?_ ?_
        · row_same <;> simp only [hr_state, hr_reset, hr_reports, hr_fin, hr_retrans, hr_next_rtt,
            hr_una, hr_iss, hr_agreed, hr_ends, hr_ts_offset, hr_active, hr_settings]
        · row_rest
          case coldMaskSound => exact hr_cold
          case estRecvFin => exact hr_estfin
          case rxShiftEq => exact hr_rxsh
          case preSyncClean => exact hr_presync
          case sendMaxLeBuf => exact fun hft => hr_maxbuf hft
      · exact hrows.rows i r0 hs
    · intro nm' hnm' inc hinc hcr
      have hnm_l := (hnames_eq nm').mp hnm'
      by_cases heq : nm' = tcpNameId nm
      · subst heq
        simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
        rcases hinc with hp | rfl
        · exact hrows.all_syns_ws _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · rw [hproto_last'] at hcr ⊢
          exact hrows.all_syns_ws _ hnm_l last (by rw [hcs_nm]; simp) hcr
      · simp only [cs', heq, ↓reduceIte] at hinc
        exact hrows.all_syns_ws _ hnm_l inc hinc hcr
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
      · have hgl_at : (cs' (slotRecordId nm.row row')).getLast? = some last' := by
          rw [hrec_id']
          simp [cs', last']
        rw [← place] at hr_slot_wf'
        exact { hr_slot_wf' with
            listener := fun hst => ⟨(hr_slot_wf'.listener hst).1, last', hgl_at,
              by rw [hrec_id']; exact hr_match', (hr_slot_wf'.listener hst).2⟩
            connected := fun hft => { hr_slot_wf'.connected hft with
              matched := ⟨last', hgl_at, by rw [hrec_id']; exact hr_match',
                (hr_slot_wf'.connected hft).matched⟩ } }
      · have hwf := hrows.slot_wf i r0 hs
        have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne]
        refine { hwf with
            listener := ?_
            connected := ?_ }
        · intro hst
          obtain ⟨hwk, inc, hgl, hm, hg⟩ := hwf.listener hst
          exact ⟨hwk, inc, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc hne hm, hg⟩
        · intro hft
          have hft_wf := hwf.connected hft
          obtain ⟨inc, hgl, hm, hg⟩ := (hrows.connected hs hft).matched
          exact { hft_wf with
              matched := ⟨inc, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc hne hm, hg⟩ }
    · intro nm' hnm' inc hinc hno
      have hnm_l := (hnames_eq nm').mp hnm'
      have hinc_l : inc ∈ cs nm' := by
        by_cases heq : nm' = tcpNameId nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
          rcases hinc with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exfalso
            exact hno ⟨nm.row, row', hslot_at', by rw [hr_state]; exact hne_cl, hrec_id', hr_match'⟩
        · simpa [cs', heq] using hinc
      have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm' inc := by
        rintro ⟨i, r0, hs, hne0, hnm0, hm0⟩
        by_cases hi : i = nm.row
        · subst hi
          obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
          rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
          rw [hrec_id] at hnm0; subst hnm0
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
          rcases hinc with hp | rfl
          · have hlk := (hreads.1 _ hnm_l).2.1
            rw [hcs_nm] at hlk
            have hend_t := linked_init_ended hlk inc hp
            rw [hm0.not_ended] at hend_t; cases hend_t
          · exact hno ⟨nm.row, row', hslot_at', by rw [hr_state]; exact hne_cl, hrec_id', hr_match'⟩
        · exact hno ⟨i, r0, (hslot_fwd i r0 hs).resolve_left (fun h => hi h.1) |>.2,
            hne0, hnm0, by rw [← hnm0]; exact hmatch_other i r0 inc hi (hnm0 ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hrows.closed_inc_ended nm' hnm_l inc hinc_l hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclock' hreads' hreop_clean' hlisten_clean' hnm' hinc hend⟩
    · intro i j r1 r2 hne hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hne
        · rw [hr_ends]; exact hrows.unique_tcb nm.row j row r2 hne hslot h2 (hr_state ▸ hf1) hf2
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · rw [hr_ends]; exact hrows.unique_tcb i nm.row r1 row hne h1 hslot hf1 (hr_state ▸ hf2)
        · exact hrows.unique_tcb i j r1 r2 hne h1 h2 hf1 hf2
    · intro i r0 inc' hact hftw
      rcases hslot_rel i r0 hact.1 with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
      · have hftw0 : row.reopen.from_tw = true := by rw [← hr_reopen]; exact hftw
        have hact0 : ActiveRowInc deviceMtu mem laws s cs l nm.row row last :=
          ⟨hslot, hne_cl, by rw [hrec_id, hcs_nm]; simp, by rw [hrec_id]; exact hmatch0⟩
        have hinc_eq : inc' = last' := by
          have hgl := hact.2.2.1
          rw [hrec_id'] at hgl; simp [cs', last'] at hgl; exact hgl.symm
        subst hinc_eq
        obtain ⟨h1, h2, hbodySeat⟩ :=
          hrows.reopen_saved_sync nm.row row last hact0 hftw0
        have currentState : row'.state = .SynReceived := hr_state.trans h1
        refine ⟨currentState, (hr_match'.syn_recv_passive currentState).mp ?_,
          TcpLayerTopInv.ReopenSeatIss.frame hbodySeat hr_iss (by rw [hr_reopen])
            (fun hd => ⟨hr_isn.trans hd, hr_max⟩)⟩
        change passiveOpen last'.proto = true
        rw [hproto_last']
        exact (hmatch0.syn_recv_passive h1).mpr h2
      · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne]
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc' := by
          rw [← hcs_eq]; exact hact.2.2.1
        have hwf := hrows.slot_wf i r0 hs
        have hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc' := by
          cases hst : r0.state with
          | Closed => exact absurd hst hact.2.1
          | Listen =>
            obtain ⟨_, inc0, hgl0, hm0, _⟩ := hwf.listener hst
            rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst]
            obtain ⟨inc0, hgl0, hm0, _⟩ := (hrows.connected hs hft).matched
            rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
        exact hrows.reopen_saved_sync i r0 inc' ⟨hs, hact.2.1, hgl, hm⟩ hftw
  have hallowed : r.Allowed (l ++ [ev]) :=
    ⟨⟨cs', hreads', hrows'.timers_kept⟩, ⟨ost, owedState_snoc_host host hnod_hev⟩,
     ⟨prs, pendingReports_snoc_host hprs⟩, hnd', unmatchedIcmpOk_append unmatched (by simp [ev]),
     TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      TcpLayerTopDataRelOnTime.lastRulesOk_snoc_dataUser pathOk he⟩
  have hnb' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc' hact hne_far
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · obtain ⟨t_arm, hta, hle⟩ := hnb.rto_floor nm.row row last hact0 (congrArg (·.retransmit) hr_timers ▸ hne_far)
        exact ⟨t_arm, Nat.le_trans hta hnow_mono, by
          rw [hr_timers]
          exact (min_le_min_right _ (Nat.add_le_add_left (rtoFloorOf_mono
          (fun on => hr_hold.trans on) hr_rto) _)).trans hle⟩
      · exact hnb.rto_floor i r0 inc' hact0 hne_far
    · intro i r0 inc' hact hne_far
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · obtain ⟨t_arm, hta, hle⟩ := hnb.persist_floor nm.row row last hact0 (congrArg (·.persist) hr_timers ▸ hne_far)
        exact ⟨t_arm, Nat.le_trans hta hnow_mono, by rw [hr_timers]; exact hle⟩
      · exact hnb.persist_floor i r0 inc' hact0 hne_far
    · intro i r0 inc' hact
      have clock : s.clock.val ≤ s'.clock.val := by rw [hclk, hnow1]; exact Nat.le_max_right _ _
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · intro finite
        rw [hr_max, hr_una, hr_timers]
        exact ((hnb.persist_at_una nm.row row last hact0).clock_mono clock (congrArg (·.persist) hr_timers ▸ finite)).imp_left (.imp_right
          (·.mono hr_sbuf_le (by rw [hr_next, hr_una]) hr_fin fun _ _ => (congrArg UScalar.val hr_next).le.trans))
      · exact (hnb.persist_at_una i r0 inc' hact0).clock_mono clock
    · intro i r0 inc' hact htw
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hr_timers, hr_tw_at_far, hproto_last']; exact hnb.time_wait_exact nm.row row last hact0 (hr_state ▸ htw)
      · exact hnb.time_wait_exact i r0 inc' hact0 htw
    · intro i r0 hs' hne
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_timers, hr_tw_at_far]; exact hnb.time_wait_only nm.row row hslot (by
          simpa only [ClosingTimerInactive, hr_state, hr_owner] using hne)
      · exact hnb.time_wait_only i r0 hs hne
    · intro i r0 hs' hcl
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · have hr_und : TcpEffect.undelivered row' = TcpEffect.undelivered row := by
          unfold TcpEffect.undelivered
          change ((decide (row'.send.max > row'.send.una) ||
            match row'.retrans.first_handoff with | .None => false | .Deferred => true) ||
              (row'.retrans.probe_ms != 0#u64)) = _
          rw [hr_max, hr_una, hr_retrans]
          rfl
        rw [hr_ut_ms, hr_state, hr_und, hr_ka_ms, hr_probes]
        exact hnb.user_timeout_valid nm.row row hslot (hr_idle.user_timeout hcl)
      · exact hnb.user_timeout_valid i r0 hs hcl
    · intro i r0 hs' hne_far
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · obtain ⟨hel, t_arm, hta, hlt⟩ := hnb.idle_positive_and_eligible nm.row row hslot (hr_idle.ran hne_far)
        exact ⟨hr_idle.eligible hne_far hel, t_arm, Nat.le_trans hta hnow_mono, Nat.lt_of_lt_of_le hlt hr_idle.later⟩
      · exact hnb.idle_positive_and_eligible i r0 hs hne_far
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact ⟨hr_idle_exact.1, hr_idle_exact.2.1, hr_idle_exact.2.2.1, hr_idle_exact.2.2.2,
          KaOwedDue.frame (hnb.idle_deadlines_exact nm.row row hslot).2.2.2.2 hr_ka_owed hr_max hr_una
            hr_ka_from hr_ka_ms hr_lka hr_rto hnow_mono hr_probes
            (fun kept ⟨eligible, flight, quiet⟩ => (kept ⟨(congrArg TcpEffect.KeepAliveEligible hr_state).mp eligible, hr_max.symm.trans (flight.trans hr_una),
              Bool.eq_false_iff.mpr fun on => Bool.eq_false_iff.mp quiet (hr_probing on)⟩).imp hr_owes
                (by rw [hr_def]; exact id))⟩
      · exact hnb.idle_deadlines_exact i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_rtt_min
      · exact hnb.rtt_min_floor i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_idle.wake (hnb.timers_wake_eq nm.row row hslot)
      · exact hnb.timers_wake_eq i r0 hs
  have hdue' : DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
    have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
    have hr_rod : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
      rintro (h1 | h2)
      · exact Or.inl (hr_owes h1)
      · exact Or.inr (by rw [hr_def]; exact h2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc' hact how
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at how
        rcases hdue.owed_conn_replies nm.row row last hact0 how with ready | held
        · exact Or.inl (hr_rod ready)
        · exact Or.inr (held.frame_reads clockLe (by rw [hproto_last']) hr_state hr_iss hr_una
            hr_next hr_max hr_first (hr_ack_syn held.2.1)
            (congrArg (·.retry_since) hr_retrans) (congrArg (·.r2_syn_ms) hr_retrans)
            (congrArg (·.retransmissions) hr_retrans) (congrArg (·.retransmit) hr_timers)
            hr_rto (fun held => hr_hold.trans held))
      · exact owedHeld_mono (hdue.owed_conn_replies i r0 inc' hact0 how) clockLe
    · intro i r0 inc' hact hst hnx
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hss : row.send.next = row.send.iss := by
          rw [← hr_next, ← hr_iss]; exact hnx
        rcases hdue.active_open_syn_due nm.row row last hact0 (hr_state ▸ hst) hss with a | ⟨hlt, b | c⟩
        · exact Or.inl (hr_rod a)
        · exact Or.inr ⟨by rw [hr_una, hr_max]; exact hlt, Or.inl (by rw [hr_timers]; exact b)⟩
        · exact Or.inr ⟨by rw [hr_una, hr_max]; exact hlt, Or.inr (by rw [hclk, hnow1, hr_rto]; omega)⟩
      · exact (hdue.active_open_syn_due i r0 inc' hact0 hst hnx).imp id
          (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hclk, hnow1]; omega)⟩)
    · intro i r0 inc' idx rx hact hidx hneeds hno
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at hidx hneeds hno
        obtain ⟨a1, a2, a3, hor⟩ := hdue.ack_deadline_armed nm.row row last idx rx hact0 hidx hneeds hno
        refine ⟨by rw [hr_state]; exact a1, by rw [hr_state]; exact a2, by rw [hr_state]; exact a3, ?_⟩
        rcases hor with ⟨ha, ho⟩ | ⟨ha, hd, hdef⟩ | ⟨ht1, ht2⟩
        · exact Or.inl ⟨hr_ack ha, hr_owes ho⟩
        · exact Or.inr (Or.inl ⟨hr_ack ha, by rw [hr_def]; exact hd,
            hdef.imp (fun hd0 => by rw [hrec_id', ← hrec_id]; exact ackDeferredBelow_mono hsub hd0)
              (fun hle => by rw [hclk, hnow1]; omega)⟩)
        · exact Or.inr (Or.inr ⟨by rw [hr_timers]; exact ht1, by rw [hr_timers]; exact ht2⟩)
      · obtain ⟨a1, a2, a3, hor⟩ := hdue.ack_deadline_armed i r0 inc' idx rx hact0 hidx hneeds hno
        refine ⟨a1, a2, a3, ?_⟩
        rcases hor with a | ⟨b1, b2, hdef⟩ | c
        · exact Or.inl a
        · exact Or.inr (Or.inl ⟨b1, b2, hdef.imp (ackDeferredBelow_mono hsub) (fun hle => by rw [hclk, hnow1]; omega)⟩)
        · exact Or.inr (Or.inr c)
    · intro i r0 inc' t0 hact heo
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at heo
        obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed nm.row row last t0 hact0 heo
        refine ⟨by rw [hr_una, hr_max]; exact h1, ?_⟩
        rcases hor with a | b | c
        · exact Or.inl (hr_rod a)
        · exact Or.inr (Or.inl (by rw [hr_timers]; exact b))
        · exact Or.inr (Or.inr (carryRto c))
      · obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed i r0 inc' t0 hact0 heo
        refine ⟨h1, ?_⟩
        rcases hor with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (c.clock_mono clockLe))
    · intro i r0 inc' hact hlt
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hlt0 : row.send.una.val < row.send.max.val := by rw [← hr_una, ← hr_max]; exact hlt
        rcases hdue.unacked_retransmit_armed nm.row row last hact0 hlt0 with a | b | d
        · exact Or.inl (by rw [hr_timers]; exact a)
        · exact Or.inr (Or.inl (carryRto b))
        · exact Or.inr (Or.inr (by rw [hr_state]; exact d))
      · exact (hdue.unacked_retransmit_armed i r0 inc' hact0 hlt).imp_right
          (fun h => h.imp_left (fun c => c.clock_mono clockLe))
    · intro i r0 inc' hact
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have kept := hdue.window_waits nm.row row last hact0
        have dated : ∀ e' ∈ [e], s.clock.val ≤ e'.time := by
          simp only [List.mem_singleton, forall_eq]
          rw [ht_e]
          exact (Nat.le_max_right _ _).trans (hnow1.symm.trans ht_eq).le
        have added : entries last'.log = entries last.log ++ [e] := by
          change entries (last.carried ++ (last.own ++ [.entry e])) = _
          rw [← List.append_assoc, entries_snoc_entry]; rfl
        have opening := fun opens : r0.state = .SynSent => hr_state.symm.trans opens
        have retransmit : row.timers.retransmit.val ≤ r0.timers.retransmit.val := by rw [hr_timers]
        have put_off : PutOffKept row r0 := .of_same hr_retrans hr_hold (by rw [hr_timers])
        rcases hr_sent with quiet | owes
        · rw [added]
          exact (kept.host hrows (hclock.row_now_le nm.row row hslot) hact0 (by simpa using quiet) dated).of_frame hr_rod
            hr_now (by rw [hr_retrans]) (by simp only [TcpEffect.rtoMs]; rw [hr_rto]) hr_hold (by rw [hr_timers])
            (.inl (by rw [hr_timers])) (by rw [hr_retrans]) (by rw [hr_retrans])
            (by rw [hr_retrans]) (by rw [hr_retrans]) hr_ts_bytes_at (hr_state.trans ·) hr_owes
            (fun opens => ⟨opening opens, .inl (by rw [hr_timers])⟩)
            (stopped := fun ⟨owed, held⟩ => .inl ⟨by rwa [show r0.incarnation.retrans = _ from hr_retrans], blocked held⟩)
            (counts := put_off)
        · by_cases four : HasFourTuple row.state
          · rw [added]
            have segments : ∀ e' ∈ [e], NoSegment e' := by
              rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [NoSegment]
            exact kept.owing owes segments
              (fun e' new => (((hrows.slot_wf nm.row row hslot).connected four).una_since.trans
                (hclock.row_now_le nm.row row hslot)).trans (dated e' new))
              (fun _ timed => .append (segments := segments) <| timed.frame rfl
                { ready := fun _ => .inl owes
                  now := hr_now
                  una_since := by rw [hr_retrans]
                  rto := by simp only [TcpEffect.rtoMs]; rw [hr_rto]
                  hold := .inl ⟨fun on => ⟨hr_hold.trans on, retransmit⟩, .inl retransmit⟩
                  persist := .inl (by rw [hr_timers])
                  ms := by rw [hr_retrans]
                  owed := by rw [hr_retrans]
                  stopped := fun _ => .inr (.inl owes)
                  put_off := put_off })
              hr_now (by rw [hr_retrans])
              (fun held => .inl (held.of_frame (fun on => ⟨hr_hold.trans on, retransmit⟩) (by rw [hr_timers]))) (by rw [hr_timers])
              (by rw [hr_retrans]) (by rw [hr_retrans]) (by rw [hr_retrans]) (by rw [hr_retrans])
              (uncounted := fun _ _ counts => (put_off counts).1)
              hr_ts_bytes_at (hr_state.trans ·) opening
          · refine .of_opening hact.2.2.2 (.inl (hr_state.trans ?_))
              fun opens => by rw [hr_timers]; exact kept.opening (opening opens)
            exact not_not.mp fun listens => four (four_of_live hact0.2.1 listens)
      · exact hdue.window_waits i r0 inc' hact0
    · intro i r0 inc' hact hfq
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rcases hdue.fin_queued_progress nm.row row last hact0 (hr_fin ▸ hfq) with a | b | c | d
        · exact Or.inl (hr_rod a)
        · exact Or.inr (Or.inl (by rw [hr_una, hr_max]; exact b))
        · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs c (by rw [hr_timers]) hr_hold
            (by rw [hr_retrans]) (by rw [hr_timers]))))
        · exact Or.inr (Or.inr (Or.inr (d.trans clockLe)))
      · rcases hdue.fin_queued_progress i r0 inc' hact0 hfq with a | b | c | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1]; omega)))
    · intro i r0 inc' hact hfq heq hempty hfree
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hempty_old : row.send_buffer.len = 0#usize := by
          apply UScalar.eq_of_val_eq
          have hempty_val := congrArg UScalar.val hempty
          have hzero : (0#usize).val = 0 := by decide
          rw [hzero] at hempty_val ⊢
          omega
        exact (hdue.fin_queued_ready nm.row row last hact0 (hr_fin ▸ hfq)
          (by rw [← hr_una, ← hr_max]; exact heq) hempty_old (by rw [← hr_hold]; exact hfree)).imp
          hr_rod (fun shut => by unfold WindowShut; rw [hr_taken, hr_edge, hr_una]; exact shut)
      · exact hdue.fin_queued_ready i r0 inc' hact0 hfq heq hempty hfree
    · intro i r0 inc' hact
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rcases hr_text with same | owes
        · exact (hdue.text_kept nm.row row last hact0).of_frame hr_rod hr_iss hr_una hr_max hr_taken hr_edge
            (by rw [hr_max_window]) same (by rw [hr_agreed]) (by rw [hr_agreed]) hr_ts_bytes hr_ts_bytes_at
            (fun held => hr_hold.trans held) (by rw [hr_timers]) (by rw [hr_state]; exact id)
        · exact .of_ready (Or.inl owes)
      · exact hdue.text_kept i r0 inc' hact0
    · intro i r0 inc' hact
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · refine (hdue.resend_kept nm.row row last hact0).of_frame hr_rod clockLe
          (state := by rw [hr_state]; exact id) (iss := hr_iss) (una := hr_una) (next := hr_next) (max := hr_max)
          (blocked := fun held => .inr (blocked held))
          (answered := TcpLayerLetGo.answered_kept (es := [e]) ?_
            (fun _ => by rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp)
            (by rw [hproto_last']; exact fun _ => id))
          (over := fun early => by rw [hr_ts_bytes_at]; exact early.trans_le hr_now)
          (probe := fun back start shut => ?_) (rxt := by rw [hr_rxt, hr_una]; exact id)
          (stamps := fun behind => ⟨fun four => by rw [hr_ts_bytes_at]; exact (behind.come (hr_state ▸ four)).trans hr_now,
            by rw [hr_ts_bytes_at, hr_una, hr_max, hr_timers]; exact behind.over⟩)
        · show entries (last.carried ++ (last.own ++ [.entry e])) = _
          rw [← List.append_assoc, entries_snoc_entry]
          rfl
        · rw [hr_una, hr_iss] at start
          rw [hr_window, hr_retrans] at shut
          rw [hr_resend]
          refine (back.probe start shut).imp_right fun empty => ?_
          rcases hr_room with same | ⟨four, noFin⟩
          · exact same.trans empty
          have most := hrows.send_max_le_buf nm.row row hslot four
          have order : row.send.iss.val ≤ row.send.una.val := ((hrows.slot_wf nm.row row hslot).connected four).iss_le_una
          have past : row.send.una.val ≠ row.send.iss.val := fun same => start (UScalar.eq_of_val_eq same)
          have out := back.out
          rw [noFin, congrArg UScalar.val empty] at most
          simp only [textStart] at most
          have : (0#usize).val = 0 := rfl
          omega
      · exact (hdue.resend_kept i r0 inc' hact0).mono clockLe
    · intro i r0 inc' hact hft hne hpos heq
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rcases hr_zwp hpos with hpos0 | how'
        · rcases hdue.unsent_progress nm.row row last hact0 (hr_state ▸ hft) (hr_state ▸ hne) hpos0
              (by rw [← hr_una, ← hr_max]; exact heq) with a | b | c
          · exact Or.inl (hr_rod a)
          · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs b (by rw [hr_timers]) hr_hold
              (by rw [hr_retrans]) (by rw [hr_timers])))
          · exact Or.inr (Or.inr (c.trans clockLe))
        · exact Or.inl (Or.inl how')
      · rcases hdue.unsent_progress i r0 inc' hact0 hft hne hpos heq with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · intro i r0 hs' hrst
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_owes (hdue.pending_reset_tracked nm.row row hslot (hr_reset ▸ hrst))
      · exact hdue.pending_reset_tracked i r0 hs hrst
    · intro i r0 inc' hact hnp
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · exfalso
        exact hnp (by
          show NoPendingEndpointObligations tcpEndpointConfig last.agreed
            (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
            ((last.own ++ [Ev.entry e]).any Ev.isRebuilt)
          rw [← List.append_assoc, entries_snoc_entry]
          exact_flag (noPending_snoc_dataUser he hmatch0.no_pending_obl))
      · rw [hrep]; exact hdue.pending_report_pullable i r0 inc' hact0 hnp
  have hontime' : OnTime r l [ev] t t :=
    onTime_snoc_dataUser_step he ht_e hmatch0.in_names hcs_nm hclock hreads hrows
      hmatch0.not_ended hclock' hqueue' hreads' hrows'
  exact ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hontime'⟩

end TcpLayerTopDataUserHelpers
