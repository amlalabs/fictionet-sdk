import TcpLayerTopStreamClosed
import TcpLayerTopHandshakeSynRecvToListen

/-! # A passive SYN-RECEIVED back to LISTEN: the LISTEN row matches the next log

RFC 9293 §3.10.7.4: "If this connection was initiated with a passive OPEN
(i.e., came from the LISTEN state), then return this connection to LISTEN
state and return." `arrive.Conn.listen_again` (`arrive.rs`) puts the row back
in LISTEN on its port with its buffers empty, its timers off and its settings
kept; `listenRow` is that row (`listen_again_spec`). The record's next log is
`listenNext`: the LISTEN log before the SYN, with the listener settings made
since (`listenCarried`).

* `lastCall_listenCarried`: a user call the log looks up that is a listener
  setting reads the same on what the next log carries as on the whole log;
  the settings `nagleOn` … `ttlNow` follow.
* `listenRow_match`: the LISTEN row matches the next log (`RowMatchesInc`),
  from the SYN-RECEIVED row's match.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvToListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextListen

/-! ## Settings on what the next log carries -/

theorem lastCall_append {M α : Type} (xs ys : List (Entry M)) (f : UserCall → Option α) :
    lastCall (xs ++ ys) f = (lastCall ys f).or (lastCall xs f) := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.head?_append]

/-- What a return to LISTEN keeps of the events after the LISTEN log: the
listener settings. -/
def keepSetting {M : Type} : Ev M → Bool
  | .entry (.user _ c) => isListenerSetting c
  | _ => false

theorem listenCarried_eq {M : Type} (a : Agreed) (l : List (Ev M)) :
    listenCarried a l = startPrefix a l ++ (l.drop (startPrefix a l).length).filter keepSetting := by
  unfold listenCarried
  dsimp only
  congr 2

theorem lastCall_entries_filter {M α : Type} (l : List (Ev M)) (f : UserCall → Option α)
    (hf : ∀ c, isListenerSetting c = false → f c = none) :
    lastCall (entries (l.filter keepSetting)) f = lastCall (entries l) f := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    have hcons : ∀ (ys : List (Ev M)), entries (e :: ys) = entries [e] ++ entries ys := by
      intro ys
      rw [show e :: ys = [e] ++ ys from rfl, Uniq.entries_append]
    by_cases hk : keepSetting e = true
    · rw [List.filter_cons_of_pos hk, hcons (rest.filter keepSetting), hcons rest,
        lastCall_append, lastCall_append, ih]
    · rw [List.filter_cons_of_neg hk, hcons rest, lastCall_append, ← ih]
      have hnone : lastCall (entries [e]) f = none := by
        cases e with
        | entry en =>
          cases en with
          | user t c =>
            have hc : isListenerSetting c = false := by simpa [keepSetting] using hk
            simp [entries, lastCall, hf c hc]
          | _ => simp [entries, lastCall]
        | dropped => simp [entries, lastCall]
        | reset => simp [entries, lastCall]
      rw [hnone]
      simp

/-- A listener setting reads the same on what the next log after a return to
LISTEN carries as on the whole log. -/
theorem lastCall_listenCarried {M α : Type} (a : Agreed) (l : List (Ev M)) (f : UserCall → Option α)
    (hf : ∀ c, isListenerSetting c = false → f c = none) :
    lastCall (entries (listenCarried a l)) f = lastCall (entries l) f := by
  rw [listenCarried_eq]
  obtain ⟨k, hk⟩ : ∃ k, startPrefix a l = l.take k := ⟨_, rfl⟩
  rw [hk]
  have hdrop : l.drop (l.take k).length = l.drop k := by
    rw [List.length_take]
    rcases Nat.le_total k l.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_of_length_le h, List.drop_of_length_le (Nat.le_refl _)]
  rw [hdrop]
  conv_rhs => rw [← List.take_append_drop k l]
  rw [Uniq.entries_append, Uniq.entries_append, lastCall_append, lastCall_append,
    lastCall_entries_filter _ f hf]

theorem nagleOn_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    nagleOn cfg (entries (listenCarried a l)) = nagleOn cfg (entries l) := by
  unfold nagleOn
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem cubicOn_listenCarried {M : Type} (a : Agreed) (l : List (Ev M)) :
    cubicOn (entries (listenCarried a l)) = cubicOn (entries l) := by
  unfold cubicOn
  rw [listenCarried_read ({} : Settings) a l]

theorem r2Now_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    r2Now cfg (entries (listenCarried a l)) = r2Now cfg (entries l) := by
  unfold r2Now
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem userTimeoutNow_listenCarried {M : Type} (a : Agreed) (l : List (Ev M)) :
    userTimeoutNow (entries (listenCarried a l)) = userTimeoutNow (entries l) := by
  unfold userTimeoutNow
  rw [listenCarried_read ({} : Settings) a l]

theorem keepAliveNow_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    keepAliveNow cfg (entries (listenCarried a l)) = keepAliveNow cfg (entries l) := by
  unfold keepAliveNow
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem reportsOn_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    reportsOn cfg (entries (listenCarried a l)) = reportsOn cfg (entries l) := by
  unfold reportsOn
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem diffservNow_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    diffservNow cfg (entries (listenCarried a l)) = diffservNow cfg (entries l) := by
  unfold diffservNow
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem ttlNow_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    ttlNow cfg (entries (listenCarried a l)) = ttlNow cfg (entries l) := by
  unfold ttlNow
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

/-! ## The LISTEN row -/

/-- The row `arrive.Conn.listen_again` makes (`listen_again_spec`). -/
def listenRow {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState) : conn.Conn Bf Rn :=
  { row with
    send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
    early := { row.early with len := 0#usize, dropped := 0#u64 },
    reopen := rs,
    recovery_exit := none,
    incarnation := { row.incarnation with
      state := conn.State.Listen,
      ack_owed := false,
      keep_alive_owed := conn.KeepAlive.No,
      cold_mask := row.cold_mask &&& ~~~ conn.COLD_DEFERRED,
      timers := conn.Timers.NONE,
      send := { row.send with fin := conn.Fin.None },
      retrans := { row.retrans with first_handoff := .None },
      recv := { row.recv with fin := false },
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      tw_at_far := false,
      challenge := { row.challenge with count := 0#u32 } } }

/-- What the next log carries, entry by entry, when it goes back to LISTEN. -/
private theorem lc_entry {e : Entry Msg} {bnd : Option AddressesRoutes.Address}
    (h : match e with
      | .user _ (.openPassive la) => la = bnd
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) :
    e.abortCall = false := by
  cases e with
  | user t c => cases c <;> first | rfl | simp [UserCall.isSetting] at h
  | _ => first | rfl | simp at h

/-- The LISTEN row matches a next log `d` that starts in LISTEN with the record's
agreed values, carries the LISTEN log as it was before the SYN with the listener
settings made since, and has no own events yet. -/
theorem listenRow_match_of {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc d : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive) (htw : row.reopen.from_tw = false)
    (hd_start : d.start = .listen) (hd_agreed : d.agreed = inc.agreed)
    (hd_carried : d.carried = listenCarried inc.agreed inc.log) (hd_own : d.own = [])
    (rs : conn.ReopenState)
    (hnames : nm ∈ names (toHostLog l'))
    (hawait : awaitsAt nm (toHostLog l') =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩)
    {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hv0 : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    RowMatchesInc lwB lwE l' nm (listenRow row rs) d := by
  have hf := hm.syn_recv_listen_carried hst hop htw
  dsimp only at hf
  obtain ⟨hnreop, hlistens, hlistening, hproj, -, hall, hboth⟩ := hf
  have hnp := (hboth Secret cfgOf secret net inc.agreed timestamps hv0 hloc).2
  have hlog : d.log = listenCarried inc.agreed inc.log := by
    show d.carried ++ d.own = listenCarried inc.agreed inc.log
    rw [hd_carried, hd_own, List.append_nil]
  have hproto : d.proto = [] := by
    show proj (entries d.log) = []
    rw [hlog]; exact hproj
  have hst' : (listenRow row rs).state = .Listen := rfl
  have hnft : ¬ HasFourTuple (listenRow row rs).state := by rw [hst']; exact id
  have hss := hm.settings_sync
  refine
    { in_names := hnames
      not_ended := by rw [hproto]; rfl
      not_awaiting_rst := by rw [hproto]; rfl
      not_pending_abort := by rw [hproto]; rfl
      no_abort_call := ?_
      no_owed_rst := by rw [hproto]; intro o ho; simp [owedReplies, withPrefix, withPrefixAux] at ho
      no_pending_obl := by rw [hlog, hd_agreed, hd_start]; exact hnp
      sent_le_now := by intro t _; rw [hproto]; rfl
      pair_eq := fun h => absurd h hnft
      phase_eq := by rw [hproto, hd_agreed]; rfl
      listening_eq := by rw [hlog]; exact hlistening
      listen_sync := fun _ => ⟨by rw [hlog]; exact hlistens, by rw [hlog]; exact hlistening, hproto,
        hawait, by rw [hlog]; exact hall, fun y hy => by rw [hd_own] at hy; simp at hy⟩
      syn_sent_syns := fun h => by cases h
      syn_recv_passive := fun h => by cases h
      syn_recv_reopened := fun h => by cases h
      syn_recv_not_resumed := fun h => by cases h
      syn_recv_crossing_offer := fun h _ => by cases h
      syn_recv_listen_carried := fun h => by cases h
      agreed_scaling_sync := fun h => absurd h hnft
      agreed_sack_sync := fun h => absurd h hnft
      repair_sack_sync := fun h => absurd h hnft
      live_sync := fun h => absurd h hnft
      state_sync := fun h => absurd h hnft
      fin_called_iff := fun h => absurd h hnft
      fin_in_closing := fun h => by rcases h with h | h | h | h | h <;> cases h
      fin_sent_iff := fun h => absurd h hnft
      snd_sync := fun h => absurd h hnft
      unsent_syn_no_syns := fun h => absurd h hnft
      rcv_sync := fun h => absurd h hnft
      rx_ack_window_sync := fun h => absurd h hnft
      rx_urgent_sync := fun h => absurd h hnft
      early_above_next := fun h => absurd h hnft
      kept_fin_backed := fun h => absurd h hnft
      rx_urgent_floor := fun h => absurd h hnft
      crossing_offers := fun h => absurd h hnft
      agreed_sync := fun h => absurd h hnft
      our_syns_ws := by rw [hproto]; intro _ s1 hs1; simp [ourSyns, txs] at hs1
      ts_sync := fun h => absurd h hnft
      settings_sync := ?_
      cong_sync := fun h => absurd h hnft
      cubic_sync := fun h => absurd h hnft
      ecn_sync := fun h => absurd h hnft
      owed_sync := fun h => absurd h hnft
      receive_mss_ok := fun h => absurd h hnft
      path_room := fun e he => by rw [hproto] at he; cases he
      early_fin_below_edge := fun h => absurd h hnft
      syn_sent_edge := fun h => by cases h
      syn_ack_ts_stamps := fun h => absurd h hnft
      syn_unacked_fin_sent := fun h => absurd h hnft
      syn_unacked_syn_acks := fun h => absurd h hnft
      syn_ack_ts_offer := fun h => absurd h hnft
      stream_closed := StreamClosed.of_noCongEntries (by
        rw [hlog]
        intro e he
        have hok := hall e he
        cases e <;> first
          | exact (show False from hok).elim
          | exact ⟨(by intro _ _ h; cases h), (by intro _ _ h; cases h)⟩) (by
        rw [hlog]
        intro e he t heq
        subst heq
        exact (show False from hall _ he).elim)
      unacked_rx_le := fun h => absurd h hnft
      syn_unacked_no_text := fun h => absurd h hnft
      syn_ack_peer_sync := fun h => absurd h hnft
      ecn_setup_syn_ack := fun h => absurd h hnft
      urgent_sync := fun h => absurd h hnft
      alive_sync := fun h => absurd h hnft
      ack_allowance_sync := fun h => absurd h hnft
      ack_owed_read := fun h => absurd h hnft
      ack_timer_unacked := fun h => absurd h hnft
      syn_probe_unanswered := fun h => absurd h hnft
      tw_una_max := fun h => False.elim (hnft (by rw [h]; trivial))
      tw_probe_clear := fun h => False.elim (hnft (by rw [h]; trivial))
      tw_retransmit_clear := fun h => False.elim (hnft (by rw [h]; trivial))
      settings_reads := by
        have defaultsRead :
            Settings.read {} (entries (listenCarried inc.agreed inc.log)) =
              Settings.read {} (entries inc.log) :=
          listenCarried_read {} inc.agreed inc.log
        have configuredRead :
            settingsNow tcpEndpointConfig (entries (listenCarried inc.agreed inc.log)) =
              settingsNow tcpEndpointConfig (entries inc.log) :=
          listenCarried_read _ inc.agreed inc.log
        obtain ⟨offer, limit, interval⟩ := hm.settings_reads
        rw [hlog]
        exact ⟨offer.trans (congrArg Settings.timestamps defaultsRead).symm,
          limit.trans (congrArg Settings.challengeLimit configuredRead).symm,
          interval.trans (congrArg Settings.challengeIntervalMs configuredRead).symm⟩
      probe_at_sync := (by
        have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inr hst)
        exact TcpLayerTopFrame.probeAt_far hfar)
      retrans_sync := fun h => absurd h hnft
      rto_sync := fun h => absurd h hnft
      retrans_timer_ge_lastSend := fun h => absurd h hnft
      last_send_rto := fun h => absurd h hnft
      karn_sync := fun h => absurd h hnft
      sent_before := fun h => absurd h hnft
      written_eq := fun h => absurd h hnft
      send_buf_bytes := fun h => absurd h hnft
      recv_buf_bytes := fun h => absurd h hnft
      recv_early_bytes := fun h => absurd h hnft }
  · rw [hlog, List.any_eq_false]
    intro e he
    simp only [Bool.not_eq_true]
    exact lc_entry (hall e he)
  · rw [hlog, nagleOn_listenCarried, cubicOn_listenCarried, r2Now_listenCarried,
      userTimeoutNow_listenCarried, keepAliveNow_listenCarried, reportsOn_listenCarried,
      diffservNow_listenCarried, ttlNow_listenCarried]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hss
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
    show openedPassively (entries (listenCarried inc.agreed inc.log)) =
      (match row.opened with | .Passive => true | .Active => false)
    rw [hop]
    exact hlistens

/-- The LISTEN row matches the next log: its LISTEN log as it was before the
SYN, with the listener settings made since. -/
theorem listenRow_match {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive) (htw : row.reopen.from_tw = false)
    (x : Rx) (m : RecvMore) (rs : conn.ReopenState)
    (hnames : nm ∈ names (toHostLog l'))
    (hawait : awaitsAt nm (toHostLog l') =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩)
    {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hv0 : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    RowMatchesInc lwB lwE l' nm (listenRow row rs) (listenNext inc x m) :=
  listenRow_match_of (d := listenNext inc x m) hm hst hop htw rfl rfl (listenNext_carried hm hst x m) rfl rs hnames hawait
    cfgOf secret net timestamps hv0 hloc

end TcpLayerTopHandshakeSynRecvEndNextListen
