import RfcFormTcp

open Machines

namespace TcpProtoSpec

variable {Message : Type}

theorem HostCalls.Uniq.entries_append {Message : Type} (a b : List (Ev Message)) :
    entries (a ++ b) = entries a ++ entries b := by
  induction a with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem HostCalls.Uniq.entries_subset {before after : List (Ev Message)}
    (included : before ⊆ after) : entries before ⊆ entries after := by
  induction before with
  | nil => exact fun _ member => nomatch member
  | cons e rest ih =>
    intro x hx
    rw [show e :: rest = [e] ++ rest from rfl, entries_append] at hx
    rcases List.mem_append.mp hx with here | later
    · obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp (included List.mem_cons_self)
      rw [split, show e :: post = [e] ++ post from rfl, entries_append, entries_append]
      exact List.mem_append_right _ (List.mem_append_left _ here)
    · exact ih (fun _ h => included (List.mem_cons_of_mem e h)) later

theorem HostCalls.Uniq.proj_append {Message : Type} (a b : List (Entry Message)) :
    proj (a ++ b) = proj a ++ proj b := by
  simp [proj, List.filterMap_append]

theorem Conn.log_eq (c : Conn Message) : c.log = c.carried ++ c.own := rfl

theorem Conn.proto_eq (c : Conn Message) : c.proto = proj (entries c.log) := rfl

theorem settingsCarried_proj (l : List (Ev Message)) :
    proj (entries (settingsCarried l)) = [] := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases hkeep : e.setting = true
    · have hcar : settingsCarried (e :: es) = [e] ++ settingsCarried es :=
        List.filter_cons_of_pos hkeep
      have hquiet : proj (entries [e]) = [] := by
        cases e with
        | entry en | rebuilt en =>
          cases en with
          | user t c => cases c <;> first | rfl | cases hkeep
          | _ => first | rfl | cases hkeep
        | _ => rfl
      rw [hcar, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append, hquiet, ih]
      rfl
    · have hcar : settingsCarried (e :: es) = settingsCarried es :=
        List.filter_cons_of_neg hkeep
      rw [hcar, ih]

theorem settingsCarried_lastCall {α : Type} (l : List (Ev Message)) (f : UserCall → Option α)
    (hf : ∀ c, c.isSetting = false → f c = none) :
    lastCall (entries (settingsCarried l)) f = lastCall (entries l) f := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have hcons (xs : List (Ev Message)) : entries (e :: xs) = entries [e] ++ entries xs := by
      exact HostCalls.Uniq.entries_append [e] xs
    by_cases hkeep : e.setting = true
    · have hcar : settingsCarried (e :: es) = e :: settingsCarried es :=
        List.filter_cons_of_pos hkeep
      rw [hcar, hcons (settingsCarried es), hcons es, lastCall_append, lastCall_append, ih]
    · have hcar : settingsCarried (e :: es) = settingsCarried es :=
        List.filter_cons_of_neg hkeep
      rw [hcar, hcons es, lastCall_append, ← ih]
      have hnone : lastCall (entries [e]) f = none := by
        cases e with
        | entry en | rebuilt en =>
          cases en with
          | user t c =>
            have hc : c.isSetting = false := Bool.eq_false_iff.mpr hkeep
            simp [entries, lastCall, hf c hc]
          | _ => rfl
        | _ => rfl
      rw [hnone]
      simp

/-- Dropping protocol events keeps every setting, including explicit disables. -/
theorem settingsCarried_read (defaults : Settings) (l : List (Ev Message)) :
    Settings.read defaults (entries (settingsCarried l)) = Settings.read defaults (entries l) := by
  simp only [Settings.read, Settings.mk.injEq]
  repeat' apply And.intro
  all_goals
    congr 1
    exact settingsCarried_lastCall l _ (by
      intro c h
      cases c <;> simp_all [UserCall.isSetting])

theorem startPrefix_prefix (a : Agreed) (l : List (Ev Message)) : startPrefix a l <+: l :=
  List.take_prefix _ _

theorem listenCarried_eq (a : Agreed) (l : List (Ev Message)) :
    listenCarried a l = startPrefix a l ++ settingsCarried (l.drop (startPrefix a l).length) := by
  unfold listenCarried settingsCarried
  dsimp only
  apply congrArg (List.append _)
  apply List.filter_congr
  intro e _
  cases e with
  | entry en | rebuilt en => cases en <;> rfl
  | _ => rfl

theorem HostCalls.Uniq.proj_listenCarried (a : Agreed) (l : List (Ev Message)) :
    proj (entries (listenCarried a l)) = proj (entries (startPrefix a l)) := by
  rw [listenCarried_eq, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
    settingsCarried_proj, List.append_nil]

theorem listenCarried_read (defaults : Settings) (a : Agreed) (l : List (Ev Message)) :
    Settings.read defaults (entries (listenCarried a l)) = Settings.read defaults (entries l) := by
  have split := List.take_append_drop (startPrefix a l).length l
  rw [← List.prefix_iff_eq_take.mp (startPrefix_prefix a l)] at split
  rw [listenCarried_eq, HostCalls.Uniq.entries_append, Settings.read_append, settingsCarried_read,
    ← Settings.read_append, ← HostCalls.Uniq.entries_append, split]

@[simp] theorem reopenCarried_getLast (l : List (Ev Message)) (y : Rx) (m : RecvMore) :
    (reopenCarried l y m).getLast? = some (.entry (.received y m)) := by
  simp [reopenCarried]

theorem reopenCarried_proj (l : List (Ev Message)) (y : Rx) (m : RecvMore) :
    proj (entries (reopenCarried l y m)) = [.received y] := by
  rw [reopenCarried, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
    settingsCarried_proj]
  rfl

theorem resumeCarried_proj (old opened : List (Ev Message)) :
    proj (entries (resumeCarried old opened)) = proj (entries old.dropLast) := by
  rw [resumeCarried, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
    settingsCarried_proj, List.append_nil]

theorem reopenCarried_read (defaults : Settings) (l : List (Ev Message)) (y : Rx) (m : RecvMore) :
    Settings.read defaults (entries (reopenCarried l y m)) = Settings.read defaults (entries l) := by
  rw [reopenCarried, HostCalls.Uniq.entries_append, Settings.read_append, settingsCarried_read]
  rfl

theorem resumeCarried_read (defaults : Settings) (old opened : List (Ev Message)) :
    Settings.read defaults (entries (resumeCarried old opened)) =
      Settings.read (Settings.read defaults (entries old.dropLast)) (entries opened) := by
  rw [resumeCarried, HostCalls.Uniq.entries_append, Settings.read_append, settingsCarried_read]

/-- On a failed reopen the restored log reads the current settings of the
tentative incarnation. -/
theorem resumeCarried_read_latest (defaults : Settings) (old opened : List (Ev Message))
    (x y : Rx) (mx my : RecvMore)
    (hlast : old.getLast? = some (.entry (.received x mx))) :
    Settings.read defaults (entries (resumeCarried old opened)) =
      Settings.read defaults (entries (reopenCarried old y my ++ opened)) := by
  have hne : old ≠ [] := by
    intro he
    rw [he] at hlast
    cases hlast
  obtain ⟨pre, last, hsp⟩ := (List.eq_nil_or_concat old).resolve_left hne
  rw [List.concat_eq_append] at hsp
  have hx : old.getLast? = some last := by rw [hsp]; simp
  rw [hlast] at hx
  cases hx
  have hread : Settings.read defaults (entries old.dropLast) = Settings.read defaults (entries old) := by
    rw [hsp, List.dropLast_concat, HostCalls.Uniq.entries_append, Settings.read_append]
    rfl
  rw [resumeCarried_read, hread, HostCalls.Uniq.entries_append, Settings.read_append, reopenCarried_read]

/-- A listener timeout starts the next log in LISTEN. -/
theorem nextStart_of_listen_timeout {c : Conn Message} {before : Option (Conn Message)}
    {t : Nat} (last : c.proto.getLast? = some (.closed t .toListenTimeout)) :
    nextStart c before = .listen := by
  simp only [nextStart, last]

/-- A TIME-WAIT donor leaves a fresh slot after handing the tuple to LISTEN. -/
theorem nextStart_of_handoff {c : Conn Message} {before : Option (Conn Message)}
    {t : Nat} (last : c.proto.getLast? = some (.closed t .handOff)) :
    nextStart c before = .fresh := by
  simp only [nextStart, last]

/-- TIME-WAIT has already consumed the peer's FIN. -/
theorem timeWait_peer_fin_present {a : Agreed} {p : List Event}
    (live : timeWait a p = true) : (peerFinSeq a p).isSome = true := by
  unfold timeWait at live
  exact (Bool.and_eq_true_iff.mp live).2

/-- An active timestamp agreement was negotiated in the connection history. -/
theorem tsOkNow_agreed {a : Agreed} {p : List Event}
    (enabled : tsOkNow a p = true) : a.tsOk = true := by
  unfold tsOkNow at enabled
  simp only [Bool.and_eq_true] at enabled
  exact enabled.1.1.2

/-- Read the most recent peer timestamp from the connection's state. -/
theorem lastTsVal_of_state {a : Agreed} {p : List Event} {state : TsConn}
    (found : tsState a p = some state) : lastTsVal a p = some state.st.tsRecent := by
  simp [lastTsVal, found]

theorem ValidTraceUntimed.event_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (trace : ValidTraceUntimed cfgOf secret net tolPpm a tr)
    {pe : List Event × Event} (member : pe ∈ withPrefix tr) :
    EventOk net (cfgOf secret) a pe := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := trace
  exact events pe member

theorem EventOk.received_action {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Rx} (event : EventOk net cfg a (p, .received x)) :
    if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
      x.d.action = .dropSilent
    else ActionOk net cfg a p x := by
  obtain ⟨_, _, _, _, _, _, received⟩ := event
  have receive : RecvOk net cfg a p x := received
  obtain ⟨_, _, _, _, _, _, _, action, _⟩ := receive
  exact action

theorem SendRules.synchronized_form {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {tx : Tx} (rules : SendRules net cfg a p tx)
    (noSyn : tx.seg.header.flags.syn = false) (noRst : tx.seg.header.flags.rst = false) :
    SynchronizedSendForm a p tx.seg := by
  obtain ⟨_, _, _, _, _, _, synchronized, _⟩ := rules
  obtain ⟨synced, ack, seq, empty, next⟩ := synchronized noSyn noRst
  exact ⟨synced, ack, seq, empty, next⟩

theorem EventOk.sent_held_queued {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x))
    {y : UInt32} (held : x.loc.held y = true) :
    ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y := by
  have rules := event.sent_rules
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, held_queued, _⟩ := rules
  exact held_queued y held

/-- Exact bridge lemma: `ValidTrace` is `ValidTraceUntimed` together with
`AckDeadlinesOk` (MUST-40). -/
theorem validTrace_iff_untimed_and_ackDeadlines {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (a : Agreed) (tr : List Event) :
    ValidTrace cfgOf secret net tolPpm a tr ↔
      ValidTraceUntimed cfgOf secret net tolPpm a tr ∧ AckDeadlinesOk a tr := by
  unfold ValidTrace ValidTraceUntimed
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12⟩, h10⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12⟩, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The cookie flag only relaxes: a log correct without it is correct with
it. -/
theorem EndpointTraceUntimed.withCookie {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff)
    (cookie : Bool) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, hisn, orphan⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, (rttPerRttOkWith_false_iff a tr).mp h10 |>.withCookie cookie,
    h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, fun hf _ => hisn hf rfl, orphan⟩

theorem EndpointTraceUntimed.valid_trace {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := by
  obtain ⟨_, _, _, _, valid, _⟩ := trace
  exact valid

theorem EndpointTraceUntimed.events_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    ∀ pe ∈ withPrefix (proj tr), EventOk net (cfgOf secret) a pe :=
  fun _ member => trace.valid_trace.event_ok member

theorem EndpointTraceUntimed.ece_timer {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    EceTimerOk cfg.rto a tr := by
  unfold EndpointTraceUntimed at trace
  iterate 17 (replace trace := trace.2)
  exact trace.1

theorem EndpointTraceUntimed.congestion_records {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    CongestionRecordsOk (cfgOf secret) cfg.rto net a tr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, records, _⟩ := trace
  exact records

theorem EndpointTraceUntimed.user_calls_state {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    UserCallsStateOk a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.open_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    OpenOk net tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.icmp_path_mtu {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    IcmpPathMtuOk (cfgOf secret) a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1.2 | replace trace := trace.2)

theorem EndpointTraceUntimed.send_data {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    SendDataOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.send_after_close {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    SendAfterCloseOk tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.fin_after_close {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    FinAfterCloseOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.receive_data {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    ReceiveDataOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.refused {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    RefusedOk net a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.close_call {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    CloseCallOk a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.loss_detected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    LossDetectedOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.syn_requires_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    SynRequiresOpenOk a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

/-- Lifting the keep-alive probe-limit abort cause across any appended suffix. -/
theorem keepAliveAbortCause_append_right {a : Agreed}
    {tr sfx : List (Entry Message)} {i : Nat} (hlt : i < tr.length)
    {cfg : EndpointConfig}
    (h : ∃ j te, inResponse tr j i = true ∧ tr[j]? = some (.keepAliveExpired te) ∧
      let q := tr.take j
      let p := proj q
      earliestOutstanding a p = none ∧
      (keepAliveNow cfg q).1 = true ∧
      userTimeoutNow q = none ∧
      2 ≤ keepAlivesUnanswered a p ∧
      (∀ tk, lastKeepAliveTime a p = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a q).rto ≤ (te : Rat)) ∧
      ∃ k x m, j < k ∧ k < i ∧ inResponse tr j k = true ∧ tr[k]? = some (.sent x m) ∧
        x.seg.header.flags.rst = true ∧ x.seg.header.flags.ack = false ∧
        x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false ∧
        x.seg.header.seq = (sndState a (proj (tr.take k))).nxt) :
    ∃ j te, inResponse (tr ++ sfx) j i = true ∧ (tr ++ sfx)[j]? = some (.keepAliveExpired te) ∧
      let q := (tr ++ sfx).take j
      let p := proj q
      earliestOutstanding a p = none ∧
      (keepAliveNow cfg q).1 = true ∧
      userTimeoutNow q = none ∧
      2 ≤ keepAlivesUnanswered a p ∧
      (∀ tk, lastKeepAliveTime a p = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a q).rto ≤ (te : Rat)) ∧
      ∃ k x m, j < k ∧ k < i ∧ inResponse (tr ++ sfx) j k = true ∧ (tr ++ sfx)[k]? = some (.sent x m) ∧
        x.seg.header.flags.rst = true ∧ x.seg.header.flags.ack = false ∧
        x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false ∧
        x.seg.header.seq = (sndState a (proj ((tr ++ sfx).take k))).nxt := by
  obtain ⟨j, te, hres, hj, heo, hka, hut, hcnt, hrto, k, x, m, hjk, hki, hres_k, hk, hr, ha, hs, hf, hseq⟩ := h
  have hjl := lt_of_inResponse hres
  have htake_j : (tr ++ sfx).take j = tr.take j := List.take_append_of_le_length (by omega)
  have htake_k : (tr ++ sfx).take k = tr.take k := List.take_append_of_le_length (by omega)
  refine ⟨j, te, ?_, by rw [List.getElem?_append_left (by omega)]; exact hj, ?_⟩
  · rw [inResponse_append tr sfx j i (by omega)]; exact hres
  · simp only [htake_j]
    refine ⟨heo, hka, hut, hcnt, hrto, k, x, m, hjk, hki, ?_, by rw [List.getElem?_append_left (by omega)]; exact hk,
      hr, ha, hs, hf, by rw [htake_k]; exact hseq⟩
    rw [inResponse_append tr sfx j k (by omega)]; exact hres_k

theorem EndpointTraceUntimed.congr_staleOffer {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s₁ s₂ : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (hagree : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → s₁ i = s₂ i)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₁ handedOff cookie) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₂ handedOff cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, (timestampOfferOkWith_congr hagree).mp hts, h45⟩

theorem EndpointTraceUntimed.timestampOfferOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s handedOff cookie) :
    TimestampOfferOkWith s a tr reopened := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hts, _⟩ := trace
  exact hts

theorem EndpointTraceUntimed.replace_timestampOfferOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s₁ s₂ : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₁ handedOff cookie)
    (hts : TimestampOfferOkWith s₂ a tr reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₂ handedOff cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, _, h45⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45⟩

theorem EndpointTraceUntimed.isnClockDrivenOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s handedOff cookie) :
    IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a tr reopened := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hisn, _⟩ := trace
  exact hisn

theorem EndpointTraceUntimed.replace_isnClockDrivenOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {h₁ h₂ cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s h₁ cookie)
    (hisn : IsnClockDrivenOkWith h₂ cookie net (cfgOf secret) a tr reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s h₂ cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, _, orphan⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, hisn, orphan⟩

theorem EndpointTraceUntimed.iff_of_all_none {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (hnone : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → ∀ o ∈ s i, o = none) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s handedOff cookie ↔
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (handedOff := handedOff)
        (cookie := cookie) := by
  constructor <;> intro trace <;>
    rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41, h42, h43, h44, hts, h45⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41, h42, h43, h44, (timestampOfferOkWith_iff_of_all_none hnone).mp hts, h45⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41, h42, h43, h44, (timestampOfferOkWith_iff_of_all_none hnone).mpr hts, h45⟩

/-- Exact bridge lemma: `EndpointTrace` is `EndpointTraceUntimed` together with
`AckDeadlinesOk` (MUST-40). -/
theorem endpointTrace_iff_untimed_and_ackDeadlines {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool := false)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) (cookie : Bool := false) :
    EndpointTrace cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie ↔
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie ∧
        AckDeadlinesOk a (proj tr) := by
  unfold EndpointTrace EndpointTraceUntimed
  rw [validTrace_iff_untimed_and_ackDeadlines]
  constructor
  · rintro ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, hrest⟩
    exact ⟨⟨h1, h2, h3, h4, h5a, hrest⟩, h5b⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5a, hrest⟩, h5b⟩
    exact ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, hrest⟩

/-- Every `ReopenOkUntimed` pair whose traces satisfy `AckDeadlinesOk` (as
enforced in `form.Finished`) satisfies full timed `TcpProtoSpec.ReopenOk`. -/
theorem reopenOk_of_untimed {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat}
    {aOld : Agreed} {old : List Event} {aNew : Agreed} {opened rest : List Event}
    (hu : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened rest)
    (haOld : AckDeadlinesOk aOld old)
    (haNew : AckDeadlinesOk aNew opened)
    (haRes : ((∃ z, opened.getLast? = some (.received z) ∧ z.d.action = .toListen) ∨
      (∃ t, opened.getLast? = some (.closed t .toListenTimeout))) →
      AckDeadlinesOk aOld (old.dropLast ++ rest)) :
    ReopenOk cfgOf secret net tolPpm aOld old aNew opened rest := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  refine ⟨(validTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm aOld old).2 ⟨h1, haOld⟩,
    (validTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm aNew opened).2 ⟨h2, haNew⟩,
    h3, h4, fun htl => ?_, h6⟩
  obtain ⟨h5a, h5b⟩ := h5 htl
  exact ⟨(validTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm aOld
    (old.dropLast ++ rest)).2 ⟨h5a, haRes htl⟩, h5b⟩

/-- A finished log is an allowed one. -/
theorem form_finished_allowed {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Ev Message)}
    (h : (form Message cfgOf secret net tolPpm cfg).Finished log) :
    (form Message cfgOf secret net tolPpm cfg).Allowed log := by
  obtain ⟨cs, r, -⟩ := h
  exact ⟨cs, r⟩

/-- The empty log is allowed: one fresh connection log with nothing in it,
when the configuration is valid and the empty log is a correct endpoint log. -/
theorem form_allowed_nil {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} (a : Agreed)
    (h : EndpointTrace cfgOf secret net tolPpm cfg a ([] : List (Entry Message))) :
    (form Message cfgOf secret net tolPpm cfg).Allowed [] := by
  refine ⟨[⟨.fresh, a, [], []⟩], ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, ?_, rfl,
    List.Pairwise.nil, fun _ he => by simp at he, fun c hc => ?_⟩⟩
  · intro d hd hend
    simp only [List.getLast?_singleton, Option.some.injEq] at hd
    subst hd
    cases hend
  · simp only [List.mem_singleton] at hc
    subst hc
    exact ((endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg a [] false).mp h).1

/-- A new connection log may start where one is deleted: after a log that
ended other than by returning to LISTEN or reopening, the part may go on
with a fresh log, which `rfc/tcp`'s one-log reading forbade. -/
theorem reads_fresh {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Ev Message)}
    {c : Conn Message} (b : Agreed) (more : List (Ev Message))
    (h : Reads cfgOf secret net tolPpm cfg log [c]) (over : ended c.proto = true)
    (deleted : nextStart c = .fresh) (ok : ∀ e ∈ more, e.Ok net)
    (trace : EndpointTrace cfgOf secret net tolPpm cfg b (entries more))
    (hmoreTime : List.Pairwise (fun x y => ∀ tx ty, x.time = some tx → y.time = some ty → tx ≤ ty) more)
    (hcrossTime : ∀ x ∈ log, ∀ y ∈ more, ∀ tx ty, x.time = some tx → y.time = some ty → tx ≤ ty)
    (hlast : ended (proj (entries more)) = true → nextStart ⟨.fresh, b, [], more⟩ = .fresh) :
    Reads cfgOf secret net tolPpm cfg (log ++ more) [c, ⟨.fresh, b, [], more⟩] := by
  obtain ⟨⟨c', rest, hc, fresh, carried⟩, -, -, -, hlog, hlogTime, okLog, traces⟩ := h
  simp only [List.cons.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have linked : Linked none [c, (⟨.fresh, b, [], more⟩ : Conn Message)] :=
    ⟨⟨over, Or.inl deleted.symm, rfl⟩, trivial⟩
  have reopens : Reopens cfgOf secret net tolPpm [c, (⟨.fresh, b, [], more⟩ : Conn Message)] :=
    ⟨fun h => Start.noConfusion h, trivial⟩
  refine ⟨⟨c, _, rfl, fresh, carried⟩, linked, reopens, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hend
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd
    subst hd
    exact Or.inl (hlast hend)
  · simp [hlog]
  · exact List.pairwise_append.mpr ⟨hlogTime, hmoreTime, hcrossTime⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact okLog e he
    · exact ok e he
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact traces _ List.mem_cons_self
    · simpa [Conn.log, Start.isReopened] using
        ((endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg b
          (entries more) false).mp trace).1.withCookie (more.any Ev.isRebuilt)

/-- Positive witness: an accepted `RECEIVE` emits `[.receive]` on `Ev.above`
and its delivered octets on `Ev.up`, matching refused `RECEIVE` symmetry. -/
theorem witness_receive_above_pos :
    Ev.above (Message := Unit) (.entry (.user 10 (.receive [72, 105]))) = [.receive] ∧
    Ev.up (Message := Unit) (.entry (.user 10 (.receive [72, 105]))) = [.data [72, 105]] ∧
    Ev.above (Message := Unit) (.entry (.refused 10 (.receive []) .connectionClosing)) = [.receive] :=
  ⟨rfl, rfl, rfl⟩

/-- Negative witness: an accepted `RECEIVE` never projects to an empty `Ev.above`
list (fixing the `0 = 1` mismatch with `MeetsRfc.call`). -/
theorem witness_receive_above_neg :
    Ev.above (Message := Unit) (.entry (.user 10 (.receive [72, 105]))) ≠ [] := by
  decide

/-- Positive witness: accepted `SEND`, `CLOSE`, `ABORT`, and `STATUS` emit
length-1 answers on `Ev.up` (matching `MeetsRfc.call`'s `[.up (.answer x)]`),
while `openActive`/`openPassive` keep `Ev.up = []` because `HostForm.Tagged.up`
emits `[.named nm]`. -/
theorem witness_call_up_len_pos :
    Ev.up (Message := Unit) (.entry (.user 10 (.send [1, 2] false false))) = [.taken] ∧
    Ev.up (Message := Unit) (.entry (.user 10 .close)) = [.taken] ∧
    Ev.up (Message := Unit) (.entry (.user 10 .abort)) = [.taken] ∧
    Ev.up (Message := Unit) (.entry (.user 10 .status)) = [.status] ∧
    Ev.up (Message := Unit) (.entry (.user 10 (.openActive none false none))) = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Negative witness: an accepted `SEND` never projects to an empty `Ev.up`. -/
theorem witness_send_up_neg :
    Ev.up (Message := Unit) (.entry (.user 10 (.send [1, 2] false false))) ≠ [] := by
  intro h
  cases h

end TcpProtoSpec
