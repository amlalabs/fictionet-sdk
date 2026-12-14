import TcpProtoSpec.Endpoint.Configuration
import TcpProtoSpec.Endpoint.Prefixes

namespace TcpProtoSpec

variable {Message : Type}

/-! ## Values in force -/

/-- The last application call of a kind, newest first. -/
def lastCall {α : Type} (tr : List (Entry Message)) (f : UserCall → Option α) : Option α :=
  (tr.reverse.filterMap fun e => match e with
    | .user _ c => f c
    | _ => none).head?

theorem lastCall_append {α : Type} (xs ys : List (Entry Message)) (f : UserCall → Option α) :
    lastCall (xs ++ ys) f = (lastCall ys f).or (lastCall xs f) := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.head?_append]

/-- Per-connection policy requested through SET calls. -/
structure Settings where
  nagle : Bool := true
  cubic : Bool := false
  timestamps : Bool := false
  ecn : Bool := false
  r2 : Option Threshold := none
  userTimeout : Option Nat := none
  finTimeoutMs : Nat := 60000
  keepAlive : Bool × Nat := (false, 2 * 60 * 60 * 1000)
  reports : Bool := true
  diffserv : Nat := 0
  ttl : Nat := 64
  ackDelayMs : Nat := 0
  challengeLimit : Nat := 10
  challengeIntervalMs : Nat := 1000
deriving DecidableEq, Repr

/-- A fresh connection starts with the default offered Timestamp setting. -/
def EndpointConfig.timestampsForNew (_ : EndpointConfig) : Bool := ({} : Settings).timestamps

/-- Read all settings from the latest successful calls on a connection. -/
abbrev Settings.read (defaults : Settings) (tr : List (Entry Message)) : Settings where
  nagle := (lastCall tr fun | .setNagle on => some on | _ => none).getD defaults.nagle
  cubic := (lastCall tr fun | .setCubic on => some on | _ => none).getD defaults.cubic
  timestamps := (lastCall tr fun | .setTimestampOffer on => some on | _ => none).getD defaults.timestamps
  ecn := (lastCall tr fun | .setEcnOffer on => some on | _ => none).getD defaults.ecn
  r2 := (lastCall tr fun | .setR2 r => some r | _ => none).getD defaults.r2
  userTimeout := (lastCall tr fun | .setUserTimeout ms => some ms | _ => none).getD defaults.userTimeout
  finTimeoutMs := (lastCall tr fun | .setFinTimeout ms => some ms | _ => none).getD defaults.finTimeoutMs
  keepAlive := (lastCall tr fun | .setKeepAlive on ms => some (on, ms) | _ => none).getD defaults.keepAlive
  reports := (lastCall tr fun | .setReports on => some on | _ => none).getD defaults.reports
  diffserv := (lastCall tr fun | .setDiffserv v => some v | _ => none).getD defaults.diffserv
  ttl := (lastCall tr fun | .setTtl v => some v | _ => none).getD defaults.ttl
  ackDelayMs := (lastCall tr fun | .setAckDelay ms => some (min ms 200) | _ => none).getD defaults.ackDelayMs
  challengeLimit := (lastCall tr fun | .setChallengeLimit n => some n | _ => none).getD defaults.challengeLimit
  challengeIntervalMs :=
    (lastCall tr fun | .setChallengeInterval ms => some (max 1 ms) | _ => none).getD defaults.challengeIntervalMs

theorem Settings.read_append (defaults : Settings) (xs ys : List (Entry Message)) :
    Settings.read defaults (xs ++ ys) = Settings.read (Settings.read defaults xs) ys := by
  simp only [Settings.read, lastCall_append, Option.getD_or]

/-- The host supplies the defaults for new connections. -/
abbrev settingsNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Settings :=
  Settings.read {
    nagle := cfg.nagle
    r2 := cfg.r2
    keepAlive := (false, cfg.keepIdle)
    reports := cfg.reports
    diffserv := cfg.diffserv
    ttl := cfg.ttl
    challengeLimit := cfg.challengeLimit
    challengeIntervalMs := cfg.challengeIntervalMs
  } tr

/-- Whether an application call contributes to the connection's settings. -/
def UserCall.isSetting : UserCall → Bool
  | .setNagle _ | .setCubic _ | .setTimestampOffer _ | .setEcnOffer _
  | .setAckDelay _ | .setR2 _ | .setUserTimeout _ | .setFinTimeout _ | .setKeepAlive _ _
  | .setReports _ | .setDiffserv _ | .setTtl _ | .setChallengeLimit _
  | .setChallengeInterval _ => true
  | _ => false

/-- A successful SET entry contributes to the configuration history. -/
def Entry.setting : Entry Message → Bool
  | .user _ c => c.isSetting
  | _ => false

/-- A suffix without successful setting calls preserves the requested policy. -/
theorem Settings.read_of_noSettings (defaults : Settings) (tr : List (Entry Message))
    (hs : ∀ e ∈ tr, e.setting = false) : Settings.read defaults tr = defaults := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    have he := hs e List.mem_cons_self
    have hfirst : Settings.read defaults [e] = defaults := by
      cases e with
      | user t c => cases c <;> first | rfl | cases he
      | _ => rfl
    rw [show e :: es = [e] ++ es from rfl, Settings.read_append, hfirst]
    exact ih (fun e hm => hs e (List.mem_cons_of_mem _ hm))

/- RFC 9293 §3.7.4, verbatim:

  A TCP implementation SHOULD implement the Nagle algorithm to coalesce
  short segments (SHLD-7).  However, there MUST be a way for an
  application to disable the Nagle algorithm on an individual
  connection (MUST-17).  In all cases, sending data is also subject to
-/

/-- Nagle in force (MUST-17). -/
def nagleOn (cfg : EndpointConfig) (tr : List (Entry Message)) : Bool :=
  (settingsNow cfg tr).nagle

/- RFC 9438 §4.6, verbatim:

   The parameter β__cubic_ SHOULD be set to 0.7, which is different from
   the multiplicative decrease factor used in [RFC5681] (and [RFC6675])
   during fast recovery.
-/

/-- Whether RFC 9438 CUBIC congestion control is selected on this connection
(default `false`, i.e., RFC 5681 NewReno). -/
def cubicOn (tr : List (Entry Message)) : Bool :=
  (Settings.read {} tr).cubic

/-- The most recent request to offer Timestamps in a future handshake. -/
def timestampOfferNow (_a : Agreed) (tr : List (Entry Message)) : Bool :=
  (Settings.read {} tr).timestamps

/- RFC 6191 §2, verbatim:

      In the above explanation, the phrase "TCP Timestamps would be
      enabled for the new incarnation for the connection" means that the
      incoming SYN segment contains a TCP Timestamps option (i.e., the
      client has enabled TCP Timestamps), and that the SYN/ACK segment
      that would be sent in response to it would also contain a
      Timestamps option (i.e., the server has enabled TCP Timestamps).
-/

/-- The setting for a future <SYN,ACK> in response to a peer offering
Timestamps. Each new incarnation on the same connection reads the carried
SETTING calls before its opening segment. -/
def tsOfferSetting (_a : Agreed) (tr : List (Entry Message)) (_reopened : Bool) : Bool :=
  (Settings.read {} tr).timestamps

/-- Appending a successful setting call makes its value the future offer. -/
theorem tsOfferSetting_snoc_set (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (on : Bool) :
    tsOfferSetting a (tr ++ [.user t (.setTimestampOffer on)]) reopened = on := by
  simp [tsOfferSetting, lastCall]

/-- Entries other than a timestamp setting call preserve the future offer. -/
theorem tsOfferSetting_snoc_other (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (e : Entry Message) (h : ∀ t on, e ≠ .user t (.setTimestampOffer on)) :
    tsOfferSetting a (tr ++ [e]) reopened = tsOfferSetting a tr reopened := by
  cases e with
  | user t c =>
    cases c <;> simp [tsOfferSetting, lastCall]
    case setTimestampOffer on => exact (h t on rfl).elim
  | _ => simp [tsOfferSetting, lastCall]

/-- The offer in effect when a passive open accepts its first peer SYN. -/
def passiveSynOffer (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Bool :=
  match (prefixes tr).find? (fun pe => match pe.2 with
    | .received x _ => x.seg.isInitialSyn && x.d.action == .process
    | _ => false) with
  | some (beforeSyn, _) => tsOfferSetting a beforeSyn reopened
  | none => false

/- RFC 7323 §3.2, verbatim:

   A TCP MAY send the TSopt in an initial <SYN> segment (i.e., segment
   containing a SYN bit and no ACK bit), and MAY send a TSopt in
   <SYN,ACK> only if it received a TSopt in the initial <SYN> segment
   for the connection.

   RFC 6191 §2, verbatim:

      *  If TCP Timestamps would be enabled for the new incarnation of
         the connection, honor the incoming connection request (creating
         a connection in the SYN-RECEIVED state).
-/

/-- An arrival that silently drops a bare initial non-RST `<SYN>` in
`TIME-WAIT`: the exact arrival whose RFC 6191 §2 decision reads the host's
matching listener offer (falling back to the TIME-WAIT row's offer when none
matches). -/
def isTwSynDrop (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  timeWait a p && x.seg.isInitialSyn && !x.seg.header.flags.rst && decide (x.d.action = .dropSilent)

/-- This side's Timestamps setting binds what it sends and what it decides
with (RFC 6191 §2, RFC 7323 §3.2, RFC 9293 §3.7.1), with a host-supplied
offer observation `staleOffer i` reserved strictly for `isTwSynDrop` arrivals.

* On a connection that never sent an initial <SYN>, the first <SYN,ACK>
  carries the Timestamps option exactly when the peer's <SYN> carried it
  and the setting offers it at SYN acceptance. Retransmissions preserve
  the option presence of the first <SYN,ACK>.
* An arrival in TIME-WAIT, or an initial <SYN> answered with a reset at
  `Phase.start` (`noSendRoom`), observes the current offer from the calls
  before it; when it is a bare initial non-RST <SYN> silently dropped in
  TIME-WAIT (`isTwSynDrop`), `(staleOffer i).getD ...` supplies the matching
  listener's offer (or falls back to the row's offer when `none`). -/
def TimestampOfferOkWith (staleOffer : Nat → List (Option Bool))
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  (∀ j x m, tr[j]? = some (.sent x m) → x.seg.isSynAck = true →
    !(ourSyns (proj (tr.take j))).any (·.isInitialSyn) = true →
    ∀ s, peerInitialSyn (proj (tr.take j)) = some s →
      (!x.seg.tsValues.isEmpty) =
        (match (txs (proj (tr.take j))).find? (fun tx => tx.seg.isSynAck) with
        | some first => !first.seg.tsValues.isEmpty
        | none => passiveSynOffer a (tr.take j) reopened && !s.tsValues.isEmpty)) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    (timeWait a (proj (tr.take i)) = true ∨
      (phase a (proj (tr.take i)) = .start ∧ x.seg.isInitialSyn = true ∧
        x.d.action = .replyRst)) →
    if isTwSynDrop a (proj (tr.take i)) x then
      match staleOffer i with
      | [] => x.d.timestampOffer = tsOfferSetting a (tr.take i) reopened
      | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting a (tr.take i) reopened)
    else x.d.timestampOffer = tsOfferSetting a (tr.take i) reopened)

/-- Canonical `TimestampOfferOk` for standalone endpoint traces: no external
listener offer overrides TIME-WAIT row settings. -/
def TimestampOfferOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  TimestampOfferOkWith (fun _ => []) a tr reopened

/-- Agreement on `staleOffer` at every `isTwSynDrop` index preserves
`TimestampOfferOkWith`. -/
theorem timestampOfferOkWith_congr {s₁ s₂ : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    (hagree : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → s₁ i = s₂ i) :
    TimestampOfferOkWith s₁ a tr reopened ↔ TimestampOfferOkWith s₂ a tr reopened := by
  constructor <;> intro h <;> refine ⟨h.1, fun i x m hi hcond => ?_⟩
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte, ← hagree i x m hi hdrop] at h2 ⊢; exact h2
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte, hagree i x m hi hdrop] at h2 ⊢; exact h2
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2

/-- When every supplied `staleOffer` element at `isTwSynDrop` arrivals is
`none` (e.g., no matching listener exists on the host),
`TimestampOfferOkWith staleOffer` is equivalent to canonical
`TimestampOfferOk`. -/
theorem timestampOfferOkWith_iff_of_all_none {s : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    (hnone : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → ∀ o ∈ s i, o = none) :
    TimestampOfferOkWith s a tr reopened ↔ TimestampOfferOk a tr reopened := by
  constructor <;> intro h <;> refine ⟨h.1, fun i x m hi hcond => ?_⟩
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte] at h2 ⊢
      cases hs : s i with
      | nil => rw [hs] at h2; exact h2
      | cons o os =>
        rw [hs] at h2
        have ho := h2 o List.mem_cons_self
        rw [hnone i x m hi hdrop o (by simp [hs])] at ho
        exact ho
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte] at h2 ⊢
      cases hs : s i with
      | nil => exact h2
      | cons o os =>
        intro o' ho'
        rw [hnone i x m hi hdrop o' (by rw [hs]; exact ho')]
        exact h2
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2

/-- An entry that is neither a <SYN,ACK> sent nor a segment arriving in
TIME-WAIT or answered with a `.start` reset under another setting keeps
`TimestampOfferOkWith`. -/
theorem timestampOfferOkWith_snoc {staleOffer : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {e : Entry Message} (he : ∀ x m, e = .sent x m → x.seg.isSynAck = false)
    (hr : ∀ x m, e = .received x m →
      (timeWait a (proj tr) = true ∨
        (phase a (proj tr) = .start ∧ x.seg.isInitialSyn = true ∧ x.d.action = .replyRst)) →
      if isTwSynDrop a (proj tr) x then
        match staleOffer tr.length with
        | [] => x.d.timestampOffer = tsOfferSetting a tr r
        | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting a tr r)
      else x.d.timestampOffer = tsOfferSetting a tr r)
    (h : TimestampOfferOkWith staleOffer a tr r) :
    TimestampOfferOkWith staleOffer a (tr ++ [e]) r := by
  have hidx : ∀ k (y : Entry Message), (tr ++ [e])[k]? = some y →
      (k < tr.length ∧ tr[k]? = some y ∧ (tr ++ [e]).take k = tr.take k) ∨
        (k = tr.length ∧ y = e ∧ (tr ++ [e]).take k = tr) := by
    intro k y hk
    have hlt' := (List.getElem?_eq_some_iff.1 hk).1
    simp only [List.length_append, List.length_singleton] at hlt'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with h1 | h1
    · exact Or.inl ⟨h1, by rwa [List.getElem?_append_left h1] at hk,
        List.take_append_of_le_length (Nat.le_of_lt h1)⟩
    · subst h1
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hk
      exact Or.inr ⟨rfl, hk.symm, by simp⟩
  refine ⟨fun j x m hj hsa hpass s hs => ?_, fun i x m hi htw => ?_⟩
  · rcases hidx j _ hj with ⟨_, hj', htake⟩ | ⟨_, hjx, _⟩
    · rw [htake] at hpass hs ⊢
      exact h.1 j x m hj' hsa hpass s hs
    · rw [he x m hjx.symm] at hsa
      cases hsa
  · rcases hidx i _ hi with ⟨_, hi', htake⟩ | ⟨rfl, hix, htake⟩
    · rw [htake] at htw ⊢
      exact h.2 i x m hi' htw
    · rw [htake] at htw ⊢
      exact hr x m hix.symm htw

/-- An entry that is neither a <SYN,ACK> sent nor a segment arriving in
TIME-WAIT or answered with a `.start` reset under another setting keeps
`TimestampOfferOk`. -/
theorem timestampOfferOk_snoc {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {e : Entry Message} (he : ∀ x m, e = .sent x m → x.seg.isSynAck = false)
    (hr : ∀ x m, e = .received x m →
      (timeWait a (proj tr) = true ∨
        (phase a (proj tr) = .start ∧ x.seg.isInitialSyn = true ∧ x.d.action = .replyRst)) →
      x.d.timestampOffer = tsOfferSetting a tr r)
    (h : TimestampOfferOk a tr r) : TimestampOfferOk a (tr ++ [e]) r :=
  timestampOfferOkWith_snoc he (fun x m hx htw => by simp [hr x m hx htw]) h

/-- Entries none of which is a <SYN,ACK> sent or a segment received keep
`TimestampOfferOkWith`. -/
theorem timestampOfferOkWith_append {staleOffer : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {es : List (Entry Message)}
    (hes : ∀ e ∈ es, (∀ x m, e = .sent x m → x.seg.isSynAck = false) ∧ ∀ x m, e ≠ .received x m)
    (h : TimestampOfferOkWith staleOffer a tr r) :
    TimestampOfferOkWith staleOffer a (tr ++ es) r := by
  induction es generalizing tr with
  | nil => simpa using h
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    exact ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
      (timestampOfferOkWith_snoc (hes e (by simp)).1
        (fun x m hx => absurd hx ((hes e (by simp)).2 x m)) h)

/-- Entries none of which is a <SYN,ACK> sent or a segment received keep
`TimestampOfferOk`. -/
theorem timestampOfferOk_append {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {es : List (Entry Message)}
    (hes : ∀ e ∈ es, (∀ x m, e = .sent x m → x.seg.isSynAck = false) ∧ ∀ x m, e ≠ .received x m)
    (h : TimestampOfferOk a tr r) : TimestampOfferOk a (tr ++ es) r :=
  timestampOfferOkWith_append hes h

/- RFC 9293 §3.8.3, verbatim:

  (d)  An application MUST (MUST-21) be able to set the value for R2
       for a particular connection.  For example, an interactive
       application might set R2 to "infinity", giving the user control
       over when to disconnect.
-/

/-- R2 for data in force (MUST-21). -/
def r2Now (cfg : EndpointConfig) (tr : List (Entry Message)) : Option Threshold :=
  (settingsNow cfg tr).r2

/- RFC 9293 §3.9.1.1, verbatim:

  The timeout, if present, permits the caller to set up a timeout for
  all data submitted to TCP.  If data is not successfully delivered to
  the destination within the timeout period, the TCP endpoint will
  abort the connection.  The present global default is five minutes.
-/

/-- The user timeout in force. -/
def userTimeoutNow (tr : List (Entry Message)) : Option Nat :=
  (Settings.read {} tr).userTimeout

/- RFC 9293 §3.8.4, verbatim:

  SND.NXT-1 and may or may not contain one garbage octet of data.  If
  keep-alives are included, the application MUST be able to turn them
  on or off for each TCP connection (MUST-24), and they MUST default to
  off (MUST-25).

  Keep-alive packets MUST only be sent when no sent data is
  outstanding, and no data or acknowledgment packets have been received
  for the connection within an interval (MUST-26).  This interval MUST
  be configurable (MUST-27) and MUST default to no less than two hours
  (MUST-28).
-/

/-- Keep-alives on and their interval (MUST-24, MUST-25, MUST-27): "they
MUST default to off (MUST-25)". -/
def keepAliveNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Bool × Nat :=
  (settingsNow cfg tr).keepAlive

/- RFC 9293 §3.9.1.8, verbatim:

  However, an application program that does not want to receive such
  ERROR_REPORT calls SHOULD be able to effectively disable these calls
  (SHLD-20).
-/

/-- ERROR_REPORT calls on (SHLD-20). -/
def reportsOn (cfg : EndpointConfig) (tr : List (Entry Message)) : Bool :=
  (settingsNow cfg tr).reports

/- RFC 5961 §7, verbatim:

  1) The system administrator can configure the number of challenge
     ACKs that can be sent out in a given interval.  For example, in
     any 5 second window, no more than 10 challenge ACKs should be
     sent.

  2) The values for both the time and number of ACKs SHOULD be tunable
     by the system administrator to accommodate different perceived
     levels of threat and/or system resources.
-/

/-- The number of challenge ACKs that can be sent out in a given interval,
in force (RFC 5961 §7 item 1). -/
def challengeLimitNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).challengeLimit

/-- That interval in ms, in force (RFC 5961 §7 item 2). -/
def challengeIntervalNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).challengeIntervalMs

/- RFC 9293 §3.9.1.9, verbatim:

  The application layer MUST be able to specify the Differentiated
  Services field for segments that are sent on a connection (MUST-48).
  The Differentiated Services field includes the 6-bit Differentiated
  Services Codepoint (DSCP) value.  It is not required, but the
  application SHOULD be able to change the Differentiated Services
  field during the connection lifetime (SHLD-21).  TCP implementations
-/

def diffservNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).diffserv

/- RFC 9293 §3.9.2, verbatim:

  Time to Live (TTL):  The TTL value used to send TCP segments MUST be
     configurable (MUST-49).
-/

def ttlNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).ttl

/- RFC 9293 §3.9.2.1, verbatim:

  An application MUST be able to specify a source route when it
  actively opens a TCP connection (MUST-51), and this MUST take
  precedence over a source route received in a datagram (MUST-52).
-/

/-- The source route the application gave at its active OPEN (MUST-51). -/
def userRoute (tr : List (Entry Message)) : Option (List Nat) :=
  (lastCall tr fun | .openActive _ _ r => some r | _ => none).getD none

/- RFC 9293 §3.9.2.1, verbatim:

  When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all
  segments sent on this connection (MUST-53).  If a different source
  route arrives in a later segment, the later definition SHOULD
  override the earlier one (SHLD-24).
-/

/-- The return routes received on processed non-RST segments, oldest first
(RFC 9293 §3.9.2.1 MUST-53, SHLD-24: rejected, dropped, or `<RST>` segments
must not inject or override the connection's return route). -/
def returnRoutes (tr : List (Entry Message)) : List (List Nat) :=
  tr.filterMap fun e => match e with
    | .received x _ =>
      if x.d.action == .process && !x.seg.header.flags.rst then x.arrival.returnRoute else none
    | _ => none

/-- The congestion state in force: the last record, a restart after idle
included. -/
def congestionNow (tr : List (Entry Message)) : Option CongestionVars :=
  (tr.reverse.filterMap fun e => match e with
    | .congestion _ c => some c
    | .idleRestart _ c => some c
    | _ => none).head?

/-- An internal/report bookkeeping entry that may occur in the immediate
reaction burst following an arrival, timer expiry, loss detection, or ICMP
event before any new wire segment, timer, loss, or user call occurs. -/
def Entry.isReaction {Message : Type} : Entry Message → Bool
  | .rtt _ _ | .congestion _ _ | .idleRestart _ _ | .report _ _ | .wire (.cwndReduced _) => true
  | _ => false

/-- Whether an entry is a `.congestion` record. -/
def Entry.isCongestion {Message : Type} : Entry Message → Bool
  | .congestion _ _ => true
  | _ => false

/-- Whether an entry is an `.rtt` measurement. -/
def Entry.isRtt {Message : Type} : Entry Message → Bool
  | .rtt _ _ => true
  | _ => false

/-- End index (exclusive) of the contiguous reaction burst immediately
following index `j`. -/
def reactionEnd {Message : Type} (tr : List (Entry Message)) (j : Nat) : Nat :=
  let rest := tr.drop (j + 1)
  j + 1 + (rest.takeWhile Entry.isReaction).length

/-- The index and entry of the non-reaction event immediately preceding any
trailing reaction entries in `pre`, if one exists. -/
def lastTrigger {Message : Type} (pre : List (Entry Message)) : Option (Nat × Entry Message) :=
  let n := (pre.reverse.takeWhile Entry.isReaction).length
  if n < pre.length then
    let j := pre.length - 1 - n
    pre[j]?.map (j, ·)
  else none

theorem lastTrigger_getElem? {tr : List (Entry Message)} {i : Nat} {e : Entry Message}
    (h : lastTrigger tr = some (i, e)) : tr[i]? = some e := by
  unfold lastTrigger at h
  dsimp only at h
  split at h
  · obtain ⟨entry, lookup, equal⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
    exact lookup
  · cases h

theorem lastTrigger_of_getLast {Message : Type} {tr : List (Entry Message)} {e : Entry Message}
    (h : tr.getLast? = some e) (hnr : e.isReaction = false) :
    lastTrigger tr = some (tr.length - 1, e) := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp h
  unfold lastTrigger
  simp [hnr]

theorem lastTrigger_snoc_reaction (tr : List (Entry Message)) (e : Entry Message)
    (reaction : e.isReaction = true) :
    lastTrigger (tr ++ [e]) = lastTrigger tr := by
  unfold lastTrigger
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.takeWhile_cons, reaction, ↓reduceIte, List.length_cons, List.length_nil, List.length_append]
  set n := (tr.reverse.takeWhile Entry.isReaction).length
  by_cases before : n < tr.length
  · have after : n + 1 < tr.length + 1 := by omega
    have index : tr.length + 1 - 1 - (n + 1) = tr.length - 1 - n := by omega
    rw [ite_eq_left after, ite_eq_left before, index, List.getElem?_append_left (by omega)]
  · have after : ¬ n + 1 < tr.length + 1 := by omega
    rw [ite_eq_right after, ite_eq_right before]

end TcpProtoSpec
