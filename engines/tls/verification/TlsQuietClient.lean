import TlsClientEnabled
import TlsQuicInterface
import TlsEarlyWrite

/-! # `quiet_reachable`, the client window

The QUIC handshake decision (crm/ideas/quic-handshakerun-decision-fable-20261118.md)
names `quiet_reachable`, the analog of `Path.drain` for a QUIC mode: from a
live state, own events alone (TLS hands QUIC a message, `.sent`, or a
secret, `.secret`; never `.took`) reach a position where TLS owes QUIC
nothing (`QuicTlsService.Quiet`). Fable's client-flight decision ("How this
feeds `quiet_reachable`") gives the client window: the messages come from
`client_messages_enabled`, each `OwnMessages.cons` is an `EventStep.sent`,
and the secrets the state holds are reported by `EventStep.secret`.

`Quiet` is a property of a service position; its state part is
`QuietAfter` (`quiet_iff`), so the theorem is stated on states and event
lists, for any history `past` already handed to QUIC:

- `quiet_client_window`: a client holding the server's Finished and not
  its own, with `ClientMessagesInv` and no early data pending, has a path
  of own events to a state that is `QuietAfter` the extended history and
  has sent its Finished. Before each message it reports every secret the
  state holds and `past` lacks (RFC 9001 section 4.1.4: "As keys at a given
  encryption level become available to TLS, TLS indicates to QUIC"), and
  it reports no secret already in `past`.

EndOfEarlyData has no QUIC level (`messageLevel_endOfEarlyData`, RFC 9001
section 8.3), so the theorem takes the early-data case out by hypothesis
(`noEarly`); a QUIC mode without 0-RTT gets it from `noEarlyKeys` and
`reachable_accepted_early_write` (`noEarly_of_earlyWrite`).
-/

namespace TlsEngine

/-- Events from one state to another, each an `EventStep`. -/
inductive EventPath (w : Codec) (k : Crypto) (cfg : Config) : State → List QuicEvent → State → Prop
  | nil (c : State) : EventPath w k cfg c [] c
  | cons {c d e : State} {ev : QuicEvent} {events : List QuicEvent} :
      EventStep w k cfg c ev d → EventPath w k cfg d events e →
      EventPath w k cfg c (ev :: events) e

theorem EventPath.append {w : Codec} {k : Crypto} {cfg : Config} {c d e : State}
    {xs ys : List QuicEvent} (first : EventPath w k cfg c xs d) (second : EventPath w k cfg d ys e) :
    EventPath w k cfg c (xs ++ ys) e := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

/-- The state part of `QuicTlsService.Quiet`: no handshake message is due
from this side, and every secret the state holds is in `past`. -/
def QuietAfter (cfg : Config) (past : List QuicEvent) (c : State) : Prop :=
  (c.failed = false → c.phase ≠ .connected → ¬ LocalTurn cfg c) ∧
  ∀ level fromClient s, levelSecret c level fromClient = some s →
    QuicEvent.secret level fromClient s ∈ past

theorem quiet_iff {w : Codec} (svc : QuicTlsService w) (p : Nat) :
    svc.Quiet p ↔ ∃ c, svc.states[p]? = some c ∧ QuietAfter svc.cfg (svc.events.take p) c :=
  Iff.rfl

/-- An event TLS produces on its own: a message handed to QUIC, a secret, or
an abort. -/
def QuicEvent.Own : QuicEvent → Prop
  | .sent _ _ | .secret _ _ _ | .aborted _ => True
  | _ => False

/-- Every level and direction. -/
def levelPairs : List (Level × Bool) :=
  [(.initial, true), (.initial, false), (.zeroRtt, true), (.zeroRtt, false),
    (.handshake, true), (.handshake, false), (.oneRtt, true), (.oneRtt, false)]

theorem mem_levelPairs (level : Level) (fromClient : Bool) : (level, fromClient) ∈ levelPairs := by
  cases level <;> cases fromClient <;> simp [levelPairs]

/-- Report the secrets of the pairs `ps` that `c` holds and `past` lacks. -/
theorem report_pairs {w : Codec} {k : Crypto} {cfg : Config} (c : State) :
    ∀ (ps : List (Level × Bool)) (past : List QuicEvent),
      ∃ events, EventPath w k cfg c events c ∧
        (∀ ev ∈ events, ∃ l f s, ev = .secret l f s ∧ levelSecret c l f = some s) ∧
        (∀ ev ∈ events, ev ∉ past) ∧ events.Nodup ∧
        ∀ l f s, (l, f) ∈ ps → levelSecret c l f = some s → .secret l f s ∈ past ++ events
  | [], past => ⟨[], .nil c, by simp, by simp, .nil, by simp⟩
  | (l, f) :: ps, past => by
    classical
    by_cases fresh : ∃ s, levelSecret c l f = some s ∧ QuicEvent.secret l f s ∉ past
    · obtain ⟨s, held, notIn⟩ := fresh
      obtain ⟨events, path, secret, new, nodup, all⟩ :=
        report_pairs c ps (past ++ [.secret l f s])
      refine ⟨.secret l f s :: events, .cons (.secret held) path, ?_, ?_, ?_, ?_⟩
      · intro ev mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨l, f, s, rfl, held⟩
        · exact secret ev mem
      · intro ev mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact notIn
        · exact fun h => new ev mem (List.mem_append_left _ h)
      · exact List.nodup_cons.mpr ⟨fun h => new _ h (by simp), nodup⟩
      · intro l' f' s' mem held'
        have := all l' f' s'
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq
          rw [held] at held'
          cases held'
          simp
        · simpa using this mem held'
    · obtain ⟨events, path, secret, new, nodup, all⟩ := report_pairs c ps past
      refine ⟨events, path, secret, new, nodup, ?_⟩
      intro l' f' s' mem held'
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        by_contra out
        exact fresh ⟨s', held', fun h => out (List.mem_append_left _ h)⟩
      · exact all l' f' s' mem held'

/-- Report every secret `c` holds and `past` lacks. -/
theorem report_all {w : Codec} {k : Crypto} {cfg : Config} (c : State) (past : List QuicEvent) :
    ∃ events, EventPath w k cfg c events c ∧
      (∀ ev ∈ events, ∃ l f s, ev = .secret l f s ∧ levelSecret c l f = some s) ∧
      (∀ ev ∈ events, ev ∉ past) ∧ events.Nodup ∧
      ∀ l f s, levelSecret c l f = some s → .secret l f s ∈ past ++ events := by
  obtain ⟨events, path, secret, new, nodup, all⟩ := report_pairs (w := w) (k := k) (cfg := cfg) c
    levelPairs past
  exact ⟨events, path, secret, new, nodup, fun l f s => all l f s (mem_levelPairs l f)⟩

/-- What the path of own events gives: own events only, no secret already
in `past`, and before each message every secret the state then holds is in
the history (RFC 9001 section 4.1.4). -/
def OwnEvents (w : Codec) (k : Crypto) (cfg : Config) (c : State) (past events : List QuicEvent) :
    Prop :=
  (∀ ev ∈ events, ev.Own) ∧ (∀ ev ∈ events, ∀ l f s, ev = .secret l f s → ev ∉ past) ∧
  ∀ pre l m post, events = pre ++ .sent l m :: post →
    ∃ c', EventPath w k cfg c pre c' ∧
      ∀ l' f s, levelSecret c' l' f = some s → .secret l' f s ∈ past ++ pre

/-- A list of secret events holds no `.sent`. -/
theorem sent_not_secret {xs : List QuicEvent} {l : Level} {m : Body}
    (secret : ∀ ev ∈ xs, ∃ l f s, ev = QuicEvent.secret l f s) : QuicEvent.sent l m ∉ xs := by
  intro mem
  obtain ⟨_, _, _, h⟩ := secret _ mem
  cases h

/-- Split `xs ++ y :: ys = pre ++ z :: post` where `xs` holds no `z`. -/
theorem split_at_sent {xs ys pre post : List QuicEvent} {l l' : Level} {m m' : Body}
    (secret : ∀ ev ∈ xs, ∃ l f s, ev = QuicEvent.secret l f s)
    (eq : xs ++ .sent l m :: ys = pre ++ .sent l' m' :: post) :
    pre = xs ∨ ∃ pre', pre = xs ++ .sent l m :: pre' ∧ ys = pre' ++ .sent l' m' :: post := by
  rcases List.append_eq_append_iff.mp eq with ⟨a', hpre, rest⟩ | ⟨c', hxs, rest⟩
  · cases a' with
    | nil => left; simpa using hpre
    | cons x a'' =>
      simp only [List.cons_append, List.cons.injEq] at rest
      obtain ⟨hx, hys⟩ := rest
      right
      exact ⟨a'', by rw [hpre, hx], hys⟩
  · cases c' with
    | nil => left; simpa using hxs.symm
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at rest
      exfalso
      exact sent_not_secret (l := l') (m := m') secret (by rw [hxs, rest.1]; simp)

/-- Own messages without EndOfEarlyData or KeyUpdate become `.sent` events,
each preceded by the secrets its state holds. -/
theorem OwnMessages.events {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {ms : List Body}
    (own : OwnMessages w k cfg c ms d) (running : c.failed = false)
    (levels : ∀ m ∈ ms, m ≠ .endOfEarlyData ∧ ∀ r, m ≠ .keyUpdate r) :
    ∀ past, ∃ events, EventPath w k cfg c events d ∧ OwnEvents w k cfg c past events ∧
      d.failed = false := by
  induction own with
  | nil c =>
    intro past
    exact ⟨[], .nil c, ⟨by simp, by simp, fun pre l m post h => by simp at h⟩, running⟩
  | @cons c d m p rest order checked sender encodable _ ih =>
    intro past
    obtain ⟨reported, rpath, rsecret, rnew, _, rall⟩ :=
      report_all (w := w) (k := k) (cfg := cfg) c past
    have secretOnly : ∀ ev ∈ reported, ∃ l f s, ev = QuicEvent.secret l f s := fun ev mem => by
      obtain ⟨l, f, s, h, _⟩ := rsecret ev mem
      exact ⟨l, f, s, h⟩
    have lv := levels m (List.mem_cons_self ..)
    obtain ⟨level, hlevel⟩ : ∃ level, stateLevel c m = some level := by
      cases m <;> simp_all [stateLevel, messageLevel]
    have short : m.enc.length < 2 ^ 24 := encodable.2
    have sent : EventStep w k cfg c (.sent level m) (commitMessage w k cfg c cfg.side m p) :=
      .sent running order checked sender encodable hlevel short
    obtain ⟨events, path, ⟨eown, enew, ekeys⟩, failed⟩ :=
      ih (by rw [commit_failed]; exact running) (fun m' mem => levels m' (List.mem_cons_of_mem _ mem))
        (past ++ reported ++ [.sent level m])
    refine ⟨reported ++ .sent level m :: events,
      rpath.append (.cons sent path), ⟨?_, ?_, ?_⟩, failed⟩
    · intro ev mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨l, f, s, rfl, _⟩ := rsecret ev mem
        trivial
      · rcases List.mem_cons.mp mem with rfl | mem
        · trivial
        · exact eown ev mem
    · intro ev mem l f s eq
      rcases List.mem_append.mp mem with mem | mem
      · exact rnew ev mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · cases eq
        · exact fun h => enew ev mem l f s eq (by simp [h])
    · intro pre l m' post eq
      rcases split_at_sent secretOnly eq with rfl | ⟨pre', rfl, rest⟩
      · exact ⟨c, rpath, rall⟩
      · obtain ⟨c', path', keys⟩ := ekeys pre' l m' post rest
        exact ⟨c', rpath.append (.cons sent path'), fun l' f s held => by
          simpa using keys l' f s held⟩

/-- A client flight is its Finished after messages that each have a QUIC
level (RFC 8446 section 2, Figure 1). -/
theorem ClientFlight.split {flight : List Body} (shape : ClientFlight flight) :
    ∃ init v, flight = init ++ [.finished v] ∧
      ∀ m ∈ flight, m ≠ .endOfEarlyData ∧ ∀ r, m ≠ .keyUpdate r := by
  match flight, shape with
  | [.finished _], _ => exact ⟨[], _, rfl, by simp⟩
  | [.certificate _, .finished _], _ => exact ⟨[_], _, rfl, by simp⟩
  | [.certificateVerify _, .finished _], _ => exact ⟨[_], _, rfl, by simp⟩
  | [.certificate _, .certificateVerify _, .finished _], _ => exact ⟨[_, _], _, rfl, by simp⟩

/-- The last message of a client's own messages is its Finished: the client
is connected after it (RFC 8446 section 4.4.4). -/
theorem OwnMessages.finished_connected {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {ms : List Body} {v : Bytes} (own : OwnMessages w k cfg c (ms ++ [.finished v]) d)
    (client : cfg.side = .client) : d.phase = .connected := by
  induction ms generalizing c with
  | nil =>
    cases own with
    | cons order _ _ _ rest =>
      cases rest
      rw [commitMessage_phase]
      rw [client] at order
      cases h : c.phase <;> simp [nextPhase, h] at order <;>
        simp_all
  | cons m ms ih =>
    cases own with
    | cons _ _ _ _ rest => exact ih rest

/-- RFC 9001 sections 4.1.4 and 8.3 with RFC 8446 sections 4.4 and 4.5:
`quiet_reachable` in the client window. A client that holds the server's
Finished and not its own, with no early data pending, reaches by own events
alone a state that has sent its Finished and owes QUIC nothing after the
history `past`. -/
theorem quiet_client_window {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (inv : ClientMessagesInv w k cfg c)
    (client : cfg.side = .client)
    (owes : c.serverFinished = true ∧ c.clientFinished = false) (running : c.failed = false)
    (noEarly : ¬ (c.earlyAccepted = true ∧ c.earlyEnded = false)) (past : List QuicEvent) :
    ∃ events d, EventPath w k cfg c events d ∧ OwnEvents w k cfg c past events ∧
      QuietAfter cfg (past ++ events) d ∧ d.clientFinished = true ∧ d.failed = false := by
  obtain ⟨flight, d, shape, own, finished, failed⟩ :=
    client_messages_enabled supported inv client owes running
  simp only [noEarly, ↓reduceIte, List.nil_append] at own
  obtain ⟨init, v, hflight, levels⟩ := shape.split
  have connected : d.phase = .connected := by
    rw [hflight] at own
    exact own.finished_connected client
  obtain ⟨events, path, ⟨eown, enew, ekeys⟩, _⟩ := own.events running levels past
  obtain ⟨reported, rpath, rsecret, rnew, _, rall⟩ :=
    report_all (w := w) (k := k) (cfg := cfg) d (past ++ events)
  refine ⟨events ++ reported, d, path.append rpath, ⟨?_, ?_, ?_⟩,
    ⟨fun _ h => absurd connected h, fun l f s held => by simpa using rall l f s held⟩,
    finished, failed⟩
  · intro ev mem
    rcases List.mem_append.mp mem with mem | mem
    · exact eown ev mem
    · obtain ⟨l, f, s, rfl, _⟩ := rsecret ev mem
      trivial
  · intro ev mem l f s eq
    rcases List.mem_append.mp mem with mem | mem
    · exact enew ev mem l f s eq
    · exact fun h => rnew ev mem (List.mem_append_left _ h)
  · intro pre l m post eq
    rcases List.append_eq_append_iff.mp eq with ⟨a', hpre, rest⟩ | ⟨c', hevents, rest⟩
    · exfalso
      have secretOnly : ∀ ev ∈ reported, ∃ l f s, ev = QuicEvent.secret l f s := fun ev mem => by
        obtain ⟨l, f, s, h, _⟩ := rsecret ev mem
        exact ⟨l, f, s, h⟩
      exact sent_not_secret (l := l) (m := m) secretOnly (by rw [rest]; simp)
    · cases c' with
      | nil =>
        exfalso
        have secretOnly : ∀ ev ∈ reported, ∃ l f s, ev = QuicEvent.secret l f s :=
          fun ev mem => by
            obtain ⟨l, f, s, h, _⟩ := rsecret ev mem
            exact ⟨l, f, s, h⟩
        exact sent_not_secret (l := l) (m := m) secretOnly (by simp at rest; rw [← rest]; simp)
      | cons x c'' =>
        simp only [List.cons_append, List.cons.injEq] at rest
        obtain ⟨hx, _⟩ := rest
        exact ekeys pre l m c'' (by rw [hevents, hx])

/-- With no early write key (a QUIC mode without 0-RTT, `noEarlyKeys`), a
reachable client has no early data pending. -/
theorem noEarly_of_earlyWrite {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (client : cfg.side = .client)
    (none_ : e.connection.earlyWrite = none) :
    ¬ (e.connection.earlyAccepted = true ∧ e.connection.earlyEnded = false) := by
  rintro ⟨accepted, waiting⟩
  obtain ⟨t, some_, _⟩ := reachable_accepted_early_write reach client accepted waiting
  rw [none_] at some_
  cases some_

#print axioms quiet_client_window
#print axioms noEarly_of_earlyWrite

end TlsEngine
