import TlsClientBudget
import TlsClientEnabled
import TlsSendCursor

/-! # The client's last flight goes out: `client_flight_enabled`

Fable's `client_flight_enabled` decision (2026-11-18), "The statement". A
reachable client that holds the server's Finished, has not sent its own and
whose write side is open (`ClientOwes`) reaches its Finished by its own
actions alone (`Own`): drain the queue, flush what it holds, send
EndOfEarlyData when early data was accepted and not yet ended (RFC 8446
section 4.5), then send `{Certificate*} {CertificateVerify*} Finished` as
one flight (section 2, Figure 1). Every send is taken with every effect
held and then flushed one effect at a time, so only `1 ≤ outputLimit` is
needed (`send_any_limit`).

There is no liveness hypothesis: in this window the client reads no record
(`ReadsRecords`, section 4.4.4), so the peer controls nothing.

- The messages come from `client_messages_enabled`.
- The records come from `SendChunks.exists_records`, with room from
  `reachable_clientRecordsInv` (the handshake key) and the budget's early
  clause (the early key, for EndOfEarlyData).
- `client_flight_enabled_with`: for a Certificate the client chooses with
  `LocalFlight`'s own premises, the flight starts with it (so the theorem
  above is not met only by declining, section 4.4.2).
-/

namespace TlsEngine

noncomputable section

/-! ## Own actions and their message inputs -/

theorem sends_append (xs ys : List Action) : sends (xs ++ ys) = sends xs ++ sends ys :=
  List.filterMap_append

theorem sends_flushes (all : List Effect) :
    sends (all.flatMap fun _ => [Action.input .flush, .drain]) = [] := by
  induction all with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons, sends_append, ih]
    rfl

theorem sends_drains (n : Nat) : sends (List.replicate n .drain) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show (Action.drain :: List.replicate n .drain) =
      [Action.drain] ++ List.replicate n .drain from rfl, sends_append, ih]
    rfl

theorem own_flushes (all : List Effect) :
    ∀ a ∈ all.flatMap (fun _ => [Action.input .flush, .drain]), Own a := by
  intro a member
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨_, _, rfl | rfl⟩ := member
  · exact .flush
  · exact .drain

theorem own_drains (n : Nat) : ∀ a ∈ List.replicate n Action.drain, Own a := by
  intro a member
  rw [(List.mem_replicate.mp member).2]
  exact .drain

/-! ## Inputs taken with every effect held (RFC 8446 section 5.1) -/

/-- An emit that holds every effect. -/
theorem emit_hold (d : State) (all : List Effect) (empty : d.outgoing = []) :
    Emit d all { d with outgoing := all } [] := by
  by_cases none : all = []
  · subst none
    rw [State.outgoing_self d empty]
    exact Emit.all d []
  · simpa using Emit.held d [] all none

/-- An input whose step holds every effect, then one flush and one drain
per effect. -/
theorem held_path {w : Codec} {k : Crypto} {cfg : Config} (room : 1 ≤ cfg.outputLimit)
    {c d : State} {input : Input} {all : List Effect}
    (step : Step w k cfg c input { d with outgoing := all } []) (running : d.failed = false)
    (empty : d.outgoing = []) :
    Path w k cfg ⟨c, []⟩ (.input input :: all.flatMap fun _ => [.input .flush, .drain])
      (.silent :: all.flatMap fun e => [.silent, .output (some e)]) ⟨d, []⟩ := by
  have first : Transition w k cfg ⟨c, []⟩ (.input input) .silent
      ⟨{ d with outgoing := all }, []⟩ := by
    have t := Transition.input c { d with outgoing := all } [] [] input step (by simp)
    simpa using t
  have rest := flush_path (w := w) (k := k) room all { d with outgoing := all } running rfl
  have shape : ({ { d with outgoing := all } with outgoing := [] } : State) = d :=
    State.outgoing_self d empty
  rw [shape] at rest
  exact Path.cons first rest

theorem SendChunks.failed {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (sent : SendChunks w k cfg c bytes d effects) :
    d.failed = c.failed := by
  have same := sent.same
  unfold SameButWrite at same
  rw [same]

theorem LocalFlight.failed {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) : d.failed = c.failed := by
  induction flight with
  | last => exact commit_failed ..
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih.trans (commit_failed ..)

/-- A direct send, every effect held, then flushed. -/
theorem send_path {w : Codec} {k : Crypto} {cfg : Config} (room : 1 ≤ cfg.outputLimit)
    {c sent : State} {m : Body} {p : Phase} {effects : List Effect}
    (running : c.failed = false) (closed : c.writeClosed = false)
    (canceled : c.writeCanceled = false) (order : nextPhase w c cfg.side m = some p)
    (checked : Good (handshakeChecks w k cfg c cfg.side m))
    (sender : SenderChecks w k cfg c.nowMs c cfg.side m) (encodable : w.encodable m)
    (chunks : SendChunks w k cfg c (w.encode m) sent effects)
    (fewest : effects.length ≤ ((w.encode m).length + 16383) / 16384) (quiet : c.outgoing = []) :
    Path w k cfg ⟨c, []⟩
      (.input (.send m) ::
        (effects ++ compatibilityEffects w cfg c [m] ++ messageEffects w k cfg c cfg.side m).flatMap
          fun _ => [.input .flush, .drain])
      (.silent ::
        (effects ++ compatibilityEffects w cfg c [m] ++ messageEffects w k cfg c cfg.side m).flatMap
          fun e => [.silent, .output (some e)])
      ⟨commitMessage w k cfg sent cfg.side m p, []⟩ := by
  have empty : (commitMessage w k cfg sent cfg.side m p).outgoing = [] := by
    rw [commitMessage_outgoing, chunks.outgoing, quiet]
  refine held_path room ?_ (by rw [commit_failed, chunks.failed]; exact running) empty
  exact Step.send c sent m p effects running closed canceled order checked sender encodable chunks
    fewest quiet _ _ (emit_hold _ _ empty)

/-- A flight, every effect held, then flushed. -/
theorem sendFlight_path {w : Codec} {k : Crypto} {cfg : Config} (room : 1 ≤ cfg.outputLimit)
    {c planned sent : State} {messages : List Body} {semantic wire : List Effect}
    (running : c.failed = false) (closed : c.writeClosed = false)
    (canceled : c.writeCanceled = false) (flight : LocalFlight w k cfg c messages planned semantic)
    (chunks : SendChunks w k cfg c (messages.flatMap w.encode) sent wire)
    (fewest : wire.length ≤ ((messages.flatMap w.encode).length + 16383) / 16384)
    (quiet : c.outgoing = []) :
    Path w k cfg ⟨c, []⟩
      (.input (.sendFlight messages) ::
        (wire ++ compatibilityEffects w cfg c messages ++ semantic).flatMap
          fun _ => [.input .flush, .drain])
      (.silent ::
        (wire ++ compatibilityEffects w cfg c messages ++ semantic).flatMap
          fun e => [.silent, .output (some e)])
      ⟨sentFlight c planned sent, []⟩ := by
  have empty : (sentFlight c planned sent).outgoing = [] := by
    show planned.outgoing = []
    rw [flight.outgoing, quiet]
  refine held_path room ?_ (by show planned.failed = false; rw [flight.failed]; exact running) empty
  exact Step.sendFlight c planned sent messages wire semantic running closed canceled flight chunks
    fewest quiet _ _ (emit_hold _ _ empty)

/-! ## From own messages to a flight -/

/-- Own messages whose only key-changing message is the last make one
`LocalFlight` (section 5.1). -/
theorem OwnMessages.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} (own : OwnMessages w k cfg c messages d) (nonempty : messages ≠ [])
    (inner : ∀ m ∈ messages.dropLast, boundaryMessage m = false) :
    ∃ effects, LocalFlight w k cfg c messages d effects := by
  induction own with
  | nil => exact absurd rfl nonempty
  | @cons c d m p rest order checked sender encodable tail ih =>
    cases rest with
    | nil =>
      cases tail
      exact ⟨_, LocalFlight.last c m p order checked sender encodable⟩
    | cons n ns =>
      have notBoundary : boundaryMessage m = false := inner m (by simp)
      obtain ⟨effects, flight⟩ := ih (by simp) (fun x hx => inner x (by
        rw [List.dropLast_cons_of_ne_nil (by simp)]; exact List.mem_cons_of_mem _ hx))
      exact ⟨_, LocalFlight.more c d m (n :: ns) p effects notBoundary order checked sender
        encodable flight⟩

theorem ClientFlight.inner {flight : List Body} (shape : ClientFlight flight) :
    ∀ m ∈ flight.dropLast, boundaryMessage m = false := by
  match flight, shape with
  | [.finished _], _ => simp
  | [.certificate _, .finished _], _ => simp [boundaryMessage]
  | [.certificateVerify _, .finished _], _ => simp [boundaryMessage]
  | [.certificate _, .certificateVerify _, .finished _], _ => simp [boundaryMessage]

theorem ClientFlight.ne_nil {flight : List Body} (shape : ClientFlight flight) : flight ≠ [] := by
  match flight, shape with
  | [.finished _], _ | [.certificate _, .finished _], _
  | [.certificateVerify _, .finished _], _
  | [.certificate _, .certificateVerify _, .finished _], _ => simp

/-- A client flight is at most what is owed (section 2, Figure 1): a
Certificate comes from a phase owing three, a CertificateVerify from one
owing two. -/
theorem ClientFlight.length_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {flight : List Body} (shape : ClientFlight flight) (client : cfg.side = .client)
    (own : OwnMessages w k cfg c flight d) : flight.length ≤ clientOwed c.phase := by
  have three : ∀ (x : Certificate) (p : Phase), nextPhase w c .client (.certificate x) = some p →
      3 ≤ clientOwed c.phase := by
    intro x p order
    cases hph : c.phase <;> simp [nextPhase, hph] at order <;> simp [clientOwed]
  have two : ∀ (x : CertificateVerify) (p : Phase),
      nextPhase w c .client (.certificateVerify x) = some p → 2 ≤ clientOwed c.phase := by
    intro x p order
    cases hph : c.phase <;> simp [nextPhase, hph] at order <;> simp [clientOwed]
  have one : 1 ≤ clientOwed c.phase := by cases c.phase <;> simp [clientOwed]

  match flight, shape, own with
  | [.finished _], _, _ => simpa using one
  | [.certificate x, .finished _], _, .cons order _ _ _ _ =>
    have := three x _ (by rw [← client]; exact order)
    simp only [List.length_cons, List.length_nil]; omega
  | [.certificateVerify x, .finished _], _, .cons order _ _ _ _ =>
    have := two x _ (by rw [← client]; exact order)
    simp only [List.length_cons, List.length_nil]; omega
  | [.certificate x, .certificateVerify _, .finished _], _, .cons order _ _ _ _ =>
    have := three x _ (by rw [← client]; exact order)
    simp only [List.length_cons, List.length_nil]; omega

/-! ## Room for the records -/

theorem Supported.room {w : Codec} {k : Crypto} {cfg : Config} (supported : Supported w k cfg) :
    1 ≤ cfg.outputLimit := by
  have := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

theorem Supported.aead {w : Codec} {k : Crypto} {cfg : Config} (supported : Supported w k cfg) :
    AeadServicesOk k :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Supported.suiteInfo {w : Codec} {k : Crypto} {cfg : Config} (supported : Supported w k cfg)
    {s : UInt16} (member : s ∈ cfg.suites) :
    ∃ info, k.suite s = some info ∧ handshakeRecords < info.recordLimit ∧
      info.recordLimit ≤ 2 ^ 64 := by
  obtain ⟨info, known, _, _, _, room, limit, _⟩ := supported.2.2.2.2.2.2.2.2.2.2.1 s member
  exact ⟨info, known, room, limit⟩

/-- In the window, with no early data owed, the client writes under its
handshake key (section 4.5: the early key ends with EndOfEarlyData). -/
theorem window_writeTraffic {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (owes : ClientOwes cfg e.connection)
    (done : ¬ (e.connection.earlyAccepted = true ∧ e.connection.earlyEnded = false)) :
    writeTraffic cfg e.connection = e.connection.write := by
  obtain ⟨client, server, own, _⟩ := owes
  obtain ⟨phase, _⟩ := reachable_window reach server own
  obtain ⟨_, _, _, _, s5, s6⟩ := reach.recordsShape client
  unfold writeTraffic
  split
  · rename_i h
    obtain ⟨_, _, _, ended, some_⟩ := h
    rcases phase with start | verify | fin
    · exact absurd ⟨s6 (by simp [AfterEE, EarlyWindow, start]) some_, ended⟩ done
    · rw [s5 (Or.inr (Or.inr (by simp [LaterPhase, verify])))] at some_; cases some_
    · rw [s5 (Or.inr (Or.inr (by simp [LaterPhase, fin])))] at some_; cases some_
  · rfl

/-! ## The flight with no early data owed -/

theorem ClientOwes.commit {w : Codec} {k : Crypto} {cfg : Config} {c sent : State} {m : Body}
    {p : Phase} (owes : ClientOwes cfg c) (same : SameButWrite c sent)
    (notFinished : ∀ v, m ≠ .finished v) : ClientOwes cfg (commitMessage w k cfg sent .client m p) := by
  obtain ⟨client, server, own, running, closed, canceled⟩ := owes
  have s : sent.serverFinished = c.serverFinished ∧ sent.clientFinished = c.clientFinished ∧
      sent.failed = c.failed ∧ sent.writeClosed = c.writeClosed ∧
      sent.writeCanceled = c.writeCanceled := by
    rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨client, ?_, ?_, ?_, ?_, ?_⟩
  · rw [commit_serverFinished]
    cases m <;> simp only [s.1, server]
    exact absurd rfl (notFinished _)
  · rw [commit_clientFinished]
    cases m <;> simp only [s.2.1, own]
    exact absurd rfl (notFinished _)
  · rw [commit_failed, s.2.2.1, running]
  · rw [commit_writeClosed, s.2.2.2.1, closed]
  · rw [commit_writeCanceled, s.2.2.2.2, canceled]

/-- From a quiet endpoint with no early data owed, a client flight of own
messages goes out as one `.sendFlight` under the handshake key. The final
connection is the flight's last state with the write counters moved. -/
theorem flight_path {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {flight : List Body}
    (supported : Supported w k cfg) (reach : Reachable w k cfg ⟨c, []⟩)
    (owes : ClientOwes cfg c) (quiet : c.outgoing = [])
    (done : ¬ (c.earlyAccepted = true ∧ c.earlyEnded = false)) (shape : ClientFlight flight)
    (messages : OwnMessages w k cfg c flight d) :
    ∃ actions observations e',
      Path w k cfg ⟨c, []⟩ actions observations e' ∧ (∀ a ∈ actions, Own a) ∧
      sends actions = [.sendFlight flight] ∧ SameButWrite d e'.connection ∧
      e'.connection.outgoing = [] ∧ e'.output = [] := by
  have owes' := owes
  obtain ⟨client, _, _, running, closed, canceled⟩ := owes'
  obtain ⟨semantic, localFlight⟩ := messages.localFlight shape.ne_nil shape.inner
  have records : ClientRecordsInv k cfg c := reachable_clientRecordsInv supported reach owes
  obtain ⟨epoch, member, room, _⟩ := records
  obtain ⟨info, known, limits, small⟩ := supported.suiteInfo member
  have traffic : writeTraffic cfg c = c.write := window_writeTraffic reach owes done
  have length := shape.length_le client messages
  have bound := flight_records localFlight.encodable
  obtain ⟨wire, chunks, count⟩ := SendChunks.exists_records (w := w) (k := k) (cfg := cfg)
    supported.aead small (flight.flatMap w.encode).length (flight.flatMap w.encode) c (by omega)
    (by rw [traffic]; simp [trafficSuite, epoch, known])
    (by rw [traffic, epoch]; simp)
    (by
      rw [traffic]
      have : 1025 * flight.length ≤ 1025 * clientOwed c.phase := Nat.mul_le_mul_left _ length
      unfold handshakeRecords at limits
      omega)
  have path := sendFlight_path supported.room running closed canceled localFlight chunks
    (le_of_eq count) quiet
  refine ⟨_, _, _, path, ?_, ?_, rfl, ?_, rfl⟩
  · intro a member
    rcases List.mem_cons.mp member with rfl | member
    · exact .sendFlight _
    · exact own_flushes _ a member
  · rw [show ∀ (x : Action) (xs : List Action), x :: xs = [x] ++ xs from fun _ _ => rfl,
      sends_append, sends_flushes]
    rfl
  · show d.outgoing = []
    rw [localFlight.outgoing, quiet]

/-- From a quiet endpoint with no early data owed: one flight, ending with
the client's Finished. -/
theorem flight_from_quiet {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (reach : Reachable w k cfg ⟨c, []⟩)
    (owes : ClientOwes cfg c) (quiet : c.outgoing = [])
    (done : ¬ (c.earlyAccepted = true ∧ c.earlyEnded = false)) :
    ∃ actions observations e' flight,
      Path w k cfg ⟨c, []⟩ actions observations e' ∧ (∀ a ∈ actions, Own a) ∧
      ClientFlight flight ∧ sends actions = [.sendFlight flight] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.outgoing = [] ∧ e'.output = [] := by
  have owes' := owes
  obtain ⟨client, server, own, running, _⟩ := owes'
  have inv : ClientMessagesInv w k cfg c := reachable_clientMessagesInv reach client server own
  obtain ⟨flight, d, shape, messages, finished, failed⟩ :=
    client_messages_enabled supported inv client ⟨server, own⟩ running
  simp only [done, ↓reduceIte, List.nil_append] at messages
  obtain ⟨actions, observations, e', path, owned, sent, same, outgoing, output⟩ :=
    flight_path supported reach owes quiet done shape messages
  refine ⟨actions, observations, e', flight, path, owned, shape, sent, ?_, ?_, outgoing, output⟩
  · rw [same]; exact failed
  · rw [same]; exact finished

/-! ## EndOfEarlyData (RFC 8446 section 4.5) -/

/-- From a quiet endpoint owing EndOfEarlyData: its send, under the early
write key the client holds (`reachable_accepted_early_write`, section 4.5),
every effect held and then flushed. The client still owes its flight, with
early data ended. -/
theorem eoed_from_quiet {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (reach : Reachable w k cfg ⟨c, []⟩)
    (owes : ClientOwes cfg c) (quiet : c.outgoing = [])
    (early : c.earlyAccepted = true ∧ c.earlyEnded = false) :
    ∃ (observations : List Observation) (d : State) (effects : List Effect),
      Path w k cfg ⟨c, []⟩ (.input (.send .endOfEarlyData) ::
        effects.flatMap fun _ => [.input .flush, .drain]) observations ⟨d, []⟩ ∧
      ClientOwes cfg d ∧ d.outgoing = [] ∧ d.earlyEnded = true := by
  have owes' := owes
  obtain ⟨client, server, own, running, closed, canceled⟩ := owes'
  have inv : ClientMessagesInv w k cfg c := reachable_clientMessagesInv reach client server own
  have start : c.phase = .clientStart := inv.2.2.1 early.1 early.2
  have noRequest : c.initialRequest = none := inv.2.2.2.1 early.1
  have one := endOfEarlyData_own (w := w) (k := k) client start early.1 early.2 noRequest
  have records : ClientRecordsInv k cfg c := reachable_clientRecordsInv supported reach owes
  obtain ⟨_, _, _, earlyKey⟩ := records
  have encoded : (w.encode .endOfEarlyData).length = 4 := by
    rw [Codec.encode_length]
    simp [Tls.Body.enc, Tls.endOfEarlyDataG, Tls.emptyG]
  -- section 4.5: the record goes under the early write key, which the client holds
  obtain ⟨t, ht, traffic, _, tEarly, _⟩ :=
    reachable_accepted_early_write reach client early.1 early.2
  have traffic' : writeTraffic cfg c = t := traffic
  obtain ⟨_, earlyMember, below⟩ := earlyKey t ht
  obtain ⟨info, known, _, small⟩ := supported.suiteInfo earlyMember
  have suite : k.suite (trafficSuite c (writeTraffic cfg c)) = some info := by
    rw [traffic']; simp [trafficSuite, tEarly, known]
  have fits_epoch : (writeTraffic cfg c).epoch ≠ .plaintext := by
    rw [traffic', tEarly]; simp
  have fits_room : (writeTraffic cfg c).sequence + 1 < info.recordLimit := by
    rw [traffic']
    have := below info known
    omega
  obtain ⟨effects, chunks, count⟩ := SendChunks.exists_records (w := w) (k := k) (cfg := cfg)
    supported.aead small (w.encode .endOfEarlyData).length (w.encode .endOfEarlyData) c (by omega)
    suite fits_epoch (by rw [encoded]; omega)
  rw [← client] at one
  cases one with
  | cons order checked sender encodable rest =>
    cases rest
    have path := send_path supported.room running closed canceled order checked sender encodable
      chunks (le_of_eq count) quiet
    refine ⟨_, _, _, path, ?_, ?_, ?_⟩
    · rw [client]
      exact owes.commit chunks.same (fun v h => by cases h)
    · rw [commitMessage_outgoing, chunks.outgoing, quiet]
    · rw [commit_earlyEnded]

/-! ## The theorems -/

/-- Fable's `client_flight_enabled` (RFC 8446 section 2, Figure 1; sections
4.4.4, 4.5 and 5.1). A reachable client that holds the server's Finished and
not its own, with its write side open, sends its last flight by its own
actions alone: EndOfEarlyData first when early data was accepted and not yet
ended, then one flight `{Certificate*} {CertificateVerify*} Finished`. It
ends with its Finished sent, nothing held, nothing queued, and no failure. -/
theorem client_flight_enabled {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (supported : Supported w k cfg) (reach : Reachable w k cfg e)
    (owes : ClientOwes cfg e.connection) :
    ∃ actions observations e' flight,
      Path w k cfg e actions observations e' ∧ (∀ a ∈ actions, Own a) ∧
      ClientFlight flight ∧
      sends actions =
        (if e.connection.earlyAccepted = true ∧ e.connection.earlyEnded = false
          then [.send .endOfEarlyData] else []) ++ [.sendFlight flight] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.outgoing = [] ∧ e'.output = [] := by
  obtain ⟨c, out⟩ := e
  have running : c.failed = false := owes.2.2.2.1
  have drained := Path.drain w k cfg c out
  have flushed := flush_path (w := w) (k := k) supported.room c.outgoing c running rfl
  have quietPath := drained.append flushed
  have reach0 := quietPath.reachable reach
  have owes0 : ClientOwes cfg { c with outgoing := [] } := owes
  have quietOwn : ∀ a ∈ List.replicate out.length Action.drain ++
      c.outgoing.flatMap (fun _ => [Action.input .flush, .drain]), Own a := by
    intro a member
    rcases List.mem_append.mp member with member | member
    · exact own_drains _ a member
    · exact own_flushes _ a member
  have quietSends : sends (List.replicate out.length Action.drain ++
      c.outgoing.flatMap (fun _ => [Action.input .flush, .drain])) = [] := by
    rw [sends_append, sends_drains, sends_flushes]; rfl
  by_cases early : c.earlyAccepted = true ∧ c.earlyEnded = false
  · obtain ⟨_, d, effects, eoed, owesD, quietD, ended⟩ :=
      eoed_from_quiet supported reach0 owes0 rfl early
    have reachD := eoed.reachable reach0
    obtain ⟨actions, observations, e', flight, path, owned, shape, sent, failed, finished,
      outgoing, output⟩ := flight_from_quiet supported reachD owesD quietD (by simp [ended])
    refine ⟨_, _, e', flight, quietPath.append (eoed.append path), ?_, shape, ?_, failed,
      finished, outgoing, output⟩
    · intro a member
      rcases List.mem_append.mp member with member | member
      · exact quietOwn a member
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_cons.mp member with rfl | member
        · exact .send _
        · exact own_flushes _ a member
      · exact owned a member
    · simp only [early, and_self, ↓reduceIte]
      rw [sends_append, quietSends, sends_append, sent,
        show ∀ (x : Action) (xs : List Action), x :: xs = [x] ++ xs from fun _ _ => rfl,
        sends_append, sends_flushes]
      rfl
  · obtain ⟨actions, observations, e', flight, path, owned, shape, sent, failed, finished,
      outgoing, output⟩ := flight_from_quiet supported reach0 owes0 rfl early
    refine ⟨_, _, e', flight, quietPath.append path, ?_, shape, ?_, failed, finished, outgoing,
      output⟩
    · intro a member
      rcases List.mem_append.mp member with member | member
      · exact quietOwn a member
      · exact owned a member
    · simp only [early, ↓reduceIte, List.nil_append]
      rw [sends_append, quietSends, sent]
      rfl

#print axioms client_flight_enabled

/-! ## A flight that starts with a chosen Certificate -/

/-- After a client's Certificate, at `.clientVerify` or `.clientFinished`,
the rest of a client flight is `{CertificateVerify*} Finished`. -/
theorem ClientFlight.after_certificate {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {flight : List Body} (shape : ClientFlight flight) (client : cfg.side = .client)
    (own : OwnMessages w k cfg c flight d)
    (phase : c.phase = .clientVerify ∨ c.phase = .clientFinished) (cert : Certificate) :
    ClientFlight (.certificate cert :: flight) ∧
      ∀ m ∈ flight, (∃ v, m = .finished v) ∨ ∃ cv, m = .certificateVerify cv := by
  have noCert : ∀ (x : Certificate) (p : Phase), nextPhase w c cfg.side (.certificate x) ≠ some p := by
    intro x p order
    rw [client] at order
    rcases phase with h | h <;> simp [nextPhase, h] at order
  match flight, shape, own with
  | [.finished _], _, _ => exact ⟨trivial, by simp⟩
  | [.certificateVerify _, .finished _], _, _ => exact ⟨trivial, by simp⟩
  | [.certificate x, .finished _], _, .cons order _ _ _ _ => exact absurd order (noCert x _)
  | [.certificate x, .certificateVerify _, .finished _], _, .cons order _ _ _ _ =>
    exact absurd order (noCert x _)

/-- CertificateVerify and Finished leave the own certificate alone. -/
theorem OwnMessages.ownCertificate {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} (own : OwnMessages w k cfg c messages d)
    (kinds : ∀ m ∈ messages, (∃ v, m = .finished v) ∨ ∃ cv, m = .certificateVerify cv) :
    d.ownCertificate = c.ownCertificate := by
  induction own with
  | nil => rfl
  | @cons c d m p rest _ _ _ _ _ ih =>
    rw [ih (fun x hx => kinds x (List.mem_cons_of_mem _ hx)),
      commitMessage_proj State.ownCertificate (fun _ _ => rfl) (fun _ _ _ => rfl)]
    rcases kinds m (List.mem_cons_self ..) with ⟨v, rfl⟩ | ⟨cv, rfl⟩
    · simp only [applyMessage]
      split
      · rfl
      · split
        · unfold installApplication setTraffic; dsimp only; split <;> rfl
        · unfold setTraffic; dsimp only; split <;> rfl
    · simp only [applyMessage]
      split <;> rfl

/-- At `.clientVerify` the rest of a client flight is the CertificateVerify
and the Finished (section 4.4.3: a nonempty Certificate is followed by its
CertificateVerify). -/
theorem ClientFlight.at_verify {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {flight : List Body} (shape : ClientFlight flight) (client : cfg.side = .client)
    (own : OwnMessages w k cfg c flight d) (phase : c.phase = .clientVerify) :
    ∃ cv fin, flight = [.certificateVerify cv, .finished fin] := by
  have none_ : ∀ (m : Body) (p : Phase), (∀ cv, m ≠ .certificateVerify cv) →
      (∀ r, m ≠ .keyUpdate r) →
      nextPhase w c cfg.side m ≠ some p := by
    intro m p notVerify notUpdate order
    rw [client] at order
    cases m <;> simp [nextPhase, phase] at order
    all_goals first | exact notVerify _ rfl | exact notUpdate _ rfl
  match flight, shape, own with
  | [.certificateVerify cv, .finished fin], _, _ => exact ⟨cv, fin, rfl⟩
  | [.finished _], _, .cons order _ _ _ _ => exact absurd order (none_ _ _ (by simp) (by simp))
  | [.certificate _, .finished _], _, .cons order _ _ _ _ =>
    exact absurd order (none_ _ _ (by simp) (by simp))
  | [.certificate _, .certificateVerify _, .finished _], _, .cons order _ _ _ _ =>
    exact absurd order (none_ _ _ (by simp) (by simp))

/-- `client_flight_enabled_with`, with the flight's shape. RFC 8446 sections 4.4.2 and
4.4.3: a client that the server asked for a certificate, with a Certificate
it may send (`LocalFlight`'s own premises for a first message), sends its
last flight starting with that Certificate, then the CertificateVerify the
Certificate promised when it is not empty (`CredentialsOk` signs it), then
its Finished, by its own actions alone. -/
theorem client_flight_enabled_with_verify {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (supported : Supported w k cfg) (reach : Reachable w k cfg e)
    (owes : ClientOwes cfg e.connection) (cert : Certificate) (phase : Phase)
    (order : nextPhase w e.connection .client (.certificate cert) = some phase)
    (checks : Good (handshakeChecks w k cfg e.connection .client (.certificate cert)))
    (sender : SentCertificate w k cfg e.connection .client cert)
    (encodable : w.encodable (.certificate cert)) :
    ∃ actions observations e' rest,
      Path w k cfg e actions observations e' ∧ (∀ a ∈ actions, Own a) ∧
      ClientFlight (.certificate cert :: rest) ∧
      sends actions = [.sendFlight (.certificate cert :: rest)] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.ownCertificate = some cert ∧
      e'.connection.outgoing = [] ∧ e'.output = [] ∧
      (cert.certificateList ≠ [] → ∃ cv fin, rest = [.certificateVerify cv, .finished fin]) := by
  obtain ⟨c, out⟩ := e
  have owesCopy := owes
  obtain ⟨client, server, own, running, _⟩ := owesCopy
  have drained := Path.drain w k cfg c out
  have flushed := flush_path (w := w) (k := k) supported.room c.outgoing c running rfl
  have quietPath := drained.append flushed
  have reach0 := quietPath.reachable reach
  let c0 : State := { c with outgoing := [] }
  have owes0 : ClientOwes cfg c0 := owes
  have order0 : nextPhase w c0 .client (.certificate cert) = some phase := order
  have checks0 : Good (handshakeChecks w k cfg c0 .client (.certificate cert)) := checks
  have sender0 : SentCertificate w k cfg c0 .client cert := sender
  -- the window: only `.clientStart` has a Certificate, without early data
  obtain ⟨windowAt, responseAt⟩ := reachable_window reach0 server own
  have window : c0.phase = .clientStart ∨ c0.phase = .clientVerify ∨ c0.phase = .clientFinished :=
    windowAt
  have response : c0.response = none := responseAt
  have start : c0.phase = .clientStart := by
    rcases window with h | h | h
    · exact h
    all_goals (simp [nextPhase, h] at order0)
  have refused : c0.earlyAccepted = false := by
    have := order0
    simp only [nextPhase, start] at this
    split at this
    · rename_i cond; exact cond.1
    · cases this
  have done : ¬ (c0.earlyAccepted = true ∧ c0.earlyEnded = false) := by simp [refused]
  have afterPhase : phase = .clientVerify ∨ phase = .clientFinished := by
    have := order0
    simp only [nextPhase, start] at this
    split at this
    · simp only [Option.some.injEq] at this
      subst this
      split <;> simp
    · cases this
  have phaseIs : cert.certificateList ≠ [] → phase = .clientVerify := by
    intro nonempty
    have := order0
    simp only [nextPhase, start] at this
    split at this
    · simp only [Option.some.injEq] at this
      subst this
      simp_all
    · cases this
  -- the Certificate
  let d1 := commitMessage w k cfg c0 .client (.certificate cert) phase
  have one : OwnMessages w k cfg c0 [.certificate cert] d1 := by
    show OwnMessages w k cfg c0 [.certificate cert] (commitMessage w k cfg c0 .client (.certificate cert) phase)
    rw [← client]
    exact .cons (by rw [client]; exact order0) (by rw [client]; exact checks0)
      (by rw [client]; exact sender0) encodable (.nil _)
  have ne : c0.phase ≠ .connected := by simp [start]
  have kept : MessagesKept w k cfg d1 :=
    (reach0.messagesKept).commit order0 (messageFacts_of_checks checks0 (fun _ => sender0))
  have d1Phase : d1.phase = phase := rfl
  have d1Accepted : d1.earlyAccepted = false := by
    show (commitMessage w k cfg c0 .client (.certificate cert) phase).earlyAccepted = false
    rw [commit_earlyAccepted]; exact refused
  have d1Response : d1.response = none := by
    show (commitMessage w k cfg c0 .client (.certificate cert) phase).response = none
    rw [commitMessage_proj State.response (fun _ _ => rfl) (fun _ _ _ => rfl)]
    simp only [applyMessage, ne, ↓reduceIte]
    split <;> exact response
  have d1Own : d1.ownCertificate = some cert := by
    show (commitMessage w k cfg c0 .client (.certificate cert) phase).ownCertificate = some cert
    rw [commitMessage_proj State.ownCertificate (fun _ _ => rfl) (fun _ _ _ => rfl)]
    simp [applyMessage, ne, client]
  have d1Owes : d1.serverFinished = true ∧ d1.clientFinished = false := by
    refine ⟨?_, ?_⟩
    · show (commitMessage w k cfg c0 .client (.certificate cert) phase).serverFinished = true
      rw [commit_serverFinished]; exact server
    · show (commitMessage w k cfg c0 .client (.certificate cert) phase).clientFinished = false
      rw [commit_clientFinished]; exact own
  have d1Failed : d1.failed = false := by
    show (commitMessage w k cfg c0 .client (.certificate cert) phase).failed = false
    rw [commit_failed]; exact running
  obtain ⟨_, _, contexts, kind, promise⟩ := kept
  have inv : ClientMessagesInv w k cfg d1 := by
    refine ⟨?_, d1Response, ?_, ?_, ?_, contexts, kind, promise client⟩
    · rw [d1Phase]; rcases afterPhase with h | h <;> simp [h]
    · intro a; rw [d1Accepted] at a; cases a
    · intro a; rw [d1Accepted] at a; cases a
    · intro _; rw [d1Phase]; rcases afterPhase with h | h <;> simp [h]
  -- the rest of the flight
  obtain ⟨rest, d, shape, messages, finished, failed⟩ :=
    client_messages_enabled supported inv client d1Owes d1Failed
  have d1Done : ¬ (d1.earlyAccepted = true ∧ d1.earlyEnded = false) := by simp [d1Accepted]
  simp only [d1Done, ↓reduceIte, List.nil_append] at messages
  obtain ⟨whole, kinds⟩ := shape.after_certificate client messages
    (by rw [d1Phase]; exact afterPhase) cert
  obtain ⟨actions, observations, e', path, owned, sent, same, outgoing, output⟩ :=
    flight_path supported reach0 owes0 rfl done whole (one.append messages)
  refine ⟨_, _, e', rest, quietPath.append path, ?_, whole, ?_, ?_, ?_, ?_, outgoing, output, ?_⟩
  · intro a member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · exact own_drains _ a member
      · exact own_flushes _ a member
    · exact owned a member
  · rw [sends_append, sends_append, sends_drains, sends_flushes, sent]
    rfl
  · rw [same]; exact failed
  · rw [same]; exact finished
  · rw [same, messages.ownCertificate kinds, d1Own]
  · intro nonempty
    exact shape.at_verify client messages (by rw [d1Phase]; exact phaseIs nonempty)


/-- Fable's `client_flight_enabled_with`. RFC 8446 sections 4.4.2 and
4.4.3: a client that the server asked for a certificate, with a Certificate
it may send (`LocalFlight`'s own premises for a first message), sends its
last flight starting with that Certificate, then the CertificateVerify the
Certificate promised when it is not empty (`CredentialsOk` signs it), then
its Finished, by its own actions alone. -/
theorem client_flight_enabled_with {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (supported : Supported w k cfg) (reach : Reachable w k cfg e)
    (owes : ClientOwes cfg e.connection) (cert : Certificate) (phase : Phase)
    (order : nextPhase w e.connection .client (.certificate cert) = some phase)
    (checks : Good (handshakeChecks w k cfg e.connection .client (.certificate cert)))
    (sender : SentCertificate w k cfg e.connection .client cert)
    (encodable : w.encodable (.certificate cert)) :
    ∃ actions observations e' rest,
      Path w k cfg e actions observations e' ∧ (∀ a ∈ actions, Own a) ∧
      ClientFlight (.certificate cert :: rest) ∧
      sends actions = [.sendFlight (.certificate cert :: rest)] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.ownCertificate = some cert ∧
      e'.connection.outgoing = [] ∧ e'.output = [] := by
  obtain ⟨actions, observations, e', rest, path, owned, shape, sent, failed, finished, own,
    outgoing, output, _⟩ :=
    client_flight_enabled_with_verify supported reach owes cert phase order checks sender encodable
  exact ⟨actions, observations, e', rest, path, owned, shape, sent, failed, finished, own,
    outgoing, output⟩

#print axioms client_flight_enabled_with_verify
#print axioms client_flight_enabled_with

end

end TlsEngine
