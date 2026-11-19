import TcpEngineSpec.ShellSound
import TcpEngineSpec.OwnedReceive

/-!
# HTTP/1.1 on TCP: the conversion

HTTP/1.1 is written against the shared byte-stream service
(`ByteStream.Service`: `Command` down, `Event` up; `Http1ByteStream.lean`).
One TCP connection gives `TcpSpec.Effect`s up and takes `TcpSpec.Command`s
(`TcpEngineSpec/Shell.lean`, the connection machine `TcpSpec.shell`). This
file is the conversion between the two vocabularies, as the `Http1Host`
spec uses it for each of its rows:

* `eventOf`: what a TCP notice is as a byte-stream event, if it is one;
* `callOf`: the TCP command for a byte-stream command;
* `Legal`: the event histories a byte-stream user may rely on, as a run of
  `Phase`: octets, then at most one end, then at most one last event.

The rest of the agreement (`Flow.lean`, `Provider.lean`, `Calls.lean`)
proves that the connection machine's notices, through `eventOf`, are
`Legal` for the commands it took through `callOf`.
-/

namespace Http1Tcp

open TcpSpec

abbrev Ev := ByteStream.Service.Event
abbrev Call := ByteStream.Service.Command

/-- The code of the one failure TCP reports: the connection is gone
(RFC 9293 section 3.9.1.5 and 3.10.7.4, "connection reset"; section 3.8.3,
the user timeout; section 3.9.2.2, a hard ICMP error). TCP says why in the
`.error` that precedes the `.reset`; the byte-stream service carries one
code and gives it no meaning of its own. -/
def gone : ByteStream.Service.Failure := ⟨1⟩

/-- A TCP notice as a byte-stream event.

* `.data` is `.data`: the same owned range (RFC 9293 section 3.9.1.3).
* `.endOfStream` is `.ended .normal`: the peer's FIN, after its last octet
  (section 3.10.7.4, eighth step, "connection closing").
* `.reset` is `.failed`: both directions are gone (sections 3.10.5 and
  3.10.7.4, "connection reset"; the timeouts of 3.8.3; a hard ICMP error).
* `.closed` is `.closed`: the connection is deleted after a CLOSE or an
  ABORT in a closing state (sections 3.10.4, 3.10.5 and 3.10.7.4).

Everything else is no byte-stream event. `.error` is the answer to one
call (section 3.9.1: "error: insufficient resources", "error: connection
closing", ...), and the connection lives on after it
(`Http1Tcp.error_is_an_answer`); every end of a connection gives `.reset`
or `.closed` beside it (`Http1Tcp.death_is_told`). `.established`,
`.request`, `.ok`, `.status`, `.urgent`, `.scaleClamped`, `.icmpReport` and
`.deliveryProblem` are TCP's own reports. The remaining effects go to IP
and never reach the application queue (`TcpSpec.enqueue`). -/
def eventOf : Effect → Option Ev
  | .data span => some (.data span)
  | .endOfStream => some (.ended .normal)
  | .reset => some (.failed gone)
  | .closed => some .closed
  | _ => none

/-- The TCP command for a byte-stream command.

* `.write` is SEND without the urgent flag (RFC 9293 section 3.9.1.2).
* `.finishWrite` is CLOSE: "no more data to send", and the user keeps
  receiving (section 3.9.1.4).
* `.close` is CLOSE too. The service's `close` also disposes of the
  connection: what arrives afterwards is not for the user. TCP has no call
  for that (section 3.6: the user who CLOSEs "may continue to RECEIVE"), so
  the `Http1Host` row drops
  later data itself (`Http1Tcp.close_keeps_receiving`).
* `.abort` is ABORT (section 3.9.1.5). -/
def callOf : Call → Command
  | .write span => .write span false
  | .finishWrite => .close
  | .close => .close
  | .abort => .abort

/-- The byte-stream events among TCP notices, in order. -/
def stream (es : List Effect) : List Ev := es.filterMap eventOf

@[simp] theorem stream_nil : stream [] = [] := rfl

theorem stream_append (xs ys : List Effect) : stream (xs ++ ys) = stream xs ++ stream ys :=
  List.filterMap_append

theorem stream_cons (x : Effect) (xs : List Effect) :
    stream (x :: xs) = (eventOf x).toList ++ stream xs := by
  cases h : eventOf x <;> simp [stream, h]

/-- The last event of a connection: it failed, or it was closed. -/
def last : Ev → Bool
  | .failed _ | .closed => true
  | _ => false

/-- A connection's last event is among these notices. -/
def Told (es : List Effect) : Prop := ∃ e ∈ stream es, last e = true

theorem Told.append_left {xs : List Effect} (h : Told xs) (ys : List Effect) : Told (xs ++ ys) := by
  obtain ⟨e, m, l⟩ := h
  exact ⟨e, by rw [stream_append]; exact List.mem_append_left _ m, l⟩

theorem Told.append_right (xs : List Effect) {ys : List Effect} (h : Told ys) : Told (xs ++ ys) := by
  obtain ⟨e, m, l⟩ := h
  exact ⟨e, by rw [stream_append]; exact List.mem_append_right _ m, l⟩

/-! ## Legal histories -/

/-- Where one connection's event history stands: octets may still come;
the receiving direction has ended; or the last event was given. -/
inductive Phase
  | open
  | ended
  | over
  deriving DecidableEq, Repr

/-- One event from a phase. Octets and the end come only while the
receiving direction is open; the last event comes once; nothing follows it.
TCP gives no `readFailed`, `writeFailed` or `writeFinished`: a reset fails
both directions at once, and TCP does not report that its FIN left the
send queue. -/
def Phase.next : Phase → Ev → Option Phase
  | .open, .data _ => some .open
  | .open, .ended _ => some .ended
  | .open, .failed _ => some .over
  | .open, .closed => some .over
  | .ended, .failed _ => some .over
  | .ended, .closed => some .over
  | _, _ => none

/-- A history from a phase, event by event. -/
def Phase.run : Phase → List Ev → Option Phase
  | p, [] => some p
  | p, e :: es => (p.next e).bind (fun q => q.run es)

/-- A byte-stream user may rely on this history: octets in order while the
receiving direction is open, its end at most once and no octet after it,
then at most one last event and nothing after it. -/
def Legal (es : List Ev) : Prop := (Phase.run .open es).isSome = true

@[simp] theorem Phase.run_nil (p : Phase) : p.run [] = some p := rfl

theorem Phase.run_append (p : Phase) (xs ys : List Ev) :
    p.run (xs ++ ys) = (p.run xs).bind (fun q => q.run ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, Phase.run]
    cases p.next x with
    | none => rfl
    | some q => exact ih q

/-- Nothing follows the last event. -/
theorem Phase.over_run {es : List Ev} {q : Phase} (h : Phase.over.run es = some q) :
    es = [] ∧ q = .over := by
  cases es with
  | nil => exact ⟨rfl, (Option.some.inj h).symm⟩
  | cons e es => cases e <;> simp [Phase.run, Phase.next] at h

/-- After the end no octet and no second end comes: only the last event. -/
theorem Phase.ended_run {es : List Ev} {q : Phase} (h : Phase.ended.run es = some q) :
    (es = [] ∧ q = .ended) ∨ (∃ e, es = [e] ∧ last e = true ∧ q = .over) := by
  cases es with
  | nil => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | cons e es =>
    cases e with
    | failed why =>
      obtain ⟨rfl, rfl⟩ := Phase.over_run (es := es) (by simpa [Phase.run, Phase.next] using h)
      exact Or.inr ⟨_, rfl, rfl, rfl⟩
    | closed =>
      obtain ⟨rfl, rfl⟩ := Phase.over_run (es := es) (by simpa [Phase.run, Phase.next] using h)
      exact Or.inr ⟨_, rfl, rfl, rfl⟩
    | _ => simp [Phase.run, Phase.next] at h

/-- A history that reaches a phase without its last event holds none. -/
theorem Phase.run_not_last {p q : Phase} {es : List Ev} (h : p.run es = some q)
    (live : q ≠ .over) : ∀ e ∈ es, last e = false := by
  induction es generalizing p with
  | nil => intro e m; cases m
  | cons x xs ih =>
    simp only [Phase.run] at h
    cases hx : p.next x with
    | none => simp [hx] at h
    | some r =>
      simp only [hx, Option.bind_some] at h
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · cases hl : last e with
        | false => rfl
        | true =>
          have gone : r = .over := by
            cases p <;> cases e <;> simp_all [Phase.next, last]
          subst gone
          exact absurd (Phase.over_run h).2 live
      · exact ih h e m

/-- A prefix of a legal history is legal. -/
theorem Legal.prefix {xs ys : List Ev} (h : Legal (xs ++ ys)) : Legal xs := by
  unfold Legal at h ⊢
  rw [Phase.run_append] at h
  cases hx : Phase.run .open xs with
  | none => simp [hx] at h
  | some q => rfl

/-- The shape of a legal history, written out: octets, then at most one
end, then at most one last event. -/
theorem Legal.shape {es : List Ev} (h : Legal es) :
    ∃ octets ending closing, es = octets ++ ending ++ closing ∧
      (∀ e ∈ octets, ∃ span, e = .data span) ∧
      (ending = [] ∨ ∃ why, ending = [.ended why]) ∧
      (closing = [] ∨ ∃ e, closing = [e] ∧ last e = true) := by
  unfold Legal at h
  induction es with
  | nil => exact ⟨[], [], [], rfl, by simp, Or.inl rfl, Or.inl rfl⟩
  | cons e es ih =>
    cases e with
    | data span =>
      obtain ⟨o, n, c, rfl, ho, hn, hc⟩ := ih (by simpa [Phase.run, Phase.next] using h)
      refine ⟨.data span :: o, n, c, rfl, ?_, hn, hc⟩
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨span, rfl⟩
      · exact ho e m
    | ended why =>
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
        (show (Phase.run .ended es).isSome = true by simpa [Phase.run, Phase.next] using h)
      rcases Phase.ended_run hq with ⟨rfl, -⟩ | ⟨e, rfl, l, -⟩
      · exact ⟨[], [.ended why], [], rfl, by simp, Or.inr ⟨why, rfl⟩, Or.inl rfl⟩
      · exact ⟨[], [.ended why], [e], rfl, by simp, Or.inr ⟨why, rfl⟩, Or.inr ⟨e, rfl, l⟩⟩
    | failed why =>
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
        (show (Phase.run .over es).isSome = true by simpa [Phase.run, Phase.next] using h)
      obtain ⟨rfl, -⟩ := Phase.over_run hq
      exact ⟨[], [], [.failed why], rfl, by simp, Or.inl rfl, Or.inr ⟨_, rfl, rfl⟩⟩
    | closed =>
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
        (show (Phase.run .over es).isSome = true by simpa [Phase.run, Phase.next] using h)
      obtain ⟨rfl, -⟩ := Phase.over_run hq
      exact ⟨[], [], [.closed], rfl, by simp, Or.inl rfl, Or.inr ⟨_, rfl, rfl⟩⟩
    | readFailed why => simp [Phase.run, Phase.next] at h
    | writeFailed why => simp [Phase.run, Phase.next] at h
    | writeFinished => simp [Phase.run, Phase.next] at h

/-! ## Commands -/

/-- A command that can start a connection again, or arm a timer on one
that is gone: OPEN in either form, the admission request, the user
timeout, and the loss of sequence memory. Every other command leaves a
connection that is gone as it is (`Http1Tcp.step_still`). -/
def revives : TcpSpec.Event → Bool
  | .activeOpen _ _ | .passiveOpen | .request _ _ | .setUserTimeout _ | .recover => true
  | _ => false

/-- The same for the machine's commands. -/
def revivesCommand : Command → Bool
  | .activeOpen _ | .passiveOpen | .request _ _ | .setUserTimeout _ | .recover => true
  | _ => false

theorem revivesCommand_event (w : Command) (iss : Int) :
    revives (w.event iss) = revivesCommand w := by
  cases w <;> rfl

/-- What arrives from IP never revives. -/
theorem below_revives (x : Below) (iss : Int) : revives (x.event iss) = false := by
  cases x <;> rfl

/-- The engine's own work never revives. -/
theorem own_revives {e : TcpSpec.Event} (own : e.isOwn = true) : revives e = false := by
  cases e <;> first | rfl | cases own

/-- The commands of one connection's life: at most one command that
starts it, and that one first. -/
def Orderly (ws : List Command) : Prop := ∀ w ∈ ws.tail, revivesCommand w = false

/-- No byte-stream command revives. -/
theorem callOf_revives (c : Call) : revivesCommand (callOf c) = false := by
  cases c <;> rfl

/-- The commands of an `Http1Host` row are orderly: the OPEN that made the
connection, if the row made it, then byte-stream commands only. -/
theorem orderly_calls (calls : List Call) : Orderly (calls.map callOf) := by
  intro w m
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail m)
  exact callOf_revives c

theorem orderly_opened (opener : Command) (calls : List Call) :
    Orderly (opener :: calls.map callOf) := by
  intro w m
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp m
  exact callOf_revives c

theorem Orderly.prefix {xs ys : List Command} (h : Orderly (xs ++ ys)) : Orderly xs := by
  intro w m
  cases xs with
  | nil => cases m
  | cons x xs => exact h w (List.mem_append_left _ m)

#print axioms Legal.shape
#print axioms Legal.prefix
#print axioms orderly_opened

end Http1Tcp
