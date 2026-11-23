import RfcFormTcpHost

/-! # `rfc/tcp` read as core's `Rfc`, for a layer of calls

`RfcFormTcpHost.lean` reads `rfc/tcp` for a whole host (`HostForm.form`),
where an unmatched segment processed in CLOSED (`HostEv.closed`) or LISTEN
(`HostEv.listen`) carries its reset reply in the same event as the arriving
segment.

A layer of calls (`core/src/layer.rs`, `LayerRfc.lean`) takes a datagram from
below in `arrive` (queueing any CLOSED/LISTEN reset in its owed-reset ring)
and hands that reset down to IP in a later `prepare` + `emit` (or drops it on
IP's `SEND => result` refusal in `unsent`, RFC 1122 §3.4).

Just as `RfcFormLinkStation.lean` splits `rfc/link`'s ARP reception from its
queued reply without restating or weakening a single rule, `HostCalls.form`
reads `HostForm.form` for a layer of calls:

* `closedOwe` / `listenOwe`: take the arriving segment in CLOSED / LISTEN,
  validated by the exact `HostForm.form` rules (`Lookup.Dispatch`, `ClosedOk`,
  `ListenOk`, `ReplyOk`, `Received`, `Encodes`) via projection `toHostLog`,
  and push the owed reply onto the FIFO queue `owedQueue`.
* `sendReply`: pop the oldest queued reply and hand it down to IP.
* `unsentReply`: IP answered the oldest queued reply's SEND with a refusal
  (`StackBoundary.SendRefusal`, RFC 1122 §3.4); pop it from the queue.
* `unmatchedIcmp`: an ICMP error from IP that matches no connection record
  (RFC 9293 §3.9.2.2: ignored when no TCB matches).
* `unmatchedPath`: a Path MTU / probe notice from IP that matches no
  connection record.
* `host`: any other `HostForm.HostEv` (all connection-record events,
  `discarded`, `ignored`, `refused`, and `closed`/`listen` with `reply = none`).

Every `Allowed` log of `HostCalls.form` projects directly to an `Allowed` log
of `HostForm.form` (`calls_allowed_projects_to_hostForm`), and every
`Finished` log projects directly to a `Finished` log of `HostForm.form` with
every owed reply drained (`calls_finished_projects_to_hostForm`).
-/

open Machines

namespace TcpProtoSpec
namespace HostCalls

open HostForm

/-- What IP hands a TCP call layer: a segment or connection input of
`HostForm.Below`, an unmatched ICMP error, a Path MTU / probe notice, or an
IP `SEND => result` refusal (RFC 1122 §3.4). -/
inductive CallsBelow (Message : Type) where
  | host (b : HostForm.Below Message)
  | icmp (e : IcmpError Message)
  | pathNotice (source destination : Address) (tos mtu : Nat)
  | sendError (reason : StackBoundary.SendRefusal)

/-- An event of a TCP call layer. -/
inductive CallsEv (Message : Type) where
  /-- Any `HostForm.HostEv` that does not owe a deferred reset. -/
  | host (e : HostEv Message)
  /-- A segment processed in CLOSED whose `ClosedOk` reply is queued to send
  in a later `prepare`/`emit` call (RFC 9293 §3.10.7.1). -/
  | closedOwe (t : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
  /-- A segment processed in LISTEN whose `ListenOk` reset reply is queued to
  send in a later `prepare`/`emit` call (RFC 9293 §3.10.7.2). -/
  | listenOwe (t : Nat) (nm : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
  /-- Emitting the oldest queued CLOSED/LISTEN reset reply down to IP. -/
  | sendReply (t : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
  /-- Dropping the oldest queued CLOSED/LISTEN reset reply after IP refused
  its SEND (RFC 1122 §3.4). -/
  | unsentReply (t : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
      (reason : StackBoundary.SendRefusal)
  /-- An ICMP error from IP matching no connection record (RFC 9293 §3.9.2.2). -/
  | unmatchedIcmp (t : Nat) (e : IcmpError Message)
  /-- A Path MTU / probe notice from IP matching no connection record. -/
  | unmatchedPath (t : Nat) (source destination : Address) (tos mtu : Nat)

variable {Message : Type}

/-- Project a call-layer event list directly into a `HostForm.HostEv` log. -/
def toHostLog : List (CallsEv Message) → List (HostEv Message)
  | [] => []
  | .host e :: rest => e :: toHostLog rest
  | .closedOwe t a r bs :: rest => .closed t a (some (r, bs)) :: toHostLog rest
  | .listenOwe t nm a r bs :: rest => .listen t nm a (some (r, bs)) :: toHostLog rest
  | .sendReply .. :: rest => toHostLog rest
  | .unsentReply .. :: rest => toHostLog rest
  | .unmatchedIcmp .. :: rest => toHostLog rest
  | .unmatchedPath .. :: rest => toHostLog rest

theorem toHostLog_append (l₁ l₂ : List (CallsEv Message)) :
    toHostLog (l₁ ++ l₂) = toHostLog l₁ ++ toHostLog l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [toHostLog, ih]

/-- A `HostEv` carries no bundled reply (deferred replies use `closedOwe` /
`listenOwe` + `sendReply` / `unsentReply`). -/
def noDeferredReply : HostEv Message → Bool
  | .closed _ _ (some _) => false
  | .listen _ _ _ (some _) => false
  | _ => true

/-- A queued CLOSED/LISTEN reply awaiting `prepare`/`emit` (or `unsent`). -/
abbrev QueuedReply := Arriving × Segment × Bytes

/-- Step the FIFO queue of owed CLOSED/LISTEN replies across one call-layer
event. Returns `none` if a bundled reply appears inside `.host` or if
`sendReply`/`unsentReply` does not match the oldest queued reply. -/
def owedStep (q : List QueuedReply) : CallsEv Message → Option (List QueuedReply)
  | .host e => if noDeferredReply e then some q else none
  | .closedOwe _ a r bs => some (q ++ [(a, r, bs)])
  | .listenOwe _ _ a r bs => some (q ++ [(a, r, bs)])
  | .sendReply _ a r bs =>
    match q with
    | (a', r', bs') :: rest =>
      if a'.destination = a.destination ∧ a'.source = a.source ∧ r' = r ∧ bs' = bs then
        some rest
      else none
    | [] => none
  | .unsentReply _ a r bs _ =>
    match q with
    | (a', r', bs') :: rest =>
      if a'.destination = a.destination ∧ a'.source = a.source ∧ r' = r ∧ bs' = bs then
        some rest
      else none
    | [] => none
  | .unmatchedIcmp .. => some q
  | .unmatchedPath .. => some q

/-- The FIFO queue of owed CLOSED/LISTEN replies after `log`, starting from `q`. -/
def owedFrom (q : List QueuedReply) : List (CallsEv Message) → Option (List QueuedReply)
  | [] => some q
  | e :: rest =>
    match owedStep q e with
    | some q' => owedFrom q' rest
    | none => none

/-- The FIFO queue of owed CLOSED/LISTEN replies after `log`, starting empty. -/
def owedQueue (log : List (CallsEv Message)) : Option (List QueuedReply) :=
  owedFrom [] log

theorem owedFrom_append (q : List QueuedReply) (l₁ l₂ : List (CallsEv Message)) :
    owedFrom q (l₁ ++ l₂) = (owedFrom q l₁).bind (fun q' => owedFrom q' l₂) := by
  induction l₁ generalizing q with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, owedFrom]
    cases hs : owedStep q e with
    | none => rfl
    | some q' => exact ih q'

def CallsEv.below : CallsEv Message → List (CallsBelow Message)
  | .host e => e.below.map .host
  | .closedOwe _ a _ _ => [.host (.segment a.source a.destination a.s)]
  | .listenOwe _ _ a _ _ => [.host (.segment a.source a.destination a.s)]
  | .sendReply .. => []
  | .unsentReply _ _ _ _ reason => [.sendError reason]
  | .unmatchedIcmp _ e => [.icmp e]
  | .unmatchedPath _ src dst tos mtu => [.pathNotice src dst tos mtu]

def CallsEv.above : CallsEv Message → List Above
  | .host e => e.above
  | _ => []

def CallsEv.up : CallsEv Message → List Up
  | .host e => e.up
  | _ => []

def CallsEv.down : CallsEv Message → List Down
  | .host e => e.down
  | .sendReply _ a _ bs => [.reply a.destination a.source bs]
  | .unsentReply _ a _ bs _ => [.reply a.destination a.source bs]
  | _ => []

def CallsEv.time : CallsEv Message → Option Nat
  | .host e => e.time
  | .closedOwe t .. | .listenOwe t .. | .sendReply t .. | .unsentReply t ..
  | .unmatchedIcmp t .. | .unmatchedPath t .. => some t

/-- Non-decreasing timestamps across the call-layer log. -/
def NonDecreasing (log : List (CallsEv Message)) : Prop :=
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) log

/-- `rfc/tcp` read as core's `Rfc` for a whole TCP host in the call form:
* Every allowed log projects directly to `HostForm.form.Allowed (toHostLog log)`,
  keeps the FIFO queue of owed CLOSED/LISTEN replies exact (`owedQueue`), and
  has non-decreasing timestamps.
* A log is `Finished` when `HostForm.form.Finished (toHostLog log)` holds AND
  every owed CLOSED/LISTEN reply has been sent (`owedQueue log = some []`). -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) :
    Rfc (CallsEv Message) (CallsBelow Message) Up Above Down where
  Allowed log :=
    (HostForm.form Message cfgOf secret tolPpm cfg).Allowed (toHostLog log) ∧
    (∃ q, owedQueue log = some q) ∧
    NonDecreasing log
  Finished log :=
    (HostForm.form Message cfgOf secret tolPpm cfg).Finished (toHostLog log) ∧
    owedQueue log = some [] ∧
    NonDecreasing log
  below := CallsEv.below
  above := CallsEv.above
  up := CallsEv.up
  down := CallsEv.down
  time := CallsEv.time
  controlOnly log b := match b with
    | .host (.segment src dst s) =>
        ∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs ∧
          (∀ p ∈ (held cs (toHostLog log)).tcbs,
            ¬ (p.localSocket.address = dst ∧ p.remoteSocket.address = src ∧
               p.localSocket.port = (parseHeader s.bytes).dstPort ∧
               p.remoteSocket.port = (parseHeader s.bytes).srcPort)) ∧
          (∀ w ∈ (held cs (toHostLog log)).listening,
            ¬ (w.port = (parseHeader s.bytes).dstPort ∧
               (w.address = none ∨ w.address = some dst)))
    | _ => False

/-! ## Bridge theorems back to `HostForm.form` -/

section Bridge

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- Every `Allowed` log of `HostCalls.form` projects directly to an `Allowed`
log of `HostForm.form`. -/
theorem calls_allowed_projects_to_hostForm {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Allowed log) :
    (HostForm.form Message cfgOf secret tolPpm cfg).Allowed (toHostLog log) :=
  h.1

/-- Every `Finished` log of `HostCalls.form` projects directly to a `Finished`
log of `HostForm.form` with every owed reply sent (`owedQueue log = some []`). -/
theorem calls_finished_projects_to_hostForm {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (HostForm.form Message cfgOf secret tolPpm cfg).Finished (toHostLog log) ∧
      owedQueue log = some [] :=
  ⟨h.1, h.2.1⟩

/-- Every `Finished` log of `HostCalls.form` is `Allowed`. -/
theorem form_finished_allowed {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (form Message cfgOf secret tolPpm cfg).Allowed log :=
  ⟨HostForm.form_finished_allowed h.1, ⟨[], h.2.1⟩, h.2.2⟩

/-- The empty log is `Allowed`. -/
theorem form_allowed_nil : (form Message cfgOf secret tolPpm cfg).Allowed [] :=
  ⟨HostForm.form_allowed_nil, ⟨[], rfl⟩, List.Pairwise.nil⟩

/-- The empty log is `Finished`. -/
theorem form_finished_nil : (form Message cfgOf secret tolPpm cfg).Finished [] :=
  ⟨HostForm.form_finished_nil, rfl, List.Pairwise.nil⟩

/-- The empty log is `Recoverable` from time 0, matching
`Machines.Calls.OnTimeAt.start`. -/
theorem tcp_recoverable_empty :
    (form Message cfgOf secret tolPpm cfg).Recoverable [] 0 := by
  refine ⟨[], ?_, ?_, form_finished_nil⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Draining a queued list of replies produces `Own` events timed at `t` that
leave `toHostLog` unchanged and empty `owedFrom`. -/
def drainEvents (t : Nat) (q : List QueuedReply) : List (CallsEv Message) :=
  q.map fun x => .sendReply t x.1 x.2.1 x.2.2

theorem drainEvents_toHostLog (t : Nat) (q : List QueuedReply) :
    toHostLog (drainEvents (Message := Message) t q) = [] := by
  induction q with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem drainEvents_own (t : Nat) (q : List QueuedReply) :
    ∀ e ∈ drainEvents (Message := Message) t q,
      (form Message cfgOf secret tolPpm cfg).Own e := by
  intro e he
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  exact ⟨rfl, rfl⟩

theorem drainEvents_from (t t' : Nat) (hle : t ≤ t') (q : List QueuedReply) :
    (form Message cfgOf secret tolPpm cfg).From t (drainEvents (Message := Message) t' q) := by
  intro e he ta hta
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  cases hta
  exact hle

theorem drainEvents_owedFrom (t : Nat) (q : List QueuedReply) :
    owedFrom q (drainEvents (Message := Message) t q) = some [] := by
  induction q with
  | nil => rfl
  | cons x rest ih =>
    simp only [drainEvents, List.map_cons, owedFrom, owedStep, and_self, ↓reduceIte]
    exact ih

theorem latest_ge_of_mem {l : List (CallsEv Message)} {e : CallsEv Message} {t : Nat}
    (he : e ∈ l) (ht : e.time = some t) :
    t ≤ (form Message cfgOf secret tolPpm cfg).latest l := by
  induction l with
  | nil => cases he
  | cons x xs ih =>
    simp only [Rfc.latest, form]
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [ht]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem nonDecreasing_append_drain {l : List (CallsEv Message)} {t : Nat} {q : List QueuedReply}
    (hnd : NonDecreasing l)
    (ht : (form Message cfgOf secret tolPpm cfg).latest l ≤ t) :
    NonDecreasing (l ++ drainEvents t q) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, ?_, ?_⟩
  · induction q with
    | nil => exact List.Pairwise.nil
    | cons x rest ih =>
      simp only [drainEvents, List.map_cons]
      refine List.Pairwise.cons ?_ ih
      intro b hb ta tb hta htb
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      cases hta; cases htb; exact Nat.le_refl _
  · intro a ha b hb ta tb hta htb
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    cases htb
    exact Nat.le_trans (latest_ge_of_mem (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
      (cfg := cfg) ha hta) ht

/-- Whenever `toHostLog l` is finished in `HostForm.form`, `owedQueue l = some q`,
and `NonDecreasing l`, the call-layer log `l` is `Recoverable` from ANY time
`t`: draining `q` at `max t (latest l)` finishes the log via `Own` events. -/
theorem recoverable_of_hostFinished {l : List (CallsEv Message)} {q : List QueuedReply}
    (hfin : (HostForm.form Message cfgOf secret tolPpm cfg).Finished (toHostLog l))
    (hq : owedQueue l = some q) (hnd : NonDecreasing l) (t : Nat) :
    (form Message cfgOf secret tolPpm cfg).Recoverable l t := by
  let t' := max t ((form Message cfgOf secret tolPpm cfg).latest l)
  refine ⟨drainEvents t' q, drainEvents_own t' q, drainEvents_from t t' (Nat.le_max_left _ _) q, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [toHostLog_append, drainEvents_toHostLog, List.append_nil]
    exact hfin
  · unfold owedQueue at hq ⊢
    rw [owedFrom_append, hq]
    exact drainEvents_owedFrom t' q
  · exact nonDecreasing_append_drain (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
      (cfg := cfg) hnd (Nat.le_max_right _ _)

end Bridge

/-! ## Positive and negative witnesses: non-vacuity of `HostCalls.form` -/

namespace Witnesses

private def testCfgOf : Unit → LocalConfig := fun _ =>
  { mmsR := 1460, rcvShiftWanted := 0, clock := { ticks := id, offset := 0 },
    isnClock := fun t => 250 * t, isnOffset := fun _ _ _ => 0,
    rfc5961Rst := false, rfc5961Syn := false, rfc5961Ack := false, maxSndWndCap := none }

private def ackArr : Arriving where
  source := .v4 0
  destination := .v4 0
  s := ⟨[], ⟨(), false, true, false, false, none⟩, ⟨.v4 0, []⟩⟩
  seg :=
    { header :=
        { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
          flags := Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
      options := [], data := [] }

private def rstReply : Segment where
  header :=
    { srcPort := 2, dstPort := 1, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 4, window := 0, checksum := 0, urgent := 0 }
  options := []
  data := []

/-- Negative witness: queueing a CLOSED reset without emitting it leaves
`owedQueue` non-empty, so the log is NOT `Finished` in `HostCalls.form`. -/
theorem witness_owed_not_finished (cfg : EndpointConfig) (bs : Bytes) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.closedOwe 0 ackArr rstReply bs] := by
  rintro ⟨-, hq, -⟩
  simp [owedQueue, owedFrom, owedStep] at hq

/-- Positive witness: draining the owed reply via `sendReply` empties
`owedQueue` and satisfies `owedQueue = some []`. -/
theorem witness_owed_then_sent_queue (bs : Bytes) :
    owedQueue ([.closedOwe 0 ackArr rstReply bs, .sendReply 0 ackArr rstReply bs] :
      List (CallsEv Unit)) = some [] := by
  simp [owedQueue, owedFrom, owedStep]

/-- Negative witness: emitting a reply when none was owed fails `owedQueue`
and is rejected by `HostCalls.form.Allowed`. -/
theorem witness_unsolicited_reply_rejected (cfg : EndpointConfig) (bs : Bytes) :
    ¬ (form Unit testCfgOf () 0 cfg).Allowed
        [.sendReply 0 ackArr rstReply bs] := by
  rintro ⟨-, ⟨q, hq⟩, -⟩
  simp [owedQueue, owedFrom, owedStep] at hq

/-- Positive witness: an accepted `RECEIVE` in `HostCalls` emits one `Above.call`
request (`UserAsk.receive`) and delivers its octets on `up`. -/
theorem witness_calls_receive_above_pos :
    CallsEv.above (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) =
      [.call 0 .receive] ∧
    CallsEv.up (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) =
      [.user 0 (.data [1, 2])] :=
  ⟨rfl, rfl⟩

/-- Negative witness: an accepted `RECEIVE` in `HostCalls` never has empty
`CallsEv.above`. -/
theorem witness_calls_receive_above_neg :
    CallsEv.above (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) ≠ [] := by
  intro h
  cases h

end Witnesses

#print axioms calls_allowed_projects_to_hostForm
#print axioms calls_finished_projects_to_hostForm
#print axioms tcp_recoverable_empty
#print axioms recoverable_of_hostFinished
#print axioms Witnesses.witness_owed_not_finished
#print axioms Witnesses.witness_owed_then_sent_queue
#print axioms Witnesses.witness_unsolicited_reply_rejected
#print axioms Witnesses.witness_calls_receive_above_pos
#print axioms Witnesses.witness_calls_receive_above_neg

end HostCalls
end TcpProtoSpec
