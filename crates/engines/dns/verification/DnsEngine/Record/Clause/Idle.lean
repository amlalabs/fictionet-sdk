import FictionetEngineDns
import Dns.Facts.ProtoSpec

/-! # What `close_if_idle_rfc` states, by name

`DnsEngineIdle.close_if_idle_rfc` states, of a closed connection, one
conjunction over two lists it writes out in full: the queued queries on the
connection and the transmissions in flight on it. `queriesOn` and
`attemptsOn` name the two lists, `IdleClosed` names the four facts, and
`idle_closed_iff` says `IdleClosed` is that conjunction. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineIdle

variable {L S A C Q P X : Std.Usize}

/-- Whether a queued output is a query on TCP connection `key`. -/
def queryOn (key : Std.U64) (q : Queued) : Bool :=
  match q with
  | .Query _ (.Tcp k) _ _ _ => decide (k = key)
  | _ => false

/-- The queued queries on TCP connection `key`. -/
def queriesOn (outXs : List Queued) (key : Std.U64) : List Queued :=
  outXs.filter (queryOn key)

/-- The live lookups: the rows `slots` holds at positions `0 .. count - 1`. -/
def liveLookups (lookups : slots.Slots (Pending S A) L) : List (Pending S A) :=
  (List.range lookups.count.val).filterMap fun i =>
    if hi : i < lookups.order.val.length then
      let slot := (lookups.order.val[i]'hi).val
      if hs : slot < lookups.rows.val.length then some (lookups.rows.val[slot]'hs) else none
    else none

/-- Whether a transmission is on TCP connection `key`. -/
def attemptOn (key : Std.U64) (a : Attempt) : Bool :=
  match a.route with
  | .Tcp k => decide (k = key)
  | .Udp _ _ => false

/-- The transmissions in flight on TCP connection `key`, over the live
lookups. -/
def attemptsOn (lookups : slots.Slots (Pending S A) L) (key : Std.U64) : List Attempt :=
  (liveLookups lookups).flatMap fun p =>
    (p.attempts.val.take p.attempt_count.val).filter (attemptOn key)

/-- What `close_if_idle_rfc` states of a closed connection with key `key`, by
name: `outstanding` answered `false` (leaving `s1`), and no queued query and
no transmission in flight is on the connection, so the session is idle. -/
structure IdleClosed (s0 s1 : Dns L S A C Q P X) (key : Std.U64) (outXs : List Queued) : Prop where
  /-- `outstanding` answered `false`, leaving `s1`. -/
  outstanding : wake.Dns.outstanding s0 key = ok (false, s1)
  /-- No queued query is on the connection. -/
  no_queries : queriesOn outXs key = []
  /-- No transmission in flight is on the connection. -/
  no_attempts : attemptsOn s0.lookups key = []
  /-- So the session is idle. -/
  idle : ∀ (msgOfQ : Queued → Dns.Message) (msgOfT : Attempt → Dns.Message),
    Dns.ClientSessionIdle ((queriesOn outXs key).map msgOfQ)
      ((attemptsOn s0.lookups key).map msgOfT)

/-- `IdleClosed` is the conjunction `close_if_idle_rfc` states. -/
theorem idle_closed_iff (s0 s1 : Dns L S A C Q P X) (key : Std.U64) (outXs : List Queued) :
    (wake.Dns.outstanding s0 key = ok (false, s1) ∧
      (outXs.filter fun q =>
        match q with
        | .Query _ (.Tcp k) _ _ _ => decide (k = key)
        | _ => false) = [] ∧
      ((List.range s0.lookups.count.val).filterMap fun i =>
        if hi : i < s0.lookups.order.val.length then
          let slot := (s0.lookups.order.val[i]'hi).val
          if hs : slot < s0.lookups.rows.val.length then some (s0.lookups.rows.val[slot]'hs) else none
        else none).flatMap (fun p =>
          (p.attempts.val.take p.attempt_count.val).filter fun a =>
            match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false) = [] ∧
      ∀ (msgOfQ : Queued → Dns.Message) (msgOfT : Attempt → Dns.Message),
        Dns.ClientSessionIdle
          ((outXs.filter fun q =>
            match q with
            | .Query _ (.Tcp k) _ _ _ => decide (k = key)
            | _ => false).map msgOfQ)
          ((((List.range s0.lookups.count.val).filterMap fun i =>
            if hi : i < s0.lookups.order.val.length then
              let slot := (s0.lookups.order.val[i]'hi).val
              if hs : slot < s0.lookups.rows.val.length then some (s0.lookups.rows.val[slot]'hs)
              else none
            else none).flatMap fun p =>
              (p.attempts.val.take p.attempt_count.val).filter fun a =>
                match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false).map msgOfT)) ↔
      IdleClosed s0 s1 key outXs := by
  constructor
  · rintro ⟨outstanding, no_queries, no_attempts, idle⟩
    exact { outstanding, no_queries, no_attempts, idle }
  · intro h
    exact ⟨h.outstanding, h.no_queries, h.no_attempts, h.idle⟩

/-- `IdleClosed` from `outstanding`'s answer and the two empty lists. -/
theorem IdleClosed.of_nil {s0 s1 : Dns L S A C Q P X} {key : Std.U64} {outXs : List Queued}
    (outstanding : wake.Dns.outstanding s0 key = ok (false, s1))
    (no_queries : queriesOn outXs key = [])
    (no_attempts : attemptsOn s0.lookups key = []) :
    IdleClosed s0 s1 key outXs :=
  { outstanding, no_queries, no_attempts
    idle := fun _ _ => ⟨by rw [no_queries]; rfl, by rw [no_attempts]; rfl⟩ }

end DnsEngineIdle
