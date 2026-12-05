import FictionetEngineDns
import Dns.Facts.ProtoSpec

/-! # What `close_if_idle_rfc` states, by name

`IdleClosed` names the parts of `DnsEngineIdle.close_if_idle_rfc`'s
conclusion (`mk_iff` gives the statement's form). A module of its own, so the
theorem's `match`es keep their own helper names. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineIdle

variable {L S A C Q P X : Std.Usize}

/-- What `close_if_idle_rfc` states of a closed connection with key `key`, by
name: `outstanding` answered `false` (leaving `s1`), and no queued query and
no in-flight transmission is on the connection, so the session is idle. -/
@[mk_iff idleClosed_iff]
structure IdleClosed (s0 s1 : Dns L S A C Q P X) (key : Std.U64) (outXs : List Queued) : Prop where
  outstanding : wake.Dns.outstanding s0 key = ok (false, s1)
  no_queries : (outXs.filter fun q =>
    match q with
    | .Query _ (.Tcp k) _ _ _ => decide (k = key)
    | _ => false) = []
  no_attempts : ((List.range s0.lookups.count.val).filterMap fun i =>
    if hi : i < s0.lookups.order.val.length then
      let slot := (s0.lookups.order.val[i]'hi).val
      if hs : slot < s0.lookups.rows.val.length then some (s0.lookups.rows.val[slot]'hs) else none
    else none).flatMap (fun p =>
      (p.attempts.val.take p.attempt_count.val).filter fun a =>
        match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false) = []
  idle : ∀ (msgOfQ : Queued → Dns.Message) (msgOfT : Attempt → Dns.Message),
    Dns.ClientSessionIdle
      ((outXs.filter fun q =>
        match q with
        | .Query _ (.Tcp k) _ _ _ => decide (k = key)
        | _ => false).map msgOfQ)
      ((((List.range s0.lookups.count.val).filterMap fun i =>
        if hi : i < s0.lookups.order.val.length then
          let slot := (s0.lookups.order.val[i]'hi).val
          if hs : slot < s0.lookups.rows.val.length then some (s0.lookups.rows.val[slot]'hs) else none
        else none).flatMap fun p =>
          (p.attempts.val.take p.attempt_count.val).filter fun a =>
            match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false).map msgOfT)


/-- `IdleClosed` from `outstanding`'s answer and the two empty lists. -/
theorem IdleClosed.of_nil {s0 s1 : Dns L S A C Q P X} {key : Std.U64} {outXs : List Queued}
    (h1 : wake.Dns.outstanding s0 key = ok (false, s1))
    (h2 : (outXs.filter fun q =>
    match q with
    | .Query _ (.Tcp k) _ _ _ => decide (k = key)
    | _ => false) = [])
    (h3 : ((List.range s0.lookups.count.val).filterMap fun i =>
    if hi : i < s0.lookups.order.val.length then
      let slot := (s0.lookups.order.val[i]'hi).val
      if hs : slot < s0.lookups.rows.val.length then some (s0.lookups.rows.val[slot]'hs) else none
    else none).flatMap (fun p =>
      (p.attempts.val.take p.attempt_count.val).filter fun a =>
        match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false) = []) :
    IdleClosed s0 s1 key outXs :=
  { outstanding := h1, no_queries := h2, no_attempts := h3
    idle := fun _ _ => ⟨by rw [h2]; rfl, by rw [h3]; rfl⟩ }

end DnsEngineIdle
