import DnsEngineRust.Server
import DnsEngineRust.ServerRead

/-! # The server's decision for a decoded query (step 4, `qr = false`)

`Dns::server_action` decides what the engine does with a query on a route,
given whether the held questions fill `maxPending` (`full`). Both sides:

* `server_action_spec`: for a related state and a message that fits, the
  Rust decision is `specAct`, a function of the spec's own tests
  (`listening`, `serverSizeOk`, `immediateError`).
* `specAct_drop`, `specAct_respond`, `specAct_keep`: each value of
  `specAct` is a `Receive` step of the spec with that outcome
  (`notForServer`, `serverOversize` or `busyUdpDrop`; `error` or `busy`;
  `question`), for every reply route `ServerRoute` allows.

Where the spec leaves a choice the engine takes one: with the held
questions full, a UDP query is dropped (`busyUdpDrop`; `busy` would also
do) and a TCP query gets SERVFAIL (`busy`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- What a server does with a query. -/
inductive Act where
  | drop
  | respond (rcode : Nat)
  | keep
  deriving DecidableEq, Repr

def actView : server.ServerAction → Act
  | .Drop => .drop
  | .Respond c => .respond c.val
  | .Keep => .keep

/-- The decision, read from the spec's tests in the order the `Receive`
constructors state them. -/
def specAct (cfg : DnsEngine.Config) (s : DnsEngine.State) (r : DnsEngine.Route)
    (dm : Dns.Message) (size : Nat) (full : Bool) : Act :=
  if DnsEngine.listening cfg s r = false then .drop
  else if DnsEngine.serverSizeOk cfg r dm size = false then .drop
  else match DnsEngine.immediateError dm with
    | some c => .respond c
    | none =>
      if full = false then .keep
      else match r with
        | .udp _ _ => .drop
        | .tcp _ => .respond 2

theorem server_action_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (route : Route) {R : Usize} {m : message.Message B R} {dm : Dns.Message} {n : Nat}
    (hm : MessageFits ob m dm n) (size : Usize) (full : Bool) :
    ∃ a, server.Dns.server_action ob st route m size full = ok a ∧
      actView a = specAct cfg s (routeView route) dm size.val full := by
  obtain ⟨v, hv, hvv⟩ := immediate_error_spec hm
  unfold server.Dns.server_action specAct
  rw [listening_spec h route]
  simp only [bind_ok]
  cases hl : DnsEngine.listening cfg s (routeView route)
  · exact ⟨_, rfl, rfl⟩
  simp only [↓reduceIte, Bool.true_eq_false]
  rw [server_size_ok_spec st h.agrees.udp route hm size]
  simp only [bind_ok]
  cases hz : DnsEngine.serverSizeOk cfg (routeView route) dm size.val
  · exact ⟨_, rfl, rfl⟩
  simp only [↓reduceIte, Bool.true_eq_false, hv, bind_ok]
  cases v with
  | some c =>
    rw [← hvv]
    exact ⟨_, rfl, rfl⟩
  | none =>
    rw [← hvv]
    simp only [Option.map_none]
    cases full
    · exact ⟨_, rfl, rfl⟩
    · cases route <;> exact ⟨_, rfl, rfl⟩

/-- A dropped query is a `Receive` step that changes nothing. -/
theorem specAct_drop {s : DnsEngine.State} {r : DnsEngine.Route} {dm : Dns.Message}
    {size : Nat} {full : Bool} (hqr : dm.header.qr = false)
    (hfull : full = true → cfg.maxPending ≤ s.asked.length)
    (ha : specAct cfg s r dm size full = .drop) : DnsEngine.Receive cfg r dm size s s := by
  unfold specAct at ha
  by_cases hl : DnsEngine.listening cfg s r = false
  · exact .notForServer s hqr hl
  have hl' : DnsEngine.listening cfg s r = true := by simpa using hl
  by_cases hz : DnsEngine.serverSizeOk cfg r dm size = false
  · exact .serverOversize s hqr hz
  have hz' : DnsEngine.serverSizeOk cfg r dm size = true := by simpa using hz
  simp only [hl', hz', Bool.true_eq_false, ↓reduceIte] at ha
  cases he : DnsEngine.immediateError dm with
  | some c => simp [he] at ha
  | none =>
    simp only [he] at ha
    cases full
    · simp at ha
    · cases r with
      | udp l rm => exact .busyUdpDrop s l rm rfl hqr hl' hz' he (hfull rfl)
      | tcp k => simp at ha

/-- A query answered at once is a `Receive` step that queues the reply
with that RCODE and no data, on any reply route `ServerRoute` allows. -/
theorem specAct_respond {s : DnsEngine.State} {r reply : DnsEngine.Route} {dm : Dns.Message}
    {size : Nat} {full : Bool} {c : Nat} (hqr : dm.header.qr = false)
    (hfull : full = true ↔ cfg.maxPending ≤ s.asked.length)
    (hroute : DnsEngine.ServerRoute cfg r reply)
    (ha : specAct cfg s r dm size full = .respond c) :
    DnsEngine.Receive cfg r dm size s
      (DnsEngine.enqueue s (DnsEngine.serverOutput cfg reply dm ⟨false, c, [], []⟩ [])) := by
  unfold specAct at ha
  by_cases hl : DnsEngine.listening cfg s r = false
  · simp [hl] at ha
  have hl' : DnsEngine.listening cfg s r = true := by simpa using hl
  by_cases hz : DnsEngine.serverSizeOk cfg r dm size = false
  · simp [hl, hz] at ha
  have hz' : DnsEngine.serverSizeOk cfg r dm size = true := by simpa using hz
  simp only [hl', hz', Bool.true_eq_false, ↓reduceIte] at ha
  cases he : DnsEngine.immediateError dm with
  | some c' =>
    simp only [he, Act.respond.injEq] at ha
    subst ha
    exact .error s c' reply hqr hl' he hz' hroute
  | none =>
    simp only [he] at ha
    cases full
    · simp at ha
    · cases r with
      | udp l rm => simp at ha
      | tcp k =>
        simp only [Bool.true_eq_false, ↓reduceIte, Act.respond.injEq] at ha
        subst ha
        exact .busy s reply hqr hl' he hz' (hfull.mp rfl) hroute

/-- A query kept is a `Receive` step that holds it (`keepQuestion`), on any
reply route `ServerRoute` allows. -/
theorem specAct_keep {s : DnsEngine.State} {r reply : DnsEngine.Route} {dm : Dns.Message}
    {size : Nat} {full : Bool} (hqr : dm.header.qr = false)
    (hfull : full = true ↔ cfg.maxPending ≤ s.asked.length)
    (hroute : DnsEngine.ServerRoute cfg r reply)
    (ha : specAct cfg s r dm size full = .keep) :
    DnsEngine.Receive cfg r dm size s (DnsEngine.keepQuestion cfg s reply dm) := by
  unfold specAct at ha
  by_cases hl : DnsEngine.listening cfg s r = false
  · simp [hl] at ha
  have hl' : DnsEngine.listening cfg s r = true := by simpa using hl
  by_cases hz : DnsEngine.serverSizeOk cfg r dm size = false
  · simp [hl, hz] at ha
  have hz' : DnsEngine.serverSizeOk cfg r dm size = true := by simpa using hz
  simp only [hl', hz', Bool.true_eq_false, ↓reduceIte] at ha
  cases he : DnsEngine.immediateError dm with
  | some c' => simp [he] at ha
  | none =>
    simp only [he] at ha
    cases full
    · have hlt : s.asked.length < cfg.maxPending := by
        have := mt hfull.mpr (by simp)
        omega
      exact .question s reply hqr hl' he hz' hlt hroute
    · cases r <;> simp at ha

end DnsEngineRust

#print axioms DnsEngineRust.server_action_spec
#print axioms DnsEngineRust.specAct_drop
#print axioms DnsEngineRust.specAct_respond
#print axioms DnsEngineRust.specAct_keep
