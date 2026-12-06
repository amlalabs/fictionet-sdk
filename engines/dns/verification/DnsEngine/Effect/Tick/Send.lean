import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Record.Resolver.WithRow
import DnsEngine.Record.Resolver.SameTrans
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Tick.Touch

/-! # `Dns::send`, the one place proofs read it

`send` (`sentState`) keeps a transmission to server `server` on `route`
with draw `draw` in the lookup in slot `slot` (`lookup::record`, sent now, with
the lookup's OPT offer), charges two credits, marks the connection active
(`touch`), uses the draw up, applies the draw's case bits to the question name
(`Name::with_case`), and queues the query with that cased question. A slot past
the table changes nothing. `send_effect` states a run as `SendRun`; it is the
only proof that unfolds `tick.Dns.send`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- The OPT offer of a lookup row's query: its UDP size when it uses EDNS. -/
def sendOpt (row : Pending S A) : Option U16 := if row.edns then some row.udp_size else none

/-- A transmission on `route` with ID `id`, case bits `caseBits`, and offer
`opt`, sent at `now`. -/
structure SendAttempt (att : Attempt) (route : Route) (id : U16) (opt : Option U16) (now : U64)
    (caseBits : Array U8 32#usize) : Prop where
  onRoute : att.route = route
  withId : att.id = id
  offers : att.opt = opt
  sentAt : att.sent = now
  withCase : att.case = caseBits

/-- What a run of `send` did. -/
inductive SendRun (s : Dns L S A C Q P X) (slot server : Usize) (route : Route) (draw : Draw)
    (delay : U64) (allIn : Bool) : Dns L S A C Q P X → Prop
  | outside (out : ¬ slot < L) : SendRun s slot server route draw delay allIn s
  | sent {row row' row1 : Pending S A} {att : Attempt} {cred : U64} {s1 s' : Dns L S A C Q P X}
      {q : Question} {cased : names.Name}
      (inside : slot < L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (attempt : SendAttempt att route draw.id (sendOpt row) s.now draw.case)
      (record : lookup.record row server att delay s.config.retry_limit allIn = ok row')
      (charge : s.client_credits - 2#u64 = ok cred)
      (touch : tick.Dns.touch { withRow s slot row' with client_credits := cred } route = ok s1)
      (ask : Dns.question { s1 with draw := none } (UScalar.cast .U16 slot) = ok q)
      (with_case : names.Name.with_case q.name draw.case = ok cased)
      (reread : Array.index_usize s1.lookups.rows slot = ok row1)
      (enqueue : Dns.enqueue { s1 with draw := none }
        (Queued.Query row1.request.handle route draw.id { q with «name» := cased }
          (sendOpt row)) = ok s') :
      SendRun s slot server route draw delay allIn s'

private theorem send_opt_eq (row : Pending S A) :
    (if row.edns then ok (some row.udp_size) else ok none : Result (Option U16)) =
      ok (sendOpt row) := by
  unfold sendOpt; cases row.edns <;> rfl

private theorem send_of_run {s s' : Dns L S A C Q P X} {slot server : Usize} {route : Route}
    {draw : Draw} {delay : U64} {allIn : Bool}
    (run : SendRun s slot server route draw delay allIn s') :
    tick.Dns.send s slot server route draw delay allIn = ok s' := by
  unfold tick.Dns.send
  match run with
  | .outside (out := out) => simp only [out, ↓reduceIte]
  | .sent (row := row) (row' := row') (row1 := row1) (att := att) (cred := cred) (s1 := s1)
      (q := q) (cased := cased) (inside := inside) (read := read) (attempt := attempt)
      (record := record) (charge := charge) (touch := touch) (ask := ask)
      (with_case := with_case) (reread := reread) (enqueue := enqueue) .. =>
    have hatt : att = Attempt.mk route draw.id (sendOpt row) s.now draw.case := by
      cases att
      cases attempt
      simp only at *
      subst_vars
      rfl
    subst hatt
    simp only [inside, ↓reduceIte, read, send_opt_eq, array_index_mut_ok _ _ _ read, record, charge,
      bind_ok, uncurry_apply_pair, lift]
    have touch' := touch
    dsimp only [withRow] at touch'
    simp only [touch', ask, with_case, reread, bind_ok]
    exact enqueue

private theorem run_of_send {s s' : Dns L S A C Q P X} {slot server : Usize} {route : Route}
    {draw : Draw} {delay : U64} {allIn : Bool}
    (h : tick.Dns.send s slot server route draw delay allIn = ok s') :
    SendRun s slot server route draw delay allIn s' := by
  unfold tick.Dns.send at h
  by_cases inside : slot < L
  · simp only [inside, ↓reduceIte] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    simp only [send_opt_eq, array_index_mut_ok _ _ _ read, bind_ok, uncurry_apply_pair] at h
    obtain ⟨row', record, h⟩ := bind_ok_inv h
    obtain ⟨cred, charge, h⟩ := bind_ok_inv h
    obtain ⟨s1, touch, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨q, ask, h⟩ := bind_ok_inv h
    obtain ⟨cased, with_case, h⟩ := bind_ok_inv h
    obtain ⟨row1, reread, h⟩ := bind_ok_inv h
    exact .sent inside read ⟨rfl, rfl, rfl, rfl, rfl⟩ record charge touch ask with_case reread h
  · simp only [inside, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .outside inside

/-- The effect lemma of `Dns::send`. -/
theorem send_effect (s s' : Dns L S A C Q P X) (slot server : Usize) (route : Route) (draw : Draw)
    (delay : U64) (allIn : Bool) :
    tick.Dns.send s slot server route draw delay allIn = ok s' ↔
      SendRun s slot server route draw delay allIn s' :=
  ⟨run_of_send, send_of_run⟩

/-- `send` changes the lookups, the client credits, the connections, the
draw and the output queue only. -/
theorem SendRun.same {s s' : Dns L S A C Q P X} {slot server : Usize} {route : Route} {draw : Draw}
    {delay : U64} {allIn : Bool} (run : SendRun s slot server route draw delay allIn s') :
    ∀ p, p ∉ [Part.lookups, Part.clientCredits, Part.connections, Part.draw,
      Part.output] → p.Same s s' := by
  match run with
  | .outside .. => intro p _; exact Part.Same.refl p s
  | .sent (row' := row') (cred := cred) (s1 := s1) (touch := touch) (enqueue := enqueue) .. =>
    have h1 : ∀ p, p ∉ [Part.lookups, Part.clientCredits] →
        p.Same s { withRow s slot row' with client_credits := cred } := by
      unfold withRow; dns_same
    have h2 := ((touch_effect _ _ route).mp touch).same
    have h3 : ∀ p, p ∉ [Part.draw] → p.Same s1 { s1 with draw := none } := by dns_same
    have h4 := DnsEffect.Dns.enqueue_frame enqueue
    have h12 := same_trans (l := [Part.lookups, Part.clientCredits,
      Part.connections]) h1 h2 (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)
    have h123 := same_trans (l := [Part.lookups, Part.clientCredits,
      Part.connections, Part.draw]) h12 h3 (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)
    exact same_trans h123 h4 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)

end DnsEffect.Tick
