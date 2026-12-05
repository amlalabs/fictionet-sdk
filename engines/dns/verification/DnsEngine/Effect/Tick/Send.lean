import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.L2Loops
import DnsEngine.Effect.Tick.Touch

/-! # `Dns::send`, the one place proofs read it

`send` (`sentState`) keeps a transmission to server `server` on `route`
with ID `id` in the lookup in slot `slot` (`lookup::record`, sent now, with
the lookup's OPT offer), charges two credits, marks the connection active
(`touch`), uses the draw up and queues the query with the question the
lookup asks (`question`). A slot past the table changes nothing.
`send_effect` states a run as `SendRun`; it is the only proof that unfolds
`tick.Dns.send`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- The OPT offer of a lookup row's query: its UDP size when it uses EDNS. -/
def sendOpt (row : Pending S A) : Option U16 := if row.edns then some row.udp_size else none

/-- A transmission on `route` with ID `id` and offer `opt`, sent at
`now`. -/
structure SendAttempt (att : Attempt) (route : Route) (id : U16) (opt : Option U16) (now : U64) :
    Prop where
  onRoute : att.route = route
  withId : att.id = id
  offers : att.opt = opt
  sentAt : att.sent = now

/-- What a run of `send` did. -/
inductive SendRun (s : Dns L S A C Q P X) (slot server : Usize) (route : Route) (id : U16)
    (delay : U64) (allIn : Bool) : Dns L S A C Q P X → Prop
  | outside (out : ¬ slot < L) : SendRun s slot server route id delay allIn s
  | sent {row row' row1 : Pending S A} {att : Attempt} {cred : U64} {s1 s' : Dns L S A C Q P X}
      {q : Question}
      (inside : slot < L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (attempt : SendAttempt att route id (sendOpt row) s.now)
      (record : lookup.record row server att delay s.config.retry_limit allIn = ok row')
      (charge : s.client_credits - 2#u64 = ok cred)
      (touch : tick.Dns.touch { withRow s slot row' with client_credits := cred } route = ok s1)
      (ask : Dns.question { s1 with draw := none } (UScalar.cast .U16 slot) = ok q)
      (reread : Array.index_usize s1.lookups.rows slot = ok row1)
      (enqueue : Dns.enqueue { s1 with draw := none }
        (Queued.Query row1.request.handle route id q (sendOpt row)) = ok s') :
      SendRun s slot server route id delay allIn s'

private theorem send_opt_eq (row : Pending S A) :
    (if row.edns then ok (some row.udp_size) else ok none : Result (Option U16)) =
      ok (sendOpt row) := by
  unfold sendOpt; cases row.edns <;> rfl

private theorem send_of_run {s s' : Dns L S A C Q P X} {slot server : Usize} {route : Route}
    {id : U16} {delay : U64} {allIn : Bool} (run : SendRun s slot server route id delay allIn s') :
    tick.Dns.send s slot server route id delay allIn = ok s' := by
  unfold tick.Dns.send
  cases run with
  | outside out => simp only [out, ↓reduceIte]
  | @sent row row' row1 att cred s1 _ q inside read attempt record charge touch ask reread
      enqueue =>
    obtain ⟨r, i, o, t⟩ := att
    obtain ⟨hr, hi, ho, ht⟩ := attempt
    simp only at hr hi ho ht
    subst hr hi ho ht
    simp only [inside, ↓reduceIte, read, send_opt_eq, rows_index_mut _ _ _ read, record, charge,
      bind_ok, bind_tc_ok, uncurry_apply_pair, lift]
    have touch' := touch
    dsimp only [withRow] at touch'
    simp only [touch', ask, reread, bind_ok, bind_tc_ok]
    exact enqueue

private theorem run_of_send {s s' : Dns L S A C Q P X} {slot server : Usize} {route : Route}
    {id : U16} {delay : U64} {allIn : Bool}
    (h : tick.Dns.send s slot server route id delay allIn = ok s') :
    SendRun s slot server route id delay allIn s' := by
  unfold tick.Dns.send at h
  by_cases inside : slot < L
  · simp only [inside, ↓reduceIte] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    simp only [send_opt_eq, rows_index_mut _ _ _ read, bind_ok, bind_tc_ok,
      uncurry_apply_pair] at h
    obtain ⟨row', record, h⟩ := bind_ok_inv h
    obtain ⟨cred, charge, h⟩ := bind_ok_inv h
    obtain ⟨s1, touch, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok, bind_tc_ok] at h
    obtain ⟨q, ask, h⟩ := bind_ok_inv h
    obtain ⟨row1, reread, h⟩ := bind_ok_inv h
    exact .sent inside read ⟨rfl, rfl, rfl, rfl⟩ record charge touch ask reread h
  · simp only [inside, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .outside inside

/-- The effect lemma of `Dns::send`. -/
theorem send_effect (s s' : Dns L S A C Q P X) (slot server : Usize) (route : Route) (id : U16)
    (delay : U64) (allIn : Bool) :
    tick.Dns.send s slot server route id delay allIn = ok s' ↔
      SendRun s slot server route id delay allIn s' :=
  ⟨run_of_send, send_of_run⟩

/-- `send` changes the lookups, the client credits, the connections, the
draw and the output queue only. -/
theorem SendRun.same {s s' : Dns L S A C Q P X} {slot server : Usize} {route : Route} {id : U16}
    {delay : U64} {allIn : Bool} (run : SendRun s slot server route id delay allIn s') :
    ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits, DnsPart.connections, DnsPart.draw,
      DnsPart.output] → p.Same s s' := by
  cases run with
  | outside => intro p _; exact DnsPart.Same.refl p s
  | @sent row row' row1 att cred s1 _ q _ _ _ _ _ touch _ _ enqueue =>
    have h1 : ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits] →
        p.Same s { withRow s slot row' with client_credits := cred } := by
      unfold withRow; dns_same
    have h2 := ((touch_effect _ _ route).mp touch).same
    have h3 : ∀ p, p ∉ [DnsPart.draw] → p.Same s1 { s1 with draw := none } := by dns_same
    have h4 := l2_enqueue_same enqueue
    have h12 := l2_same_trans (l := [DnsPart.lookups, DnsPart.client_credits,
      DnsPart.connections]) h1 h2 (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)
    have h123 := l2_same_trans (l := [DnsPart.lookups, DnsPart.client_credits,
      DnsPart.connections, DnsPart.draw]) h12 h3 (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)
    exact l2_same_trans h123 h4 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)

end DnsEffect.Tick
