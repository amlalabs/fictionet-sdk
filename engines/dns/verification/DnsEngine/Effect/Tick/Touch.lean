import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L2Loops
import CoreProofs.Lemmas.Loop.Admissible

/-! # `Dns::touch`, the one place proofs read it

`touch` (`touch`): a complete message on a connection is activity now. Over
UDP it changes nothing; over TCP it walks the connection table by position
from 0 (`TouchSteps`) and sets the activity of each connection with the
route's key to the clock. `touch_effect` states a run as `TouchRun`; this
file is the only one that unfolds `tick.Dns.touch` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- A connection active at `now`. -/
def touched (c : Connection) (now : U64) : Connection := { c with activity := now }

/-- The walk of `touch` with key `key` over the connection table from
position `at` to its end: a connection with the key at a position in the
table is active now; the others are kept. -/
inductive TouchSteps (key : U64) : Dns L S A C Q P X → Usize → Dns L S A C Q P X → Prop
  | done {s : Dns L S A C Q P X} {at_ : Usize} (past : ¬ at_ < s.connection_count) :
      TouchSteps key s at_ s
  | outside {s s' : Dns L S A C Q P X} {at_ at1 : Usize} (within : at_ < s.connection_count)
      (out : ¬ at_ < C) (next : at_ + 1#usize = ok at1) (rest : TouchSteps key s at1 s') :
      TouchSteps key s at_ s'
  | other {s s' : Dns L S A C Q P X} {at_ at1 : Usize} {c : Connection}
      (within : at_ < s.connection_count) (inside : at_ < C)
      (read : Array.index_usize s.connections at_ = ok c) (differs : ¬ c.key = key)
      (next : at_ + 1#usize = ok at1) (rest : TouchSteps key s at1 s') :
      TouchSteps key s at_ s'
  | active {s s' : Dns L S A C Q P X} {at_ at1 : Usize} {c : Connection}
      (within : at_ < s.connection_count) (inside : at_ < C)
      (read : Array.index_usize s.connections at_ = ok c) (same : c.key = key)
      (next : at_ + 1#usize = ok at1)
      (rest : TouchSteps key
        { s with connections := Std.Array.set s.connections at_ (touched c s.now) } at1 s') :
      TouchSteps key s at_ s'

/-- What a run of `touch` on `route` did. -/
inductive TouchRun (s : Dns L S A C Q P X) : Route → Dns L S A C Q P X → Prop
  | udp (l r : Endpoint) : TouchRun s (Route.Udp l r) s
  | tcp {key : U64} {s' : Dns L S A C Q P X} (walk : TouchSteps key s 0#usize s') :
      TouchRun s (Route.Tcp key) s'

/-- The fields of a resolver as the loop answers them. -/
private def touchOut (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups, s.rtts, s.connections, s.opening)

private theorem touch_loop_of_steps {key : U64} {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : TouchSteps key s at_ s') : tick.Dns.touch_loop s key at_ = ok (touchOut s') := by
  induction steps with
  | done past =>
    rw [tick.Dns.touch_loop]
    simp only [past, ↓reduceIte]
    rfl
  | outside within out next _ ih =>
    rw [tick.Dns.touch_loop]
    simp only [within, out, ↓reduceIte, next, bind_ok, bind_tc_ok]
    exact ih
  | other within inside read differs next _ ih =>
    rw [tick.Dns.touch_loop]
    simp only [within, inside, ↓reduceIte, read, eq_false differs, next, bind_ok, bind_tc_ok]
    exact ih
  | active within inside read same next _ ih =>
    rw [tick.Dns.touch_loop]
    simp only [within, inside, ↓reduceIte, read, eq_true same, l2_index_mut _ _ _ read, next,
      bind_ok,
      bind_tc_ok, uncurry_apply_pair]
    exact ih

private theorem steps_of_touch_loop (key : U64) :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, tick.Dns.touch_loop s key at_ = ok r →
      ∃ s', TouchSteps key s at_ s' ∧ r = touchOut s' := by
  apply tick.Dns.touch_loop.fixpoint_induct key
    (motive := fun f => ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, f s at_ = ok r →
      ∃ s', TouchSteps key s at_ s' ∧ r = touchOut s')
  · exact Loop.answers_admissible2 (fun (s : Dns L S A C Q P X) (at_ : Usize) r =>
      ∃ s', TouchSteps key s at_ s' ∧ r = touchOut s')
  · intro f ih s at_ r h
    dsimp only at h
    by_cases within : at_ < s.connection_count
    · simp only [within, ↓reduceIte] at h
      by_cases inside : at_ < C
      · simp only [inside, ↓reduceIte] at h
        obtain ⟨c, read, h⟩ := bind_ok_inv h
        by_cases same : c.key = key
        · simp only [eq_true same, ↓reduceIte, l2_index_mut _ _ _ read, bind_ok, bind_tc_ok,
            uncurry_apply_pair] at h
          obtain ⟨at1, next, h⟩ := bind_ok_inv h
          obtain ⟨s', rest, hr⟩ := ih _ at1 r h
          exact ⟨s', .active within inside read same next rest, hr⟩
        · simp only [eq_false same, ↓reduceIte] at h
          obtain ⟨at1, next, h⟩ := bind_ok_inv h
          obtain ⟨s', rest, hr⟩ := ih s at1 r h
          exact ⟨s', .other within inside read same next rest, hr⟩
      · simp only [inside, ↓reduceIte] at h
        obtain ⟨at1, next, h⟩ := bind_ok_inv h
        obtain ⟨s', rest, hr⟩ := ih s at1 r h
        exact ⟨s', .outside within inside next rest, hr⟩
    · simp only [within, ↓reduceIte] at h
      exact ⟨s, .done within, (ok_inj h).symm⟩

private theorem touch_of_run {s s' : Dns L S A C Q P X} {route : Route}
    (run : TouchRun s route s') : tick.Dns.touch s route = ok s' := by
  cases run with
  | udp l r => rfl
  | tcp walk =>
    unfold tick.Dns.touch
    simp only [touch_loop_of_steps walk, touchOut, bind_ok, bind_tc_ok, uncurry_apply_pair]

private theorem run_of_touch {s s' : Dns L S A C Q P X} {route : Route}
    (h : tick.Dns.touch s route = ok s') : TouchRun s route s' := by
  unfold tick.Dns.touch at h
  cases route with
  | Udp l r =>
    rw [← ok_inj h]
    exact .udp l r
  | Tcp key =>
    simp only at h
    obtain ⟨r, loop, h⟩ := bind_ok_inv h
    obtain ⟨s1, walk, rfl⟩ := steps_of_touch_loop key _ _ r loop
    simp only [touchOut, uncurry_apply_pair] at h
    rw [← ok_inj h]
    exact .tcp walk

/-- The effect lemma of `Dns::touch`. -/
theorem touch_effect (s s' : Dns L S A C Q P X) (route : Route) :
    tick.Dns.touch s route = ok s' ↔ TouchRun s route s' :=
  ⟨run_of_touch, touch_of_run⟩

/-- The walk of `touch` changes the connection table only. -/
theorem TouchSteps.same {key : U64} {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : TouchSteps key s at_ s') :
    ∀ p, p ∉ [Part.connections] → p.Same s s' := by
  induction steps with
  | done => intro p _; exact Part.Same.refl p _
  | outside _ _ _ _ ih => exact ih
  | other _ _ _ _ _ _ ih => exact ih
  | active _ _ _ _ _ _ ih =>
    exact l2_same_trans (l1 := [Part.connections]) (l2 := [Part.connections])
      (by dns_same) ih (fun p hp => by rcases hp with hp | hp <;> exact hp)

/-- `touch` changes the connection table only. -/
theorem TouchRun.same {s s' : Dns L S A C Q P X} {route : Route} (run : TouchRun s route s') :
    ∀ p, p ∉ [Part.connections] → p.Same s s' := by
  cases run with
  | udp => intro p _; exact Part.Same.refl p s
  | tcp walk => exact walk.same

/-- The walk of `touch` keeps the key and the remote end of every
connection. -/
theorem TouchSteps.keys {key : U64} {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : TouchSteps key s at_ s') :
    s'.connections.val.map (fun c => (c.key, c.remote)) =
      s.connections.val.map (fun c => (c.key, c.remote)) := by
  induction steps with
  | done => rfl
  | outside _ _ _ _ ih => exact ih
  | other _ _ _ _ _ _ ih => exact ih
  | @active s0 _ at0 _ c _ _ read _ _ _ ih =>
    rw [ih]
    have hget : s0.connections.val[at0.val]? = some c := by
      simp only [Array.index_usize] at read
      split at read <;> simp_all
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    apply List.ext_getElem?
    intro k
    simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_map, List.getElem?_set]
    split
    · rename_i hk; subst hk; simp [List.getElem?_eq_getElem hl, hl, touched]
    · rfl

/-- `touch` keeps the key and the remote end of every connection. -/
theorem TouchRun.keys {s s' : Dns L S A C Q P X} {route : Route} (run : TouchRun s route s') :
    s'.connections.val.map (fun c => (c.key, c.remote)) =
      s.connections.val.map (fun c => (c.key, c.remote)) := by
  cases run with
  | udp => rfl
  | tcp walk => exact walk.keys

end DnsEffect.Tick
