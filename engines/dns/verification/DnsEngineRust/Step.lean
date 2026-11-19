import DnsEngineRust.CloseIdle
import DnsEngineRust.Reduce
import DnsEngineRust.Server
import DnsEngineRust.Answer

/-! # The translated engine refines the DNS engine spec: the client side, malformed messages and held questions

What is proved so far is partial. `step_refines` covers 13 of the spec's 15
inputs (no `message` or `replaceZones`); `malformed` is in `Server.lean`
(`malformed_step`), `answer` in `Answer.lean` (`answer_step`). `Rel` reads
the held questions and their handle counter from the engine's table; it
reads `zones` and a lookup's alias chain (`aliases`, `aliasesAt`, `seen`) as
the spec's empty values, since no Rust input can change them yet. This is
not yet `Interface.Obligations.refines`.

* `tick_step`: `Input::Tick` is the spec's `Transition.tick`: `advance`
  (with `expireAsked`), then `Service` over every lookup, then `AnswerAll`
  over every held question (`answer_all_spec`), then `closeIdle`.
* `reduceUdp_step` (`Reduce.lean`): `Input::ReduceUdp` under
  `ReduceAllowed` is the spec's `reduceUdp`; `reduceUdp_refused` is the
  other side, no change where `ReduceAllowed` fails.
* `tick_refused`: past the machine limit of owner decision 1 (a tick that
  would carry the clock to `CLOCK_LIMIT`, 2^62 milliseconds, about 146
  million years) the engine refuses the input: no output and no change.
  `ClockFits` is the run hypothesis that excludes those inputs.
* `step_refines`: from a state related to a reachable spec state, for every
  input the engine takes that the layers below can supply (`InputBelow`) and
  that keeps the clock below the limit (`ClockFits`), `Dns.step` returns
  normally, and there is a spec `Transition` with the same output to a
  reachable state related to the new engine state. A drained query carries
  its question, copied from its lookup's slot at the drain (`emit_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Interface (KeysNodup)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- The machine limit of owner decision 1 for one input: a tick keeps the
clock below `clockLimit`. Every other input fits. -/
def ClockFits (s : DnsEngine.State) : DnsEngine.Input → Prop
  | .tick elapsed => s.now + elapsed < clockLimit
  | _ => True

theorem clock_limit_val : CLOCK_LIMIT.val = clockLimit := by simp [CLOCK_LIMIT, clockLimit]

/-- The octets handle of a received message hands its octets over (the
one thing the engine asks of `Octets`; `sliceOctets` always does). -/
def OctetsOk : Input B S → Prop
  | .Malformed _ b _ => ∃ bytes, ob.octets b = ok bytes
  | _ => True

/-- `Input::Tick` within the clock limit is the spec's tick. -/
theorem tick_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hr : DnsEngine.Interface.Reachable cfg s) (elapsed : U64)
    (hclock : st.now.val + elapsed.val < clockLimit) :
    ∃ st' s', Dns.step ob st (.Tick elapsed) = ok (none, st') ∧
      DnsEngine.Transition cfg s (.tick elapsed.val) none s' ∧ Rel cfg st' s' := by
  have bound := (DnsEngine.Interface.reachable_memory hr).retained
  obtain ⟨st1, st2, mid, hadv, hsvc, hserv, h2, bound2⟩ :=
    advance_service_spec h bound elapsed hclock
  -- After `advance` every held question is live, and it is on a connected
  -- route (`AskedConnected`); `Service` keeps both (`sameHeld_service`).
  have hlive : ∀ a ∈ mid.asked, DnsEngine.connected mid a.route = true ∧ mid.now < a.deadline := by
    have hsame := DnsEngine.Interface.sameHeld_service hserv
    obtain ⟨hc, hn, ha⟩ := DnsEngine.Interface.advance_held cfg s elapsed.val
    intro a ham
    rw [hsame.1] at ham
    obtain ⟨has, hdl⟩ := ha a ham
    refine ⟨?_, ?_⟩
    · rw [hsame.2.2, DnsEngine.Interface.connected_congr hc]
      exact DnsEngine.Interface.reachable_askedConnected hr a has
    · rw [hsame.2.1, hn]
      exact hdl
  obtain ⟨st3, final, hans, hall, h3, bound3⟩ := answer_all_spec h2 bound2 hlive
  have hn : KeysNodup final :=
    (((DnsEngine.Interface.keysSub_advance cfg s elapsed.val).trans
      (DnsEngine.Interface.keysSub_service hserv)).trans
      (DnsEngine.Interface.keysSub_answer hall)).nodup
      (DnsEngine.Interface.reachable_keysNodup hr)
  obtain ⟨st4, hci, h4⟩ := close_idle_spec h3 hn bound3
  have hK := clock_limit_val
  have hc := h.clock
  obtain ⟨room, hroom, hroomv⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := CLOCK_LIMIT) (y := st.now) (by scalar_tac))
  have hlt : elapsed.val < room.val := by omega
  refine ⟨st4, _, ?_, .tick s mid final elapsed.val hserv hall, h4⟩
  simp [Dns.step, hroom, hlt, tick.Dns.tick, hadv, hsvc, hans, hci]

/-- Past the clock limit the engine refuses a tick: no output, no change.
This is the fail-closed side of owner decision 1; `ClockFits` excludes these
inputs from the runs `step_refines` covers. -/
theorem tick_refused {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (elapsed : U64) (hclock : clockLimit ≤ st.now.val + elapsed.val) :
    Dns.step ob st (.Tick elapsed) = ok (none, st) := by
  have hK := clock_limit_val
  have hc := h.clock
  obtain ⟨room, hroom, hroomv⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := CLOCK_LIMIT) (y := st.now) (by scalar_tac))
  have hlt : ¬ elapsed.val < room.val := by omega
  simp [Dns.step, hroom, hlt]

/-- Every translated step is a spec step, for every input the engine takes
within the clock limit. Each output is read on its own (`emitView`): a
query carries its question. -/
theorem step_refines {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hr : DnsEngine.Interface.Reachable cfg s) (i : Input B S)
    (hb : DnsEngine.Interface.InputBelow cfg s (inputView i))
    (hfit : ClockFits s (inputView i)) (hok : OctetsOk i := by trivial) :
    ∃ o st' s', Dns.step ob st i = ok (o, st') ∧
      DnsEngine.Transition cfg s (inputView i) (o.map (emitView cfg)) s' ∧
      Rel cfg st' s' ∧ DnsEngine.Interface.Reachable cfg s' := by
  have bound := (DnsEngine.Interface.reachable_memory hr).retained
  suffices ∃ o st' s', Dns.step ob st i = ok (o, st') ∧
      DnsEngine.Transition cfg s (inputView i) (o.map (emitView cfg)) s' ∧
      Rel cfg st' s' by
    obtain ⟨o, st', s', run, ht, hrel⟩ := this
    exact ⟨o, st', s', run, ht, hrel, .step hr hb ht⟩
  cases i with
  | Lookup l => exact lookup_step h bound l
  | PartialRead key =>
    obtain ⟨run, ht, hrel⟩ := partialRead_step h key
    exact ⟨none, st, s, run, ht, hrel⟩
  | Established c =>
    obtain ⟨hest, room⟩ := hb
    obtain ⟨st', run, hrel⟩ := established_step h c room
    exact ⟨none, st', _, run, .established s _ hest, hrel⟩
  | Closed key =>
    obtain ⟨st', run, hrel⟩ := closed_step h key
    exact ⟨none, st', _, by simp [Dns.step, run], .closed s _, hrel⟩
  | ConnectFailed l r =>
    obtain ⟨st', s', run, ht, hrel⟩ := connectFailed_step h l r
    exact ⟨none, st', s', run, ht, hrel⟩
  | AbortConnection key =>
    obtain ⟨st', s', run, ht, hrel⟩ := abort_step h bound key
    exact ⟨none, st', s', run, ht, hrel⟩
  | ServerIdlePolicy ms =>
    obtain ⟨run, ht, hrel⟩ := serverIdle_step h ms
    exact ⟨none, _, _, run, ht, hrel⟩
  | Entropy id port =>
    obtain ⟨run, ht, hrel⟩ := entropy_step h hb id port
    exact ⟨none, _, _, run, ht, hrel⟩
  | Drain =>
    obtain ⟨o, st', s', run, ht, hrel, _⟩ := drain_step h
    exact ⟨o, st', s', run, ht, hrel⟩
  | Tick elapsed =>
    have hclock : st.now.val + elapsed.val < clockLimit := by
      have : s.now + elapsed.val < clockLimit := hfit
      rw [h.now] at this
      exact this
    obtain ⟨st', s', run, ht, hrel⟩ := tick_step h hr elapsed hclock
    exact ⟨none, st', s', run, ht, hrel⟩
  | ReduceUdp handle size =>
    obtain ⟨st', s', run, ht, hrel⟩ := reduceUdp_step h handle size hb
    exact ⟨none, st', s', run, ht, hrel⟩
  | Malformed r b opt =>
    obtain ⟨bytes, hbytes⟩ := hok
    have room : DnsEngine.retainedCredits s < cfg.maxRetained := by
      cases r with
      | Udp l rm => exact hb.2.1.2
      | Tcp key => exact hb.1.2
    obtain ⟨st', s', run, ht, hrel⟩ := malformed_step h r b opt hbytes room
    exact ⟨none, st', s', by simp [Dns.step, run], ht, hrel⟩
  | Answer handle =>
    obtain ⟨st', s', run, ht, hrel⟩ := answer_step h hr handle
    exact ⟨none, st', s', run, ht, hrel⟩

/-- A drained query is complete: for a drain that returns
`Query { route, id, question, opt }`, the spec drains exactly the standard
query of that route, ID, question and OPT. Nothing about it is read from
the engine afterwards. -/
theorem drain_query {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hr : DnsEngine.Interface.Reachable cfg s) {r : Route} {id : U16} {q : Question}
    {opt : Option U16} {st' : Dns B L S A C Q P X}
    (run : Dns.step ob st .Drain = ok (some (.Query r id q opt), st')) :
    ∃ s', DnsEngine.Transition cfg s .drain (some (.query (routeView r)
        (DnsEngine.queryMessage ⟨routeView r, fin16 id, questionView q, optView opt, 0⟩))) s' ∧
      Rel cfg st' s' ∧ DnsEngine.Interface.Reachable cfg s' := by
  obtain ⟨o, st'', s', run', ht, hrel, _⟩ := drain_step h
  rw [run] at run'
  simp only [ok.injEq, Prod.mk.injEq] at run'
  obtain ⟨rfl, rfl⟩ := run'
  exact ⟨s', ht, hrel, .step (i := .drain) hr trivial ht⟩

end DnsEngineRust

#print axioms DnsEngineRust.tick_step
#print axioms DnsEngineRust.tick_refused
#print axioms DnsEngineRust.step_refines
#print axioms DnsEngineRust.drain_query
