import StackProofs.Acceptance.OnePair
import StackProofs.Top.Accept.Final
import TcpLayer.Top.Calls.OpenedNames

/-! # Each host of a run has its records

`hosts_on_record`: the first half of the statement on one pair of connections. The calls of one program on its network have the
records that the whole-stack statement gives them, one state after each call (`Trail`, by `CallReplays.through`), and the run of both
programs passes through these states at the calls of this one (`Trail.onRecord`). The reading of TCP's record is the one that the
rules of the records ask for (`reads_of_replay`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Streams (Side)
open TcpProtoSpec.HostForm (HostReads Inc subLog)
open TcpProtoSpec.HostCalls (tcpEndpointConfig toHostLog)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll

variable {o : Offsets} {s : Settings}

/-- The RFC's reading of all that TCP has on record after a replay. -/
theorem reads_of_replay {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r) :
    ∃ cs, HostReads (tcpHost o s) s.tcpKey 0 tcpEndpointConfig (toHostLog (TcpLayerTopJoin.project r.tcpLog)) cs
      (s.cookieKey.map o.cookie) := by
  cases replay with
  | nil =>
    show (TcpProtoSpec.HostForm.form _ (tcpHost o s) s.tcpKey 0 tcpEndpointConfig (s.cookieKey.map o.cookie)).Allowed []
    exact TcpProtoSpec.HostForm.form_allowed_nil
  | next _ _ _ _ _ hold => exact hold.crossed.tcp.allowed.1.1.1.imp fun _ => And.left

/-- The states of a replay: what the program knows and the records, before the first call and after each one. -/
structure Trail (o : Offsets) (s : Settings) (steps : List Step) (states : List (Program × Records)) : Prop where
  length : states.length = steps.length + 1
  replay : ∀ k state, states[k]? = some state → Replay o s (steps.take k) state.1 state.2
  next : ∀ k step state, steps[k]? = some step → states[k]? = some state → ∃ more told now,
    Tells o s (state.2.and more) more state.1 told step ∧ (setsTcpClock step.call = false → CallsOnly more) ∧
      states[k + 1]? = some (told.after o s step (state.2.and more) more now, state.2.and more)

theorem Trail.start : Trail o s [] [({ limit := s.receiveLimit, now := s.started }, {})] where
  length := rfl
  replay k state at_ := by
    cases k with
    | zero =>
      obtain rfl := Option.some.inj at_
      exact .nil
    | succ k => simp at at_
  next k step state at_ := by simp at at_

/-- One more call. -/
theorem Trail.step {steps : List Step} {states : List (Program × Records)} {g : Program} {r : Records} (trail : Trail o s steps states)
    (last : states[steps.length]? = some (g, r)) (step : Step) (more : Records) (told : Program) (now : Nat)
    (hold : RecordsHold o s (r.and more)) (shown : CallShows o s g r more step now) (tells : Tells o s (r.and more) more g told step)
    (does : sends step.call = true → PollDoes o s (told.after o s step (r.and more) more now) r more step)
    (bare : setsTcpClock step.call = false → CallsOnly more) :
    Trail o s (steps ++ [step]) (states ++ [(told.after o s step (r.and more) more now, r.and more)]) where
  length := by simp [trail.length]
  replay k state at_ := by
    have long := trail.length
    by_cases old : k < states.length
    · rw [List.getElem?_append_left old] at at_
      rw [List.take_append_of_le_length (by omega)]
      exact trail.replay k state at_
    · obtain rfl : k = states.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        rw [List.length_append, List.length_singleton] at this
        omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_
      obtain rfl := Option.some.inj at_
      have before := trail.replay _ _ last
      rw [List.take_length] at before
      rw [long, List.take_of_length_le (by simp)]
      exact before.next step more told now hold shown tells does
  next k step' state at₁ at₂ := by
    have long := trail.length
    by_cases old : k < steps.length
    · rw [List.getElem?_append_left old] at at₁
      rw [List.getElem?_append_left (by omega)] at at₂
      obtain ⟨more', told', now', tells', bare', after⟩ := trail.next k step' state at₁ at₂
      exact ⟨more', told', now', tells', bare', by rw [List.getElem?_append_left (by omega)]; exact after⟩
    · obtain rfl : k = steps.length := by
        have := (List.getElem?_eq_some_iff.mp at₁).1
        rw [List.length_append, List.length_singleton] at this
        omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at₁
      obtain rfl := Option.some.inj at₁
      rw [List.getElem?_append_left (by omega), last] at at₂
      obtain rfl := Option.some.inj at₂
      exact ⟨more, told, now, tells, bare, by rw [List.getElem?_append_right (by omega), long, Nat.sub_self]; rfl⟩

/-- An OPEN is the first event that TCP has on record of its name. -/
def OpensFirst (r : Records) : Prop :=
  ∀ nm k x, (subLog nm (toHostLog (TcpLayerTopJoin.project r.tcpLog)))[k]? = some x → x.ev.isOpen = true → k = 0

/-- **The calls of a made network have a trail**, with the settings that its constructors were given. -/
theorem trail_of_calls {p : PublicProfile} {initial : p.State} (start : PublicNetStart p initial) {last : p.Iface} {final : p.Sockets}
    {calls : ProgramTrace p initial.ifaceState initial.sockets last final} {steps : List Step}
    (shown : ProgramSteps (fun _ _ _ => RunStepOf) calls steps) :
    ∃ settings states g r, MadeAsAsked codeOffsets start settings ∧ Trail codeOffsets settings steps states ∧
      states[steps.length]? = some (g, r) ∧ OpensFirst r := by
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  obtain ⟨_, g, r, listed, ⟨states, trail, last⟩, _, _, stood⟩ :=
    CallReplays.through (callReplays s m.linkLog.length)
      (Done := fun done g r => ∃ states, Trail codeOffsets s done states ∧ states[done.length]? = some (g, r))
      (fun step more told now ⟨states, trail, last⟩ hold shown tells does bare =>
        ⟨_, trail.step last step more told now hold shown tells does bare, by
          rw [List.length_append, List.length_singleton, ← trail.length, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl⟩)
      calls ⟨_, .start, rfl⟩ (stands_start start run made reached)
  obtain rfl := ProgramSteps.unique (shows := fun _ _ _ => RunStepOf) (fun _ _ _ _ _ _ => RunStepOf.unique) shown listed
  exact ⟨s, states, g, r, run.asked, trail, last, fun _ _ _ at_ =>
    TcpTop.TcpRel.open_first stood.with_.reached.tcp.1 (stood.with_.records.tcpLog ▸ at_)⟩

/-! ## The run of both programs -/

/-- The calls of one end are those among the first calls of the run, and the later ones. -/
theorem callsOf_take (run : Run) (e : Side) (i : Nat) : ∃ later, callsOf run e = callsOf (run.take i) e ++ later :=
  ⟨callsOf (run.drop i) e, by simp only [callsOf, ← List.filterMap_append, List.take_append_drop]⟩

theorem callsOf_succ {run : Run} {i : Nat} {d : Side} {step : Step} (turn : run[i]? = some (d, step)) (e : Side) :
    callsOf (run.take (i + 1)) e = callsOf (run.take i) e ++ if d = e then [step] else [] := by
  by_cases mine : d = e <;> simp [callsOf, List.take_add_one, turn, mine]

/-- The host that the states of one end's calls give the run: at a call of the other end nothing changes. -/
def hostOf (run : Run) (e : Side) (settings : Settings) (states : List (Program × Records))
    (conns : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)) : Host where
  settings := settings
  before i := states[(callsOf (run.take i) e).length]?.getD ({ limit := settings.receiveLimit, now := settings.started }, {})
  conns := conns

theorem Trail.onRecord {shows : ∀ p, Shows p} {run : Run} {e : Side} {ran : Ran shows (callsOf run e)} {settings : Settings}
    {states : List (Program × Records)} {g : Program} {r : Records} (made : MadeAsAsked o ran.start settings)
    (trail : Trail o settings (callsOf run e) states) (last : states[(callsOf run e).length]? = some (g, r)) (opens : OpensFirst r) :
    ∃ host, OnRecord o run e ran host := by
  have long := trail.length
  have at_ (conns) (i : Nat) : ∃ state, states[(callsOf (run.take i) e).length]? = some state ∧
      (hostOf run e settings states conns).before i = state := by
    obtain ⟨later, whole⟩ := callsOf_take run e i
    have := congrArg List.length whole
    rw [List.length_append] at this
    have inside : (callsOf (run.take i) e).length < states.length := by omega
    exact ⟨_, List.getElem?_eq_getElem inside, by
      show states[(callsOf (run.take i) e).length]?.getD _ = _
      rw [List.getElem?_eq_getElem inside]
      rfl⟩
  have final (conns) : (hostOf run e settings states conns).before run.length = (g, r) := by
    show states[(callsOf (run.take run.length) e).length]?.getD _ = (g, r)
    rw [List.take_length, last]
    rfl
  obtain ⟨cs, reads⟩ := reads_of_replay (trail.replay _ _ last)
  refine ⟨hostOf run e settings states cs, made, fun i _ => ?_, fun i step turn => ?_, ?_, fun i step turn => ?_, ?_⟩
  · obtain ⟨state, is, same⟩ := at_ cs i
    obtain ⟨later, whole⟩ := callsOf_take run e i
    have replay := trail.replay _ _ is
    rw [whole, List.take_left] at replay
    rw [same]
    exact replay
  · obtain ⟨state, is, same⟩ := at_ cs i
    have grown := callsOf_succ turn e
    simp only [↓reduceIte] at grown
    obtain ⟨later, whole⟩ := callsOf_take run e (i + 1)
    obtain ⟨more, told, now, tells, bare, after⟩ := trail.next _ step state
      (by rw [whole, grown, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) is
    rw [same]
    refine ⟨more, told, now, tells, bare, ?_⟩
    show states[(callsOf (run.take (i + 1)) e).length]?.getD _ = _
    rw [grown, List.length_append, List.length_singleton, after]
    rfl
  · rw [Host.tcp, final]
    exact opens
  · have grown : callsOf (run.take (i + 1)) e = callsOf (run.take i) e := by
      simpa [show e.other ≠ e by cases e <;> decide] using callsOf_succ turn e
    show states[(callsOf (run.take (i + 1)) e).length]?.getD _ = states[(callsOf (run.take i) e).length]?.getD _
    rw [grown]
  · rw [Host.tcp, final]
    exact reads

/-- **Each host of a run has records that the whole-stack statement allows for its calls.** -/
theorem hosts_on_record {run : Run} (ran : ∀ e, Ran (fun _ _ _ => RunStepOf) (callsOf run e)) (e : Side) :
    ∃ host, OnRecord codeOffsets run e (ran e) host :=
  let ⟨_, _, _, _, made, trail, last, opens⟩ := trail_of_calls (ran e).start (ran e).shown
  trail.onRecord made last opens

end StackAccept.OnePair
