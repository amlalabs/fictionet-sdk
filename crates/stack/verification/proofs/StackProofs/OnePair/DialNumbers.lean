import StackProofs.OnePair.Trail
import StackProofs.Top.Accept.CallsThrough
import StackProofs.Top.Accept.DialNumberGiven

/-! # The number of each dial of a program

`ClockNumbers`: for each `connect` that a program was answered well, a SYN on the record of its connection has the number that
the clock gives at the first poll after the `connect`. Each call keeps this, with what stands of the dials
between two calls (`DialsHeld.step`, `DialsHeld.ran`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (DialClock DialTo OpenQuiet SynOn clockNumber synOn_append)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The first poll among the calls after the call `j`. -/
def firstPoll (steps : List Step) (j : Nat) : Option Step := (steps.drop (j + 1)).find? (polls ·.call)

/-- The call `j` on `h` opened `nm` for the flow, and the SYNs on the record of `nm` after the last call have the number of
the clock at the first poll. -/
structure DialNumbered (s : Settings) (steps : List Step) (states : List (Program × Records)) (j : Nat)
    (h : sockets.TcpHandle) (nm : TcpName) (flow : Flow) : Prop where
  opened : ∃ state past, states[j + 1]? = some state ∧ state.1.nm h = some nm ∧ past <+: state.2.tcpLog ∧
    OpenQuiet past nm flow.pair
  number : ∀ after, states[steps.length]? = some after → ∀ tx, SynOn after.2.tcpLog nm tx →
    ∃ first, firstPoll steps j = some first ∧ clockNumber s.tcpKey flow.pair first.now.toNat = some tx.seg.header.seq

/-- The flow is one that `connect` was asked for. -/
structure AskedFor (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint) (flow : Flow) : Prop where
  remote : flow.remote = remote
  port : from_.port ≠ 0#u16 → flow.port = from_.port
  source : ∀ a, from_.address = some a → flow.source = a

/-- Each `connect` that was answered well has its dial. -/
def ClockNumbers (s : Settings) (steps : List Step) (states : List (Program × Records)) : Prop :=
  ∀ j step h remote from_, steps[j]? = some step → step.call = .tcpConnect h remote from_ (.Ok ()) →
    ∃ nm flow, AskedFor remote from_ flow ∧ DialNumbered s steps states j h nm flow

/-- What stands of a dial between two calls: its OPEN is on record, and it has a number if there was a poll since. `clock`
says which number the TCP table gave a connection (`DialClock`). -/
structure DialHeld (clock : TcpName → Option Nat → Prop) (r : Records) (steps : List Step) (j : Nat) (nm : TcpName)
    (flow : Flow) : Prop where
  opened : DialTo r.tcpLog nm flow.pair
  clock : clock nm ((firstPoll steps j).map (·.now.toNat))

/-- The dials of the calls so far stand. -/
def DialsHeld (s : Settings) (clock : TcpName → Option Nat → Prop) (steps : List Step) (states : List (Program × Records))
    (r : Records) : Prop :=
  ∀ j step h remote from_, steps[j]? = some step → step.call = .tcpConnect h remote from_ (.Ok ()) →
    ∃ nm flow, AskedFor remote from_ flow ∧ DialNumbered s steps states j h nm flow ∧ DialHeld clock r steps j nm flow

theorem ClockNumbers.of_held {clock : TcpName → Option Nat → Prop} {steps : List Step} {states : List (Program × Records)} {r : Records}
    (held : DialsHeld s clock steps states r) : ClockNumbers s steps states := fun j step h remote from_ at_ connects =>
  let ⟨nm, flow, asked, numbered, _⟩ := held j step h remote from_ at_ connects
  ⟨nm, flow, asked, numbered⟩

theorem firstPoll_append {steps : List Step} {j : Nat} (inside : j < steps.length) (step : Step) :
    firstPoll (steps ++ [step]) j = (firstPoll steps j).or (if polls step.call then some step else none) := by
  unfold firstPoll
  rw [List.drop_append_of_le_length inside, List.find?_append, List.find?_singleton]

/-- After a call the program is `g`, with `r` on record, and in it a `connect` opened `nm`, which has no number and no SYN yet. -/
structure DialOpened (clock : TcpName → Option Nat → Prop) (g : Program) (r : Records) (h : sockets.TcpHandle)
    (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint) (nm : TcpName) (flow : Flow) : Prop where
  asked : AskedFor remote from_ flow
  named : g.nm h = some nm
  opened : ∃ past, past <+: r.tcpLog ∧ OpenQuiet past nm flow.pair
  clock : clock nm none
  silent : ∀ tx, ¬ SynOn r.tcpLog nm tx

/-- **One call more**, in which `more` came. The first poll after a `connect` gives the dial its number, and only a poll puts a
SYN on record. -/
theorem DialsHeld.step {clock clock' : TcpName → Option Nat → Prop} {done : List Step} {step : Step}
    {states : List (Program × Records)} {g after : Program} {r more : Records} (dials : DialsHeld s clock done states r)
    (long : states.length = done.length + 1) (last : states[done.length]? = some (g, r))
    (opens : ∀ h remote from_, step.call = .tcpConnect h remote from_ (.Ok ()) →
      ∃ nm flow, DialOpened clock' after (r.and more) h remote from_ nm flow)
    (keeps : ∀ {nm pair chosen}, DialTo r.tcpLog nm pair → clock nm chosen →
      clock' nm (chosen.or (if polls step.call then some step.now.toNat else none)))
    (number : ∀ {nm} {flow : Flow} {chosen tx}, DialTo r.tcpLog nm flow.pair → clock nm chosen → SynOn more.tcpLog nm tx →
      polls step.call = true ∧ clockNumber s.tcpKey flow.pair (chosen.getD step.now.toNat) = some tx.seg.header.seq) :
    DialsHeld s clock' (done ++ [step]) (states ++ [(after, r.and more)]) (r.and more) := by
  have new {state : Program × Records} : (states ++ [state])[done.length + 1]? = some state := by
    rw [← long, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  intro j was h remote from_ at_ connects
  by_cases old : j < done.length
  · rw [List.getElem?_append_left old] at at_
    obtain ⟨nm, flow, asked, numbered, dialled, clock⟩ := dials j was h remote from_ at_ connects
    have polled := firstPoll_append old step
    refine ⟨nm, flow, asked, ⟨?_, fun state at_ tx syn => ?_⟩, dialled.append, ?_⟩
    · obtain ⟨state, past, there, rest⟩ := numbered.opened
      exact ⟨state, past, by rw [List.getElem?_append_left (by omega)]; exact there, rest⟩
    · rw [List.length_append, List.length_singleton, new] at at_
      cases at_
      rcases synOn_append.mp syn with had | added
      · obtain ⟨first, is, number⟩ := numbered.number _ last tx had
        exact ⟨first, by rw [polled, is]; rfl, number⟩
      · obtain ⟨polling, number⟩ := number dialled clock added
        rw [polled, polling]
        cases is : firstPoll done j with
        | none => rw [is] at number; exact ⟨step, rfl, number⟩
        | some first => rw [is] at number; exact ⟨first, rfl, number⟩
    · have clock := keeps dialled clock
      rw [polled, Option.map_or]
      split at clock <;> simp_all
  · obtain rfl : j = done.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      rw [List.length_append, List.length_singleton] at this
      omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_
    cases at_
    obtain ⟨nm, flow, asked, named, ⟨past, begins, quiet⟩, clock, noSyn⟩ := opens _ _ _ connects
    have none_ : firstPoll (done ++ [step]) done.length = none := by
      unfold firstPoll
      rw [List.drop_of_length_le (by simp)]; rfl
    refine ⟨nm, flow, asked, ⟨⟨_, past, new, named, begins, quiet⟩, fun state at_ tx syn => ?_⟩,
      begins.choose_spec ▸ quiet.dialTo.append, by rw [none_]; exact clock⟩
    rw [List.length_append, List.length_singleton, new] at at_
    cases at_
    exact (noSyn tx syn).elim

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {device : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {items : List UdpItem} {g told : Program} {r : Records} {done : List Step}

/-- A `connect` that is answered well opens a dial, which has no number yet and no SYN on record. -/
private theorem opens {step : Step} (c : CallRan codeOffsets s n call m next seen device calls items g r step)
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step)
    {h : sockets.TcpHandle} {remote : addresses.Endpoint} {from_ : sockets.ListenEndpoint}
    (connects : step.call = .tcpConnect h remote from_ (.Ok ())) :
    ∃ nm flow, DialOpened (DialClock Mem after.sockets.tcp.host) told (r.and (recordsSeen seen items)) h remote from_ nm flow := by
  have told_ := tells.1
  rw [connects] at told_
  obtain ⟨-, _, nm, source, port, ⟨_, _, split, -⟩, ⟨_, _, _, is, held, -, -, same⟩, -, -, ⟨row, rfl⟩, rfl, -⟩ := told_
  cases is
  obtain ⟨-, ⟨_, new, starts⟩, past, later, grown, free, _, _, _, _, ⟨_, _, larger, ran⟩, asked⟩ :=
    opened_quiet (flow := ⟨source, port, remote⟩) (nm := nm) c.saw c.ran.shown tells
      (split ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨rel, -, -, dials⟩ := c.stood.with_.reached.tcp.grown larger
  refine ⟨nm, ⟨source, port, remote⟩, ⟨rfl, same, fun a is => ?_⟩, by simp [Program.opened, put], ⟨_, ⟨later, ?_⟩, free⟩,
    ran.1.opens_unnumbered rel dials.marked asked, fun tx on => ?_⟩
  · rw [is] at held; exact held
  · rw [← c.stood.with_.records.tcpLog, List.append_assoc, ← grown]; rfl
  · have rel' := rel_follows c.there c.ordered.valid.follows
    obtain ⟨⟨_, _, there, -⟩, -⟩ := (synOn_append.mp on).resolve_right fun added => by
      have polled := c.polls_of_syn added
      rw [connects] at polled; cases polled
    have none_ := rel'.record_starts (TcpTop.mem_subLog_of_entry new) starts
    rw [← c.stood.with_.records.tcpLog] at none_
    exact List.ne_nil_of_mem (TcpTop.mem_subLog_of_entry there) none_

theorem DialsHeld.ran {step : Step} {states : List (Program × Records)} {now : Nat}
    (dials : DialsHeld s (DialClock Mem before.sockets.tcp.host) done states r) (long : states.length = done.length + 1)
    (last : states[done.length]? = some (g, r)) (c : CallRan codeOffsets s n call m next seen device calls items g r step)
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) :
    DialsHeld s (DialClock Mem after.sockets.tcp.host) (done ++ [step]) (states ++ [(told.after codeOffsets s step
      (r.and (recordsSeen seen items)) (recordsSeen seen items) now, r.and (recordsSeen seen items))])
        (r.and (recordsSeen seen items)) := by
  refine dials.step long last (fun h remote from_ connects => ?_) (fun on clock => ?_) fun on clock syn => ?_
  · obtain ⟨nm, flow, opened⟩ := opens c tells connects
    exact ⟨nm, flow, { opened with }⟩
  · have clock := c.stood.with_.reached.dial_clock c.stood.with_.tcpDue call c.there c.ordered.valid.follows early
      (c.stood.with_.records.tcpLog ▸ on) clock
    rwa [← Int.toNat_natCast after.ifaceState.now.micros.val, ← c.ran.shown.clock_after, ← polls_shownBy, ← c.ran.shown.said] at clock
  · exact ⟨c.polls_of_syn syn, c.dial_number early (c.stood.with_.records.tcpLog ▸ on) clock syn⟩

end StackAccept.OnePair
