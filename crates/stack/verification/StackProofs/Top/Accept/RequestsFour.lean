import StackProofs.Acceptance.LinkRules
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.HopRequested

/-! # An ARP request on Link's record is for four octets

Link's rules let a station ask for an address as long as one of its own ("target.length = myAddr.length"). Link starts
with no address, and the stack gives it addresses of four octets alone (`InstallsFour`).

`HopRequested` is imported since Lean makes the same helper lemmas of `Link.Calls.Step` in both files. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAccept

/-- Link starts without an IPv4 address, and each one it was given has four octets. -/
structure InstallsFour (s : Settings) (r : Records) : Prop where
  none_ : s.link.station.st.addrs = []
  given_ : ∀ a, .address4 (.install a) ∈ r.linkLog → a.length = 4

variable {s : Settings} {r more : Records} {addressing : fictionet_stack.iface.Addressing}

/-- Nothing was given to Link at the start. -/
theorem InstallsFour.start {p : StackGlue.Poll.PublicProfile} {state : p.State}
    {start : StackGlue.Poll.PublicNetStart p state} {o : Offsets} (asked : MadeAsAsked o start s) :
    InstallsFour s {} where
  none_ := by obtain ⟨_, _, is, -⟩ := asked.link; rw [is]; rfl
  given_ _ := nofun

/-- A call gives Link only addresses that the interface shows. -/
theorem InstallsFour.step (fours : InstallsFour s r)
    (shown : ∀ a, .address4 (.install a) ∈ more.linkLog → a ∈ shown4 addressing) : InstallsFour s (r.and more) where
  none_ := fours.none_
  given_ a there := (List.mem_append.mp there).elim (fours.given_ a) fun new => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (shown a new)
    exact FictionetSpec.Ip.Host.Witness.natBytes_length ..

/-- The addresses of the host and those it asked for have four octets. -/
private def Four (q : _root_.Link.Calls.State) : Prop :=
  (∀ x ∈ q.addrs4, x.2.length = 4) ∧ ∀ row ∈ q.arp.unanswered, row.1.length = 4

private theorem Four.step {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (four : Four q) (step : _root_.Link.Calls.Step c q e q') (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped)
    (given_ : ∀ a, e = .address4 (.install a) → a.length = 4) : Four q' := by
  obtain ⟨own, asked⟩ := four
  cases e
  case station e =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨arp, m, step, -, rfl, -, -⟩ := step
    refine ⟨own, fun row waits => ?_⟩
    cases e
    case request t target p r w =>
      obtain ⟨-, -, -, made, -, rfl⟩ := step
      refine (List.mem_append.mp waits).elim (asked row) fun new => ?_
      obtain rfl := List.mem_singleton.mp new
      rcases made with ⟨-, ⟨-, ⟨mine, held, same, -⟩, -⟩, -⟩ | ⟨-, ⟨mine, held, same, -⟩, -⟩ <;>
        exact same.trans (own _ held)
    all_goals
      refine asked row ?_
      simp only [_root_.Link.Station.Step, _root_.Link.Station.State.unansweredAfter] at step
      grind
  case address4 rq => cases rq <;> simp only [_root_.Link.Calls.Step] at step <;> unfold Four <;> grind
  case evict claim _ =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, m, -, gone⟩ := step
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes, _root_.Link.Calls.State.at] at gone <;>
      unfold Four <;> grind
  case request =>
    obtain ⟨_, _, _, step⟩ := step
    rcases step with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨own, asked⟩
  case deviceRefusedOwn why dropped => exact absurd rfl (told why dropped)
  all_goals simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; unfold Four; grind

/-- **Each unanswered request on Link's record** is for four octets. -/
theorem InstallsFour.unanswered (fours : InstallsFour s r)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ r.linkLog) {q : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) r.linkLog q)
    {row : _root_.Link.Bytes × Nat} (waits : row ∈ q.state.arp.unanswered) : row.1.length = 4 := by
  obtain ⟨none_, given_⟩ := fours
  suffices Four q.state from this.2 row waits
  clear waits
  generalize r.linkLog = log at runs told given_
  induction runs with
  | nil first =>
    cases first
    exact ⟨fun x mem => by change x ∈ s.link.station.st.addrs at mem; simp [none_] at mem, nofun⟩
  | @snoc log q q' e _ step ih =>
    have four := ih (fun why dropped mem => told why dropped (List.mem_append_left _ mem))
      fun a mem => given_ a (List.mem_append_left _ mem)
    cases e with
    | rule e =>
      obtain ⟨own, _, step, rfl⟩ := step
      exact four.step step (fun why dropped is => told why dropped (by simp [is])) (by rintro a rfl; cases own)
    | address4 asked =>
      obtain ⟨_, step, rfl⟩ := step
      exact four.step step nofun fun a is => given_ a (by simp [_root_.Link.Calls.Ev.address4.inj is])
    | address6 => obtain ⟨_, step, rfl⟩ := step; exact four.step step nofun nofun
    | broadcasts => cases step; exact ⟨four.1, fun row mem => four.2 row (List.mem_of_mem_filter mem)⟩
    | station => cases step; exact four
    | neighbour => cases step; exact ⟨four.1, fun row mem => four.2 row (List.mem_of_mem_filter mem)⟩
    | dropped => obtain ⟨-, rfl⟩ := step; exact four

end StackAccept
