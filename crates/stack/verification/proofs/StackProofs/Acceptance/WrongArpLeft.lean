import RfcFormLinkCalls.Checks
import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.WholeStack

/-! # A host that leaves an ARP request with room for its answer

Link may leave a frame when the places for its answers are all taken and the frame asks for one more (`LinkBusy`). Answers that
fit are no reason (`room_no_reason_for_frame`): a host that owes one reply, has room for eight and leaves the next request is
refused (`LeavesArp.refuted`), although its record is one the rules allow and is not finished (`LeavesArp.stands`). No theorem
carries this to a whole run of the stack. -/

open Machines
open _root_.Link (Station.Checks.requestFrame Station.Checks.took)
open _root_.Link.Calls.Checks (y runs_single)

set_option autoImplicit false

namespace StackAccept

/-- Where the answers owed leave room for one more, no frame is left. -/
theorem room_no_reason_for_frame {s : Settings} {log : List LinkEvent} {b : _root_.Link.Calls.Below}
    (room : ∀ x, Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) log x →
      x.state.arp.owed.length + x.state.nd.owedNa.length < s.linkAnswers) : ¬ LinkBusy s log b :=
  fun ⟨_, x, runs, full, _⟩ => Nat.not_le.mpr (room x runs) full

namespace LeavesArp

/-- A host on Ethernet with an IPv4 address and places for eight answers. -/
noncomputable def settings : Settings := { HeldBack.settings with medium := .Ethernet, link := y }

/-- The request of a neighbor came, and its reply is still to go. -/
def log : List LinkEvent := [.rule (.station Station.Checks.took)]

theorem runs {x : LinkHost} (ran : Rfc.Runs (· = LinkHost.first y) (LinkStep y) log x) :
    ∃ q, _root_.Link.Calls.Step y (.initial y) (.station Station.Checks.took) q ∧ x = { LinkHost.first y with state := q } :=
  let ⟨q, ran, is⟩ := (linkRuns_rules (log := [.station Station.Checks.took]) (by simp [_root_.Link.Calls.Ev.asks]) x).mp ran
  ⟨q, runs_single ran, is⟩

/-- The host owes one answer, and a second request asks for one more. -/
theorem owes_one {x : LinkHost} (ran : Rfc.Runs (· = LinkHost.first y) (LinkStep y) log x) :
    x.state.arp.owed.length = 1 ∧ x.state.nd.owedNa = [] ∧ x.state.Asks (.frame Station.Checks.requestFrame) := by
  obtain ⟨_, ⟨_, _, ⟨-, -, -, -, -, -, -, rfl⟩, -, rfl, -⟩, rfl⟩ := runs ran
  exact ⟨rfl, rfl, .inl ⟨_, _, ⟨.envelope, false, .inl _root_.Link.Station.Checks.request_decodes⟩,
    _root_.Link.Station.Checks.request_packet, rfl, List.mem_singleton.mpr rfl⟩⟩

/-- The rules allow the record, and the host has still to send the reply. -/
theorem stands : (linkRules settings).Allowed log ∧ ¬ (linkRules settings).Finished log := by
  constructor
  · obtain ⟨q, ran⟩ := _root_.Link.Calls.Checks.took_allowed
    exact ⟨_, (linkRuns_rules (by simp [_root_.Link.Calls.Ev.asks]) _).mpr ⟨q, ran, rfl⟩⟩
  · rintro ⟨_, ran, ⟨none_, -⟩, -⟩
    exact absurd ((congrArg List.length none_).symm.trans (owes_one ran).1) (by decide)

/-- **A host that leaves the next request is refused**: its answer has a place. -/
theorem refuted (b : _root_.Link.Calls.Below) : ¬ LinkBusy settings log b :=
  room_no_reason_for_frame fun _ ran => by rw [(owes_one ran).1, (owes_one ran).2.1]; decide

end LeavesArp

end StackAccept
