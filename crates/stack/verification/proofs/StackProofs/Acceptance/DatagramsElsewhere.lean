import StackProofs.Acceptance.NotAsked
import StackProofs.Acceptance.OneAddress
import StackProofs.Top.Accept.TellsNames

/-! # A program that sends datagrams to other hosts alone has UDP take none to its own

A datagram that the program writes into the room it was given is for the remote that it asked the room for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}

/-- **Each datagram that UDP took from such a program is for another host.** -/
theorem Replay.datagrams_elsewhere (replay : Replay o s steps g r) (each : ∀ step ∈ steps, Outward s.medium step) :
    ∀ d ∈ acceptedIn r.udpLog, Elsewhere d.to_.remote.address := by
  suffices all : (∀ d ∈ acceptedIn r.udpLog, Elsewhere d.to_.remote.address) ∧
      ∀ h options data to_, g.draft h = some (options, data, to_) → Elsewhere to_.remote.address from all.1
  induction replay with
  | nil => exact ⟨nofun, nofun⟩
  | @next steps g r _ step more told _ _ _ tells _ ih =>
    obtain ⟨sent, placed⟩ := ih fun step inside => each step (List.mem_append_left _ inside)
    have out := (each step (List.mem_append_right _ (.head _))).1
    have udp := tells.1.2.1
    refine ⟨fun d inside => ?_, fun h options data to_ some_ => ?_⟩
    · rw [acceptedIn, show (r.and more).udpLog = r.udpLog ++ more.udpLog from rfl, List.filterMap_append] at inside
      refine (List.mem_append.mp inside).elim (sent d) fun new => ?_
      change d ∈ acceptedIn more.udpLog at new
      generalize step.call = call at udp out
      unfold TellsUdp at udp
      split at udp
      case h_9 =>
        obtain ⟨-, -, _, one, queued⟩ := udp
        obtain rfl := List.mem_singleton.mp (one ▸ new)
        exact queued.dest ▸ out
      case h_13 =>
        obtain ⟨-, -, _, _, _, _, there, one, queued⟩ := udp
        obtain rfl := List.mem_singleton.mp (one ▸ new)
        exact queued.dest ▸ placed _ _ _ _ there
      all_goals exact absurd (udp.1 ▸ new) List.not_mem_nil
    · change told.draft h = _ at some_
      by_cases room : ∃ len to_ octets, step.call = .udpRoom h len to_ (.Ok octets)
      · obtain ⟨_, _, _, is⟩ := room
        rw [is] at udp out
        obtain ⟨-, -, -, -, rfl⟩ := udp
        simp only [put, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at some_
        exact some_.2.2 ▸ out
      cases listener : onListener step.call with
      | true => exact placed _ _ _ _ ((tells.1.draft_on_listener listener ▸ some_ : g.draft h = _))
      | false => exact placed _ _ _ _ ((tells.1.one listener).draft_was some_ fun len to_ octets is => room ⟨len, to_, octets, is⟩).1

end StackAccept
