import StackProofs.Acceptance.Messages

/-! # A reply by a router that is none, and no reply where there is a hop

A host at 192.0.2.1/24 and 198.51.100.1/24, on bare IP, reads an Echo Request from 198.51.100.5 to 192.0.2.1. The way back
goes by a router: "the destination is accessible only through a gateway" (RFC 1122 3.3.1.1).

* `by_broadcast_refuted`: its only route is by 192.0.2.255, a broadcast address, and it replies all the same.
* `silent_refuted`: its route is by 192.0.2.254, and it does not reply.

Both are refuted by `MessagesAnswered` for the poll. No theorem carries this to a whole run of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- 192.0.2.1/24 and 198.51.100.1/24. -/
def twoNets : List (Nat × Nat) := [(0xc0000201, 24), (0xc6336401, 24)]

/-- 198.51.100.0/24 by 192.0.2.`last`. -/
def wayBack (last : U8) : fictionet_layer_ip.given.GivenRoute :=
  { cidr := { address := .V4 (Array.make 4#usize [198#u8, 51#u8, 100#u8, 0#u8]), prefix_len := 24#u8 }
    via_router := .V4 (Array.make 4#usize [192#u8, 0#u8, 2#u8, last]), preferred_until := none, expires_at := none }

/-- 198.51.100.5 asks 192.0.2.1. -/
def asksAcross : List U8 := [69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 142#u8, 167#u8, 198#u8, 51#u8, 100#u8, 5#u8,
  192#u8, 0#u8, 2#u8, 1#u8, 8#u8, 0#u8, 247#u8, 247#u8, 0#u8, 7#u8, 0#u8, 1#u8]

/-- The reply. -/
def repliesAcross : List U8 := [69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 142#u8, 167#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  198#u8, 51#u8, 100#u8, 5#u8, 0#u8, 0#u8, 255#u8, 247#u8, 0#u8, 7#u8, 0#u8, 1#u8]

/-- The reply is right but for its way. -/
theorem replies_across : Answers4 asksAcross repliesAcross := by
  unfold Answers4
  rw [ite_eq_left (by decide)]
  unfold AnswersEcho Returns4; decide

theorem asksAcross_not_straight : ¬ Straight twoNets (long asksAcross 16) (long asksAcross 12) := by unfold Straight Shares; decide

theorem wayBack_best (last : U8) (one : last = 254#u8 ∨ last = 255#u8) (clock : Int) :
    BestRoute [wayBack last] clock (long asksAcross 12) (wayBack last) := by
  refine ⟨List.mem_singleton_self _, ?_, fun other mem _ => by rw [List.mem_singleton.mp mem]⟩
  rcases one with rfl | rfl <;>
    exact ⟨rfl, rfl, by decide, by decide, (fun _ no => by cases no), by unfold Shares; decide⟩

/-- The poll of a host that owed nothing, with the one request in it and a device that takes every frame. -/
structure AsksOnce (s : Settings) (g : Program) (step : Step) (last : U8) : Prop where
  medium : s.medium = .Ip
  mtu : 28 ≤ min g.limit.val s.mtu.val
  idle : g.idle = true
  groups : g.groups = []
  addrs : g.addrs true = []
  got : g.got = []
  routes : g.routes = [wayBack last]
  held : heldBy step.addressing false = twoNets
  read : step.read = [asksAcross]
  refused : step.refused = []

/-- The clause's packets for that poll. -/
theorem AsksOnce.asked {s : Settings} {g : Program} {step : Step} {last : U8} (at_ : AsksOnce s g step last)
    (meets : MessagesAnswered s g step) : ∃ asked,
      (HasHop g twoNets step.now asksAcross → asked = [asksAcross]) ∧ (¬ MayHaveHop g twoNets step.now asksAcross → asked = []) ∧
      Replies (· ∈ step.refused) false asked (step.wrote.filter isIcmp4) := by
  classical
  obtain ⟨asked, low, high, replies⟩ := meets at_.medium at_.idle at_.groups at_.addrs (by rw [at_.got]; exact fun _ no => by cases no)
    (by rw [at_.read]; decide) (by
      rw [at_.read, at_.held]
      refine List.forall_mem_singleton.mpr (.inl ⟨?_, by decide, by decide, by decide, by decide, by decide⟩)
      refine ⟨by decide, by decide, by decide, by decide, le_min (by decide) at_.mtu, by decide, by decide, by decide, by decide, ?_⟩
      unfold Neighbour Shares; decide)
  rw [at_.read, at_.held] at low high
  refine ⟨asked, fun has => ?_, fun none_ => ?_, replies⟩
  · rw [List.filter_cons_of_pos (by simpa using has)] at low
    exact ((high.trans List.filter_sublist).eq_of_length_le low.length_le)
  · rw [List.filter_cons_of_neg (by simpa using none_)] at high
    exact List.sublist_nil.mp high

theorem by_broadcast_refuted {s : Settings} {g : Program} {step : Step} (at_ : AsksOnce s g step 255#u8)
    (wrote : step.wrote = [repliesAcross]) : ¬ MessagesAnswered s g step := fun meets => by
  obtain ⟨asked, -, none_, replies⟩ := at_.asked meets
  rw [none_ (by
    unfold MayHaveHop
    rw [at_.routes]
    rintro (near | ⟨f, mem, -⟩ | ⟨r, best, not_⟩)
    · exact asksAcross_not_straight near
    · rw [at_.got] at mem; cases mem
    · rw [List.mem_singleton.mp best.1] at not_
      exact not_ (.inr ⟨(0xc0000201, 24), by simp [twoNets], by decide, by unfold Shares; decide, by decide⟩)),
    wrote, show [repliesAcross].filter isIcmp4 = [repliesAcross] from by decide] at replies
  cases replies

theorem silent_refuted {s : Settings} {g : Program} {step : Step} (at_ : AsksOnce s g step 254#u8)
    (wrote : step.wrote = []) : ¬ MessagesAnswered s g step := fun meets => by
  obtain ⟨asked, all, -, replies⟩ := at_.asked meets
  have none_ : ¬ Redirected g (long asksAcross 12) := by
    rintro ⟨f, mem, -⟩
    rw [at_.got] at mem
    cases mem
  have hop : HasHop g twoNets step.now asksAcross := by
    refine .inr ⟨none_, ?_⟩
    rw [at_.routes]
    refine ⟨⟨_, wayBack_best _ (.inl rfl) _⟩, fun r best => ?_⟩
    rw [List.mem_singleton.mp best.1]
    unfold BroadcastHere Shares; decide
  rw [all hop, wrote, at_.refused] at replies
  cases replies with
  | kept why _ =>
    obtain no | ⟨f, -, no⟩ := why
    · cases no
    · cases no

end StackAccept
