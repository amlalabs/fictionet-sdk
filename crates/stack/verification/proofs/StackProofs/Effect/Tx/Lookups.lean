import Endpoints.Core
import RfcFormIpCalls.Memory
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want
import FictionetStack.Groups.tx_Stack_lookups_next
import FictionetStack.Groups.tx_TURN_MS
import Library
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.SyncLinkDue

/-! # `Stack.lookups`: a lookup that would take a known neighbour's place comes last

Only the functions here read or write the field, and `lookup_at`. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

deriving instance DecidableEq for fictionet_stack.Lookups

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory}

local notation "takesKnown" => fictionet_layer_link.Link.takes_known lm.mem
local notation "linkWant" => fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem

/-- A lookup is put off. -/
def putOff : Lookups → Bool
  | .PutOff _ => true
  | _ => false

/-- The next hop that is kept when a lookup of `hop` is put off: the first over IPv6. -/
def putOffWith : Lookups → fictionet_core.addresses.Address → fictionet_core.addresses.Address
  | .PutOff (.V6 first), _ => .V6 first
  | _, hop => hop

/-- Nothing is put off once the lookups have their turn; before that, a lookup that would take a known
neighbour's place is. -/
theorem puts_off_eq (s : stackOn! lm im) (request : fictionet_interface_packets.Frame U32) :
    tx.Stack.puts_off lm.mem im.mem s request = (if s.lookups = .Now then ok (false, s) else do
      let known ← takesKnown s.link request.next_hop
      ok (known, if known then { s with lookups := .PutOff (putOffWith s.lookups request.next_hop) } else s)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, lookups, _, _⟩ := s
  unfold tx.Stack.puts_off
  obtain _ | (_ | _) | _ := lookups <;>
    simp only [bind_ok, uncurry_apply_pair, reduceCtorEq, Bool.false_eq_true, ↓reduceIte, putOffWith] <;>
    exact congrArg (Std.bind _) (funext fun known => by cases known <;> rfl)

/-- The stack stays as it is, or the lookup is put off. -/
theorem puts_off_ran {s left : stackOn! lm im} {request : fictionet_interface_packets.Frame U32} {off : Bool}
    (ran : tx.Stack.puts_off lm.mem im.mem s request = ok (off, left)) :
    off = false ∧ left = s ∨ off = true ∧ ∃ hop, left = { s with lookups := .PutOff hop } := by
  rw [puts_off_eq] at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨known, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    cases known
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, _, rfl⟩

/-- Before the lookups have their turn, one that is not put off takes no known neighbour's place. -/
theorem puts_off_unknown {s left : stackOn! lm im} {request : fictionet_interface_packets.Frame U32}
    (ran : tx.Stack.puts_off lm.mem im.mem s request = ok (false, left)) (first : s.lookups ≠ .Now) :
    takesKnown s.link request.next_hop = ok false := by
  rw [puts_off_eq, ite_eq_right first] at ran
  obtain ⟨_, read, ran⟩ := Library.bind_ok_inv ran
  exact (Library.ok_pair_inj ran).1 ▸ read

/-- The call returns where the link says whether the lookup takes a known neighbour's place. -/
theorem puts_off_returns {s : stackOn! lm im} {request : fictionet_interface_packets.Frame U32}
    (known : ∃ known, takesKnown s.link request.next_hop = ok known) :
    ∃ off left, tx.Stack.puts_off lm.mem im.mem s request = ok (off, left) := by
  obtain ⟨known, known_⟩ := known
  rw [puts_off_eq, known_, bind_ok]
  split <;> exact ⟨_, _, rfl⟩

/-- The egress goes on for the lookups put off, whose turn it then is; else other output is first again. -/
theorem lookups_next_eq (s : stackOn! lm im) :
    tx.Stack.lookups_next lm.mem im.mem s = ok (putOff s.lookups,
      { s with lookups := if putOff s.lookups then .Now else .Last }) := by
  unfold tx.Stack.lookups_next
  cases s.lookups <;> simp [putOff]

/-- The device ends the poll. The first IPv6 lookup put off takes its place, where the device took a frame and the last
such lookup is long enough ago. -/
def takePlace (s : stackOn! lm im) : Result (stackOn! lm im) :=
  match s.lookups with
  | .PutOff (.V6 hop) =>
    if s.sent = true ∧ s.last_now ≥ s.lookup_at then do
      let link ← linkWant s.link s.last_now ⟨.V6 hop, 0#u32, 0#u8⟩
      Stack.sync_link_due lm.mem im.mem { s with link, lookup_at := core.num.U64.saturating_add s.last_now tx.TURN_MS }
    else ok s
  | _ => ok s

/-- Then other output is first again. It tells whether a lookup was put off or the lookups had their turn. -/
theorem lookups_stop_eq (s : stackOn! lm im) :
    tx.Stack.lookups_stop lm.mem im.mem s = (do
      let left ← takePlace s
      ok (decide (s.lookups ≠ .Last), { left with lookups := .Last })) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, lookups, _, sent⟩ := s
  unfold tx.Stack.lookups_stop takePlace
  obtain _ | (_ | _) | _ := lookups <;> cases sent <;>
    simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte, sync_link_due_run, bind_ok] <;>
    try (simp; done)
  split <;> simp [lift, Std.bind_assoc]

/-- The link was asked for an IPv6 neighbour, and the stack notes when the link is next due. Or nothing changed. -/
inductive PlaceTaken (s : stackOn! lm im) : stackOn! lm im → Prop
  | none : PlaceTaken s s
  | asked {hop link lookup_at left} (off : putOff s.lookups) (want : linkWant s.link s.last_now ⟨.V6 hop, 0#u32, 0#u8⟩ = ok link)
      (due : Stack.sync_link_due lm.mem im.mem { s with link, lookup_at } = ok left) : PlaceTaken s left

/-- No field changes but the link, when it is next due and `lookup_at`. -/
theorem PlaceTaken.frame {s left : stackOn! lm im} (taken : PlaceTaken s left) :
    left = { s with link := left.link, link_due := left.link_due, lookup_at := left.lookup_at } := by
  cases taken with
  | none => rfl
  | asked _ _ due => rw [sync_link_due_run] at due; cases Library.ok_inj due; rfl

theorem takePlace_ran {s left : stackOn! lm im} (ran : takePlace s = ok left) : PlaceTaken s left := by
  unfold takePlace at ran
  split at ran <;> rename_i off
  · split at ran
    · obtain ⟨_, want, due⟩ := Library.bind_ok_inv ran
      exact .asked (by rw [off]; rfl) want due
    · exact Library.ok_inj ran ▸ .none
  · exact Library.ok_inj ran ▸ .none

/-- The call returns where the link answers whatever it is asked for. -/
theorem takePlace_returns {s : stackOn! lm im} (want : putOff s.lookups → ∀ request, ∃ link, linkWant s.link s.last_now request = ok link) :
    ∃ left, takePlace s = ok left := by
  unfold takePlace
  split <;> rename_i off
  · obtain ⟨_, want⟩ := want (by rw [off]; rfl) ⟨.V6 _, 0#u32, 0#u8⟩
    rw [want, bind_ok, sync_link_due_run]
    split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The stack asks the link for the next hop of `request`, or puts the lookup off. -/
def ask (s : stackOn! lm im) (now : U64) (request : fictionet_interface_packets.Frame U32) : Result (stackOn! lm im) := do
  let (off, s) ← tx.Stack.puts_off lm.mem im.mem s request
  if off then ok s
  else do
    let link ← linkWant s.link now request
    ok { s with link }

variable {s asked : stackOn! lm im} {now : U64} {request : fictionet_interface_packets.Frame U32}

/-- The link was asked, or the lookup is put off and nothing else changed. -/
theorem ask_ran (ran : ask s now request = ok asked) :
    (∃ link, linkWant s.link now request = ok link ∧ asked = { s with link }) ∨
      ∃ hop, asked = { s with lookups := .PutOff hop } := by
  unfold ask at ran
  obtain ⟨⟨off, left⟩, put, rest⟩ := Library.bind_ok_inv ran
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
  · obtain ⟨link, want, rest⟩ := Library.bind_ok_inv rest
    exact .inl ⟨link, want, (Library.ok_inj rest).symm⟩
  · exact .inr ⟨_, (Library.ok_inj rest).symm⟩

/-- The link is asked, or need not be. -/
theorem ask_returns (known : ∃ known, takesKnown s.link request.next_hop = ok known)
    (want : ∃ link, linkWant s.link now request = ok link) : ∃ asked, ask s now request = ok asked := by
  obtain ⟨_, want⟩ := want
  obtain ⟨_, _, put⟩ := puts_off_returns known
  unfold ask
  rw [put, bind_ok]
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
  · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, want, bind_ok]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A turn that the lookups have stays theirs. -/
theorem ask_keeps_now (ran : ask s now request = ok asked) (turn : s.lookups = .Now) : asked.lookups = .Now := by
  unfold ask at ran
  rw [puts_off_eq, ite_eq_left turn, bind_ok] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact turn

/-- No field but the link and the turn of the lookups changes. -/
theorem ask_frame (ran : ask s now request = ok asked) :
    asked = { s with link := asked.link, lookups := asked.lookups } := by
  rcases ask_ran ran with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- What the link has before and after it is asked, it has after `ask`. Until the lookups have their turn, one that it is
asked for takes no known neighbour's place. -/
theorem ask_link {P : _ → Prop} (ran : ask s now request = ok asked) (before : P s.link)
    (after : ∀ link, (s.lookups ≠ .Now → takesKnown s.link request.next_hop = ok false) →
      linkWant s.link now request = ok link → P link) : P asked.link := by
  unfold ask at ran
  obtain ⟨⟨off, left⟩, put, rest⟩ := Library.bind_ok_inv ran
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
  · obtain ⟨link, want, rest⟩ := Library.bind_ok_inv rest
    exact Library.ok_inj rest ▸ after link (puts_off_unknown put) want
  · exact Library.ok_inj rest ▸ before

/-- A change of the link that its two calls carry goes through `ask`. -/
theorem ask_changed (change : _ → _) (gen)
    (known : takesKnown (change s.link) request.next_hop = takesKnown s.link request.next_hop)
    (want : linkWant (change s.link) now request = (linkWant s.link now request >>= fun asked => ok (change asked))) :
    ask { s with link := change s.link, config_gen := gen } now request =
      (ask s now request >>= fun r => ok { r with link := change r.link, config_gen := gen }) := by
  unfold ask
  simp only [puts_off_eq, known]
  split
  · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, want, bind_tc_eq, Std.bind_assoc]
  · simp only [bind_tc_eq, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun known => ?_)
    cases known <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, want, bind_tc_eq,
      Std.bind_assoc]

end StackEffect.Tx
