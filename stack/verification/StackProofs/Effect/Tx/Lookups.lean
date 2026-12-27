module

public import FictionetStack.Groups.IpArena
public import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want
public import FictionetStack.Groups.tx_Stack_lookups_next
public import FictionetStack.Groups.tx_Stack_lookups_stop
public import Library
import all FictionetStack.Groups.IpArena
import all FictionetStack.Groups.tx_Stack_lookups_next
import all FictionetStack.Groups.tx_Stack_lookups_stop

@[expose] public section

/-! # `Stack.lookups`: a lookup that would take a known neighbour's place comes last

Only the functions here read or write the field. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

deriving instance DecidableEq for fictionet_stack.Lookups

namespace StackEffect.Tx

variable {R MB : Usize}

local notation "takesKnown" => fictionet_layer_link.Link.takes_known fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
local notation "linkWant" => fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- Nothing is put off once the lookups have their turn; before that, a lookup that would take a known
neighbour's place is. -/
theorem puts_off_eq (s : Stack R MB) (request : fictionet_interface_packets.Frame U32) :
    tx.Stack.puts_off s request = (if s.lookups = .Now then ok (false, s) else do
      let known ← takesKnown s.link request.next_hop
      ok (known, if known then { s with lookups := .PutOff } else s)) := by
  unfold tx.Stack.puts_off
  cases off : s.lookups <;> simp only [bind_ok, uncurry_apply_pair, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [← off] <;> refine congrArg (Std.bind _) (funext fun known => ?_) <;> cases known <;> rfl

/-- The stack stays as it is, or the lookup is put off. -/
theorem puts_off_ran {s left : Stack R MB} {request : fictionet_interface_packets.Frame U32} {off : Bool}
    (ran : tx.Stack.puts_off s request = ok (off, left)) :
    off = false ∧ left = s ∨ off = true ∧ left = { s with lookups := .PutOff } := by
  rw [puts_off_eq] at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨known, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    cases known
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-- Before the lookups have their turn, one that is not put off takes no known neighbour's place. -/
theorem puts_off_unknown {s left : Stack R MB} {request : fictionet_interface_packets.Frame U32}
    (ran : tx.Stack.puts_off s request = ok (false, left)) (first : s.lookups ≠ .Now) :
    takesKnown s.link request.next_hop = ok false := by
  rw [puts_off_eq, ite_eq_right first] at ran
  obtain ⟨_, read, ran⟩ := Library.bind_ok_inv ran
  exact (Library.ok_pair_inj ran).1 ▸ read

/-- The call returns where the link says whether the lookup takes a known neighbour's place. -/
theorem puts_off_returns {s : Stack R MB} {request : fictionet_interface_packets.Frame U32}
    (known : ∃ known, takesKnown s.link request.next_hop = ok known) :
    ∃ off left, tx.Stack.puts_off s request = ok (off, left) := by
  obtain ⟨known, known_⟩ := known
  rw [puts_off_eq, known_, bind_ok]
  split <;> exact ⟨_, _, rfl⟩

/-- The egress goes on for the lookups put off, whose turn it then is; else other output is first again. -/
theorem lookups_next_eq (s : Stack R MB) :
    tx.Stack.lookups_next s = ok (decide (s.lookups = .PutOff),
      { s with lookups := if s.lookups = .PutOff then .Now else .Last }) := by
  unfold tx.Stack.lookups_next
  cases s.lookups <;> simp

/-- If the device took no frame, the next poll starts with other output first. -/
theorem lookups_stop_eq (s : Stack R MB) :
    tx.Stack.lookups_stop s = ok (decide (s.lookups = .PutOff), { s with lookups := .Last }) := by
  unfold tx.Stack.lookups_stop
  cases turn : s.lookups <;> simp
  cases s
  simp_all

/-- The stack asks the link for the next hop of `request`, or puts the lookup off. -/
def ask (s : Stack R MB) (now : U64) (request : fictionet_interface_packets.Frame U32) : Result (Stack R MB) := do
  let (off, s) ← tx.Stack.puts_off s request
  if off then ok s
  else do
    let link ← linkWant s.link now request
    ok { s with link }

variable {s asked : Stack R MB} {now : U64} {request : fictionet_interface_packets.Frame U32}

/-- The link was asked, or the lookup is put off and nothing else changed. -/
theorem ask_ran (ran : ask s now request = ok asked) :
    (∃ link, linkWant s.link now request = ok link ∧ asked = { s with link }) ∨
      asked = { s with lookups := .PutOff } := by
  unfold ask at ran
  obtain ⟨⟨off, left⟩, put, rest⟩ := Library.bind_ok_inv ran
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨link, want, rest⟩ := Library.bind_ok_inv rest
    exact .inl ⟨link, want, (Library.ok_inj rest).symm⟩
  · exact .inr (Library.ok_inj rest).symm

/-- The link is asked, or need not be. -/
theorem ask_returns (known : ∃ known, takesKnown s.link request.next_hop = ok known)
    (want : ∃ link, linkWant s.link now request = ok link) : ∃ asked, ask s now request = ok asked := by
  obtain ⟨_, want⟩ := want
  obtain ⟨_, _, put⟩ := puts_off_returns known
  unfold ask
  rw [put, bind_ok]
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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
  rcases ask_ran ran with ⟨_, _, rfl⟩ | rfl <;> rfl

/-- What the link has before and after it is asked, it has after `ask`. Until the lookups have their turn, one that it is
asked for takes no known neighbour's place. -/
theorem ask_link {P : _ → Prop} (ran : ask s now request = ok asked) (before : P s.link)
    (after : ∀ link, (s.lookups ≠ .Now → takesKnown s.link request.next_hop = ok false) →
      linkWant s.link now request = ok link → P link) : P asked.link := by
  unfold ask at ran
  obtain ⟨⟨off, left⟩, put, rest⟩ := Library.bind_ok_inv ran
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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
