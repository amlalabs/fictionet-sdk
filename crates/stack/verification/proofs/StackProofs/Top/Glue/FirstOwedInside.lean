import StackProofs.Acceptance.OnMemory
import IpLayer.Top.Inside.Itself
import IpLayer.Top.MessageAt
import FictionetStack.Groups.tx_Stack_first_owed_inside_loop
import FictionetStack.Groups.tx_ip_packet_destination
import StackProofs.Effect.Tx.Memory
import StackProofs.Effect.Tx.TxIpHeader
import Library

/-! # The first message owed that is for the host itself

`first_owed_inside_reads`: the place that `Stack::first_owed_inside` answers is that of the first message owed whose
destination is the host's, or the end of the queue when there is none. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {c₀ : Config} {h : Hosted} {s : stackOn! lm im} {st : IpEvolvedState}

/-- Octets read one by one are the slice they stand in. -/
private theorem read_octets {p : Slice U8} (n from_ : Nat) (octets : List U8) (count : octets.length = n)
    (each : ∀ k (_ : k < n), p.val[from_ + k]? = octets[k]?) : wire octets = slice (wire p.val) from_ n := by
  refine List.ext_getElem? fun k => ?_
  simp only [wire, slice, List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  split
  · rw [each k ‹_›]
  · rw [List.getElem?_eq_none (by omega)]; rfl

/-- The stack reads the destination of a message of the host's own. -/
theorem packet_destination {p : Slice U8} {f : StackBoundary.Frame} (same : wire p.val = f.bytes)
    (whole : 20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4 ∨ 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) :
    ∃ to_, tx.ip_packet_destination p = ok (some to_) ∧ addrOf to_ = (frameKey f).destination := by
  have size : p.length = f.bytes.length := by rw [← same, wire_length]
  have octet {k : Nat} (inside : k < p.length) : p.val[k]? = some p.val[k]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem inside]; rfl
  have run (i : Usize) (inside : i.val < p.length) : Slice.index_usize p i = ok p.val[i.val]! := by
    obtain ⟨x, run, rfl⟩ := ok_of_spec (Slice.index_usize_spec p i inside)
    rw [run, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem inside]; rfl
  have some_ : 0 < p.length := by omega
  have more : core.slice.Slice.is_empty p = ok false := by unfold core.slice.Slice.is_empty; simp [some_.ne']
  obtain ⟨ver, shift, value, -⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := p.val[(0#usize : Usize).val]!) (y := 4#i32) (by decide) (by decide))
  replace value : ver.val = byteAt f.bytes 0 / 16 := by
    rw [value, ← same, byteAt_wire _ _ some_, Nat.shiftRight_eq_div_pow]
    exact congrArg (·.val / 16) (getElem!_pos p.val 0 some_)
  rcases whole with ⟨long, version⟩ | ⟨long, version⟩
  · have is : ver = 4#u8 := UScalar.eq_of_val_eq (value.trans version)
    refine ⟨.V4 (Array.make 4#usize ([16, 17, 18, 19].map (p.val[·]!))), ?_, ?_⟩
    · unfold tx.ip_packet_destination
      simp only [more, run 0#usize some_, shift, is, bind_ok, Bool.false_eq_true, ↓reduceIte,
        show ¬ Slice.len p < 20#usize by scalar_tac]
      simp (disch := scalar_tac) only [run, bind_ok]
      rfl
    · rw [frameKey4 version, ← same]
      exact read_octets 4 16 _ rfl fun k _ => by interval_cases k <;> exact octet (by scalar_tac)
  · have is : ver = 6#u8 := UScalar.eq_of_val_eq (value.trans version)
    refine ⟨.V6 (Array.make 16#usize ([24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39].map
      (p.val[·]!))), ?_, ?_⟩
    · unfold tx.ip_packet_destination
      simp only [more, run 0#usize some_, shift, is, bind_ok, Bool.false_eq_true, ↓reduceIte,
        show ¬ (6#u8 : U8) = 4#u8 by decide, show ¬ Slice.len p < 40#usize by scalar_tac]
      simp (disch := scalar_tac) only [run, bind_ok]
      rfl
    · rw [frameKey6 long version, ← same]
      exact read_octets 16 24 _ rfl fun k _ => by interval_cases k <;> exact octet (by scalar_tac)

/-- `Stack::owed_inside` reads whether the message at `i` has not begun to leave and is for the host itself. A bare-IP loopback
device brings every packet back itself, so there the stack keeps none. -/
theorem owed_inside_reads (at_ : RoutedAt (ipMem im) c₀ h s.ip st) {i : Usize} {f : StackBoundary.Frame} {begun : Bool}
    (message : MessageAt (ipMem im) s.ip.host.icmp i.val f begun) {away : Bool} (medium : Stack.is_ip_medium lm.mem im.mem s = ok
        away)
    (apart : (s.ip.host.config.loopback && away) = false) :
    ∃ yes, tx.Stack.owed_inside lm.mem im.mem s i = ok yes ∧
      (yes = true ↔ begun = false ∧ st.ToSelf c₀ s.ip.host.now.val (frameKey f).destination) := by
  unfold tx.Stack.owed_inside
  rw [message.begun_run at_.inv.icmpCountHalf, bind_ok]
  cases begun with
  | true => exact ⟨false, by simp, by simp⟩
  | false =>
    obtain ⟨bytes, read, same, -⟩ := message.bytes_run at_.inv.icmpCountHalf
    obtain ⟨to_, found, is⟩ := packet_destination same message.version
    obtain ⟨yes, taken, means⟩ := at_.takes_itself to_
    refine ⟨yes, ?_, by rw [and_iff_right rfl, ← is]; exact means⟩
    simp only [StackEffect.Tx.turns_back_eq, read, found, medium, apart, taken, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- What the search answers: no message before `place` that has not begun to leave is for the host itself, and the one there is, if
it is not the end of the queue. -/
def FirstInside (c₀ : Config) (st : IpEvolvedState) (s : stackOn! lm im) (place : Usize) : Prop :=
  (∀ i < place.val, ∀ f, MessageAt (ipMem im) s.ip.host.icmp i f false →
    ¬ st.ToSelf c₀ s.ip.host.now.val (frameKey f).destination) ∧
  (place = s.ip.host.icmp.len ∨ ∃ f, MessageAt (ipMem im) s.ip.host.icmp place.val f false ∧
    st.ToSelf c₀ s.ip.host.now.val (frameKey f).destination)

/-- A message found is on no loopback device that brings every packet back itself. -/
theorem first_owed_inside_apart {place : Usize} (first : tx.Stack.first_owed_inside lm.mem im.mem s = ok place)
    (owed : place ≠ s.ip.host.icmp.len) :
    ∃ away, Stack.is_ip_medium lm.mem im.mem s = ok away ∧ (s.ip.host.config.loopback && away) = false := by
  suffices search : ∀ left (i : Usize), s.ip.host.icmp.len.val - i.val = left → i.val ≤ s.ip.host.icmp.len.val →
      tx.Stack.first_owed_inside_loop lm.mem im.mem s i = ok place →
      ∃ away, Stack.is_ip_medium lm.mem im.mem s = ok away ∧ (s.ip.host.config.loopback && away) = false from
    search _ 0#usize rfl (Nat.zero_le _) first
  intro left
  induction left with
  | zero =>
    intro i none_ inside run
    rw [tx.Stack.first_owed_inside_loop, ite_eq_right (by scalar_tac)] at run
    exact absurd (UScalar.eq_of_val_eq (by rw [← Library.ok_inj run]; omega)) owed
  | succ left ih =>
    intro i more inside run
    rw [tx.Stack.first_owed_inside_loop, ite_eq_left (by scalar_tac)] at run
    obtain ⟨yes, asked, run⟩ := Library.bind_ok_inv run
    cases yes with
    | false =>
      obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
      have value := UScalar.add_equiv i 1#usize
      rw [add, Result.match.ok] at value
      replace value := value.2.1
      have one : (1#usize : Usize).val = 1 := rfl
      exact ih next (by omega) (by omega) run
    | true =>
      unfold tx.Stack.owed_inside at asked
      obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
      split at asked
      · cases Library.ok_inj asked
      obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
      obtain ⟨to_, -, asked⟩ := Library.bind_ok_inv asked
      cases to_ with
      | none => cases Library.ok_inj asked
      | some to_ =>
        obtain ⟨_, back, asked⟩ := Library.bind_ok_inv asked
        obtain ⟨away, medium, asked⟩ := Library.bind_ok_inv asked
        cases Library.ok_inj back
        refine ⟨away, medium, Bool.eq_false_iff.mpr fun both => ?_⟩
        rw [ite_eq_left both] at asked
        cases Library.ok_inj asked

/-- One is found only where something is owed. -/
theorem first_owed_inside_some {place : Usize} (first : tx.Stack.first_owed_inside lm.mem im.mem s = ok place)
    (owed : place ≠ s.ip.host.icmp.len) : 0 < s.ip.host.icmp.len.val := by
  refine Nat.pos_of_ne_zero fun none_ => owed ?_
  unfold tx.Stack.first_owed_inside at first
  rw [tx.Stack.first_owed_inside_loop, ite_eq_right (by scalar_tac)] at first
  exact Library.ok_inj first ▸ UScalar.eq_of_val_eq none_.symm

/-- **`Stack::first_owed_inside` finds the first message for the host itself that has not begun to leave.** -/
theorem first_owed_inside_reads (at_ : RoutedAt (ipMem im) c₀ h s.ip st) {away : Bool}
    (medium : Stack.is_ip_medium lm.mem im.mem s = ok away) (apart : (s.ip.host.config.loopback && away) = false) :
    ∃ place, tx.Stack.first_owed_inside lm.mem im.mem s = ok place ∧ FirstInside c₀ st s place := by
  suffices search : ∀ left (i : Usize), s.ip.host.icmp.len.val - i.val = left → i.val ≤ s.ip.host.icmp.len.val →
      (∀ j < i.val, ∀ f, MessageAt (ipMem im) s.ip.host.icmp j f false →
        ¬ st.ToSelf c₀ s.ip.host.now.val (frameKey f).destination) →
      ∃ place, tx.Stack.first_owed_inside_loop lm.mem im.mem s i = ok place ∧ FirstInside c₀ st s place from
    search _ 0#usize rfl (Nat.zero_le _) nofun
  intro left
  induction left with
  | zero =>
    intro i none_ most before
    exact ⟨i, by rw [tx.Stack.first_owed_inside_loop, ite_eq_right (by scalar_tac)], before, .inl (by scalar_tac)⟩
  | succ left ih =>
    intro i more most before
    have inside : i < s.ip.host.icmp.len := by scalar_tac
    obtain ⟨f, begun, message⟩ := message_at at_.inv.owed (i := i.val) (by scalar_tac)
    obtain ⟨yes, run, means⟩ := owed_inside_reads at_ message medium apart
    rw [tx.Stack.first_owed_inside_loop, ite_eq_left inside, run, bind_ok]
    cases yes with
    | true =>
      obtain ⟨rfl, self⟩ := means.mp rfl
      exact ⟨i, rfl, before, .inr ⟨f, message, self⟩⟩
    | false =>
      obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, add, bind_ok]
      refine ih next (by simp at value; omega) (by scalar_tac) fun j early g there self => ?_
      obtain earlier | rfl : j < i.val ∨ j = i.val := by simp at value; omega
      · exact before j earlier g there self
      · obtain ⟨_, again, means⟩ := owed_inside_reads at_ there medium apart
        cases Library.ok_inj (run.symm.trans again)
        exact Bool.false_ne_true (means.mpr ⟨rfl, self⟩)

end StackGlue.Poll
