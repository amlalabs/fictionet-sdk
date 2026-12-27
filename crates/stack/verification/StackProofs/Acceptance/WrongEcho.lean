import StackProofs.Acceptance.WrongMessageRuns

/-! # Stacks that answer Echo Requests wrongly

Each is the stack that runs, but what it sends in a poll that read Echo Requests is a list of its own, and it sends
nothing in any other poll. On bare IP with the address 192.0.2.1 a program polls at 0, when nothing came, and at
one millisecond, when 192.0.2.7 has asked. By the fact on owed messages that each breaks:

* the messages go in the order they were made, and there is no other: `swaps` answers the second request first,
  `invents` adds a reply to a request that did not come;
* the source is one the host may send from: `fromNinth` answers from 192.0.2.9;
* the octets and the TOS are those of the message made: `garbles` changes an octet of the data, and its checksum fits;
  `givesTos` sends TOS 16; `answersEight` sends to another host;
* what is made is written, once: `drops` sends nothing, `losesOne` answers the first of two, `answersTwice` answers twice;
* a refused frame excuses no frame before it: `blames` sends nothing when a request behind the first is longer than
  the device takes.

From one millisecond on the device takes no frame longer than 40 octets. The right answers meet the clause
(`right_answers`), also when a longer one is refused and what is behind it stays (`right_with_one_kept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-! ## The packets -/

/-- 192.0.2.7 asks 192.0.2.1, with sequence number 1. -/
def asks₁ : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 212#u8, 192#u8, 0#u8, 2#u8, 7#u8,
  192#u8, 0#u8, 2#u8, 1#u8, 8#u8, 0#u8, 243#u8, 241#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- The same with sequence number 2. -/
def asks₂ : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 212#u8, 192#u8, 0#u8, 2#u8, 7#u8,
  192#u8, 0#u8, 2#u8, 1#u8, 8#u8, 0#u8, 243#u8, 240#u8, 0#u8, 7#u8, 0#u8, 2#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- 192.0.2.7 asks with 20 octets of data, 48 octets in all. -/
def asksLong : List U8 := [
  69#u8, 0#u8, 0#u8, 48#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8,
  192#u8, 0#u8, 2#u8, 1#u8, 8#u8, 0#u8, 147#u8, 137#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 4#u8,
  5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8]

/-- The reply to `asks₁`. -/
def reply₁ : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 212#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 0#u8, 0#u8, 251#u8, 241#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- The reply to `asks₂`. -/
def reply₂ : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 212#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 0#u8, 0#u8, 251#u8, 240#u8, 0#u8, 7#u8, 0#u8, 2#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- `reply₁` from 192.0.2.9, which the host does not hold. -/
def reply₉ : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 204#u8, 192#u8, 0#u8, 2#u8, 9#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 0#u8, 0#u8, 251#u8, 241#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- `reply₁` to 192.0.2.8, who did not ask. -/
def replyTo₈ : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 211#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 8#u8, 0#u8, 0#u8, 251#u8, 241#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- `reply₁` with another last octet, and a checksum that fits it. -/
def garbled₁ : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 212#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 0#u8, 0#u8, 251#u8, 240#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 5#u8]

/-- `reply₁` with TOS 16. -/
def tos₁ : List U8 := [
  69#u8, 16#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 0#u8, 0#u8, 251#u8, 241#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- The reply to `asksLong`. -/
def replyLong : List U8 := [
  69#u8, 0#u8, 0#u8, 48#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 0#u8, 0#u8, 155#u8, 137#u8, 0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 2#u8, 3#u8, 4#u8,
  5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8]

/-- The requests are plain ones. -/
theorem asks_plain : ∀ p ∈ [asks₁, asks₂, asksLong], PlainEcho [(3221225985, 24)] 1500 p := by decide

/-- The replies are right, so the clause can be met. -/
theorem right_answers : Replies (40 < ·) false [asks₁, asks₂] ([reply₁, reply₂].filter isIcmp4) :=
  .reply (by decide) (.reply (by decide) .none)

/-- The first one is refused, and the one behind it goes or stays. -/
theorem right_with_one_kept : Replies (40 < ·) false [asksLong, asks₂] ([reply₂].filter isIcmp4) ∧
    Replies (40 < ·) false [asksLong, asks₂] (([] : List (List U8)).filter isIcmp4) :=
  have refused : ∃ f, Answers4 asksLong f ∧ 40 < f.length := ⟨replyLong, by decide, by decide⟩
  ⟨.kept (.inr refused) (.reply (by decide) .none), .kept (.inr refused) (.kept (.inl rfl) .none)⟩

/-! ## The wrong stacks -/

def oneRequest : List (Slice U8) := [Slice.from asks₁ (by simp [asks₁]; scalar_tac)]
def twoRequests : List (Slice U8) := [Slice.from asks₁ (by simp [asks₁]; scalar_tac), Slice.from asks₂ (by simp [asks₂]; scalar_tac)]
def longRequest : List (Slice U8) := [Slice.from asks₂ (by simp [asks₂]; scalar_tac), Slice.from asksLong (by simp [asksLong]; scalar_tac)]

/-- An Echo Reply has the length of its request. -/
theorem echo_length {p f : List U8} (echo : octet p 9 = 1) (right : Answers4 p f) : f.length = p.length := by
  unfold Answers4 at right
  rw [ite_eq_left echo] at right
  exact right.2.2.1

theorem one_refuted {wrong : List (List U8)} (no : ¬ List.Forall₂ Answers4 [asks₁] (wrong.filter isIcmp4))
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) : ¬ MeetsRfc (changed (answersWith wrong)) :=
  fun meets => no ((messages_run 40 rfl meets sources ports ipv4Ids oneRequest (by decide)
    (List.forall_mem_singleton.mpr (.inl (asks_plain _ (by simp))))).each (List.forall_mem_singleton.mpr fun f right => by
      rw [echo_length (by decide) right]; decide))

theorem two_refuted {wrong : List (List U8)} (no : ¬ List.Forall₂ Answers4 [asks₁, asks₂] (wrong.filter isIcmp4))
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) : ¬ MeetsRfc (changed (answersWith wrong)) :=
  fun meets => no ((messages_run 40 rfl meets sources ports ipv4Ids twoRequests (by decide)
    (List.forall_mem_cons.mpr ⟨.inl (asks_plain _ (by simp)), List.forall_mem_singleton.mpr (.inl (asks_plain _ (by simp)))⟩)).each
    (List.forall_mem_cons.mpr ⟨fun f right => by rw [echo_length (by decide) right]; decide,
      List.forall_mem_singleton.mpr fun f right => by rw [echo_length (by decide) right]; decide⟩))

/-- It answers the two short requests, and when a longer one came too it sends nothing at all. -/
def blames (read : List (List U8)) : List (List U8) :=
  if ∃ p ∈ read, 40 < p.length then [] else read.map fun p => if p = asks₁ then reply₁ else reply₂

/-- The right replies when the device takes them all. -/
theorem blames_answers : Replies (40 < ·) false [asks₁, asks₂] ((blames [asks₁, asks₂]).filter isIcmp4) := by
  rw [show blames [asks₁, asks₂] = [reply₁, reply₂] from by decide]
  exact right_answers

/-- The short reply stands before the one that the device refuses. -/
theorem blames_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (reframed blames)) := fun meets => by
  have replies : Replies (40 < ·) false [asks₂, asksLong] ((blames [asks₂, asksLong]).filter isIcmp4) :=
    messages_run 40 rfl meets sources ports ipv4Ids longRequest (by decide)
      (List.forall_mem_cons.mpr ⟨.inl (asks_plain _ (by simp)), List.forall_mem_singleton.mpr (.inl (asks_plain _ (by simp)))⟩)
  rw [show (blames [asks₂, asksLong]).filter isIcmp4 = [] from by decide] at replies
  cases replies with
  | kept why _ =>
    obtain ⟨f, right, no⟩ := why.resolve_left Bool.false_ne_true
    rw [echo_length (by decide) right] at no
    revert no; decide

theorem drops_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [])) := one_refuted (by decide) sources ports ipv4Ids

theorem losesOne_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [reply₁])) := two_refuted (by decide) sources ports ipv4Ids

theorem answersTwice_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [reply₁, reply₁])) := one_refuted (by decide) sources ports ipv4Ids

theorem swaps_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [reply₂, reply₁])) := two_refuted (by decide) sources ports ipv4Ids

theorem invents_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [reply₁, reply₂])) := one_refuted (by decide) sources ports ipv4Ids

theorem fromNinth_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [reply₉])) := one_refuted (by decide) sources ports ipv4Ids

theorem answersEight_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [replyTo₈])) := one_refuted (by decide) sources ports ipv4Ids

theorem garbles_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [garbled₁])) := one_refuted (by decide) sources ports ipv4Ids

theorem givesTos_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [tos₁])) := one_refuted (by decide) sources ports ipv4Ids

end

end StackAccept

#print axioms StackAccept.right_answers
#print axioms StackAccept.right_with_one_kept
#print axioms StackAccept.blames_answers
#print axioms StackAccept.blames_refuted
#print axioms StackAccept.drops_refuted
#print axioms StackAccept.losesOne_refuted
#print axioms StackAccept.answersTwice_refuted
#print axioms StackAccept.swaps_refuted
#print axioms StackAccept.invents_refuted
#print axioms StackAccept.fromNinth_refuted
#print axioms StackAccept.answersEight_refuted
#print axioms StackAccept.garbles_refuted
#print axioms StackAccept.givesTos_refuted
