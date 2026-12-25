import StackProofs.Acceptance.WrongMessageRuns

/-! # Stacks that answer a packet that nobody takes wrongly

Each is the stack that runs, but what it sends in a poll that read packets is a list of its own, and it sends nothing in
any other poll. A program with no socket has the address 192.0.2.1, and 192.0.2.7 sent a datagram for a port, or a
packet of a protocol, that nobody takes. By the fact on owed messages that each breaks:

* no false reason for a message left unsent: `saysNothing` sends nothing, whatever its records say of it, and the
  device refused nothing;
* the message is the one RFC 792 has for the event: `wrongCode` sends code 2 about a port;
* its octets: `quotesLess` has the header of the datagram alone, and `garblesQuote` has another port in it;
* it goes from an address of the host to the sender of the datagram: `tellsEight`, `asNine`;
* it goes once, and in order: `twice`, `swapsErrors`.

The right messages meet the clause (`right_unreachable`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

noncomputable section

/-! ## The packets -/

/-- 192.0.2.7 sends a datagram from port 53 to port 7000 of 192.0.2.1. -/
def forPort : List U8 := [
  69#u8, 0#u8, 0#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8,
  192#u8, 0#u8, 2#u8, 1#u8, 0#u8, 53#u8, 27#u8, 88#u8, 0#u8, 12#u8, 92#u8, 58#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- 192.0.2.7 sends 192.0.2.1 a packet of protocol 47. -/
def forProtocol : List U8 := [
  69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 47#u8, 246#u8, 170#u8, 192#u8, 0#u8, 2#u8, 7#u8,
  192#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8, 8#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- The Port Unreachable about `forPort`, with all of it. -/
def noPort : List U8 := [
  69#u8, 0#u8, 0#u8, 60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 184#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 3#u8, 3#u8, 129#u8, 35#u8, 0#u8, 0#u8, 0#u8, 0#u8, 69#u8, 0#u8, 0#u8, 32#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  0#u8, 53#u8, 27#u8, 88#u8, 0#u8, 12#u8, 92#u8, 58#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- The Protocol Unreachable about `forProtocol`. -/
def noProtocol : List U8 := [
  69#u8, 0#u8, 0#u8, 56#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 188#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 3#u8, 2#u8, 240#u8, 247#u8, 0#u8, 0#u8, 0#u8, 0#u8, 69#u8, 0#u8, 0#u8, 28#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 47#u8, 246#u8, 170#u8, 192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  0#u8, 0#u8, 8#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- A Protocol Unreachable about `forPort`. -/
def noProtocolForPort : List U8 := [
  69#u8, 0#u8, 0#u8, 60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 184#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 3#u8, 2#u8, 129#u8, 36#u8, 0#u8, 0#u8, 0#u8, 0#u8, 69#u8, 0#u8, 0#u8, 32#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  0#u8, 53#u8, 27#u8, 88#u8, 0#u8, 12#u8, 92#u8, 58#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- It has the header of `forPort` and none of its data. -/
def quotesHeader : List U8 := [
  69#u8, 0#u8, 0#u8, 48#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 3#u8, 3#u8, 252#u8, 252#u8, 0#u8, 0#u8, 0#u8, 0#u8, 69#u8, 0#u8, 0#u8, 32#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8]

/-- It has `forPort` with another port. -/
def quotesOther : List U8 := [
  69#u8, 0#u8, 0#u8, 60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 184#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 3#u8, 3#u8, 129#u8, 34#u8, 0#u8, 0#u8, 0#u8, 0#u8, 69#u8, 0#u8, 0#u8, 32#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  0#u8, 53#u8, 27#u8, 89#u8, 0#u8, 12#u8, 92#u8, 58#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- It goes to 192.0.2.8, who sent nothing. -/
def toEight : List U8 := [
  69#u8, 0#u8, 0#u8, 60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 183#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  192#u8, 0#u8, 2#u8, 8#u8, 3#u8, 3#u8, 129#u8, 35#u8, 0#u8, 0#u8, 0#u8, 0#u8, 69#u8, 0#u8, 0#u8, 32#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  0#u8, 53#u8, 27#u8, 88#u8, 0#u8, 12#u8, 92#u8, 58#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- It comes from 192.0.2.9, which the host does not hold. -/
def errorFromNine : List U8 := [
  69#u8, 0#u8, 0#u8, 60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 246#u8, 176#u8, 192#u8, 0#u8, 2#u8, 9#u8,
  192#u8, 0#u8, 2#u8, 7#u8, 3#u8, 3#u8, 129#u8, 35#u8, 0#u8, 0#u8, 0#u8, 0#u8, 69#u8, 0#u8, 0#u8, 32#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 196#u8, 192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8,
  0#u8, 53#u8, 27#u8, 88#u8, 0#u8, 12#u8, 92#u8, 58#u8, 1#u8, 2#u8, 3#u8, 4#u8]

/-- With no socket on any port, `forPort` has no receiver. -/
theorem forPort_plain {g : Program} (none_ : g.udps = []) : NoReceiver g [(3221225985, 24)] 1500 forPort := by
  refine ⟨by decide, by decide, by decide, by decide, .inr (by decide), fun h mem => ?_⟩
  rw [none_] at mem
  exact absurd mem List.not_mem_nil

theorem forProtocol_plain : NoProtocol [(3221225985, 24)] 1500 forProtocol := by decide

/-- The messages are right, so the clause can be met; also when the first is refused and the other stays. -/
theorem right_unreachable : Replies (600 < ·) false [forPort, forProtocol] ([noPort, noProtocol].filter isIcmp4) ∧
    Replies (40 < ·) false [forPort, forProtocol] (([] : List (List U8)).filter isIcmp4) :=
  ⟨.reply (by decide) (.reply (by decide) .none), .kept (.inr ⟨noPort, by decide, by decide⟩) (.kept (.inl rfl) .none)⟩

/-! ## The wrong stacks -/

def ofPort : List (Slice U8) := [Slice.from forPort (by simp [forPort]; scalar_tac)]
def ofBoth : List (Slice U8) := [Slice.from forPort (by simp [forPort]; scalar_tac), Slice.from forProtocol (by simp [forProtocol]; scalar_tac)]

/-- No error has more than 576 octets. -/
theorem error_short {p f : List U8} (error : octet p 9 ≠ 1) (right : Answers4 p f) : ¬ 600 < f.length := by
  unfold Answers4 at right
  rw [ite_eq_right error] at right
  have := right.2.2.2.2.2.1
  omega

/-- The device takes 600 octets, so it refuses no error. -/
theorem port_refuted {wrong : List (List U8)} (no : ¬ List.Forall₂ Answers4 [forPort] (wrong.filter isIcmp4))
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) : ¬ MeetsRfc (changed (answersWith wrong)) :=
  fun meets => no ((messages_run 600 rfl meets sources ports ipv4Ids ofPort (by decide)
    (List.forall_mem_singleton.mpr (.inr (.inl fun _ => forPort_plain)))).each
    (List.forall_mem_singleton.mpr fun _ => error_short (by decide)))

theorem both_refuted {wrong : List (List U8)} (no : ¬ List.Forall₂ Answers4 [forPort, forProtocol] (wrong.filter isIcmp4))
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) : ¬ MeetsRfc (changed (answersWith wrong)) :=
  fun meets => no ((messages_run 600 rfl meets sources ports ipv4Ids ofBoth (by decide)
    (List.forall_mem_cons.mpr ⟨.inr (.inl fun _ => forPort_plain), List.forall_mem_singleton.mpr (.inr (.inr forProtocol_plain))⟩)).each
    (List.forall_mem_cons.mpr ⟨fun _ => error_short (by decide), List.forall_mem_singleton.mpr fun _ => error_short (by decide)⟩))

theorem saysNothing_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [])) := port_refuted (by decide) sources ports ipv4Ids

theorem wrongCode_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [noProtocolForPort])) := port_refuted (by decide) sources ports ipv4Ids

theorem quotesLess_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [quotesHeader])) := port_refuted (by decide) sources ports ipv4Ids

theorem garblesQuote_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [quotesOther])) := port_refuted (by decide) sources ports ipv4Ids

theorem tellsEight_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [toEight])) := port_refuted (by decide) sources ports ipv4Ids

theorem asNine_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [errorFromNine])) := port_refuted (by decide) sources ports ipv4Ids

theorem twice_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [noPort, noPort])) := port_refuted (by decide) sources ports ipv4Ids

theorem swapsErrors_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answersWith [noProtocol, noPort])) := both_refuted (by decide) sources ports ipv4Ids

end

end StackAccept

#print axioms StackAccept.right_unreachable
#print axioms StackAccept.saysNothing_refuted
#print axioms StackAccept.wrongCode_refuted
#print axioms StackAccept.quotesLess_refuted
#print axioms StackAccept.garblesQuote_refuted
#print axioms StackAccept.tellsEight_refuted
#print axioms StackAccept.asNine_refuted
#print axioms StackAccept.twice_refuted
#print axioms StackAccept.swapsErrors_refuted
