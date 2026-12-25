import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SentInFrame
import TcpLayer.Top.Calls.AnswerWindow

/-! # OPEN: what the first text of an answered dial rests on, in a stack at rest

NOT PROVED. `stream_at_rest` reads these lemmas; nothing else is in this file.

* `answer_held`: the way of the answer from its frame through Link and IP onto the record of the dial.
* `answered_over`: what ends a connection that got the answer to its SYN, and no frame since. Open like `limit_passed`.
* `lost_text`: false while the text has no arm for a segment that was lost to a next hop that did not answer, like
  `lost_unsent`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int} {d : Dial} {window : Nat}

/-- The SYN that was answered went out in a frame, and the answer is the one segment that the connection received. -/
theorem answer_held (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (answered : g.answered d.handle = some window) (single : (g.got.drop d.got).length = 1)
    {c : Inc fictionet_interface_datagrams.IcmpMessage} {log : List (Ev fictionet_interface_datagrams.IcmpMessage)}
    (current : ConnectionNow codeOffsets s r d.nm fun c' log' => c' = c ∧ log' = log)
    (live : ended (proj (entries log)) = false) :
    ∃ syn ∈ g.sent.drop d.sent, ∃ iss : UInt32, CarriesSyn s.medium syn.2 d.toFlow iss.toNat ∧
      TcpTop.Answers c.agreed (proj (entries log)) iss window := sorry

theorem answered_over (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (answered : g.answered d.handle = some window) (single : (g.got.drop d.got).length = 1)
    (over : Over codeOffsets s r d.nm) : EndedAlone s r clock d := sorry

/-- The connection is not over, and TCP withheld a segment of it with the first octets that the program gave, which no
frame since the dial carries. -/
theorem lost_text (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    {tx : Tx} (sent : ConnectionNow codeOffsets s r d.nm fun _ log => ended (proj (entries log)) = false ∧
      tx ∈ txs (proj (entries log)))
    (first : tx.seg.data ≠ [] ∧ tx.seg.data <+: tcpOcts (g.gave d.handle))
    (lost : ∀ data ∈ g.sent.drop d.sent, ¬ CarriesFirst s.medium data.2 d.toFlow tx.seg.header.seq.toNat (g.gave d.handle))
    (withheld : Withheld d.toFlow.pair tx r.tcpEvents r.tcpLog) :
    Unsent s r g False state.ifaceState.cx.addressing clock d := sorry

end StackAccept.FinalOpen
