import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SentInFrame

/-! # OPEN: what the first text of an answered dial rests on, in a stack at rest

NOT PROVED. `stream_at_rest` reads these lemmas; nothing else is in this file.

* `answered_over`: what ends a connection that got the answer to its SYN, and no frame since. Open like `limit_passed`.
* `lost_text`: what the layers below TCP lose a segment of text for. IP's refusal for want of a route or of a source is no
  loss: TCP puts the segment off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int} {d : Dial} {window : Nat}

theorem answered_over (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (answered : g.answered d.handle = some window) (single : (g.got.drop d.got).length = 1)
    (over : Over codeOffsets s r d.nm) : EndedAlone s r g clock d := sorry

/-- The connection is not over, and TCP withheld a segment of it with the first octets that the program gave, which no
frame since the dial carries. -/
theorem lost_text (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    {tx : Tx} (sent : ConnectionNow codeOffsets s r d.nm fun _ log => ended (proj (entries log)) = false ∧
      tx ∈ txs (proj (entries log)))
    (first : tx.seg.data ≠ [] ∧ tx.seg.data <+: tcpOcts (g.gave d.handle))
    (lost : ∀ data ∈ g.sent.drop d.sent, ¬ CarriesFirst s.medium data.2 d.toFlow tx.seg.header.seq.toNat (g.gave d.handle))
    (withheld : Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog) :
    Stopped codeOffsets s r clock d ∨ Unsent codeOffsets s r g False state.ifaceState.cx.addressing clock d := sorry

end StackAccept.FinalOpen
