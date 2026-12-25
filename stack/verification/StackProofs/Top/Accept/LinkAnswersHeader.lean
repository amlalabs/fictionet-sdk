import LinkLayer.Top.Form.AnswersHeader
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks

/-! # What the stack's link says of a packet it is asked to send

`AnswersHeader` on the relation the stack keeps of its link, on each medium. A packet sent, or refused, after a
`prepare` that had nothing to send leaves nothing late at the next time that was not late before it. -/

open Aeneas Aeneas.Std LinkLayerForm StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {c : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
  {k : StackDriven.LinkState} {l : List LinkConfigEv} {h : List PollLinkEv}

theorem link_answers_header (rel : configuredLinkRelForMedium c mtu medium k l h)
    (rq : fictionet_interface_packets.Frame U32) :
    AnswersHeader c (configuredLinkRelForMedium c mtu medium) k l h rq := by
  cases medium with
  | Ip => exact ((bareIpConfig_logsOwn c).header rq rel.1).at_limit rel.2
  | Ethernet =>
    by_cases ipv6 : 1280 ≤ mtu.val
    · simp only [configuredLinkRelForMedium, ipv6, ↓reduceIte] at rel ⊢
      exact ((linkConfigRel_logsOwn c).header rq rel.1).at_limit rel.2
    · simp only [configuredLinkRelForMedium, ipv6, ↓reduceIte] at rel ⊢
      exact ((disabledV6EthConfigRel_logsOwn c).header rq rel.1).at_limit rel.2

#print axioms link_answers_header

end StackAccept
