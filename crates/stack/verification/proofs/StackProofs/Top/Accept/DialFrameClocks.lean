import StackProofs.Top.Accept.DialsSent

/-! # The poll clocks of frames that carry a dial's segments -/

open Aeneas Aeneas.Std fictionet_core
open Machines (callTime)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- The ledger keeps the times of frames and the time of each dialled transmission that went. -/
structure DialFrameClocks (medium : fictionet_layer_link.Medium) (g : Program) (r : Records) : Prop where
  ordered : g.sent.Pairwise fun a b => a.1 ≤ b.1
  before : ∀ frame ∈ g.sent, frame.1 ≤ g.now
  sent : ∀ d ∈ g.dials, ∀ x ∈ recordOf r (tcpNameId d.nm), ∀ tx more, x.ev = .entry (.sent tx more) →
    (∃ frame ∈ g.sent.drop d.sent, ∃ request octets, UnitOf d.toFlow.pair request octets tx.bytes ∧
      CarriesUnit medium request octets frame.2 ∧ tx.t = msOf frame.1) ∨
    (∃ clock request octets packet, StackGlue.Poll.WentInside r.ipLog clock request octets packet ∧
      UnitOf d.toFlow.pair request octets tx.bytes ∧ CarriesUnit .Ip request octets packet ∧ tx.t = callTime clock ∧
      msOf d.now ≤ tx.t) ∨
    Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog

theorem DialFrameClocks.start (s : Settings) : DialFrameClocks s.medium { limit := s.receiveLimit, now := s.started } {} where
  ordered := .nil
  before := fun _ no => nomatch no
  sent := fun _ no => nomatch no

end StackAccept
