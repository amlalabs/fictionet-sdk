import Link.Facts.Satisfiable
import WirePrelude

section

namespace Link
namespace Eth
end Eth
namespace Arp
end Arp
namespace Nd
end Nd
namespace Examples
end Examples
/-! ### Checks

RFC 826's request from X, broadcast in an Ethernet frame padded to the
minimum size: every permitted receive choice decodes the same frame, and
it carries the request. -/

def requestFrameWireEx : Bytes :=
  Eth.header ⟨Eth.broadcast, Examples.xMac, none, .typed Eth.etherTypeArp Examples.requestWire⟩
    ++ Examples.requestWire ++ List.replicate 18 0

end Link

end

section

namespace Link.Model
/-- The ARP packet checks of `Arp.WellFormed`, as a computation. -/
def arpWellFormed (p : Arp.Packet) : Bool :=
  decide (p.tha.length = p.sha.length ∧ p.tpa.length = p.spa.length
    ∧ p.sha.length < 256 ∧ p.spa.length < 256 ∧ p.hrd < 65536 ∧ p.pro < 65536 ∧ p.op < 65536)

/-- The ND receive step: a router may handle a Redirect privately (8.2); any
other message is checked against every validity rule, and a valid one is acted
on with every used option the receiver can act on. -/
def ndReceive (rx : Nd.Receiver) (ip : Nd.IpFields) (icmp : Bytes) : Nd.Outcome :=
  if rx.role = .router ∧ byteAt icmp 0 = Nd.Kind.redirect.type then
    if Nd.broken rx .redirect ip icmp = [] then .routerRedirect else .discard
  else
    match Nd.kindOf (byteAt icmp 0) with
    | none => .discard
    | some k =>
      if Nd.broken rx k ip icmp = [] ∧ (k = .redirect → rx.role = .host) then
        match Nd.decodeFields k icmp with
        | some m => .accept m.body ((Nd.usedOptions m).filter
            fun o => !Nd.unusableOnEthernet o && !Nd.mustIgnore rx o)
        | none => .discard
      else .discard

open Classical in
/-- The ND send step: the octets `Nd.build` computes (type, code, checksum over
the pseudo-header, fixed part, options), sent when the sending rules allow them.
Whether they do depends on facts about the sending interface (`Nd.Sender`), which
the spec states as propositions; the decision is made on them classically. -/
noncomputable def ndEncode (s : Nd.Sender) (cause : Nd.Cause) (body : Nd.Body)
    (opts : List Nd.RawOption) (ip : Nd.IpFields) : Option Bytes :=
  if Nd.Encodes s cause body opts ip (Nd.build ip body opts) then some (Nd.build ip body opts) else none

/-! ## The rules at work: examples from the standards -/

/-- RFC 826's request from X for Y, broadcast in an Ethernet frame. -/
def arpRequestFrame : Eth.Request :=
  ⟨Eth.broadcast, Examples.xMac, none, .typed Eth.etherTypeArp (Arp.bytes Examples.arpRequest)⟩

theorem arpRequestFrame_sendable : sendable arpRequestFrame = true := by decide +kernel

end Link.Model
namespace Link.HostModel
open Nd Nd.Host
def yMac : Eth.Mac := Examples.yMac
def zMac : Eth.Mac := #v[2, 0, 0, 0, 0, 3]

/-- Their link-local addresses, from their MACs (RFC 2464 sections 4 and 5). -/
def xLl : Ip6 := linkLocalOf (interfaceIdentifier xMac)
def yLl : Ip6 := linkLocalOf (interfaceIdentifier yMac)
def zLl : Ip6 := linkLocalOf (interfaceIdentifier zMac)

/-- Y asks for X's address. -/
def yAsks : Arp.Packet := ⟨1, 0x0800, 1, yMac.toList, Examples.yIp, List.replicate 6 0, Examples.xIp⟩

/-- X's table after the request, and the reply X sends. -/
def tableAfter : Arp.Table := [⟨0x0800, Examples.yIp, yMac.toList⟩]
def xAnswers : Arp.Reply := ⟨yMac.toList, ⟨1, 0x0800, 2, xMac.toList, Examples.xIp, yMac.toList, Examples.yIp⟩⟩

theorem arp_answers : Arp.receive station ⟨true, true, true⟩ [] yAsks = (tableAfter, some xAnswers) := by
  decide

/-- X's reply goes to Y in an Ethernet frame padded with zeros. -/
def replyFrame : Eth.Request := ⟨yMac, xMac, none, .typed Eth.etherTypeArp (Arp.bytes xAnswers.packet)⟩

theorem arp_reply_sent :
    Arp.EthReplyEncodes station ⟨true, true, true⟩ [] tableAfter yAsks xAnswers replyFrame
      (Model.frame replyFrame) :=
  ⟨rfl, by unfold Arp.WellFormed; decide, arp_answers, by unfold Arp.WellFormed; decide,
    ⟨rfl, rfl, rfl, rfl⟩, (Model.encodes_frame (by decide +kernel)).1⟩

/-- X resolving Z, which its table does not hold, broadcasts a request. -/
def zIp : Bytes := [192, 0, 2, 3]
def xAsksZ : Arp.Packet := ⟨1, 0x0800, 1, xMac.toList, Examples.xIp, List.replicate 6 0, zIp⟩
def requestFrame : Eth.Request := ⟨Eth.broadcast, xMac, none, .typed Eth.etherTypeArp (Arp.bytes xAsksZ)⟩

theorem arp_request_sent :
    Arp.EthRequestEncodes station tableAfter Eth.etherTypeIPv4 zIp xAsksZ requestFrame
      (Model.frame requestFrame) := by
  refine ⟨rfl, ⟨?_, ?_, by unfold Arp.WellFormed; decide⟩, ⟨rfl, rfl, rfl, rfl⟩,
    (Model.encodes_frame (by decide +kernel)).1⟩
  · rintro ⟨e, he, -, hs⟩
    simp [tableAfter] at he; subst he; simp [zIp, Examples.yIp] at hs
  · exact ⟨Examples.xIp, by simp [station], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- X polls Y, whose pair its table holds: the request goes point to point
to Y's hardware address (RFC 1122 section 2.3.2.1, Unicast Poll). -/
def xPollsY : Arp.Packet := ⟨1, 0x0800, 1, xMac.toList, Examples.xIp, List.replicate 6 0, Examples.yIp⟩
def pollFrame : Eth.Request := ⟨yMac, xMac, none, .typed Eth.etherTypeArp (Arp.bytes xPollsY)⟩

/-! ### Neighbor Discovery (RFC 4861, RFC 4862) -/

/-- Y's interface: it holds `yLl`. -/
def senderY : Sender where
  role := .host
  assigned := fun a => a = yLl
  mac := yMac
  linkMtu := 1500
  maxRtrAdvInterval := 600
  minRtrAdvInterval := 198
  dadInProgress := fun _ => False
  proxied := fun _ => False

/-- X's interface after Duplicate Address Detection: it holds `xLl`. -/
def senderX : Sender := { senderY with assigned := fun a => a = xLl, mac := xMac }

/-- X's view as a receiver. -/
def receiverX : Receiver := ⟨.host, fun _ => none, fun a => a == xLl, fun _ => false, fun _ => false, none⟩

theorem lls_ok : isUnspecified xLl = false ∧ isLoopback xLl = false ∧ isMulticast xLl = false
    ∧ isUnspecified yLl = false ∧ isLoopback yLl = false ∧ isMulticast yLl = false := by decide

theorem senderY_wellFormed : senderY.WellFormed := by
  refine ⟨by decide, by decide, by decide, fun a h => ?_, fun _ h => by simp [senderY] at h⟩
  simp only [senderY, or_false] at h; subst h
  exact ⟨lls_ok.2.2.2.1, lls_ok.2.2.2.2.1, lls_ok.2.2.2.2.2⟩

theorem senderX_wellFormed : senderX.WellFormed := by
  refine ⟨by decide, by decide, by decide, fun a h => ?_, fun _ h => by simp [senderX, senderY] at h⟩
  simp only [senderX, senderY, or_false] at h; subst h
  exact ⟨lls_ok.1, lls_ok.2.1, lls_ok.2.2.1⟩

theorem receiverX_wellFormed : receiverX.WellFormed := by
  refine ⟨fun a h => ?_, fun _ h => by simp [receiverX] at h⟩
  simp [receiverX] at h; subst h
  exact ⟨lls_ok.1, lls_ok.2.1, lls_ok.2.2.1⟩

/-- Y's link-layer address option, and X's. -/
def yLinkOpt : RawOption := ⟨optSourceLinkAddr, 1, yMac.toList⟩
def xLinkOpt : RawOption := ⟨optTargetLinkAddr, 1, xMac.toList⟩

/-- Y solicits X's link-layer address (RFC 4861 section 7.2.2). -/
def nsIp : IpFields := ⟨yLl, solicitedNode xLl, 255, [], 0, none⟩
def nsWire : Bytes := build nsIp (.ns xLl) [yLinkOpt]

theorem ns_encodes : Encodes senderY .none (.ns xLl) [yLinkOpt] nsIp nsWire := by
  refine ⟨senderY_wellFormed, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, by decide +kernel, ?_, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals decide +kernel
  · intro o m
    simp only [List.mem_singleton] at m; subst m
    refine ⟨?_, ?_⟩
    · unfold optionSenderOk; decide
    · exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h; exact absurd h (by decide +kernel)
    · intro _ _; decide +kernel

/-- X answers with a solicited advertisement carrying its address (RFC 4861
section 7.2.4). -/
def naIp : IpFields := ⟨xLl, yLl, 255, [], 0, none⟩
def naBody : Body := .na false true true xLl
def naWire : Bytes := build naIp naBody [xLinkOpt]

theorem na_encodes : Encodes senderX (.answers nsIp nsWire) naBody [xLinkOpt] naIp naWire := by
  refine ⟨senderX_wellFormed, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, by decide +kernel, ?_, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  · exact ⟨by decide +kernel, fun i h5 h8 => by
      obtain rfl | rfl | rfl : i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals decide +kernel⟩
  · intro o m
    simp only [List.mem_singleton] at m; subst m
    refine ⟨?_, ?_⟩
    · unfold optionSenderOk; decide
    · exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · decide +kernel
    · intro h; exact absurd h (by decide +kernel)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact Or.inl (show ip6At nsWire 8 = xLl by decide +kernel)
      · exact fun h => h.elim
      · intro _; decide +kernel
      · exact fun h => h.elim

theorem ns_valid : Valid receiverX nsIp nsWire ⟨.ns xLl, [interpret yLinkOpt]⟩ :=
  ns_encodes.valid receiverX_wellFormed
    (show (receiverX.valid xLl || receiverX.proxied xLl || receiverX.tentative xLl) = true by decide)

/-- A router advertises itself and the prefix 2001:db8::/64 for on-link
determination and autoconfiguration (RFC 4861 sections 4.2 and 4.6.2). -/
def raIp : IpFields := ⟨Examples.routerLl, allNodes, 255, [], 0, none⟩
def prefixAddr : Ip6 := #v[0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Valid lifetime 86400 s, preferred 14400 s, L and A set. -/
def pio : RawOption :=
  ⟨optPrefixInfo, 4, [64, 0xC0, 0, 1, 0x51, 0x80, 0, 0, 0x38, 0x40, 0, 0, 0, 0] ++ prefixAddr.toList⟩
def rLinkOpt : RawOption := ⟨optSourceLinkAddr, 1, yMac.toList⟩
def raBody : Body := .ra (some 64) false false 1800 none none
def raWire : Bytes := build raIp raBody [rLinkOpt, pio]
def prefixInfo : PrefixInfo := ⟨64, true, true, .seconds 86400, .seconds 14400, prefixAddr⟩

theorem ra_encodes : Encodes (Examples.advertiser 600) .none raBody [rLinkOpt, pio] raIp raWire := by
  refine ⟨Examples.advertiser_wellFormed _, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, show byteAt raWire 5 % 64 = 0 by decide +kernel,
    by decide +kernel, ?_, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  · intro o m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ⟨by unfold optionSenderOk; decide, fun _ => rfl, fun h => absurd h (by decide)⟩
    · refine ⟨?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      unfold optionSenderOk
      refine ⟨by decide, by decide, by decide, by decide +kernel, fun h => absurd h (by decide), ?_,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      intro _
      refine ⟨rfl, by decide +kernel, by decide +kernel, fun i h10 h14 => ?_, by decide +kernel,
        by decide +kernel⟩
      obtain rfl | rfl | rfl | rfl : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      all_goals decide +kernel
  · refine ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
      Or.inr ⟨by decide, by decide⟩, ?_, ?_, rfl⟩
    · intro r h; cases h
    · intro o m h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> exact absurd h (by decide)

theorem ra_used : (usedOptions ⟨raBody, [rLinkOpt, pio].map interpret⟩).filter
    (fun o => !unusableOnEthernet o && !mustIgnore receiverX o)
    = [.sourceLinkAddr yMac.toList, .prefixInfo prefixInfo] := by decide +kernel

theorem ra_received : ReceivesWithOnLink receiverX raIp raWire
    (.accept raBody [.sourceLinkAddr yMac.toList, .prefixInfo prefixInfo]) prefixAddr 64 none
    (some (.seconds 86400)) := by
  refine ⟨ra_used ▸ ra_encodes.receives receiverX_wellFormed trivial, fun _ => ?_⟩
  refine ⟨_, List.Perm.refl _, ?_⟩
  decide +kernel

/-- The groups X is in: all-nodes and its address's solicited-node group. -/
def joined (g : Ip6) : Bool := g == allNodes || g == solicitedNode xLl

/-! ## Address recognition (IEEE 802.3 clause 4.2.4.1.1) -/

/-- The all-nodes group's Ethernet address (RFC 2464 section 7). -/
def allNodesMac : Eth.Mac := multicastMac allNodes

/-- X's MAC, out of promiscuous mode, with the all-nodes group active. -/
def xRecognition : Eth.Recognition where
  station := xMac
  station_individual := by decide
  active m := decide (m = allNodesMac)
  active_group m h := by
    rw [decide_eq_true_eq] at h
    subst h
    decide
  promiscuous := false

/-- X recognizes frames to itself, to broadcast and to all-nodes, and not
frames to Y. -/
theorem x_recognizes :
    xRecognition.Recognizes xMac ∧ xRecognition.Recognizes Eth.broadcast
      ∧ xRecognition.Recognizes allNodesMac ∧ ¬ xRecognition.Recognizes yMac := by
  decide

end Link.HostModel

end
