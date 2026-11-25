import LinkWireFormat
import LinkNdHost

/-
# Link layer: the rules can all be met, and doing nothing does not meet them

Proofs about `LinkProtoSpec`, `LinkHostRules` and `LinkNdHost` by
themselves.

## The wire rules (`LinkProtoSpec`)

`Model` meets the wire rules with functions that do the work: `frame` pads
frames with zeros to the minimum size (RFC 894) and is an encoding
`Eth.Encodes` allows for every request it can send (`Model.encodes_frame`,
and `Model.sendable_of_encodes`: it can send every request some frame
encodes); `Arp.bytes` writes every well-formed ARP packet; `Model.ndReceive`
acts on every valid Neighbor Discovery message with every option it can act
on (`Model.ndReceive_receives`); and `Model.ndEncode` writes ND messages with
their checksum (`Nd.build`), deciding the sending rules classically: they
are stated over facts about the sending interface (`Nd.Sender.assigned` and
the like are propositions), and the octets it sends are the only ones the
rules allow (`Nd.Encodes.eq_build`). `Model.sends_arp_request` and
`Model.rs_exchange` run them on RFC 826's request and on a Router
Solicitation.

Discarding does not meet the receive rule where RFC 4861 requires acting: a
router must act on a valid Router Solicitation
(`Model.router_must_take_rs`).

## A station (`LinkHostRules`, `LinkNdHost`)

`HostModel.host_run` is one run of a station X that meets, at once, every
rule of the two files that applies to it, and acts: it answers Y's ARP
request and sends the reply frame, broadcasts its own request for Z, tests
its link-local address with one solicitation and assigns it once unique,
joins its groups, solicits routers and concludes there are none, answers
Y's valid Neighbor Solicitation with the advertisement section 7.2.4 gives
(a message X may send, `HostModel.na_encodes`), resolves Z, processes a
Router Advertisement with a prefix (on-link, router, autoconfigured
address). `HostModel.host_run_rest` covers the remaining rules on the same
run: source selection, default router selection and rotation, group
changes, variables, routes on receipt, Redirect, router removal, its own
looped-back DAD solicitation, address refresh and resolvable next hops.

`HostModel.xRecognition` is X's address recognition (IEEE 802.3 clause
4.2.4.1.1): it takes frames to X, to broadcast and to all-nodes, and not
frames to Y (`HostModel.x_recognizes`, `HostModel.frame_to_other`).

The do-nothing station fails each duty: `HostModel.arp_must_answer` (RFC
826 reply), `HostModel.nd_must_answer` (RFC 4861 7.2.4),
`HostModel.must_resolve` (7.2.2), `HostModel.must_solicit` (RFC 4862
5.4.2), `HostModel.must_join` (7.2.1), `HostModel.must_flush` (RFC 1122
2.3.2.1), `HostModel.must_queue` (7.2.2), `HostModel.must_recognize` (IEEE 802.3
4.2.4.1.1 a)), `HostModel.must_hand_up` (RFC 1122 2.3.3).
-/

namespace Link.Model

/-! ## Functions that meet the wire rules -/

/-- The pad a sender adds: zero octets up to minFrameSize, nothing for a frame
already that long (IEEE 802.3 clause 3.2.8; RFC 894 "padded (with octets of
zero)"). -/
def padLength (r : Eth.Request) : Nat :=
  Eth.minFrameNoFcs - ((Eth.header r).length + r.body.data.length)

/-- The frame `r` is sent in: its header, its data and a zero pad. -/
def frame (r : Eth.Request) : Bytes :=
  Eth.header r ++ r.body.data ++ List.replicate (padLength r) 0

/-- The checks `Eth.Encodes` makes of a request, as a computation. -/
def sendable (r : Eth.Request) : Bool :=
  !Eth.isGroup r.src
  && decide ((Eth.header r).length + r.body.data.length ≤ Eth.FrameLimit.envelope.withoutFcs)
  && (match r.body with
      | .llc d => decide (d.length ≤ Eth.maxClientData)
      | .typed et _ => decide (Eth.minType ≤ et ∧ et < 65536) && (r.tag.isSome || et != Eth.tpidCTag))
  && (match r.tag with
      | some t => t.vid.val != Eth.reservedVid
      | none => true)

theorem sendable_of_encodes {r : Eth.Request} {b : Bytes} (h : Eth.Encodes r b) : sendable r = true := by
  obtain ⟨ind, size, llcLe, typedRange, noTpid, vidOk, -⟩ := h
  obtain ⟨dst, src, tag, body⟩ := r
  simp only [sendable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨ind, size⟩, ?_⟩, ?_⟩
  · cases body with
    | llc d => simpa using llcLe d rfl
    | typed et d =>
      obtain ⟨lo, hi⟩ := typedRange et d rfl
      simp only [lo, hi, and_self, decide_true, Bool.true_and, Bool.or_eq_true, bne_iff_ne]
      cases tag with
      | some t => simp
      | none => exact Or.inr fun e => noTpid rfl d (by rw [e])
  · cases tag with
    | some t => simpa using vidOk t rfl
    | none => rfl

theorem encodes_frame {r : Eth.Request} (h : sendable r = true) :
    Eth.Encodes r (frame r) ∧ Eth.ZeroPadded r (frame r) := by
  obtain ⟨dst, src, tag, body⟩ := r
  simp only [sendable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨ind, size⟩, bodyOk⟩, vidOk⟩ := h
  have hl := Eth.header_length ⟨dst, src, tag, body⟩
  refine ⟨⟨ind, size, ?_, ?_, ?_, ?_, List.replicate (padLength ⟨dst, src, tag, body⟩) 0, ?_, rfl⟩,
    ⟨_, fun x m => (List.mem_replicate.mp m).2, rfl⟩⟩
  · intro d e; cases e; simpa using bodyOk
  · intro et d e; cases e; simp at bodyOk; exact ⟨bodyOk.1, bodyOk.2.1⟩
  · intro ht d e; cases e; simp only at ht; subst ht; simp [Eth.tpidCTag] at bodyOk
  · intro t ht; cases ht; simpa using vidOk
  · simp only [padLength, List.length_replicate, Eth.padLengthOk, Eth.minFrameNoFcs] at *
    rw [hl]; omega

/-- The ARP packet checks of `Arp.WellFormed`, as a computation. -/
def arpWellFormed (p : Arp.Packet) : Bool :=
  decide (p.tha.length = p.sha.length ∧ p.tpa.length = p.spa.length
    ∧ p.sha.length < 256 ∧ p.spa.length < 256 ∧ p.hrd < 65536 ∧ p.pro < 65536 ∧ p.op < 65536)

theorem arpWellFormed_iff (p : Arp.Packet) : arpWellFormed p = true ↔ Arp.WellFormed p := by
  simp [arpWellFormed, Arp.WellFormed]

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

theorem ndReceive_receives {rx : Nd.Receiver} (hrx : rx.WellFormed) (ip : Nd.IpFields) (icmp : Bytes) :
    Nd.Receives rx ip icmp (ndReceive rx ip icmp) := by
  refine ⟨hrx, ?_⟩
  unfold ndReceive
  by_cases rr : rx.role = .router ∧ byteAt icmp 0 = Nd.Kind.redirect.type
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rr), ite_eq_left_of_eq_true _ _ (eq_true rr)]
    split
    · exact Or.inr ⟨by assumption, rfl⟩
    · exact Or.inl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false rr), ite_eq_right_of_eq_false _ _ (eq_false rr)]
  have noValid : (¬ ∃ m, Nd.Valid rx ip icmp m) → (¬ ∃ m, Nd.Valid rx ip icmp m) ∧ Nd.Outcome.discard = .discard :=
    fun h => ⟨h, rfl⟩
  split
  · rename_i hk
    exact Or.inl (noValid fun ⟨m, _, k, hk', _⟩ => by rw [hk] at hk'; cases hk')
  · rename_i k hk
    split
    · rename_i ok
      split
      · rename_i m hm
        refine Or.inr ⟨m, ⟨hrx, k, hk, ok.1, ok.2, hm⟩, Or.inl ⟨fun _ => false, fun _ e => absurd e (by simp), ?_⟩⟩
        simp
      · rename_i hm
        exact Or.inl (noValid fun ⟨m, _, k', hk', _, _, hm'⟩ => by
          rw [hk] at hk'; cases hk'; rw [hm] at hm'; cases hm')
    · rename_i bad
      exact Or.inl (noValid fun ⟨m, _, k', hk', hb, hr, _⟩ => by
        rw [hk] at hk'; cases hk'; exact bad ⟨hb, hr⟩)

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

/-- RFC 826's request goes out in a frame padded with zeros to the minimum
size that `Eth.Encodes` allows, and reading that frame back gives the
request. -/
theorem sends_arp_request :
    ∃ b, Eth.Encodes arpRequestFrame b ∧ b.length = Eth.minFrameNoFcs
      ∧ ∃ f, Eth.decode b = .ok f ∧ Arp.ofFrame f = some (.ok Examples.arpRequest) := by
  refine ⟨frame arpRequestFrame, (encodes_frame arpRequestFrame_sendable).1, by decide +kernel, ?_⟩
  obtain ⟨pad, -, dec⟩ := Eth.decode_of_encodes (encodes_frame arpRequestFrame_sendable).1
  refine ⟨Eth.received arpRequestFrame pad, dec, ?_⟩
  have wf : Arp.WellFormed Examples.arpRequest := by unfold Arp.WellFormed; decide
  show (match (Eth.received arpRequestFrame pad).client with
    | some (et, d) => if et = Eth.etherTypeArp then some (Arp.decode d) else none
    | none => none) = _
  rw [Eth.Frame.client_typed (data := Arp.bytes Examples.arpRequest ++ pad) rfl]
  simp only [ite_true, Arp.decode_bytes _ wf]

/-- RFC 4861 sections 4.1 and 6.3.7: the Router Solicitation a host with no
address sends from the unspecified address to all-routers. -/
theorem rs_encodes : Nd.Encodes Examples.soliciting .none .rs [] Examples.rsIp Examples.rsWire := by
  refine ⟨Examples.soliciting_wellFormed, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide +kernel, by simp, rfl, by decide, by decide, by decide, by decide, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · exact ⟨Or.inr ⟨by decide, by simp [Examples.soliciting]⟩, fun _ => rfl, rfl⟩

theorem router_wellFormed : Examples.router.WellFormed := by
  simp [Nd.Receiver.WellFormed, Examples.router]

/-- `ndEncode` writes that solicitation, and a router reading it with
`ndReceive` acts on it. -/
theorem rs_exchange :
    ndEncode Examples.soliciting .none .rs [] Examples.rsIp = some Examples.rsWire
    ∧ ndReceive Examples.router Examples.rsIp Examples.rsWire = .accept .rs [] := by
  constructor
  · simp only [ndEncode]
    rw [← rs_encodes.eq_build, ite_eq_left_of_eq_true _ _ (eq_true rs_encodes)]
  · simp only [ndReceive]
    decide +kernel

/-! ## Discarding does not meet the receive rule -/

/-- A router must act on a valid Router Solicitation: discarding it is not an
outcome `Nd.Receives` allows (RFC 4861 sections 6.1.1 and 6.2.6). -/
theorem router_must_take_rs :
    ¬ Nd.Receives Examples.router Examples.rsIp Examples.rsWire .discard :=
  Nd.Receives.not_discard (rs_encodes.valid router_wellFormed rfl) (by decide) (by decide)

end Link.Model


namespace Link.HostModel

open Nd Nd.Host

/-- Station X of RFC 826's example, and two neighbours. -/
def xMac : Eth.Mac := Examples.xMac
def yMac : Eth.Mac := Examples.yMac
def zMac : Eth.Mac := #v[2, 0, 0, 0, 0, 3]

/-- Their link-local addresses, from their MACs (RFC 2464 sections 4 and 5). -/
def xLl : Ip6 := linkLocalOf (interfaceIdentifier xMac)
def yLl : Ip6 := linkLocalOf (interfaceIdentifier yMac)
def zLl : Ip6 := linkLocalOf (interfaceIdentifier zMac)

/-! ### ARP (RFC 826, RFC 1122 section 2.3.2) -/

def station : Arp.Station := ⟨Arp.hrdEthernet, xMac.toList, [(Eth.etherTypeIPv4, Examples.xIp)]⟩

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

/-- Positive: the unicast poll of Y is a request X may send. -/
theorem arp_poll_sent :
    Arp.EthPollEncodes station tableAfter Eth.etherTypeIPv4 Examples.yIp xPollsY pollFrame
      (Model.frame pollFrame) :=
  ⟨rfl, ⟨Examples.xIp, by simp [station], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by unfold Arp.WellFormed; decide,
    ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (Model.encodes_frame (by decide +kernel)).1⟩

/-- Negative: a poll goes only to the hardware address the table holds for
the target; to Z's address it is no poll. -/
theorem arp_poll_elsewhere_refused (w : Bytes) :
    ¬ Arp.EthPollEncodes station tableAfter Eth.etherTypeIPv4 Examples.yIp xPollsY
      { pollFrame with dst := zMac } w := by
  rintro ⟨-, -, -, ⟨e, he, -, -, -, -, hdst, -⟩, -⟩
  simp [tableAfter] at he; subst he
  exact absurd hdst (by decide)

/-- Negative: nor is a request for Z, whose pair the table does not hold, a
poll. -/
theorem arp_poll_unknown_refused (r : Eth.Request) (w : Bytes) :
    ¬ Arp.EthPollEncodes station tableAfter Eth.etherTypeIPv4 zIp xAsksZ r w := by
  rintro ⟨-, -, -, ⟨e, he, -, hs, -⟩, -⟩
  simp [tableAfter] at he; subst he; simp [zIp, Examples.yIp] at hs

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

/-- Satisfiable: one run of station X meets every rule of `LinkHostRules` and
`LinkNdHost` that applies to it, at once, and does the work they ask for. X
answers Y's ARP request and broadcasts its own; tests `xLl` with one
solicitation and assigns it once unique; is in its groups; solicits routers
three times and concludes there are none; answers Y's valid Neighbor
Solicitation with the advertisement section 7.2.4 gives, which is a message
X may send; records Y's address; resolves Z with two solicitations and the
advertisement that answers them. -/
theorem host_run :
    -- RFC 826 and RFC 1122 section 2.3.2
    Arp.Receives station [] yAsks tableAfter (some xAnswers)
    ∧ Arp.EthReplyEncodes station ⟨true, true, true⟩ [] tableAfter yAsks xAnswers replyFrame
        (Model.frame replyFrame)
    ∧ Arp.EthRequestEncodes station tableAfter Eth.etherTypeIPv4 zIp xAsksZ requestFrame
        (Model.frame requestFrame)
    ∧ Arp.FlushOk [.timeout 60000] ∧ Arp.RequestSpacing [0, 1000]
    ∧ Arp.saveLatest 1 [(1 : Nat)] 2 = [2]
    -- RFC 4862 section 5.4
    ∧ NeedsDad 1 false = true ∧ DadTimes 1 retransTimerDefault 0 0 true [300]
    ∧ dadDone 1 retransTimerDefault 300 1300 ⟨1, 0⟩ = .unique
    ∧ Assigns [.pending, .unique] true
    -- RFC 4861 section 7.2.1
    ∧ Memberships [xLl] joined
    -- RFC 4861 section 6.3.7
    ∧ RsTimes 0 [500, 4500, 8500] [] ∧ NoRoutersAt [500, 4500, 8500] [] 9500
    -- RFC 4861 sections 7.2.3 and 7.2.4
    ∧ Valid receiverX nsIp nsWire ⟨.ns xLl, [interpret yLinkOpt]⟩
    ∧ Answers false xMac (fun _ => false) (fun _ => false) [(2000, yLl, solicitedNode xLl, xLl)]
        [(2000, naReply false xMac yLl (solicitedNode xLl) xLl false false false)]
    ∧ naReply false xMac yLl (solicitedNode xLl) xLl false false false
        = ⟨naIp.dst, false, true, true, xLl, some xMac⟩
    ∧ Encodes senderX (.answers nsIp nsWire) naBody [xLinkOpt] naIp naWire
    ∧ nsLearn yLl (some yMac) none = some ⟨.stale, some yMac, false⟩
    -- RFC 4861 sections 7.2.2 and 7.2.5
    ∧ nudStep none (.send false) = (some ⟨.incomplete, none, false⟩, [.multicastNs])
    ∧ NsSpacing retransTimerDefault [3000, 4000]
    ∧ naUpdate false true true (some zMac) (some ⟨.incomplete, none, false⟩)
        = (some ⟨.reachable, some zMac, false⟩, [.sendQueued])
    ∧ QueueCapacity 1
    -- RFC 4861 sections 6.3.2, 6.3.4 and 7.2.6
    ∧ ReachableTimeOk reachableTimeDefault 15000 ∧ RouterRetention 2
    ∧ UnsolicitedNaTimes retransTimerDefault []
    -- RFC 4861 sections 6.3.4 and 4.6.2, RFC 4862 section 5.5.3
    ∧ Encodes (Examples.advertiser 600) .none raBody [rLinkOpt, pio] raIp raWire
    ∧ ReceivesWithOnLink receiverX raIp raWire
        (.accept raBody [.sourceLinkAddr yMac.toList, .prefixInfo prefixInfo]) prefixAddr 64 none
        (some (.seconds 86400))
    ∧ raLearn (some yMac) none = some ⟨.stale, some yMac, true⟩
    ∧ routerUpdate 0 1800 none = some 1800000
    ∧ slaac 0 64 false prefixInfo none = .form prefixAddr 64 (some 86400000) (some 14400000)
    ∧ addressState 20000000 (some 86400000) (some 14400000) = .deprecated := by
  refine ⟨⟨_, arp_answers⟩, arp_reply_sent, arp_request_sent, ⟨by simp, by simp⟩, by simp [Arp.RequestSpacing],
    by decide, by decide, ?_, by decide, ?_, ?_, ?_, ?_, ns_valid, ?_, by decide, na_encodes, by decide,
    by decide, by simp [NsSpacing, retransTimerDefault], by decide, by simp [QueueCapacity],
    by simp [ReachableTimeOk, reachableTimeDefault], by simp [RouterRetention],
    by simp [UnsolicitedNaTimes, maxNeighborAdvertisement], ra_encodes, ra_received, by decide,
    by decide, by decide +kernel, by decide⟩
  · refine ⟨rfl, by decide, by decide, ?_, ?_⟩
    · intro t ht; simp at ht; subst ht; decide
    · intro i h; simp at h
  · exact ⟨fun _ => by decide, fun h => absurd h (by decide)⟩
  · refine ⟨by decide, fun a m => ?_⟩
    simp at m; subst m; simp [joined]
  · refine ⟨by decide, ?_, by decide, by simp⟩
    intro t ht; simp at ht; subst ht; decide
  · exact ⟨by decide, by simp, ⟨8500, rfl, rfl⟩⟩
  · refine ⟨id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    exact ⟨le_refl _, fun h => by simp at h, false, rfl⟩

/-- The same run, for the remaining rules of `LinkHostRules` and `LinkNdHost`:
X picks its own address as the source of its solicitations; selects and
rotates its one default router; leaves no group; keeps its variables when the
advertisement leaves them unspecified; receives the advertisement without
touching routes; follows a Redirect to Z; drops a router's destinations when
it goes; loops its own DAD solicitation back without a duplicate; refreshes
its autoconfigured address from a second advertisement; and resolves only
unicast next hops. -/
theorem host_run_rest :
    solicitationSource (· == xLl) xLl xLl
    ∧ SelectsRouter [Examples.routerLl]
        (fun a => if a = Examples.routerLl then some ⟨.stale, some yMac, true⟩ else none) Examples.routerLl
    ∧ RoundRobin [Examples.routerLl] [Examples.routerLl, Examples.routerLl]
    ∧ Leaves [xLl] joined joined
    ∧ raVariables ⟨1500, 64, reachableTimeDefault, 15000, retransTimerDefault⟩ 64 0 0 [] 1500 15000
        = ⟨1500, 64, reachableTimeDefault, 15000, retransTimerDefault⟩
    ∧ ReceivesWithRoutes receiverX raIp raWire
        (.accept raBody [.sourceLinkAddr yMac.toList, .prefixInfo prefixInfo]) () ()
    ∧ DestinationCache.redirect (fun _ => none) prefixAddr zLl prefixAddr = some zLl
    ∧ redirectLearn zLl prefixAddr (some zMac) none = some ⟨.stale, some zMac, true⟩
    ∧ DestinationCache.dropRouter (fun _ => some Examples.routerLl) Examples.routerLl prefixAddr = none
    ∧ dadOnNs true unspecified ⟨1, 0⟩ = (⟨1, 1⟩, .pending)
    ∧ TentativeAccepts false = true ∧ autoconfigureDefault = true
    ∧ slaac 1000 64 false prefixInfo (some ⟨prefixAddr, 64, some 86400000, some 14400000⟩)
        = .update (some 86401000) (some 14401000)
    ∧ resolvableHop zLl zLl = true ∧ resolvableHop zLl allNodes = false := by
  refine ⟨⟨by simp, fun _ => rfl⟩, ⟨by simp, fun _ => ⟨⟨.stale, some yMac, true⟩, by simp, by decide⟩⟩,
    ⟨by simp, fun i => ?_⟩, fun g a b => absurd a (by simp [b]), by decide, ⟨ra_received.1, ?_⟩,
    by simp [DestinationCache.redirect], by decide, by simp [DestinationCache.dropRouter], by decide, rfl, rfl,
    by decide +kernel, by decide, by decide⟩
  · rcases i with _ | _ | i <;> simp
  · intro h; cases h

/-! ### The do-nothing station does not meet the rules -/

/-- RFC 826: a station that answers nothing does not process Y's request. -/
theorem arp_must_answer (tbl : Arp.Table) : ¬ Arp.Receives station [] yAsks tbl none := by
  rintro ⟨⟨hln, pln, adds⟩, h⟩
  have answers : (Arp.receive station ⟨hln, pln, adds⟩ [] yAsks).2 = some xAnswers := by
    cases hln <;> cases pln <;> cases adds <;> decide
  rw [h] at answers
  cases answers

/-- RFC 4861 section 7.2.4: a node that sends nothing does not answer Y. -/
theorem nd_must_answer :
    ¬ Answers false xMac (fun _ => false) (fun _ => false) [(2000, yLl, solicitedNode xLl, xLl)] [] := by
  rintro ⟨f, -, -⟩
  exact Fin.elim0 (f ⟨0, by decide⟩)

/-- RFC 4861 section 7.2.2: a node with a packet for an unknown neighbor must
start address resolution. -/
theorem must_resolve : ¬ NudAllows none (.send false) (none, []) := by
  rintro (h | ⟨h, -⟩) <;> simp [nudStep] at h

/-- RFC 4862 section 5.4.2: a node that sends no solicitation does not test
an address. -/
theorem must_solicit : ¬ DadTimes 1 retransTimerDefault 0 0 true [] := fun h => by
  cases h.1

/-- RFC 4861 section 7.2.1: an interface in no group. -/
theorem must_join : ¬ Memberships [xLl] (fun _ => false) := fun h => by
  cases h.1

/-- RFC 1122 section 2.3.2.1: no flushing mechanism. -/
theorem must_flush : ¬ Arp.FlushOk [] := fun h => h.1 rfl

/-- RFC 4861 section 7.2.2: a queue that keeps no packet. -/
theorem must_queue : ¬ QueueCapacity 0 := by simp [QueueCapacity]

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

/-- IEEE 802.3 clause 4.2.4.1.1 a): every station recognizes some frame,
its own, so a station that takes no frame meets no recognition. -/
theorem must_recognize (r : Eth.Recognition) : ¬ ∀ dst, ¬ r.Recognizes dst :=
  fun h => h r.station r.recognizes_station

/-- RFC 1122 section 2.3.3: an IPv4 frame to X goes to IP; handing IP
nothing does not meet the rule. -/
theorem must_hand_up (data : Bytes) :
    ¬ Eth.HandsUp xRecognition ⟨xMac, yMac, none, .typed Eth.etherTypeIPv4 data⟩ none := by
  intro h
  have own : xRecognition.Recognizes xMac := xRecognition.recognizes_station
  have sent : ¬ Eth.OwnMulticast xRecognition ⟨xMac, yMac, none, .typed Eth.etherTypeIPv4 data⟩ := by
    rintro ⟨hs, -, -⟩
    exact absurd hs (show yMac ≠ xMac by decide)
  simp only [Eth.HandsUp, own, sent, not_false_eq_true, and_self, ↓reduceIte,
    Eth.HandsUpClient] at h
  cases h

/-- IEEE 802.3 clause 4.2.4.1.1: a frame to Y is not X's, and goes nowhere. -/
theorem frame_to_other (data : Bytes) (out : Option (StackBoundary.IpInput Bytes))
    (h : Eth.HandsUp xRecognition ⟨yMac, zMac, none, .typed Eth.etherTypeIPv4 data⟩ out) :
    out = none :=
  h.unrecognized x_recognizes.2.2.2

end Link.HostModel
