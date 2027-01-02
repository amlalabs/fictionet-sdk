import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Error4.Response
import IpLayer.Top.ErrorRate
import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Routed.Reads

/-! # Why a refused IPv4 datagram gets no error, and where its error goes

`RefusedMessage4` says of the message the host owes about a datagram that a transport handed
back: with none there is one of the reasons below, the limit on the rate of errors counts exactly
the ones owed that leave the host, and one that is owed comes from the address the datagram was sent to, has at most the 576
octets every host takes (RFC 791 3.1), and goes to a first hop of its own path. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- What the host found of the datagram `p` before it gave it to a transport: sound, not of ICMP,
and from a source it takes datagrams from. -/
structure Handed4 (cfg : HostConfig) (p : List UInt8) : Prop where
  well_formed : WellFormed4 p
  clean : Clean4 p
  not_icmp : v4Protocol p ≠ 1
  source : validSource4InProfile cfg (source4 p) cfg.rejectOwnSource4 = true

/-- What the host accepted is, cut to its length, what the rules let it answer for. -/
theorem handed4_of_accepted {cfg : HostConfig} {p : List UInt8} {link : StackBoundary.LinkCast}
    (well_formed : WellFormed4 p) (clean : Clean4 p) (other : v4Protocol p ≠ 1) (addressed : Addressed4 cfg p link) :
    Handed4 cfg (datagram4 p) := by
  have header := datagram4_header_eq p well_formed
  exact ⟨header.well_formed, header.clean clean, by rw [header.protocol]; exact other,
    by rw [header.source_bytes]; exact addressed.2.1⟩

/-- Why no error goes about the refused datagram `p`, which came as `link`, or from the host itself when `own`: the rules forbid one,
the host `cfg` no longer has its destination, it came to a group, the errors sent at the times `past` leave no room for one, the
queue is full, or there is no way back to the source. -/
def NoErrorBack4 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : Whole.State) (now : Nat)
    (p : List UInt8) (link : StackBoundary.LinkCast) (own : Bool) (past : List Nat) : Prop :=
  (Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
      ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩ ∨
    (errorContext4 cfg cfg.upper4).host.directedBroadcast (addr4 (destination4 p))) ∨
  cfg.local4 (destination4 p) = false ∨
  link = .multicast ∨
  (own = false ∧ ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond ((past ++ [now]).map (· / ipChoices.tickMs))) ∨
  q.ring ≤ q.messages ∨
  ¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 q.paths now ⟨false, destination4 p, source4 p, 0⟩ hop

/-- The message `owe` about the refused datagram `p`, which came as `link`, or from the host itself when `own`,
at the host `cfg` in the state `q`; `before` and `after` are the limit on the rate of errors. -/
structure RefusedMessage4 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (q : Whole.State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (own : Bool)
    (before after : icmp.Limit) (owe : List StackBoundary.Frame) : Prop where
  silent : owe = [] → Handed4 cfg p → ∀ past, ErrorsCounted before now past → NoErrorBack4 cfg r4 r6 q now p link own past
  counted : ∀ past, ErrorsCounted before now past →
    ErrorsCounted after now (match owe with | [] => past | _ :: _ => if own then past else past ++ [now])
  /-- One that stays in the host leaves the limit alone. -/
  still : own = true → after = before
  routed : ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧
    OrderedFirstHopWithStatic cfg r4 r6 q.paths now (Whole.key4 f.bytes) f.nextHop
  from_ : ∀ f ∈ owe, source4 f.bytes = destination4 p ∧ f.bytes.length ≤ 576
  one : owe.length ≤ 1
  /-- Only a datagram with a whole header gets one. -/
  long : owe ≠ [] → 20 ≤ p.length

/-- When no error may go to the source, the rules forbid one, the frame was to a group, or the host
no longer has the address the datagram was sent to. -/
theorem refused4_not_allowed {cfg : HostConfig} {e4 : List Cidr4} {p : Slice U8}
    {h : fictionet_proto_ip.ipv4.Header} (info : TakenPost p h) {cast : fictionet_interface_packets.LinkCast}
    {class_ : v4.Cast4}
    (ours : class_ = .Ours ↔ Addressed4 cfg (wire p.val) (castOf cast) ∧
      cfg.local4 (destination4 (wire p.val)) = true ∧ cast ≠ .Broadcast)
    (single : cfg.local4 (destination4 (wire p.val)) = true → SingleHost4 e4 h.destination)
    (no : ¬ (class_ = .Ours ∧ cast = .Unicast ∧ h.source.val / 2 ^ 24 ≠ 0 ∧ h.source.val / 2 ^ 28 ≠ 15))
    (handed : Handed4 cfg (wire p.val)) :
    Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
        ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 cfg (destination4 (wire p.val))⟩ ∨
      cfg.local4 (destination4 (wire p.val)) = false ∨ castOf cast = .multicast := by
  cases cast with
  | Broadcast => exact .inl (by unfold Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast; simp [castOf])
  | Multicast => exact .inr (.inr rfl)
  | Unicast =>
  cases own : cfg.local4 (destination4 (wire p.val)) with
  | false => exact .inr (.inl rfl)
  | true =>
  have long : 20 ≤ (wire p.val).length := handed.well_formed.1
  have octets : destination4 (wire p.val) = natBytes 4 h.destination.val := slice4_word (by omega) info.destination_eq
  have destined : destined4 cfg (destination4 (wire p.val)) = true := by
    unfold destined4
    rw [own, octets, Bool.true_or, Bool.true_or, Bool.and_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      loopback4_natBytes]
    exact (single own).notLoop
  have isOurs := ours.mpr ⟨⟨destined, handed.source, fun no => by cases no⟩, own, fun no => by cases no⟩
  have header := datagram4_header_eq (wire p.val) handed.well_formed
  have source : (BitVec.ofNat 32 (v4Src (datagram4 (wire p.val)))).toNat = h.source.val := by
    rw [header.src, ← info.source_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt h.source)]
  have either : h.source.val / 2 ^ 24 = 0 ∨ h.source.val / 2 ^ 28 = 15 := by
    by_contra both
    push Not at both
    exact no ⟨isOurs, rfl, both⟩
  left
  unfold Icmp4ErrorForbidden
  rcases either with zero | classE
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold v4IsThisNetwork
    rwa [source]
  · by_cases all : v4IsLimitedBroadcast (BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl all))))))))))
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨?_, all⟩)))))))))))
      rwa [source]

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The next hop of the error about a datagram from `source` to `destination`: the source itself when the host sent the
datagram to itself (`own`), else the host's next hop on the way there. -/
def errorHop4 (own : Bool) (view : IpAdmissionView) (clock : U64) (destination source : U32) : Option U32 :=
  if own then some source else view.nextHop4 clock destination source 0#u8

/-- The rules have the first hops for the error about `p` that the host finds. -/
def HopsBack4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (cfg : HostConfig) (now : U64)
    (own : Bool) (p : Slice U8) : Prop :=
  ∀ h, TakenPost p h → cfg.local4 (destination4 (wire p.val)) = true → ∀ hop,
    OrderedFirstHopWithStatic cfg r4 r6 q.paths now.val ⟨false, destination4 (wire p.val), source4 (wire p.val), 0⟩ hop ↔
      ∃ next, errorHop4 own (hostView c e4 e6 r4 r6 s.host) s.host.now h.destination h.source = some next ∧
        hop = natBytes 4 next.val

end IpLayerTop
