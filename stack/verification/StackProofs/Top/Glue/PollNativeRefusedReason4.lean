import StackProofs.Top.Glue.PollAnyIpV4Arrival
import StackProofs.Top.Glue.PollNativeOrderedRouter4
import StackProofs.Top.Glue.PollNativeErrorsCounted4
import IpLayer.Step.V4.Refused

/-! # Why a refused IPv4 datagram gets no error, and where its error goes

`RefusedMessage4` says of the message the native host owes about a datagram a transport handed
back: with none there is one of the reasons below, the limit on the rate of errors counts exactly
the ones owed, and one that is owed comes from the address the datagram was sent to, has at most the 576
octets every host takes (RFC 791 3.1), and goes to a first hop of its own path. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the host found of the datagram `p` before it gave it to a transport: sound, not of ICMP,
and from a source it takes datagrams from. -/
structure Handed4 (cfg : HostConfig) (p : List UInt8) : Prop where
  well_formed : WellFormed4 p
  clean : Clean4 p
  not_icmp : v4Protocol p ≠ 1
  source : validSource4InProfile cfg (source4 p) cfg.rejectOwnSource4 = true

/-- The message `owe` about the refused datagram `p`, which came as `link`, at the host `cfg` in
the state `q`; `before` and `after` are the limit on the rate of errors. -/
structure RefusedMessage4 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (q : Whole.State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
    (before after : icmp.Limit) (owe : List StackBoundary.Frame) : Prop where
  silent : owe = [] → Handed4 cfg p → ∀ past, ErrorsCounted before now past →
    (Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
        ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩ ∨
      (errorContext4 cfg cfg.upper4).host.directedBroadcast (addr4 (destination4 p))) ∨
    cfg.local4 (destination4 p) = false ∨
    link = .multicast ∨
    ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond ((past ++ [now]).map (· / ipChoices.tickMs)) ∨
    q.ring ≤ q.owed.length ∨
    ¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 q.paths now ⟨false, destination4 p, source4 p, 0⟩ hop
  counted : ∀ past, ErrorsCounted before now past →
    ErrorsCounted after now (match owe with | [] => past | _ :: _ => past ++ [now])
  routed : ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧
    OrderedFirstHopWithStatic cfg r4 r6 q.paths now (Whole.key4 f.bytes) f.nextHop
  from_ : ∀ f ∈ owe, source4 f.bytes = destination4 p ∧ f.bytes.length ≤ 576

/-- The call that answers a refused datagram counts the error it owes, among events that owe none. -/
theorem RefusedMessage4.counts {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {q : Whole.State} {before now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    {limit limit' : icmp.Limit} {owe : List StackBoundary.Frame} {pre tail : List IpNativeRoutedEv}
    {why : HandBack} {t : U64} {address : TakenAddress}
    (message : RefusedMessage4 cfg r4 r6 q now p link limit limit' owe) (le : before ≤ now)
    (quietPre : errorTimes4 pre = []) (quietTail : errorTimes4 tail = []) (past : List Nat)
    (counted : ErrorsCounted limit before past) :
    ErrorsCounted limit' now
      (past ++ errorTimes4 (pre ++ [arrivalEv4 (.handBack4 now p link why owe) t address none] ++ tail)) := by
  have after := message.counted past (counted.later le)
  rw [errorTimes4_append, errorTimes4_append, quietPre, quietTail, List.nil_append, List.append_nil, errorTimes4,
    List.filterMap_cons, errorTime4_arrivalEv4]
  cases owe with
  | nil => simpa [errorOf4] using after
  | cons _ _ => simpa [errorOf4] using after

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
  {q : Whole.State}

/-- When no error may go to the source, the rules forbid one, the frame was to a group, or the host
no longer has the address the datagram was sent to. -/
theorem refused4_not_allowed (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) {p : Slice U8}
    {h : fictionet_proto_ip.ipv4.Header} (info : TakenPost p h) {cast : fictionet_interface_packets.LinkCast}
    {class_ : v4.Cast4} {top24 top28 : U32} (top24Is : top24.val = h.source.val / 2 ^ 24)
    (top28Is : top28.val = h.source.val / 2 ^ 28)
    (ours : class_ = .Ours ↔ Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf cast) ∧
      (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = true ∧ cast ≠ .Broadcast)
    (no : mayReport4Bool class_ cast top24 top28 = false)
    (handed : Handed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)) :
    let cfg := hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)
    Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
        ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 cfg (destination4 (wire p.val))⟩ ∨
      cfg.local4 (destination4 (wire p.val)) = false ∨ castOf cast = .multicast := by
  intro cfg
  cases cast with
  | Broadcast => exact .inl (by unfold Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast; simp [castOf])
  | Multicast => exact .inr (.inr rfl)
  | Unicast =>
  cases own : cfg.local4 (destination4 (wire p.val)) with
  | false => exact .inr (.inl rfl)
  | true =>
  have long : 20 ≤ (wire p.val).length := handed.well_formed.1
  obtain ⟨_, _, _, notLoop⟩ := hostTaking4_local inv long own
  have word : wireDestination4 (wire p.val) = h.destination := word4_of info.destination_eq
  have octets : destination4 (wire p.val) = natBytes 4 (wireDestination4 (wire p.val)).val :=
    slice4_word (by omega) (by rw [word]; exact info.destination_eq)
  have destined : destined4 cfg (destination4 (wire p.val)) = true := by
    unfold destined4
    rw [own, octets, Bool.true_or, Bool.true_or, Bool.and_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      loopback4_natBytes]
    exact notLoop
  have isOurs := ours.mpr ⟨⟨destined, handed.source, fun no => by cases no⟩, own, fun no => by cases no⟩
  subst isOurs
  have header := datagram4_header_eq (wire p.val) handed.well_formed
  have source : (BitVec.ofNat 32 (v4Src (datagram4 (wire p.val)))).toNat = h.source.val := by
    rw [header.src, ← info.source_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt h.source)]
  have either : top24 = 0#u32 ∨ top28 = 15#u32 := by
    by_contra both
    push Not at both
    simp [mayReport4Bool, both.1, both.2] at no
  left
  unfold Icmp4ErrorForbidden
  rcases either with zero | classE
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold v4IsThisNetwork
    rw [source, ← top24Is, zero]
    rfl
  · by_cases all : v4IsLimitedBroadcast (BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl all))))))))))
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨?_, all⟩)))))))))))
      rw [source, ← top28Is, classE]
      rfl

#print axioms RefusedMessage4.counts
#print axioms refused4_not_allowed

end StackGlue.Poll
