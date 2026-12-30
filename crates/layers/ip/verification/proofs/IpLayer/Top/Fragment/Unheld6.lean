import IpLayer.Lemmas.V6.Reasm.Made6
import IpLayer.Lemmas.V6.Reasm.MadeFragment6
import IpLayer.Top.Fragment.Arrive6Shows
import IpLayer.Top.Fragment.EndsEcho6
import IpLayer.Top.Fragment.EndsWrong6

/-! # The packet put together from fragments is not for a transport

`HeldAt.unheld`: the reassembly ends, or the packet is a fragment itself. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {now : U64} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {stx sty : IpEvolvedState}
  {k : Key} {entry : Reassembly} {tables : HostConfig} {r r1 free : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {i : Usize} {others : List (Key × Reassembly)} {slot : reasm.Slot} {made : Slice U8}
  {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}

/-- The destination of the packet is an address of the machine. -/
private theorem _root_.IpLayerV6.Packet6.to_ {cast : fictionet_interface_packets.LinkCast}
    (packet : IpLayerV6.Packet6 k entry cast made) : ∃ destination : U128,
      destination6 (wire made.val) = natBytes 16 destination.val :=
  ⟨⟨_⟩, (natBytes_destination6 (by simpa [wire_length] using packet.long)).symm⟩

variable (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h { s with reasm := free } sty)
  (again : callNow now = now) (clock : s.host.now = now) (aged : sty.q.aged = now.val)
  (into : Made6 mem tables r i k others slot true made r1) (packet : IpLayerV6.Packet6 k entry slot.cast made)
  (frees : reasm.Reassembly.free mem r1 i = ok free) (reads : v6.held slot.cast made = ok none)
  (addressed : Addressed6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val))
include held at_ clock aged into packet frees reads addressed

/-- The packet can not be read, or it is one of IPsec. -/
private theorem HeldAt.unread
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes made = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) :
    ∃ s', v6.reassembled mem { s with reasm := r } now i = ok ((.Done, none), s') ∧
      Ended6 mem c₀ h now (sty.takenFor6 c₀ now (wire made.val)) stx sty { s with reasm := free } s' := by
  obtain ⟨_, to_⟩ := packet.to_
  have posed := IpEffect.problem_of_eq decoded
  cases problem : IpEffect.problemOf decoded with
  | none =>
    rw [problem] at posed
    have unread := fun formed => wrong_not_walked (c := h.config) (e4 := h.addresses4) (e6 := h.addresses6)
      (g4 := h.groups4) (g6 := h.groups6) decode ipsec formed
    refine ⟨_, into.silent reads decode posed (fun header read => .inl (ipsec header read)) frees,
      held.silent at_ clock aged packet.completes to_ (fun _ _ accepted => ?_) (fun position fragment => ?_)
        ((quiet_error6 decode ipsec posed).imp_right fun ⟨e, _, stops, allowed, known⟩ => ⟨e, stops, allowed _, known⟩)⟩
    · exact (unread accepted.1).1 _ _ (accepted6_taking.mp accepted).2.2
    · obtain ⟨formed, _, ⟨field, walk⟩, _⟩ := fragment
      rw [walkFrom_taking] at walk
      exact (unread formed).2 posed position field walk
  | some problem_ =>
    rw [problem] at posed
    obtain ⟨host, reports, ends⟩ := held.wrong at_ clock aged packet.completes packet.long packet.version to_ addressed
      decode ipsec posed
    exact ⟨_, into.wrong reads decode posed reports frees, ends⟩

include again in
/-- **The reassembly ends with the packet `made`, or the packet is a fragment itself.** -/
theorem HeldAt.unheld :
    (∃ s', v6.reassembled mem { s with reasm := r } now i = ok ((.Done, none), s') ∧
      Ended6 mem c₀ h now (sty.takenFor6 c₀ now (wire made.val)) stx sty { s with reasm := free } s') ∨
    ∃ header offset, V6MadeFragment mem (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val)))
      { s with reasm := r } now i k entry r1 free slot.cast made header offset := by
  obtain ⟨_, to_⟩ := packet.to_
  obtain ⟨_, reads', said⟩ := v6_held_taking (c := h.config) (taken := sty.takenFor6 c₀ now (wire made.val))
    (configOk_withTaken6 at_.inv.cfgOk takenFor6_unicast) rfl slot.cast made addressed
  cases Library.ok_inj (reads'.symm.trans reads)
  obtain ⟨transport, message⟩ := said (by rw [packet.limit]; exact packet.short.trans (by scalar_tac))
  obtain ⟨decoded, decode, -⟩ := ok_of_spec
    (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper made)
  have unread := held.unread at_ clock aged into packet frees reads addressed decode
  cases decoded with
  | Err => exact .inl (unread nofun)
  | Ok header =>
  obtain ⟨formed, limit, -, source, destination, jumbo, ends⟩ := decode6_readback made header decode
  have posed := IpEffect.problem_of_eq (.Ok header)
  cases tail : header.tail with
  | Ipsec protocol offset => exact .inl (unread fun _ read => by cases read; exact ⟨_, _, tail⟩)
  | NoNext offset =>
    rw [tail] at ends
    simp only [IpEffect.problemOf, tail] at posed
    have walk : walked (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val) = .noNext := by
      rw [walked, walkFrom_taking]
      exact (walkChain_to_walkFrom h.config h.addresses4 h.addresses6 h.groups4 h.groups6 (wire made.val)
        formed.2.2 jumbo formed.1 formed.2.1 (decode6_option_limit made header decode)).no_next _ ends
    refine .inl ⟨_, into.silent reads decode posed (fun _ read => by cases read; exact .inr ⟨_, tail⟩) frees,
      held.silent at_ clock aged packet.completes to_ (fun _ _ accepted => ?_) (fun _ fragment => ?_)
        (.inl (.inr (.inr (.inr (.inr (.inl walk))))))⟩
    · cases walk.symm.trans accepted.2.2
    · obtain ⟨_, other⟩ := fragment.2.2.1
      cases walk.symm.trans other
  | Upper protocol offset =>
    rw [tail] at ends
    simp only [IpEffect.problemOf, tail] at posed
    have accepted : Accepted6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val)
        protocol.val offset.val :=
      accepted6_taking.mpr ⟨formed, addressed, walked_of_decode (c := h.config) (e4 := h.addresses4)
        (e6 := h.addresses6) (g4 := h.groups4) (g6 := h.groups6) decode tail⟩
    by_cases icmp : protocol = 58#u8
    swap
    · exact absurd (upper6_for_transport ends accepted fun same => icmp (UScalar.eq_of_val_eq same)) transport
    subst icmp
    obtain ⟨host, answers, last⟩ := held.message at_ again clock aged packet.completes
      (.of_decode decode tail (by rw [limit, packet.limit]; exact packet.short.trans (by scalar_tac))) accepted
      (message _ accepted)
    exact .inl ⟨_, into.message reads decode posed rfl tail answers frees, last⟩
  | Fragment offset =>
    simp only [IpEffect.problemOf, tail] at posed
    exact .inr ⟨header, offset, {
      run := into.fragment reads decode posed rfl tail
      wf := into.wf
      inside := into.inside
      used := into.used
      not_held := into.not_held
      unit := into.unit
      freed := frees
      decoded := decode
      tail
      long := packet.long
      version := packet.version
      addressed
      source
      destination
      completes := packet.completes }⟩

end IpLayerTop
