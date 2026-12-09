import CallTime
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.ArriveIp
import LinkLayer.Effect.Header
import LinkLayer.Effect.Wrap

/-! # Bridge L5: the link on a bare IP medium

On `Medium::Ip` the fused stack hands IPv4 packets to IP without calling
the link (`Stack::deliver_frame_ip`), and asks `supports_family` and IP's
header without the link's (`tx_ip_header`). These are the link's own
answers there:

* `arrive` is `arrive_ip` and changes nothing, not even the clock: a packet
  over the receive limit, an empty one, or one of another version than 4 or
  6 is taken and dropped (`Done`); an IPv4 packet goes up whole as unicast;
* `header` is `Now` with an empty header exactly when the family is
  supported and the datagram fits the MTU, and otherwise refuses it for
  good, never `Later`;
* `wrap` writes nothing and changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkDriven

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The header a bare IP link answers: nothing in front, no least length. -/
def bareHeader : fictionet_core.layer.Header fictionet_interface_frames.Device :=
  { len := 0#usize, requested := (), least := 0#usize }

/-- **L5, `arrive`.** On a bare IP medium `arrive` answers by `arrive_ip`
and leaves the link as it was. -/
theorem arrive_bare (s : Link M A N O N6 R6 D6 Ow OU) (ip : s.medium = .Ip) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem s now below =
      ok (if Slice.len below.bytes > s.receive_limit then .Done
          else LinkEffect.bareAnswer below.bytes (decide (s.device_mtu < nd.MIN_LINK_MTU)), s) := by
  have same : ({ s with medium := .Ip } : Link M A N O N6 R6 D6 Ow OU) = s := by
    cases s; simp only at ip ⊢; rw [ip]
  by_cases over : Slice.len below.bytes > s.receive_limit
  · rw [ite_eq_left_of_eq_true _ _ (eq_true over)]
    have run := LinkEffect.arrive_of_run mem s now below _
      (.overLimitIp (Machines.call_time_eq now) ip over)
    rwa [same] at run
  · rw [ite_eq_right_of_eq_false _ _ (eq_false over)]
    have run := LinkEffect.arrive_of_run mem s now below _
      (.ip (Machines.call_time_eq now) ip over (LinkEffect.arrive_ip_answer _ _))
    rwa [same] at run

/-- An IPv4 packet within the receive limit goes up whole, as unicast. -/
theorem arrive_bare_v4 (s : Link M A N O N6 R6 D6 Ow OU) (ip : s.medium = .Ip) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) {b0 : U8} {rest : List U8}
    (bytes : below.bytes.val = b0 :: rest) (v4 : b0.val / 16 = 4)
    (fits : ¬ Slice.len below.bytes > s.receive_limit) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem s now below = ok (.Up (.Packet (.Ipv4 below.bytes .Unicast)), s) := by
  rw [arrive_bare mem s ip, ite_eq_right_of_eq_false _ _ (eq_false fits)]
  simp [LinkEffect.bareAnswer, bytes, v4]

/-- An empty packet, one over the receive limit, or one of a version other
than 4 or 6 is dropped, the link unchanged. -/
theorem arrive_bare_done (s : Link M A N O N6 R6 D6 Ow OU) (ip : s.medium = .Ip) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (dropped : below.bytes.val = [] ∨ Slice.len below.bytes > s.receive_limit ∨
      ∃ b0 rest, below.bytes.val = b0 :: rest ∧ b0.val / 16 ≠ 4 ∧ b0.val / 16 ≠ 6) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem s now below = ok (.Done, s) := by
  rw [arrive_bare mem s ip]
  by_cases over : Slice.len below.bytes > s.receive_limit
  · rw [ite_eq_left_of_eq_true _ _ (eq_true over)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false over)]
    rcases dropped with empty | over' | ⟨b0, rest, bytes, n4, n6⟩
    · simp [LinkEffect.bareAnswer, empty]
    · exact absurd over' over
    · simp [LinkEffect.bareAnswer, bytes, n4, n6]

/-- **L5, `header`.** On a bare IP medium `header` answers the empty header
when the family is supported and the datagram fits, refuses an unsupported
family as `LocalNetwork` and a datagram over the MTU as `TooLarge`. -/
theorem header_bare (s : Link M A N O N6 R6 D6 Ow OU) (ip : s.medium = .Ip)
    (rq : fictionet_interface_packets.Frame U32) {sup fits : Bool}
    (supports : Link.supports_family mem s rq.next_hop = ok sup)
    (fitsMtu : Link.fits_mtu mem s rq = ok fits) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (if sup then (if fits then .Now bareHeader else .Never .TooLarge)
          else .Never .LocalNetwork) := by
  apply (LinkEffect.header_effect mem s rq _).mpr
  rw [LinkEffect.fits_mtu_eq, ok.injEq] at fitsMtu
  cases sup with
  | false =>
    have dis : LinkEffect.v6DisabledHop s rq.next_hop := by
      rw [LinkEffect.supports_family_eq, ok.injEq] at supports
      cases hop : rq.next_hop with
      | V4 a => rw [hop] at supports; simp at supports
      | V6 a =>
        rw [hop] at supports
        exact ⟨⟨a, rfl⟩, by simpa using supports⟩
    exact .disabledV6 dis
  | true =>
    have enabled : ¬ LinkEffect.v6DisabledHop s rq.next_hop := by
      intro dis
      rw [LinkEffect.unsupported_family mem s rq.next_hop dis] at supports
      simp at supports
    cases fits with
    | false =>
      have big : rq.bytes > LinkEffect.sendMtu s rq.next_hop := by
        have := of_decide_eq_false fitsMtu
        exact lt_of_not_ge this
      exact .tooLarge enabled big
    | true =>
      have small : ¬ rq.bytes > LinkEffect.sendMtu s rq.next_hop := by
        have := of_decide_eq_true fitsMtu
        exact not_lt_of_ge this
      exact .bare enabled small ip

/-- On a bare IP medium `header` is `Now` with the empty header exactly when
`supports_family` and `fits_mtu` both hold. -/
theorem header_bare_iff (s : Link M A N O N6 R6 D6 Ow OU) (ip : s.medium = .Ip)
    (rq : fictionet_interface_packets.Frame U32) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
        ok (.Now bareHeader) ↔
      Link.supports_family mem s rq.next_hop = ok true ∧ Link.fits_mtu mem s rq = ok true := by
  obtain ⟨sup, supports⟩ : ∃ sup, Link.supports_family mem s rq.next_hop = ok sup :=
    ⟨_, LinkEffect.supports_family_eq mem s rq.next_hop⟩
  obtain ⟨fits, fitsMtu⟩ : ∃ fits, Link.fits_mtu mem s rq = ok fits :=
    ⟨_, LinkEffect.fits_mtu_eq mem s rq⟩
  rw [header_bare mem s ip rq supports fitsMtu, supports, fitsMtu]
  cases sup <;> cases fits <;> simp

/-- **L5, `wrap`.** On a bare IP medium `wrap` writes nothing and changes
nothing. -/
theorem wrap_bare (s : Link M A N O N6 R6 D6 Ow OU) (ip : s.medium = .Ip) (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now rq out =
      ok (s, out) :=
  LinkEffect.wrap_ip mem s ip now rq out

end LinkDriven
