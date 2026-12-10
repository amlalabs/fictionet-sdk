import LinkLayer.Effect.Advance
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Client
import LinkLayer.Effect.EthernetDecode
import LinkLayer.Lemmas.Driven.EtherTypes
import LinkLayer.Lemmas.Eth.Arrive

/-! # A unicast IPv4 frame to this station (bridge L4)

`Stack::deliver_frame_eth` hands a unicast IPv4 frame addressed to the
link straight to IP, without calling the link, when it is 60 to 1996
octets long and within the receive limit (1996 octets is never more than
the link's `longest_frame`, on a device MTU of at most 65535 octets, the
most `Link::new` takes) (IEEE 802.3 4.2.4.2.2: a shorter
frame is the link's to pad or drop). That is what the link's `arrive`
does with it at a time that does not move its clock (the stack's
`Own.link_clock`): the octets after the 14-octet header go up as a
unicast IPv4 packet (RFC 894), and nothing in the link changes.
`arrive_unicast_ipv4` states it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkDriven

/-- `advance` to a time no later than the link's clock changes nothing. -/
theorem advance_behind (s : ArrayLink) (now : U64) (behind : (callNow now).val ≤ s.now.val) :
    Link.advance Mem s now = ok s := by
  rw [LinkEffect.advance_eq]
  unfold LinkEffect.advancedLink LinkEffect.advancedNow
  have notAfter : ¬ callNow now > s.now := by
    intro after
    have : s.now.val < (callNow now).val := after
    omega
  simp only [notAfter, ↓reduceIte]

/-- The first six octets of a frame that match six octets one by one are
those six octets. -/
private theorem six_octets {l x : List U8} (hx : x.length = 6) (same : ∀ i < 6, l[i]! = x[i]!) :
    [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!] = x := by
  rcases x with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, x⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hx
  rw [same 0 (by omega), same 1 (by omega), same 2 (by omega), same 3 (by omega), same 4 (by omega),
    same 5 (by omega)]
  rfl

/-- The octets of a frame after its 14-octet header. -/
private theorem after_header (sl : Slice U8) (long : 60 ≤ sl.length) :
    ∃ sub : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
        { start := 14#usize, «end» := Slice.len sl } = ok sub ∧ sub.val = sl.val.drop 14 := by
  obtain ⟨sub, slice, subVal⟩ := LinkLayerEthArrive.eth_slice_range_spec sl 14#usize
    (Slice.len sl) (by scalar_tac) (by scalar_tac)
  refine ⟨sub, slice, ?_⟩
  rw [subVal]
  apply List.take_of_length_le
  simp only [List.length_drop]
  scalar_tac

/-- The two octets `0x08 0x00` read as the type field: IPv4. -/
private theorem type_ipv4 (sl : Slice U8) (b12 : sl.val[12]! = 8#u8) (b13 : sl.val[13]! = 0#u8) :
    LinkEffect.typeField sl = IPV4 := by
  apply UScalar.eq_of_val_eq
  rw [LinkPz.num16_val]
  simp only [LinkEthRead.headerValue, Std.Array.make, b12, b13]
  unfold IPV4
  rfl

/-- **L4.** A unicast IPv4 frame of 60 to 1996 octets to the link's
address, within the receive limit, at a time that does not move the
link's clock, on a device MTU of at most 65535 octets (what `Link::new`
takes): `arrive` hands the octets after the header up as a unicast IPv4
packet and leaves the link as it was. -/
theorem arrive_unicast_ipv4 (s : ArrayLink) (eth : s.medium = .Ethernet)
    (mtu : s.device_mtu.val ≤ 65535) (now : U64)
    (behind : (callNow now).val ≤ s.now.val) (below : fictionet_interface_frames.Wire (Slice U8))
    (long : 60 ≤ below.bytes.length) (short : below.bytes.length ≤ 1996)
    (fits : ¬ Slice.len below.bytes > s.receive_limit)
    (ours : ∀ i < 6, below.bytes.val[i]! = s.address.val[i]!)
    (unicast : (below.bytes.val[0]!).val % 2 = 0)
    (b12 : below.bytes.val[12]! = 8#u8) (b13 : below.bytes.val[13]! = 0#u8) :
    ∃ sub : Slice U8, sub.val = below.bytes.val.drop 14 ∧
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Mem s now below = ok (.Up (.Packet (.Ipv4 sub .Unicast)), s) := by
  have len : below.bytes.val.length = below.bytes.length := rfl
  -- the clock: `advance` at the call's time changes nothing
  have same : ({ s with medium := .Ethernet } : ArrayLink) = s := by
    cases s; simp only at eth ⊢; rw [eth]
  have adv : Link.advance Mem { s with medium := .Ethernet } (callNow now) = ok s := by
    rw [same]
    apply advance_behind
    rw [callNow_callNow]
    exact behind
  -- the frame: untagged, of type IPv4
  have kind := type_ipv4 below.bytes b12 b13
  obtain ⟨lng, hlong, -⟩ := LinkEffect.longest_frame_ok Mem s mtu
  have hlng := LinkEffect.longest_frame_envelope Mem s hlong
  have dec := LinkEffect.decode_up_to_untagged_typed below.bytes lng (by omega) (by omega)
    (by rw [kind, ipv4_val]; omega)
    (by
      rw [kind]
      intro e
      have v := congrArg UScalar.val e
      rw [ipv4_val, show (33024#u16).val = 33024 from rfl] at v
      omega)
  -- its destination is the link's address, a unicast one
  have dest : (LinkEthRead.headerValue below.bytes.val).destination.val = s.address.val :=
    six_octets s.address.property ours
  obtain ⟨cast, castRun, castIs⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.cast_of_spec (LinkEthRead.headerValue below.bytes.val).destination)
  have castUnicast : cast = .Unicast := by
    have first : ((LinkEthRead.headerValue below.bytes.val).destination.val.getD 0 0#u8).val % 2 = 0 := by
      simpa [LinkEthRead.headerValue, Std.Array.make] using unicast
    have notBroadcast : (LinkEthRead.headerValue below.bytes.val).destination.val ≠ BROADCAST.val := by
      intro e
      rw [e] at first
      simp [BROADCAST, Array.repeat] at first
    rw [castIs]
    simp only [notBroadcast, first, ↓reduceIte, Nat.zero_ne_one]
  subst castUnicast
  have neq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      (LinkEthRead.headerValue below.bytes.val).destination s.address = ok false := by
    rw [LinkStationSend.array_ne, dest]
    simp
  -- the payload: the octets after the header
  obtain ⟨sub, slice, subDrop⟩ := after_header below.bytes long
  -- the link's client: an IPv4 packet goes up, nothing changed
  obtain ⟨sent, sentRun, sentIff⟩ := LinkLayerEthArrive.sent_here_spec s
    (LinkEthRead.headerValue below.bytes.val).source (LinkEffect.typeField below.bytes) .Unicast
  have notSent : sent = false := by
    cases sent
    · rfl
    · exact absurd ((sentIff.mp rfl).1) (by simp)
  subst notSent
  obtain ⟨o, inputPost⟩ := LinkLayerEthArrive.input_of_spec (LinkEffect.typeField below.bytes) .Unicast sub
  have input := inputPost.run
  rw [inputPost.ipv4 kind] at input
  have notV6 : LinkEffect.typeField below.bytes ≠ IPV6 := by
    rw [kind]
    intro e
    have v := congrArg UScalar.val e
    rw [ipv4_val, ipv6_val] at v
    omega
  have client := LinkEffect.client_of_run Mem (.up sentRun input notV6)
  refine ⟨sub, subDrop, LinkEffect.arrive_of_run Mem s now below _
    (.eth (call_time_eq now) eth adv fits (.client (LinkEffect.decodeAt_of hlong dec) rfl castRun neq rfl rfl slice client))⟩

end LinkDriven
