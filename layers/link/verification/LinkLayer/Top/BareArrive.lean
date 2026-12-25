import CallTime
import LinkLayer.Effect.ArriveIp

/-! # What `Link::arrive` does on bare IP

On the bare IP medium `Link::arrive` leaves the link unchanged, drops any frame longer than
`receive_limit`, and hands up the whole frame as unicast IPv4 when its first nibble is 4 or as
unicast IPv6 when its first nibble is 6 and `device_mtu` is at least 1280, dropping every other
frame. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

/-- On bare IP, `Link::arrive` leaves the link unchanged, drops frames longer than `receive_limit`,
and hands up the whole frame as unicast IPv4 when its first nibble is 4 or as unicast IPv6 when
its first nibble is 6 and `device_mtu` is at least 1280, dropping every other frame. -/
theorem bare_arrive_eq {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {link : Link M A N O N6 R6 D6 Ow OU} (bare : link.medium = .Ip) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem link now below =
      ok (if below.bytes.length ≤ link.receive_limit.val then
            match below.bytes.val.head? with
            | some first =>
              if first.val / 16 = 4 then .Up (.Packet (.Ipv4 below.bytes .Unicast))
              else if first.val / 16 = 6 ∧ 1280 ≤ link.device_mtu.val then
                .Up (.Packet (.Ipv6 below.bytes false))
              else .Done
            | none => .Done
          else .Done, link) := by
  have sameLink : { link with medium := .Ip } = link := by
    cases link; simp only at bare; subst bare; rfl
  by_cases fits : below.bytes.length ≤ link.receive_limit.val
  · simp only [fits, ↓reduceIte]
    rw [LinkEffect.arrive_ip_eq mem link now (Machines.callNow now) below (Machines.call_time_eq now)
          bare (Nat.not_lt.mpr fits),
        LinkEffect.arrive_ip_answer, Std.bind_ok, sameLink]
    have v6on : (decide (link.device_mtu < nd.MIN_LINK_MTU) = false) ↔ 1280 ≤ link.device_mtu.val := by
      rw [LinkEffect.min_link_mtu_eq, decide_eq_false_iff_not]
      change ¬ link.device_mtu.val < 1280 ↔ 1280 ≤ link.device_mtu.val
      omega
    cases below.bytes.val.head? with
    | none => rfl
    | some first =>
      by_cases h4 : first.val / 16 = 4
      · simp only [h4, ↓reduceIte]
      · simp only [h4, ↓reduceIte]
        by_cases h6 : first.val / 16 = 6 ∧ 1280 ≤ link.device_mtu.val
        · have left : first.val / 16 = 6 ∧ decide (link.device_mtu < nd.MIN_LINK_MTU) = false :=
            ⟨h6.1, v6on.mpr h6.2⟩
          simp only [left, h6]
        · have left : ¬ (first.val / 16 = 6 ∧ decide (link.device_mtu < nd.MIN_LINK_MTU) = false) :=
            fun h => h6 ⟨h.1, v6on.mp h.2⟩
          simp only [left, h6, ↓reduceIte]
  · simp only [fits, ↓reduceIte]
    have ran := (LinkEffect.arrive_effect mem link now below (.Done, { link with medium := .Ip })).mpr
      (.overLimitIp (Machines.call_time_eq now) bare (Nat.lt_of_not_ge fits))
    rwa [sameLink] at ran

#print axioms bare_arrive_eq

end LinkLayerTop
