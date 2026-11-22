import RfcAcceptance
import LinkStationSend

/-! # RFC acceptance: the link layer

The top theorems of `layers/link`, each checked against the link spec
(`rfc/link`). The examples are `rfc/link`'s own: station X (`xMac`,
`xIp`). See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Link.Examples

namespace LinkLayerAcceptance

/-- An empty cache place. -/
def noNeighbour : Neighbour := ⟨0#u32, Std.Array.repeat 6#usize 0#u8, 0#u64⟩

/-- An empty owed place. -/
def noOwed : Owed := ⟨0#u16, Std.Array.repeat 6#usize 0#u8, 0#u32, 0#u32⟩

/-- The link as station X: Ethernet at `xMac` (2:0:0:0:0:1), an empty cache. -/
def x : Link :=
  { medium := .Ethernet
    address := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    addresses := Std.Array.repeat 4#usize 0#u32
    addresses_len := 0#usize
    neighbours := Std.Array.repeat 8#usize noNeighbour
    asked := 0#u32
    asked_at := 0#u64
    owed := Std.Array.repeat 2#usize noOwed
    owed_start := 0#usize
    owed_len := 0#usize
    now := 0#u64 }

/-- The limited broadcast address, 255.255.255.255. -/
def allOnes : Std.Array U8 4#usize := Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8]

/-- IP's unit to the limited broadcast address. -/
def toAll : fictionet_interface_packets.Frame Unit :=
  { next_hop := .V4 allOnes, bytes := (), tos := 0#u8 }

/-- A buffer of 60 zero octets: the header's 14 and a 46-octet datagram. -/
def buffer : Slice U8 := Slice.from (List.replicate 60 0#u8) (by simp only [List.length_replicate]; scalar_tac)

/-- Station X as RFC 826 sees it. -/
def xStation : Link.Arp.Station := ⟨Link.Arp.hrdEthernet, xMac.toList, [(Link.Eth.etherTypeIPv4, xIp)]⟩

theorem x_header : Link.Insts.Fictionet_coreLayerLayerWireIpInputTupleFrameTupleWireWireTaken.header x toAll =
    ok (some ⟨HEADER, ()⟩) := by
  rw [LinkStationSend.header_eth _ _ rfl]
  rw [show toAll.next_hop = .V4 allOnes from rfl, LinkStationSend.destination_broadcast _ _ _ rfl]
  simp only [Std.bind_ok]

theorem x_cache : ∀ n ∈ x.neighbours.val, n.address.val ≠ 0 → x.now.val < n.until.val →
    ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
      (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈
        ([] : Link.Arp.Table) := by
  intro n hn h0
  simp only [x, Std.Array.repeat_val, List.mem_replicate] at hn
  rw [hn.2] at h0
  exact absurd rfl h0

#rfc_acceptance LinkStationSend.wrap_sends
  (witness := ⟨x, toAll, allOnes, buffer, xStation, [], ⟨HEADER, ()⟩, rfl, rfl, x_header,
    by simp [buffer, HEADER], by simp [buffer], rfl, rfl, by decide, x_cache, trivial⟩)
  (mutant Link.Insts.Fictionet_coreLayerLayerWireIpInputTupleFrameTupleWireWireTaken.wrap :=
    fun s _ _ out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨out', e, -, -, -, -, dst, src, -, how, -, ⟨-, -, -, -, -, -, pad, -, hwire⟩, -⟩ :=
      claim x toAll allOnes buffer xStation [] ⟨HEADER, ()⟩ rfl rfl x_header (by simp [buffer, HEADER]) (by simp [buffer])
        rfl rfl (by decide) x_cache
    simp only [ok.injEq, Prod.mk.injEq, true_and] at e
    subst e
    have h6 := congrArg (List.take 6) hwire
    simp [buffer, Link.Eth.header] at h6
    rcases how with ⟨en, hen, -⟩ | ⟨-, rfl⟩ | ⟨a, b, c, d, hab, h14, -⟩
    · simp at hen
    · revert h6; decide
    · simp only [allOnes, Std.Array.make, Std.Array.from_val, List.map_cons, List.map_nil, List.cons.injEq] at hab
      rw [← hab.1] at h14
      revert h14; decide)
  (pin := 16088228935824193264)

end LinkLayerAcceptance
