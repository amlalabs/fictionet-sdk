import LayerUdpAcceptance.Base
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Lemmas.Bridge
import UdpLayer.Record.Clause.Proto
import UdpLayer.Record.Build.Datagram
import UdpLayer.Record.Build.Queue
import UdpLayer.Record.Build.Socket
import UdpLayer.Record.Build.Udp

/-! # RFC acceptance of the UDP layer: the worked arrival

The worked datagram of `UdpProtoSpec` as IP hands it up, the layer with a
socket bound to its port, and the facts `take_rfc` and `udp_meets_rfc` ask of
them (`LayerUdpAcceptance.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

/-- The worked datagram's octets (`UdpProtoSpec`, "Worked example"). -/
def exBytes : List U8 :=
  [4#u8, 210#u8, 0#u8, 53#u8, 0#u8, 11#u8, 0x4A#u8, 0x37#u8, 97#u8, 98#u8, 99#u8]

/-- The IPv4 packet that carries it: a twenty-octet header (version 4, protocol
17, from 192.0.2.1 to 198.51.100.2; IP's own fields as IP left them), then the
datagram. -/
def exPacket : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 0#u8, 0#u8,
    192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, 2#u8] ++ exBytes

/-- IP's record of it: the packet, the datagram from octet 20 to 31 of it, a
unicast to the header destination. -/
def exDg : fictionet_interface_datagrams.Datagram (Slice U8) :=
  (UdpBuild.datagram (sl exPacket) 20#u32 31#u32 .Destination .Unicast)

theorem ex_ends :
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses exDg = ok (src4, dst4) := by
  obtain ⟨a, b, hav⟩ := addresses_v4 exDg (sl exPacket) rfl
    (by simp [sl, Slice.length, exPacket, exBytes])
    (by intro x hx; simp [sl, exPacket] at hx; subst hx; decide)
  have h := hav.call
  have ha := hav.src
  have hb := hav.dst
  have ea : a = Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] :=
    Std.Array.ext _ _ (by rw [ha]; simp [sl, exPacket, exBytes])
  have eb : b = Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8] :=
    Std.Array.ext _ _ (by rw [hb]; simp [sl, exPacket, exBytes])
  rw [h, ea, eb]
  rfl

theorem ex_bin :
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram exDg = ok (sl exBytes) := by
  obtain ⟨t, h, ht⟩ := datagram_spec exDg (sl exPacket) rfl (by decide)
    (by simp [exDg, sl, Slice.length, exPacket, exBytes])
  rw [h, Slice.ext t (sl exBytes) (by rw [ht]; simp [exDg, sl, exPacket, exBytes, List.slice])]

/-- The same datagram as `rfc/udp` reads it: unicast, no IP options. -/
def exArrival : Udp.Host.Arrival where
  source := [192, 0, 2, 1]
  destination := [198, 51, 100, 2]
  specificDestination := some [198, 51, 100, 2]
  bytes := [4, 210, 0, 53, 0, 11, 0x4A, 0x37, 97, 98, 99]
  options := []
  tos := 0
  replyAllowed := true
  directedBroadcast := false
  interfaceAddresses := []
  link := .unicast
  sourceDirectedBroadcast := false
  fromOutside := true
  sourceAnycast := false

/-- An empty receive queue with room for one datagram of the largest data. -/
def bigRx : Queue (Slice Meta) (Slice U8) :=
  (UdpBuild.queue (sl [Meta.EMPTY]) (Slice.from (List.replicate 65527 0#u8) (by rw [List.length_replicate]; scalar_tac)))

/-- A socket bound to port 53 on every local address. -/
def sock53 : Sock := UdpBuild.socket 53#u16 bigRx emptyTx

def exLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) memory.Addresses :=
  (UdpBuild.udp (some sock53) noAddrs 1500#usize 1500#usize (chosen := 0#usize))

/-- The receive port the socket stands for. -/
def port53 : Udp.Host.ReceivePort := ⟨none, 53, none⟩

def exState : Udp.Host.State := { ports := [port53] }

theorem ex_bytes : exArrival.bytes = octs (sl exBytes).val := by decide

/-- No IP options: the datagram starts right after the twenty-octet header. -/
theorem ex_opt : exArrival.options = (optionsOf exDg) := by
  simp [exArrival, exDg, sl, exPacket, exBytes]

theorem ex_addr : (fromIp src4 dst4 exArrival) := ⟨rfl, rfl⟩

/-- The receive context of the example. -/
theorem ex_ctx (ctx : Udp.RecvCtx) (h : exArrival.ctx {} = some ctx) :
    ctx = exArrival.ctxAt {} (.v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl) := by
  simp only [Udp.Host.Arrival.ctx, Udp.Host.Arrival.addrs, Udp.Host.ipAddrsOf] at h
  rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)] at h
  exact (Option.some.inj h).symm

theorem ex_del (ctx : Udp.RecvCtx) (h : exArrival.ctx {} = some ctx) : Udp.IpDelivery ctx := by
  have e := ex_ctx ctx h
  subst e
  simp [Udp.IpDelivery, Udp.SpecificDestinationValid, Udp.Host.Arrival.ctxAt, exArrival]

theorem ex_facts : (ipFacts exDg exArrival) :=
  ipFacts_iff.2 {
    source_directed_broadcast := rfl, from_outside := rfl, source_anycast := rfl,
    directed_broadcast := rfl, link := rfl, specific_destination := rfl }

theorem ex_ports : ∀ p, p ∈ exState.ports ↔ ∃ i s, i.val < (1#usize).val ∧
    oneRow.row exLayer.rows i = ok (some s) ∧ s.port ≠ 0#u16 ∧ p.port = s.port.val ∧
    p.remote = (remoteOfN s.remote) ∧ p.address.map Udp.Host.Address.octets = localOf s.address := by
  intro p
  constructor
  · intro hp
    simp only [exState, List.mem_singleton] at hp
    subst hp
    exact ⟨0#usize, sock53, by decide, rfl, by decide, rfl, rfl, rfl⟩
  · rintro ⟨i, s, hi, hrow, -, hpp, hpr, hpa⟩
    obtain ⟨-, hs⟩ := oneRow_some hi hrow
    simp only [exLayer, Option.some.injEq] at hs
    subst hs
    simp only [exState, List.mem_singleton, port53]
    obtain ⟨pa, pp, pr⟩ := p
    simp only [sock53] at hpp hpa
    simp only at hpr
    subst hpr hpp
    cases pa with
    | none => rfl
    | some _ => simp at hpa

theorem ex_wait : ∀ i s p, i.val < (1#usize).val → oneRow.row exLayer.rows i = ok (some s) →
    s.rx.len ≠ 0#usize → p ∈ exState.ports → p.port = s.port.val → p.remote = (remoteOfN s.remote) →
    p.address.map Udp.Host.Address.octets = localOf s.address → exState.Waiting p := by
  intro i s p hi hrow hne
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [exLayer, Option.some.injEq] at hs
  subst hs
  exact absurd rfl hne

theorem ex_queues : ∀ i s, i.val < (1#usize).val → oneRow.row exLayer.rows i = ok (some s) →
    ∀ met pay, (refS Meta).as_ref s.rx.meta = ok met → (refS U8).as_ref s.rx.payload = ok pay →
    0 < met.length ∧ (optionsOf exDg).length + (Udp.maxLength - Udp.headerLen) ≤ pay.length ∧
    pay.length + pay.length ≤ Usize.max ∧ met.length + met.length ≤ Usize.max ∧
    s.rx.len.val ≤ met.length ∧ s.rx.tail.val ≤ pay.length ∧
    (s.rx.len.val ≠ 0 → s.rx.start.val < met.length ∧
      ∀ m ∈ met.val[s.rx.start.val]?, m.offset.val ≤ pay.length) := by
  intro i s hi hrow met pay hm hp
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [exLayer, Option.some.injEq] at hs
  subst hs
  simp only [refS, Result.ok.injEq] at hm hp
  subst hm hp
  have hmx : 4294967295 ≤ Usize.max := by scalar_tac
  rw [← ex_opt]
  apply rxRoom_iff.2
  have h0 : exArrival.options.length = 0 := rfl
  exact {
    meta_pos := by simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_cons, List.length_nil] ; omega
    room := by simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_replicate, Udp.maxLength, Udp.headerLen] ; omega
    pay_fit := by simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_replicate] ; omega
    meta_fit := by simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_cons, List.length_nil] ; omega
    len_le := by simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_cons, List.length_nil] ; simp
    tail_le := by simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_replicate] ; simp
    front := by simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_replicate, List.length_cons, List.length_nil] ; exact fun h => absurd rfl h }

/-- A datagram the layer refuses to deliver to the socket bound to its port
is one `rfc/udp` delivers: port 53 takes every acceptable datagram to port 53
here. -/
theorem port53_receives (ctx : Udp.RecvCtx) (d : Udp.Delivered)
    (hd : Udp.Receive ctx exArrival.bytes (.accept d)) : port53.Receives d := by
  obtain ⟨h, hd⟩ := UdpClause.receive_accept_iff.mp hd
  have hp := hd.header
  have hdst := hd.dst_port
  have e : Udp.parseHeader exArrival.bytes = some ⟨1234, 53, 11, 0x4A37⟩ := by decide
  rw [e, Option.some.injEq] at hp
  subst hp
  exact ⟨hdst.symm, Or.inl rfl, trivial⟩

theorem ex_not_acquiring : exDg.specific ≠ .Acquiring := by
  intro h
  cases h

/-- The worked arrival as `arrivalOf exDg` reads it (with the destination as
the interface address). -/
def exArrivalTop : Udp.Host.Arrival :=
  { exArrival with interfaceAddresses := [[198, 51, 100, 2]] }

theorem ex_arrival_top_ctx (ctx : Udp.RecvCtx) (h : exArrivalTop.ctx {} = some ctx) :
    ctx = exArrivalTop.ctxAt {} (.v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl) := by
  simp only [Udp.Host.Arrival.ctx, Udp.Host.Arrival.addrs, Udp.Host.ipAddrsOf] at h
  rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)] at h
  exact (Option.some.inj h).symm

/-- The worked datagram is accepted by `Udp.Receive` in its receive context and
cannot be rejected. -/
theorem ex_arrival_no_reject (ctx : Udp.RecvCtx) (hctx : exArrivalTop.ctx {} = some ctx) :
    ∀ e l z, ¬ Udp.Receive ctx exArrivalTop.bytes (.reject e l z) := by
  have ec := ex_arrival_top_ctx ctx hctx
  subst ec
  have he : Udp.parseHeader exArrivalTop.bytes = some ⟨1234, 53, 11, 0x4A37⟩ := by decide
  intro e l z hr
  rcases hr with ⟨hrej, -⟩
  cases e <;> simp only [Udp.RejectAllowed] at hrej
  · rw [he] at hrej; cases hrej
  · obtain ⟨h, hp, hl⟩ := hrej
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hl (by decide)
  · obtain ⟨h, hp, hl⟩ := hrej
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hl (by decide)
  · obtain ⟨h, hrej⟩ := UdpClause.checksumMismatch_iff.mp hrej
    have hp := hrej.header
    have hbad := hrej.mismatch
    rw [he, Option.some.injEq] at hp; subst hp
    exact hbad (by decide +kernel)
  · obtain ⟨h, hp, hz, -⟩ := hrej
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hz (by decide)
  · obtain ⟨h, hrej⟩ := UdpClause.zeroChecksumAddresses_iff.mp hrej
    have hp := hrej.header
    have hz := hrej.no_checksum
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hz (by decide)
  · obtain ⟨h, hrej⟩ := UdpClause.noChecksumRefused_iff.mp hrej
    have hp := hrej.header
    have hz := hrej.no_checksum
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hz (by decide)
  · revert hrej; decide +kernel

theorem ex_arrival_eq : Udp.Host.udpArrivalOf exDg = exArrivalTop := by
  unfold Udp.Host.udpArrivalOf Udp.Host.udpOptionsOf Udp.Host.udpOcts
  simp [exDg, exPacket, exBytes, exArrivalTop, exArrival, sl, Slice.length, Slice.from_val]

end UdpLayerAcceptance
