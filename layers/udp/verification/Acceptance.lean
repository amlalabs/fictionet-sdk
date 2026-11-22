import RfcAcceptance
import UdpLayerRfc

/-! # RFC acceptance: the UDP layer

The top theorems of `layers/udp`, each checked against the UDP spec
(`rfc/udp`: `UdpProtoSpec`, `UdpHostSpec`). The
examples are the worked datagram of `UdpProtoSpec`: from 192.0.2.1 port 1234
to 198.51.100.2 port 53, the data "abc", Checksum 0x4A37. Each mutant gives a
wrong answer on it that the spec rules out. See `core/verification/README.md`,
"The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

/-- A slice of a list. -/
def sl {T : Type} (l : List T) (h : l.length ≤ 4294967295 := by decide) : Slice T :=
  Slice.from l (by have := h; scalar_tac)

/-- The identity views of a slice. -/
def refS (T : Type) : core.convert.AsRef (Slice T) (Slice T) := ⟨fun x => ok x⟩
def mutS (T : Type) : core.convert.AsMut (Slice T) (Slice T) := ⟨fun x => ok (x, fun y => y)⟩

abbrev Sock := Socket (Slice Meta) (Slice U8)

/-- One row of sockets, or none. -/
def oneRow : fictionet_core.layer.Rows (Option Sock) Sock where
  count := fun _ => ok 1#usize
  row := fun r i => ok (if i = 0#usize then r else none)
  row_mut := fun r i => ok (if i = 0#usize then r else none, fun o => if i = 0#usize then o else r)

/-- 192.0.2.1 and 198.51.100.2. -/
def src4 : fictionet_core.addresses.Address := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8])
def dst4 : fictionet_core.addresses.Address :=
  .V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8])

/-- The worked datagram's octets (`UdpProtoSpec`, "Worked example"). -/
def exBytes : List U8 :=
  [4#u8, 210#u8, 0#u8, 53#u8, 0#u8, 11#u8, 0x4A#u8, 0x37#u8, 97#u8, 98#u8, 99#u8]

/-- The IPv4 packet that carries it: a twenty-octet header (version 4, protocol
17, from 192.0.2.1 to 198.51.100.2; IP's own fields as IP left them), then the
datagram. -/
def exPacket : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 0#u8, 0#u8,
    192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, 2#u8] ++ exBytes

/-- IP's record of it: the datagram from octet 20 to 31 of the packet, a
unicast to the header destination. -/
def exDg : fictionet_interface_datagrams.Datagram Unit :=
  ⟨(), 20#u32, 31#u32, .Destination, .Unicast, true, false, false, true, false⟩

theorem ex_ends :
    fictionet_interface_datagrams.DatagramTuple.ends_in exDg (sl exPacket) = ok (src4, dst4) := by
  obtain ⟨a, b, h, ha, hb⟩ := ends_in_v4 exDg (sl exPacket) (by simp [sl, Slice.length, exPacket, exBytes])
    (by intro x hx; simp [sl, exPacket] at hx; subst hx; decide)
  have ea : a = Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] :=
    Std.Array.ext _ _ (by rw [ha]; simp [sl, exPacket, exBytes])
  have eb : b = Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8] :=
    Std.Array.ext _ _ (by rw [hb]; simp [sl, exPacket, exBytes])
  rw [h, ea, eb]
  rfl

theorem ex_bin :
    fictionet_interface_datagrams.DatagramTuple.bytes_in exDg (sl exPacket) = ok (sl exBytes) := by
  obtain ⟨t, h, ht⟩ := bytes_in_spec exDg (sl exPacket) (by decide)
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
  ⟨sl [Meta.EMPTY], Slice.from (List.replicate 65527 0#u8) (by rw [List.length_replicate]; scalar_tac), 0#usize, 0#usize,
    0#usize⟩

/-- An empty send queue. -/
def emptyTx : Queue (Slice Meta) (Slice U8) := ⟨sl [Meta.EMPTY], sl [], 0#usize, 0#usize, 0#usize⟩

/-- A socket bound to port 53 on every local address. -/
def sock53 : Sock := ⟨53#u16, none, bigRx, emptyTx⟩

def exLayer : Udp (Slice Meta) (Slice U8) (Option Sock) :=
  ⟨some sock53, 0#usize, 0#usize, 0#u32, 0#u128, ()⟩

/-- The receive port the socket stands for. -/
def port53 : Udp.Host.ReceivePort := ⟨none, 53, none⟩

def exState : Udp.Host.State := { ports := [port53] }

theorem ex_bytes : exArrival.bytes = octs (sl exBytes).val := by decide

theorem ex_addr : (fromIp src4 dst4 exArrival) := ⟨rfl, rfl⟩

/-- The receive context of the example. -/
theorem ex_ctx (ctx : Udp.RecvCtx) (h : exArrival.ctx {} = some ctx) :
    ctx = exArrival.ctxAt {} (.v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl) := by
  simp only [Udp.Host.Arrival.ctx, Udp.Host.Arrival.addrs, Udp.Host.ipAddrsOf] at h
  rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)] at h
  exact (Option.some.inj h).symm

theorem ex_ip {R : Type} (rowsI : fictionet_core.layer.Rows R Sock) (rows : R) (ctx : Udp.RecvCtx)
    (h : exArrival.ctx {} = some ctx) :
    ctx.sourceInvalid = false ∧ Udp.IpDelivery ctx ∧
      (ctx.specificDestination = some ctx.addrs.dst ∨
        ∀ i s, rowsI.row rows i = ok (some s) → s.address = none) := by
  have e := ex_ctx ctx h
  subst e
  refine ⟨by decide, ?_, Or.inl rfl⟩
  simp [Udp.IpDelivery, Udp.SpecificDestinationValid, Udp.Host.Arrival.ctxAt, exArrival]

theorem lawfulS (T : Type) : lawful (refS T) (mutS T) :=
  fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩

theorem oneRow_R (r : Option Sock) :
    ∀ i, ∃ o back, oneRow.row r i = ok o ∧ oneRow.row_mut r i = ok (o, back) :=
  fun _ => ⟨_, _, rfl, rfl⟩

theorem oneRow_some {r : Option Sock} {i : Usize} {s : Sock} (hi : i.val < (1#usize).val)
    (h : oneRow.row r i = ok (some s)) : i = 0#usize ∧ r = some s := by
  have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by simp at hi ⊢; omega)
  subst hi0
  simp [oneRow] at h
  exact ⟨rfl, h⟩

theorem ex_ports : ∀ p, p ∈ exState.ports ↔ ∃ i s, i.val < (1#usize).val ∧
    oneRow.row exLayer.rows i = ok (some s) ∧ s.port ≠ 0#u16 ∧ p.port = s.port.val ∧
    p.remote = none ∧ p.address.map Udp.Host.Address.octets = localOf s.address := by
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
    s.rx.len ≠ 0#usize → p ∈ exState.ports → p.port = s.port.val →
    p.address.map Udp.Host.Address.octets = localOf s.address → exState.Waiting p := by
  intro i s p hi hrow hne
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [exLayer, Option.some.injEq] at hs
  subst hs
  exact absurd rfl hne

theorem ex_queues : ∀ i s, i.val < (1#usize).val → oneRow.row exLayer.rows i = ok (some s) →
    ∀ met pay, (refS Meta).as_ref s.rx.meta = ok met → (refS U8).as_ref s.rx.payload = ok pay →
    0 < met.length ∧ Udp.maxLength - Udp.headerLen ≤ pay.length ∧
    pay.length + Udp.maxLength ≤ Usize.max ∧ met.length + met.length ≤ Usize.max ∧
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
  simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_replicate,
    List.length_cons, List.length_nil, Udp.maxLength, Udp.headerLen]
  refine ⟨by omega, by omega, by omega, by omega, by simp, by simp, fun h => absurd rfl h⟩

/-- A datagram the layer refuses to deliver to the socket bound to its port
is one `rfc/udp` delivers: port 53 takes every acceptable datagram to port 53
here. -/
theorem port53_receives (ctx : Udp.RecvCtx) (d : Udp.Delivered)
    (hd : Udp.Receive ctx exArrival.bytes (.accept d)) : port53.Receives d := by
  obtain ⟨h, hp, -, -, -, -, hdst, -⟩ := hd
  have e : Udp.parseHeader exArrival.bytes = some ⟨1234, 53, 11, 0x4A37⟩ := by decide
  rw [e, Option.some.injEq] at hp
  subst hp
  exact ⟨hdst.symm, Or.inl rfl, trivial⟩

#rfc_acceptance take_rfc
  (witness := ⟨Slice Meta, Slice U8, Option Sock, refS Meta, mutS Meta, refS U8, mutS U8, oneRow,
    exLayer, 17#u8, exDg, sl exPacket, src4, dst4, sl exBytes, exState, exArrival, 1#usize, ex_ends,
    ex_bin, ex_bytes, ex_addr,
    ex_ip oneRow exLayer.rows, rfl, lawfulS Meta, lawfulS U8, oneRow_R exLayer.rows, rfl, ex_ports,
    ex_wait, ex_queues, trivial⟩)
  (mutant Udp.take := fun {M P R} _ _ _ _ _ self _ _ => ok (.Refused { datagram := () }, self))
  (refutes := fun claim => by
    obtain ⟨r, self', hr, ctx, -, hm⟩ := claim (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow
      exLayer 17#u8 exDg (sl exPacket) src4 dst4 (sl exBytes) exState exArrival 1#usize ex_ends ex_bin
      ex_bytes ex_addr
      (ex_ip oneRow exLayer.rows) rfl (lawfulS Meta) (lawfulS U8) (oneRow_R exLayer.rows) rfl
      ex_ports ex_wait ex_queues
    rw [Result.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨-, ⟨c, -, ⟨d, hd, hun⟩, -⟩, -, -⟩ := hm
    exact hun port53 (List.mem_singleton.2 rfl) (port53_receives c d hd))
  (pin := 11099350979026483507)

/-! ## Send -/

/-- The worked datagram queued to send: to 198.51.100.2 port 53, from
192.0.2.1, three octets of data at the start of the queue's octets. -/
def exMeta : Meta := ⟨src4, dst4, 53#u16, 0#usize, 3#usize⟩

def exTx : Queue (Slice Meta) (Slice U8) := ⟨sl [exMeta], sl [97#u8, 98#u8, 99#u8], 0#usize, 1#usize, 3#usize⟩

/-- A socket bound to port 1234 with the datagram queued. -/
def sock1234 : Sock := ⟨1234#u16, none, emptyTx, exTx⟩

def sendLayer : Udp (Slice Meta) (Slice U8) (Option Sock) :=
  ⟨some sock1234, 0#usize, 0#usize, 0#u32, 0#u128, ()⟩

theorem send_turn : sendLayer.turn.val + (1#usize).val ≤ Usize.max := by
  simp [sendLayer]; scalar_tac

theorem send_queues : ∀ i s, i.val < (1#usize).val → oneRow.row sendLayer.rows i = ok (some s) →
    s.tx.len ≠ 0#usize → ∀ met pay, (refS Meta).as_ref s.tx.meta = ok met →
    (refS U8).as_ref s.tx.payload = ok pay →
    s.tx.start.val < met.length ∧ ∀ m ∈ met.val[s.tx.start.val]?,
      m.offset.val + m.len.val ≤ pay.length ∧ Udp.headerLen + m.len.val ≤ Udp.maxLength := by
  intro i s hi hrow _ met pay hm hp
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [sendLayer, Option.some.injEq] at hs
  subst hs
  simp only [refS, Result.ok.injEq] at hm hp
  subst hm hp
  refine ⟨by simp [sock1234, exTx, sl, Slice.length], fun m hm => ?_⟩
  simp [sock1234, exTx, sl] at hm
  subst hm
  simp [exMeta, sock1234, exTx, sl, Slice.length, Udp.headerLen, Udp.maxLength]

/-- The spec's addresses of two translated IP addresses of one family. -/
def ipAddrsOf : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Udp.IpAddrs
  | .V4 s, .V4 d => .v4 (octs s.val) (octs d.val) (by simp) (by simp)
  | .V6 s, .V6 d => .v6 (octs s.val) (octs d.val) (by simp) (by simp)
  | _, _ => .v4 [0, 0, 0, 0] [0, 0, 0, 0] rfl rfl

#rfc_acceptance send_rfc
  (witness := ⟨Slice Meta, Slice U8, Option Sock, refS Meta, mutS Meta, refS U8, mutS U8, oneRow,
    sendLayer, 0#u64, 1#usize, lawfulS Meta, lawfulS U8, oneRow_R sendLayer.rows, rfl, send_turn,
    send_queues, trivial⟩)
  (mutant Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.emit :=
    fun {M P R} _ _ _ _ _ self _ out => ok (self, out))
  (refutes := fun claim => by
    obtain ⟨o, self1, -, hm⟩ := claim (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow sendLayer
      0#u64 1#usize (lawfulS Meta) (lawfulS U8) (oneRow_R sendLayer.rows) rfl send_turn send_queues
    rcases o with _ | h
    · have := hm 0#usize sock1234 (by decide) rfl
      simp [sock1234, exTx] at this
    · obtain ⟨-, i, s, met, pay, m, hi, hrow, -, hmet, hpay, hmm, hdst, hsrc, hlen, hall⟩ := hm
      obtain ⟨-, hs⟩ := oneRow_some hi hrow
      simp only [sendLayer, Option.some.injEq] at hs
      subst hs
      simp only [refS, Result.ok.injEq] at hmet hpay
      subst hmet hpay
      simp [sock1234, exTx, sl] at hmm
      subst hmm
      have h11 : h.len.val = 11 := by
        rw [hlen]; simp [Udp.layout, exMeta, sock1234, exTx, sl, Udp.beBytes, Wire.beBytes]
      obtain ⟨self2, out', hem, hlay, -⟩ := hall (sl (List.replicate 11 0#u8))
        (by simp [sl, Slice.length, h11]) (ipAddrsOf src4 dst4) (by
          have hr : resolved src4 0#u32 0#u128 = ok src4 := by
            have hz : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8]) ≠
                0#u32 := by
              intro e
              have := congrArg UScalar.val e
              rw [CodecMeaning.u32_from_be_bytes] at this
              revert this; decide
            simp [resolved, src4, lift, hz]
          simp only [exMeta, sendLayer] at hsrc hdst
          rw [hr, Result.ok.injEq] at hsrc
          rw [hdst, ← hsrc]
          exact ⟨rfl, rfl⟩)
      rw [Result.ok.injEq, Prod.mk.injEq] at hem
      obtain ⟨-, rfl⟩ := hem
      have := congrArg List.head? hlay
      simp [sl, Udp.layout, Udp.beBytes, Wire.beBytes, sock1234] at this
      revert this
      decide)
  (pin := 12349216609830506688)

end UdpLayerAcceptance
