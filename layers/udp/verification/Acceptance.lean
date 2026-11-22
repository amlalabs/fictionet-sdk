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

/-- IP's record of it: the packet, the datagram from octet 20 to 31 of it, a
unicast to the header destination. -/
def exDg : fictionet_interface_datagrams.Datagram (Slice U8) :=
  ⟨sl exPacket, 20#u32, 31#u32, .Destination, .Unicast, true, false, false, true, false⟩

theorem ex_ends :
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses exDg = ok (src4, dst4) := by
  obtain ⟨a, b, h, ha, hb⟩ := addresses_v4 exDg (sl exPacket) rfl
    (by simp [sl, Slice.length, exPacket, exBytes])
    (by intro x hx; simp [sl, exPacket] at hx; subst hx; decide)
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
  ⟨sl [Meta.EMPTY], Slice.from (List.replicate 65527 0#u8) (by rw [List.length_replicate]; scalar_tac), 0#usize, 0#usize,
    0#usize⟩

/-- An empty send queue. -/
def emptyTx : Queue (Slice Meta) (Slice U8) := ⟨sl [Meta.EMPTY], sl [], 0#usize, 0#usize, 0#usize⟩

/-- A socket bound to port 53 on every local address. -/
def sock53 : Sock := ⟨53#u16, none, none, bigRx, emptyTx⟩

def exLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) :=
  ⟨some sock53, 0#usize, 0#usize, 0#u32, 0#u128, 1500#usize, 1500#usize⟩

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

theorem ex_facts : (ipFacts exDg exArrival) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  simp only [sock53, bigRx, sl, Slice.length, Slice.from_val, List.length_replicate,
    List.length_cons, List.length_nil, Udp.maxLength, Udp.headerLen]
  have h0 : exArrival.options.length = 0 := rfl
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
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, refS Meta, mutS Meta, refS U8, mutS U8, oneRow,
    exLayer, exDg, src4, dst4, sl exBytes, exState, exArrival, 1#usize, ex_ends, ex_bin, ex_bytes,
    ex_addr, ex_facts, ex_del, ex_opt, lawfulS Meta, lawfulS U8, oneRow_R exLayer.rows, rfl, ex_ports,
    ex_wait, ex_queues, trivial⟩)
  (mutant Udp.take := fun {X M P R} _ self d => ok (.Refused { datagram := d }, self))
  (refutes := fun claim => by
    obtain ⟨r, self', hr, ctx, -, hm⟩ := claim (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow
      exLayer exDg src4 dst4 (sl exBytes) exState exArrival 1#usize ex_ends ex_bin ex_bytes ex_addr
      ex_facts ex_del ex_opt (lawfulS Meta) (lawfulS U8) (oneRow_R exLayer.rows) rfl ex_ports ex_wait
      ex_queues
    rw [Result.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨-, -, ⟨c, -, ⟨⟨d, hd, hun⟩, -⟩, -⟩, -⟩ := hm
    exact hun port53 (List.mem_singleton.2 rfl) (port53_receives c d hd))
  (pin := 12696464016992281822)

/-! ## Send -/

/-- The worked datagram queued to send: to 198.51.100.2 port 53, from
192.0.2.1, three octets of data at the start of the queue's octets. -/
def exMeta : Meta := ⟨src4, dst4, 53#u16, 0#usize, 3#usize, .Outbound 1234#u16 0#u8 none⟩

def exTx : Queue (Slice Meta) (Slice U8) :=
  ⟨sl [exMeta], sl [97#u8, 98#u8, 99#u8], 0#usize, 1#usize, 3#usize⟩

/-- A socket bound to port 1234 with the datagram queued. -/
def sock1234 : Sock := ⟨1234#u16, none, none, emptyTx, exTx⟩

/-- The interface's IPv4 address is 192.0.2.1; MMS_S 1500 octets. -/
def sendLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) :=
  ⟨some sock1234, 0#usize, 0#usize, 3221225985#u32, 0#u128, 1500#usize, 1500#usize⟩

theorem oneRow_law : (rowsLaw oneRow) := by
  refine ⟨fun _ _ => ⟨_, _, rfl, rfl⟩, fun t i s back h s' => ?_⟩
  simp only [oneRow, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  by_cases hi : i = 0#usize
  · subst hi
    refine ⟨rfl, fun j => ?_⟩
    simp only [oneRow, ↓reduceIte]
    by_cases hj : j = 0#usize
    · simp [hj]
    · simp [hj]
  · simp [hi] at h1

theorem send_queues : ∀ i s, i.val < (1#usize).val → oneRow.row sendLayer.rows i = ok (some s) →
    (txInv (refS Meta) (refS U8) s.tx) := by
  intro i s hi hrow met pay hm hp
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [sendLayer, Option.some.injEq] at hs
  subst hs
  simp only [refS, Result.ok.injEq] at hm hp
  subst hm hp
  refine ⟨by simp [sock1234, exTx, sl, Slice.length], fun _ => by
    simp [sock1234, exTx, sl, Slice.length], fun k hk m hmm => ?_⟩
  simp only [sock1234, exTx] at hk
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  simp [sock1234, exTx, sl, Slice.length] at hmm
  subst hmm
  simp [exMeta, sock1234, exTx, sl, Slice.length]

/-- The worked datagram may be sent: its source is the interface's address. -/
theorem ex_source_ok : source_ok exMeta.local exMeta.remote sendLayer.source4 sendLayer.source6 =
    ok true := by
  obtain ⟨g, hg, hgv⟩ := group4_spec (3221225985#u32)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  have hn : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8]) =
      3221225985#u32 := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide
  unfold source_ok
  simp only [exMeta, src4, dst4, sendLayer, lift, bind_ok, hg, hg', hn]
  rw [Result.ok.injEq]
  decide

/-- A datagram from port 1234 starts with octet 4. -/
theorem layout_head (d : Udp.Datagram) (x : Nat) (h : d.srcPort = 1234) :
    ∃ rest, Udp.layout d x = 4 :: rest := by
  refine ⟨210 :: (Udp.beBytes 2 d.dstPort ++ Udp.beBytes 2 (Udp.headerLen + d.data.length) ++
    Udp.beBytes 2 x ++ d.data), ?_⟩
  simp only [Udp.layout, h]
  rfl

/-- Zeros are never a datagram from port 1234. -/
theorem zeros_not (n : Nat) (rest : List UInt8) :
    octs (List.replicate n 0#u8) ≠ 4 :: rest := by
  intro h
  cases n with
  | zero => simp at h
  | succ k =>
    simp only [List.replicate_succ, List.map_cons, List.cons.injEq] at h
    exact absurd h.1 (by decide)

theorem no_zeros (n : Nat) (d : Udp.Datagram) (x : Nat)
    (h : octs (List.replicate n 0#u8) = Udp.layout d x) (hs : d.srcPort = 1234) : False := by
  obtain ⟨rest, hrest⟩ := layout_head d x hs
  rw [hrest] at h
  exact zeros_not _ _ h

#rfc_acceptance send_rfc
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, refS Meta, mutS Meta, refS U8, mutS U8, oneRow,
    sendLayer, 0#u64, 1#usize, lawfulS Meta, lawfulS U8, oneRow_law, rfl, send_queues, trivial⟩)
  (mutant Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit :=
    fun {X M P R} _ self _ out => ok (self, out))
  (refutes := fun claim => by
    obtain ⟨o, self1, -, hdrop, hm⟩ := claim (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow
      sendLayer 0#u64 1#usize (lawfulS Meta) (lawfulS U8) oneRow_law rfl send_queues
    obtain ⟨s1, hs1, hp1, -, -, hmet1, hpay1, hl1, hk1⟩ := hdrop 0#usize sock1234 (by decide) rfl
    rcases o with _ | h
    · have h0 := hm 0#usize s1 (by decide) hs1
      have hsend := (hk1 (sl [exMeta]) rfl).2 0 (by rw [h0]; simp [sock1234, exTx]) exMeta
        (by simp [sock1234, exTx, sl])
      rcases hsend with hs | hs
      · rw [ex_source_ok] at hs; simp at hs
      · apply hs { hostAddresses := [], ownsSourcePort := true, chosenSource := none, mmsS := 1500 }
          { srcPort := 1234, destination := .v4 [198, 51, 100, 2] rfl, dstPort := 53,
            data := [97, 98, 99] } rfl rfl rfl (by decide) (by decide) rfl rfl
        simp [Udp.Host.SendFits, Udp.Datagram.Fits, Udp.Host.lengthLimit, Udp.headerLen,
          Udp.maxLength, Udp.Host.Address.isV4]
    · obtain ⟨-, i, s, met, pay, m, sp, tos, hl, hi, hrow, -, hmet, -, hmm, hent, -, -, -, -, -, -,
        -, -, A, -, hall⟩ := hm
      obtain ⟨-, hs⟩ := oneRow_some hi hrow
      rw [hs] at hs1
      simp only [oneRow, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at hs1
      subst hs1
      rw [hmet1] at hmet
      simp only [refS, Result.ok.injEq, sock1234, exTx] at hmet
      subst hmet
      have hm1 : m = exMeta := by
        have := List.mem_of_getElem? hmm
        simpa [sl] using this
      subst hm1
      simp only [exMeta, Entry.Outbound.injEq] at hent
      obtain ⟨hsp, -, -⟩ := hent
      obtain ⟨self2, out', hem, hlay, -⟩ := hall
        (Slice.from (List.replicate h.len.val 0#u8) (by rw [List.length_replicate]; scalar_tac))
        (by simp [Slice.length])
      rw [Result.ok.injEq, Prod.mk.injEq] at hem
      obtain ⟨-, rfl⟩ := hem
      rw [Slice.from_val] at hlay
      exact no_zeros _ _ _ hlay (by rw [← hsp]; rfl))
  (pin := 6309425309445292184)

end UdpLayerAcceptance
