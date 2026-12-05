import RfcAcceptance
import UdpLayer.Top.CallForm
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Top.Rfc.Send
import UdpLayer.Top.Rfc.Take
/-! # RFC acceptance: the UDP layer

The top theorems of `layers/udp`, each checked against the UDP spec
(`rfc/udp`: `UdpProtoSpec`, `UdpHostSpec`). The
examples are the worked datagram of `UdpProtoSpec`: from 192.0.2.1 port 1234
to 198.51.100.2 port 53, the data "abc", Checksum 0x4A37. Each mutant gives a
wrong answer on it that the spec rules out. See `core/verification/README.md`,
"The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A slice of a list. -/
def sl {T : Type} (l : List T) (h : l.length ≤ 4294967295 := by decide) : Slice T :=
  Slice.from l (by have := h; scalar_tac)

/-- The identity views of a slice. -/
def refS (T : Type) : core.convert.AsRef (Slice T) (Slice T) := ⟨fun x => ok x⟩
def mutS (T : Type) : core.convert.AsMut (Slice T) (Slice T) := ⟨fun x => ok (x, fun y => y)⟩

abbrev Sock := Socket (Slice Meta) (Slice U8)

/-- The identity view of the host's address set. -/
def refAd : core.convert.AsRef memory.Addresses memory.Addresses := ⟨fun x => ok x⟩

/-- A host with no other address. -/
def noAddrs : memory.Addresses :=
  ⟨Std.Array.make 4#usize [0#u32, 0#u32, 0#u32, 0#u32],
    Std.Array.make 4#usize [0#u128, 0#u128, 0#u128, 0#u128], false⟩

theorem g4_zero : group4 0#u32 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group4_spec (0#u32)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

theorem g6_zero : group6 0#u128 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (0#u128)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

/-- `noAddrs` holds no group address and no IPv4 address. -/
theorem noAddrs_ok (s4 : U32) : ∃ ad, refAd.as_ref noAddrs = ok ad ∧
    (∀ x ∈ ad.v4.val, group4 x = ok false ∧ (s4 = 0#u32 → x = 0#u32)) ∧
    ∀ x ∈ ad.v6.val, group6 x = ok false := by
  refine ⟨noAddrs, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · have : x = 0#u32 := by simpa [noAddrs, Std.Array.make] using hx
    subst this; exact ⟨g4_zero, fun _ => rfl⟩
  · have : x = 0#u128 := by simpa [noAddrs, Std.Array.make] using hx
    subst this; exact g6_zero

theorem any_group_none : any_group noAddrs = ok false := by
  unfold any_group
  obtain ⟨ad, had, h4, h6⟩ := noAddrs_ok 0#u32
  simp only [refAd, Result.ok.injEq] at had; subst had
  exact UdpLayerSim.any_group_loop_false noAddrs (fun x hx => (h4 x hx).1) h6 4 0#usize rfl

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
def sock53 : Sock := ⟨53#u16, false, none, .Unchecked, .Unchecked, none, .Off, bigRx, emptyTx⟩

def exLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) memory.Addresses :=
  ⟨some sock53, 0#usize, 0#usize, 0#u32, 0#u128, noAddrs, 1500#usize, 1500#usize, none, 0#usize, 0#u32,
    0#u32, core.num.U64.MAX, ⟨.Off, ()⟩⟩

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

theorem ex_not_acquiring : exDg.specific ≠ .Acquiring := by
  intro h
  cases h

#rfc_acceptance take_rfc
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, memory.Addresses, refS Meta, mutS Meta, refS U8, mutS U8, oneRow, refAd,
    ok .Off, exLayer, exDg, src4, dst4, sl exBytes, exState, exArrival, 1#usize, ex_ends, ex_bin, ex_bytes,
    ex_addr, ex_facts, ex_del, ex_opt, ex_not_acquiring, lawfulS Meta, lawfulS U8, oneRow_R exLayer.rows, rfl, ex_ports,
    ex_wait, ex_queues, trivial⟩)
  (mutant Udp.take := fun {X M P R AD} _ self d => ok (.Refused { datagram := d }, self))
  (refutes := fun claim => by
    obtain ⟨r, self', hr, ctx, -, hm⟩ := claim (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow refAd
      (ok .Off) exLayer exDg src4 dst4 (sl exBytes) exState exArrival 1#usize ex_ends ex_bin ex_bytes ex_addr
      ex_facts ex_del ex_opt ex_not_acquiring (lawfulS Meta) (lawfulS U8) (oneRow_R exLayer.rows) rfl ex_ports ex_wait
      ex_queues
    rw [Result.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨-, -, ⟨c, -, ⟨⟨d, hd, hun⟩, -⟩, -⟩, -⟩ := hm
    exact hun port53 (List.mem_singleton.2 rfl) (port53_receives c d hd))
  (pin := 1664721028993332438)

/-! ## Send -/

/-- The worked datagram queued to send: to 198.51.100.2 port 53, from
192.0.2.1, three octets of data at the start of the queue's octets. -/
def exMeta : Meta := ⟨src4, dst4, 53#u16, 0#usize, 3#usize, .Outbound 1234#u16 .Unchecked 0#u8 none false⟩

def exTx : Queue (Slice Meta) (Slice U8) :=
  ⟨sl [exMeta], sl [97#u8, 98#u8, 99#u8], 0#usize, 1#usize, 3#usize⟩

/-- A socket bound to port 1234 with the datagram queued. -/
def sock1234 : Sock := ⟨1234#u16, false, none, .Unchecked, .Unchecked, none, .Off, emptyTx, exTx⟩

/-- The interface's IPv4 address is 192.0.2.1; MMS_S 1500 octets. -/
def sendLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) memory.Addresses :=
  ⟨some sock1234, 0#usize, 0#usize, 3221225985#u32, 0#u128, noAddrs, 1500#usize, 1500#usize, none, 0#usize,
    0#u32, 0#u32, core.num.U64.MAX, ⟨.Off, ()⟩⟩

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
theorem ex_source_ok :
    source_ok exMeta.local exMeta.remote sendLayer.source4 sendLayer.source6 =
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
  have hne0 : (3221225985#u32 : U32) ≠ 0#u32 := by decide
  simp only [hne0, Result.ok.injEq]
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

/-- `sendLayer`'s address set and its queued datagram's source: no other
address, and the worked datagram goes from the interface's address. -/
theorem send_addrs : ∃ ad, refAd.as_ref sendLayer.addresses = ok ad ∧
    (∀ x ∈ ad.v4.val, group4 x = ok false ∧ (sendLayer.source4 = 0#u32 → x = 0#u32)) ∧
    (∀ x ∈ ad.v6.val, group6 x = ok false) ∧
    ∀ i s met m, i.val < (1#usize).val → oneRow.row sendLayer.rows i = ok (some s) →
      s.tx.len ≠ 0#usize → (refS Meta).as_ref s.tx.meta = ok met → met.val[s.tx.start.val]? = some m →
      ((∃ sp tos hl df, m.entry = .Outbound sp .Unspecified tos hl df) ∧ Bootstrap.Off = .Acquiring) ∨
      source_ok m.local m.remote sendLayer.source4 sendLayer.source6 = ok true ∨
        (match (generalizing := false) m.local, m.remote with
          | .V4 u, .V4 _ =>
              core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ ad.v4.val
          | .V6 u, .V6 _ =>
              core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ ad.v6.val
          | _, _ => False) := by
  obtain ⟨ad, had, h4, h6⟩ := noAddrs_ok sendLayer.source4
  refine ⟨ad, had, h4, h6, fun i s met m hi hrow _ hmet hmm => Or.inr (Or.inl ?_)⟩
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [sendLayer, Option.some.injEq] at hs
  subst hs
  simp only [refS, Result.ok.injEq, sock1234, exTx] at hmet
  subst hmet
  have hm1 : m = exMeta := by
    have := List.mem_of_getElem? hmm
    simpa [sl] using this
  subst hm1
  exact ex_source_ok

#rfc_acceptance send_rfc
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, memory.Addresses, refS Meta, mutS Meta, refS U8, mutS U8, oneRow, refAd,
    .Off, sendLayer, rfl, 0#u64, 1#usize, lawfulS Meta, lawfulS U8, oneRow_law, rfl, rfl, rfl, send_queues, send_addrs, trivial⟩)
  (mutant Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit :=
    fun {X M P R AD} _ self _ out => ok (self, out))
  (refutes := fun claim => by
    obtain ⟨o, self1, -, hrows1, hm⟩ := claim (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow refAd
      .Off sendLayer rfl 0#u64 1#usize (lawfulS Meta) (lawfulS U8) oneRow_law rfl rfl rfl send_queues send_addrs
    rcases o with _ | h
    · rcases hm with hall | ⟨i, s, met, m, hi, hrow, -, hmet, hmm, huns⟩
      · have h0 := hall 0#usize sock1234 (by decide) (by rw [hrows1]; rfl)
        cases h0
      · rw [hrows1] at hrow
        obtain ⟨-, hs⟩ := oneRow_some hi hrow
        simp only [sendLayer, Option.some.injEq] at hs
        subst hs
        simp only [refS, Result.ok.injEq, sock1234, exTx] at hmet
        subst hmet
        have hm1 : m = exMeta := by
          have := List.mem_of_getElem? hmm
          simpa [sl] using this
        subst hm1
        rcases huns with ⟨-, hs⟩ | ⟨⟨-, hboot⟩, -⟩ | hs
        · rw [ex_source_ok] at hs
          exact Bool.noConfusion (Result.ok_injective hs)
        · cases hboot
        · apply hs { hostAddresses := [], ownsSourcePort := true, chosenSource := none, route := [], mmsS := 1500 }
            { srcPort := 1234, destination := .v4 [198, 51, 100, 2] rfl, dstPort := 53,
              data := [97, 98, 99] } rfl rfl rfl (by decide) (by decide) rfl rfl rfl
          simp [Udp.Host.SendFits, Udp.Datagram.Fits, Udp.Host.lengthLimit,
            Udp.Host.effectiveOptionLen, Udp.Host.paddedOptionLen, Udp.Host.routingHeaderLen,
            Udp.headerLen, Udp.maxLength, Udp.Host.Address.isV4]
    · obtain ⟨-, i, s, met, pay, m, sp, sc, tos, hl, df, hi, hrow, -, hmet, -, hmm, hent, -, -, -, -, -,
        -, -, A, -, hall⟩ := hm
      rw [hrows1] at hrow
      obtain ⟨-, hs⟩ := oneRow_some hi hrow
      simp only [sendLayer, Option.some.injEq] at hs
      subst hs
      simp only [refS, Result.ok.injEq, sock1234, exTx] at hmet
      subst hmet
      have hm1 : m = exMeta := by
        have := List.mem_of_getElem? hmm
        simpa [sl] using this
      subst hm1
      simp only [exMeta, Entry.Outbound.injEq] at hent
      obtain ⟨hsp, -, -, -, -⟩ := hent
      obtain ⟨self2, out', hem, hlay, -⟩ := hall
        (Slice.from (List.replicate h.len.val 0#u8) (by rw [List.length_replicate]; scalar_tac))
        (by simp [Slice.length])
      rw [Result.ok.injEq, Prod.mk.injEq] at hem
      obtain ⟨-, rfl⟩ := hem
      rw [Slice.from_val] at hlay
      exact no_zeros _ _ _ hlay (by rw [← hsp]; rfl))
  (pin := 11775720732486353800)

/-! ## The UDP layer in the call form (`UdpLayerTop.udp_meets_rfc`) -/

/-- An empty receive/send queue with `net`'s real benchmark sizes:
8 `Meta` entries and an 8192-octet payload buffer (`net/benches/phases.rs:185-189`,
`net/benches/against.rs:214-218`). -/
def netQueue8192 : Queue (Slice Meta) (Slice U8) :=
  ⟨Slice.from (List.replicate 8 Meta.EMPTY) (by rw [List.length_replicate]; scalar_tac),
   Slice.from (List.replicate 8192 0#u8) (by rw [List.length_replicate]; scalar_tac),
   0#usize, 0#usize, 0#usize⟩

/-- An unbound socket with `net`'s real 8-entry, 8192-byte rx and tx queues. -/
def sock0 : Sock := ⟨0#u16, false, none, .Unchecked, .Unchecked, none, .Off, netQueue8192, netQueue8192⟩

/-- The same socket bound to port 53 on every local address. -/
def sock53Top : Sock := ⟨53#u16, false, none, .Held, .Unchecked, none, .Off, netQueue8192, netQueue8192⟩

/-- The socket as `Socket::bind` leaves it, before its sources are checked. -/
def sock53Bound : Sock := ⟨53#u16, false, none, .Unchecked, .Unchecked, none, .Off, netQueue8192, netQueue8192⟩

/-- The `Memory` dictionary on `oneRow` and slices. -/
def memOne : memory.Memory Unit (Slice Meta) (Slice U8) (Option Sock) memory.Addresses :=
  ⟨ok .Off, refS Meta, mutS Meta, refS U8, mutS U8, oneRow, refAd⟩

/-- `net`'s real default UDP queue configuration: 1 socket, 8 `Meta` entries,
8192-octet payload buffers. -/
def defaultConfig : memory.Config := ⟨1#usize, 8#usize, 8192#usize⟩

/-- `net`'s real default UDP host configuration: IPv4 source `10.0.0.1`
(`0x0a000001`), no IPv6 source, `MMS_S = 1480/1460` (MTU 1500), ephemeral seed 0. -/
def defaultHost : memory.HostConfig := ⟨167772161#u32, 0#u128, 1480#usize, 1460#usize, 0#u32⟩

/-- One-row arena holding the unbound socket `sock0`. -/
def defaultArenas : memory.Arenas Unit (Slice Meta) (Slice U8) (Option Sock) memory.Addresses := ⟨some sock0, noAddrs⟩

/-- The initial empty UDP layer built by `Udp.new` on `defaultConfig`,
`defaultHost`, `defaultArenas`. -/
def initLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) memory.Addresses :=
  ⟨some sock0, 0#usize, core.num.Usize.MAX, 167772161#u32, 0#u128, noAddrs, 1480#usize, 1460#usize, none,
    0#usize, 0#u32, 0#u32, core.num.U64.MAX, ⟨.Off, ()⟩⟩

/-- The layer after binding socket 0 to port 53 on every local address. -/
def bound53Layer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) memory.Addresses :=
  ⟨some sock53Top, 0#usize, core.num.Usize.MAX, 167772161#u32, 0#u128, noAddrs, 1480#usize, 1460#usize, none,
    0#usize, 0#u32, 0#u32, core.num.U64.MAX, ⟨.Off, ()⟩⟩

theorem oneRow_ok : (UdpLayerSim.RowsOk oneRow) := by
  refine ⟨oneRow_law, ?_, ?_⟩
  · intro t n i hn hle
    simp only [oneRow, Result.ok.injEq] at hn ⊢
    subst hn
    have hne : i ≠ 0#usize := fun h => by subst h; simp at hle
    simp [hne]
  · intro t i back h
    simp only [oneRow, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    by_cases hi : i = 0#usize
    · subst hi; simp at h1 ⊢; exact h1.symm
    · simp [hi]

theorem oneRow_lawful : Machines.Storage.RowsLawful oneRow :=
  ⟨oneRow_law.1, oneRow_law.2, oneRow_ok.2.1, oneRow_ok.2.2⟩

theorem init_g4 : group4 167772161#u32 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group4_spec (167772161#u32)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

theorem init_g6 : group6 0#u128 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (0#u128)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

/-- `Udp.new` accepts `net`'s real default configuration and builds `initLayer`. -/
theorem udp_new_net_default :
    Udp.new memOne defaultConfig defaultHost defaultArenas = ok (some initLayer) := by
  have h21 : (2#usize : Usize) * 1#usize = ok 2#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.mul_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
    have : z = 2#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have h28 : (2#usize : Usize) * 8#usize = ok 16#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))
    have : z = 16#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have h2p : (2#usize : Usize) * 8192#usize = ok 16384#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.mul_spec (x := 2#usize) (y := 8192#usize) (by scalar_tac))
    have : z = 16384#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have hlay : memory.layout defaultConfig =
      ok ⟨1#usize, 8#usize, 8192#usize, 16#usize, 16384#usize⟩ := by
    unfold memory.layout defaultConfig
    simp only [h21, h28, h2p, bind_ok]
  have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : z = 1#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  obtain ⟨half, hhalf, hhalfv⟩ :=
    ok_of_spec' (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  have hhalf_ge : 8192 ≤ half.val := by
    have hmx : 4294967295 ≤ Usize.max := by scalar_tac
    have hm : core.num.Usize.MAX.val = Usize.max := by scalar_tac
    have h2 : (2#usize).val = 2 := rfl
    rw [hhalfv, hm, h2]; omega
  have hlt01 : (0#usize : Usize) < 1#usize := by decide
  have hnlt11 : ¬ ((1#usize : Usize) < 1#usize) := by decide
  have hqf1 : memory.queues_fit_loop (refS Meta) (refS U8) oneRow (some sock0)
      ⟨1#usize, 8#usize, 8192#usize, 16#usize, 16384#usize⟩ half 1#usize 1#usize = ok true := by
    rw [memory.queues_fit_loop]
    simp only [hnlt11, ↓reduceIte]
  have hqf0 : memory.queues_fit_loop (refS Meta) (refS U8) oneRow (some sock0)
      ⟨1#usize, 8#usize, 8192#usize, 16#usize, 16384#usize⟩ half 1#usize 0#usize = ok true := by
    rw [memory.queues_fit_loop]
    simp only [hlt01, ↓reduceIte]
    have hrow : oneRow.row (some sock0) 0#usize = ok (some sock0) := rfl
    have hm : (refS Meta).as_ref sock0.rx.meta = ok sock0.rx.meta := rfl
    have hp : (refS U8).as_ref sock0.rx.payload = ok sock0.rx.payload := rfl
    rw [hrow, bind_ok]
    change (do
      let s ← (refS Meta).as_ref sock0.rx.meta
      let rx_m := Slice.len s
      let s1 ← (refS Meta).as_ref sock0.tx.meta
      let tx_m := Slice.len s1
      let s2 ← (refS U8).as_ref sock0.rx.payload
      let rx_p := Slice.len s2
      let s3 ← (refS U8).as_ref sock0.tx.payload
      let tx_p := Slice.len s3
      if (rx_m < 8#usize) || (rx_m > half) then ok false
      else if (tx_m < 8#usize) || (tx_m > half) then ok false
      else if (rx_p < 8192#usize) || (rx_p > half) then ok false
      else if (tx_p < 8192#usize) || (tx_p > half) then ok false
      else do
        let at1 ← 0#usize + 1#usize
        memory.queues_fit_loop (refS Meta) (refS U8) oneRow (some sock0)
          ⟨1#usize, 8#usize, 8192#usize, 16#usize, 16384#usize⟩ half 1#usize at1) = ok true
    have hmlen : (Slice.len netQueue8192.meta).val = 8 := by
      simp only [Slice.len, netQueue8192, Slice.from_val, List.length_replicate]
      rfl
    have hplen : (Slice.len netQueue8192.payload).val = 8192 := by
      simp only [Slice.len, netQueue8192, Slice.from_val, List.length_replicate]
      rfl
    have hc1f : ((Slice.len netQueue8192.meta < 8#usize) || (Slice.len netQueue8192.meta > half)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact ⟨by show ¬ (Slice.len netQueue8192.meta).val < 8; omega,
             by show ¬ half.val < (Slice.len netQueue8192.meta).val; omega⟩
    have hc2f : ((Slice.len netQueue8192.payload < 8192#usize) || (Slice.len netQueue8192.payload > half)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact ⟨by show ¬ (Slice.len netQueue8192.payload).val < 8192; omega,
             by show ¬ half.val < (Slice.len netQueue8192.payload).val; omega⟩
    simp only [refS, bind_ok, sock0, hc1f, hc2f, Bool.false_eq_true, ↓reduceIte, h01]
    exact hqf1
  have hqf : memory.queues_fit (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow (some sock0)
      ⟨1#usize, 8#usize, 8192#usize, 16#usize, 16384#usize⟩ = ok true := by
    unfold memory.queues_fit
    rw [hhalf, bind_ok, show oneRow.count (some sock0) = ok 1#usize from rfl, bind_ok]
    exact hqf0
  have hnl1 : Udp.new_loop memOne 1#usize (some sock0) 1#usize = ok (some sock0) := by
    rw [Udp.new_loop]
    simp only [hnlt11, ↓reduceIte]
  have hnl0 : Udp.new_loop memOne 1#usize (some sock0) 0#usize = ok (some sock0) := by
    rw [Udp.new_loop]
    simp only [hlt01, ↓reduceIte]
    have hrm : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut (some sock0) 0#usize =
        ok (some sock0, fun o => o) := rfl
    have hcl : Socket.close (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0 = ok sock0 := by
      unfold Socket.close Queue.clear
      simp only [bind_ok]
      rfl
    have hclr : Queue.clear (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0.tx = ok sock0.tx := rfl
    rw [hrm, bind_ok]
    show (do
      let rows1 ← (do
        let row1 ← Socket.close (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0
        let q ← Queue.clear (refS Meta) (mutS Meta) (refS U8) (mutS U8) row1.tx
        ok (some { row1 with deferred := false, tx := q }))
      let at1 ← 0#usize + 1#usize
      Udp.new_loop memOne 1#usize rows1 at1) = ok (some sock0)
    rw [hcl, bind_ok, hclr, bind_ok, bind_ok, h01, bind_ok]
    exact hnl1
  unfold Udp.new
  have hcfg : ((defaultConfig.entries = 0#usize) || (defaultConfig.payload_bytes < MIN_RECEIVE_BUFFER)) = false := by
    unfold defaultConfig MIN_RECEIVE_BUFFER
    decide
  simp only [hcfg, Bool.false_eq_true, ↓reduceIte, defaultHost, defaultArenas, init_g4, init_g6, hlay, bind_ok]
  rw [show memOne.coreconvertAsRefSelf_AddressesAddressesInst.as_ref noAddrs = ok noAddrs from rfl, bind_ok,
    any_group_none, bind_ok]
  simp only [show noAddrs.any_ip = false from rfl, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hc0 : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.count (some sock0) = ok 1#usize := rfl
  have hcnt_ok : ¬ ((1#usize : Usize) < 1#usize) := by decide
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hc0, bind_ok, hcnt_ok]
  rw [show memory.queues_fit memOne.coreconvertAsRefSelf_MetaSliceMetaInst
      memOne.coreconvertAsMutSelf_MetaSliceMetaInst memOne.coreconvertAsRefSelf_PayloadSliceU8Inst
      memOne.coreconvertAsMutSelf_PayloadSliceU8Inst memOne.fictionet_corelayerRowsSelf_RowsSocketInst
      (some sock0) ⟨1#usize, 8#usize, 8192#usize, 16#usize, 16384#usize⟩ = ok true from hqf]
  have hs4 : source4_of 167772161#u32 noAddrs = ok 167772161#u32 := by
    unfold source4_of; simp
  have bootstrap : BootstrapMode.configured memOne = ok ⟨.Off, ()⟩ := by
    unfold BootstrapMode.configured
    change ((ok Bootstrap.Off : Result Bootstrap) >>= fun b => ok (⟨b, ()⟩ : BootstrapMode Unit)) = _
    simp only [Bind.bind, bind_ok]
  simp only [bind_ok, ↓reduceIte, hnl0, hs4, bootstrap]
  rfl

/-- Check B2 witness: `Udp.new` accepts `net`'s real default 8192-byte
configuration (closed configuration, proved on the foundations). -/
theorem udp_starts_net_default :
    ∃ s, Udp.new memOne defaultConfig defaultHost defaultArenas = ok (some s) :=
  ⟨initLayer, udp_new_net_default⟩

#print axioms udp_starts_net_default

/-- Non-vacuity witness: `net`'s real default UDP configuration (8 `Meta`
entries, 8192-byte rx and tx payload buffers, IPv4 source `10.0.0.1`, MTU 1500
`MMS_S = 1480/1460`) satisfies EVERY hypothesis of `UdpLayerTop.udp_meets_rfc`. -/
theorem net_default_8192_meets_rfc :
    type_of% (UdpLayerTop.udp_meets_rfc memOne (lawfulS Meta) (lawfulS U8) oneRow_lawful
      defaultConfig defaultHost defaultArenas initLayer udp_new_net_default) :=
  UdpLayerTop.udp_meets_rfc memOne (lawfulS Meta) (lawfulS U8) oneRow_lawful
    defaultConfig defaultHost defaultArenas initLayer udp_new_net_default

#print axioms net_default_8192_meets_rfc

/-- An empty byte slice. -/
def emptySl : Slice U8 := sl []

/-- `Udp.call` binding port 53 on `initLayer` succeeds at handle `0` and leaves
`bound53Layer`. -/
theorem init_bind53 :
    Udp.call memOne initLayer 0#u64 (.Bind ⟨none, 53#u16, none⟩) emptySl =
      ok (some (.Bound (.Bound ⟨none, 53#u16, none⟩) (some 0#usize)), bound53Layer, emptySl) := by
  have h01 : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : z = 1#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have hlt01 : (0#usize : Usize) < 1#usize := by decide
  have hnlt11 : ¬ ((1#usize : Usize) < 1#usize) := by decide
  have h53ne0 : (53#u16 : U16) ≠ 0#u16 := by decide
  have hsb : Socket.bind (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0 ⟨none, 53#u16, none⟩ =
      ok (.Bound ⟨none, 53#u16, none⟩, sock53Bound) := by
    unfold Socket.bind Socket.receive_port
    simp only [sock0, sock53Bound, h53ne0, ↓reduceIte, bind_ok]
  have hck : Socket.check_source (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock53Bound 167772161#u32
      0#u128 noAddrs = ok sock53Top := by
    have hq : Queue.check_sources (refS Meta) (mutS Meta) (refS U8) (mutS U8) netQueue8192 167772161#u32
        0#u128 noAddrs = ok netQueue8192 := by
      have hnlt : ¬ ((0#usize : Usize) < netQueue8192.len) := by
        rw [show netQueue8192.len = 0#usize from rfl]; decide
      unfold Queue.check_sources
      simp only [refS, bind_ok]
      rw [Queue.check_sources_loop]
      simp only [hnlt, ↓reduceIte, bind_ok]
    have h4 : check 167772161#u32 0#u128 noAddrs (.V4 (Std.Array.repeat 4#usize 0#u8)) =
        ok SourceCheck.Held := by
      have hz : core.num.U32.from_be_bytes (Std.Array.repeat 4#usize 0#u8) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
      unfold check; simp [lift, hz, init_g4]
    have h6 : check 167772161#u32 0#u128 noAddrs (.V6 (Std.Array.repeat 16#usize 0#u8)) =
        ok SourceCheck.Unchecked := by
      have hz : core.num.U128.from_be_bytes (Std.Array.repeat 16#usize 0#u8) = 0#u128 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
      unfold check; simp [lift, hz, init_g6]
    unfold Socket.check_source
    simp only [sock53Bound, h4, h6, hq, bind_ok]
    rfl
  have hloop1 : Udp.bind_loop0 memOne (some sock0) 167772161#u32 0#u128 noAddrs 53#u16 1#usize 0#usize
      1#usize = ok (.Bound ⟨none, 53#u16, none⟩, some 0#usize, some sock53Top) := by
    rw [Udp.bind_loop0]
    simp only [hnlt11, ↓reduceIte]
    dsimp only [memOne]
    rw [show oneRow.row_mut (some sock0) 0#usize = ok (some sock0, fun o => o) from rfl]
    simp [hsb, show refAd.as_ref noAddrs = ok noAddrs from rfl, hck]
  have hloop0 : Udp.bind_loop0 memOne (some sock0) 167772161#u32 0#u128 noAddrs 53#u16 1#usize
      core.num.Usize.MAX 0#usize =
      ok (.Bound ⟨none, 53#u16, none⟩, some 0#usize, some sock53Top) := by
    rw [Udp.bind_loop0]
    simp only [hlt01, ↓reduceIte]
    have hr0 : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.row (some sock0) 0#usize = ok (some sock0) := rfl
    have hp0 : sock0.port = 0#u16 := rfl
    rw [hr0]
    simp only [bind_ok, hp0, ↓reduceIte, h01, hloop1]
  have hbind : Udp.bind memOne initLayer ⟨none, 53#u16, none⟩ =
      ok (.Bound (.Bound ⟨none, 53#u16, none⟩) (some 0#usize), bound53Layer) := by
    unfold Udp.bind
    have hc0 : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.count initLayer.rows = ok 1#usize := rfl
    simp only [h53ne0, ↓reduceIte, hc0, bind_ok]
    rw [show initLayer.rows = some sock0 from rfl, show initLayer.source4 = 167772161#u32 from rfl,
      show initLayer.source6 = 0#u128 from rfl, show initLayer.addresses = noAddrs from rfl, hloop0]
    simp only [bind_ok]
    rfl
  unfold Udp.call
  dsimp only
  rw [hbind]
  simp only [bind_ok]
  rfl

/-- `bound53Layer` has empty send queues and no pending send error, so `prepare`
answers `none` (it owes no output). -/
theorem bound53_not_owes :
    ¬ ∃ hd s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare memOne bound53Layer 0#u64 =
        ok (some hd, s') := by
  have hq : ∀ i s, i.val < (1#usize).val → oneRow.row bound53Layer.rows i = ok (some s) →
      txInv (refS Meta) (refS U8) s.tx := by
    intro i s hi hrow
    obtain ⟨-, hs⟩ := oneRow_some hi hrow
    simp only [bound53Layer, Option.some.injEq] at hs
    subst hs
    intro met pay hm hp
    simp only [refS, Result.ok.injEq] at hm hp
    subst hm hp
    exact ⟨by simp only [sock53Top, netQueue8192, Slice.length, Slice.from_val, List.length_replicate]; exact Nat.zero_le 8,
      fun h => absurd rfl h,
      fun k hk => by simp only [sock53Top, netQueue8192] at hk; exact absurd hk (Nat.not_lt_zero k)⟩
  obtain ⟨o, self1, hprep, hrows1, hm⟩ :=
    send_rfc (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow refAd .Off bound53Layer rfl 0#u64 1#usize
      (lawfulS Meta) (lawfulS U8) oneRow_law rfl rfl rfl hq (by
        obtain ⟨ad, had, h4, h6⟩ := noAddrs_ok bound53Layer.source4
        refine ⟨ad, had, h4, h6, fun i s met m hi hrow hne _ _ => absurd ?_ hne⟩
        obtain ⟨-, hs⟩ := oneRow_some hi hrow
        simp only [bound53Layer, Option.some.injEq] at hs
        subst hs; rfl)
  rintro ⟨hd, s', hp⟩
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare memOne bound53Layer 0#u64 = _ at hprep
  rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨-, i, s, -, -, -, -, -, -, -, -, hi, hrow, hne, -⟩ := hm
  rw [hrows1] at hrow
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [bound53Layer, Option.some.injEq] at hs
  subst hs
  exact hne rfl

/-- `Receive 0` on `bound53Layer` returns `Received 0 none` because its receive
queue is empty. -/
theorem bound53_recv_none :
    Udp.call memOne bound53Layer 0#u64 (.Receive 0#usize) emptySl =
      ok (some (.Received 0#usize none), bound53Layer, emptySl) := by
  have hlen0 : sock53Top.rx.len = 0#usize := rfl
  have hrec : Socket.receive (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock53Top 0#usize emptySl =
      ok (some (.Received 0#usize none), sock53Top, emptySl) := by
    unfold Socket.receive Queue.front
    rw [hlen0]
    simp only [↓reduceIte, bind_ok]
  unfold Udp.call
  dsimp only
  have hrm : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut bound53Layer.rows 0#usize =
      ok (some sock53Top, fun o => o) := rfl
  rw [hrm]
  simp only [bind_ok]
  change (Socket.receive (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock53Top 0#usize emptySl >>=
    fun (o1, s1, out1) => ok (o1, { bound53Layer with rows := some s1 }, out1)) = _
  rw [hrec]
  simp only [Bind.bind, bind_ok]
  rfl

theorem forall₂_singleton_left {α β : Type} {R : α → β → Prop} {a : α} {bs : List β}
    (h : List.Forall₂ R [a] bs) : ∃ b, bs = [b] ∧ R a b := by
  cases h with
  | cons hab hnil => cases hnil; exact ⟨_, rfl, hab⟩

theorem forall₂_nil_left {α β : Type} {R : α → β → Prop} {bs : List β}
    (h : List.Forall₂ R [] bs) : bs = [] := by
  cases h; rfl

theorem runs_nil_inv {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {q : Q}
    (h : Machines.Rfc.Runs init step [] q) : init q := by
  generalize hl : ([] : List E) = xs at h
  cases h with
  | nil hi => exact hi
  | snoc _ _ => simp at hl

theorem runs_snoc_inv {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l : List E} {e : E} {q' : Q}
    (h : Machines.Rfc.Runs init step (l ++ [e]) q') :
    ∃ q, Machines.Rfc.Runs init step l q ∧ step q e q' := by
  generalize hl : l ++ [e] = xs at h
  cases h with
  | nil _ => simp at hl
  | snoc hr hs =>
    rename_i log' q0 e'
    have hlen : l.length = log'.length := by
      have := congrArg List.length hl
      simp at this
      exact this
    obtain ⟨rfl, h2⟩ := List.append_inj hl hlen
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact ⟨q0, hr, hs⟩

theorem runs_triple {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {e1 e2 e3 : E} {q3 : Q}
    (h : Machines.Rfc.Runs init step (([e1] ++ [e2]) ++ [e3]) q3) :
    ∃ q0 q1 q2, init q0 ∧ step q0 e1 q1 ∧ step q1 e2 q2 ∧ step q2 e3 q3 := by
  obtain ⟨q2, h2, s3⟩ := runs_snoc_inv h
  obtain ⟨q1, h1, s2⟩ := runs_snoc_inv h2
  have h1' : Machines.Rfc.Runs init step ([] ++ [e1]) q1 := h1
  obtain ⟨q0, h0, s1⟩ := runs_snoc_inv h1'
  exact ⟨q0, q1, q2, runs_nil_inv h0, s1, s2, s3⟩

/-- Every `Udp.Host.Ev` carries at least one visible item on one of its four
sides. -/
theorem ev_side_nonempty {M : Type} (e : Udp.Host.Ev M) :
    e.below ≠ [] ∨ e.above ≠ [] ∨ e.up ≠ [] ∨ e.down ≠ [] := by
  cases e with
  | step ev r =>
    cases ev <;> simp [Udp.Host.Ev.below, Udp.Host.Ev.above, Udp.Host.Ev.up, Udp.Host.Ev.down]
  | take _ _ _ => simp [Udp.Host.Ev.above]
  | send _ _ _ _ => simp [Udp.Host.Ev.down]
  | failSend _ _ _ _ => simp [Udp.Host.Ev.up]
  | takeError _ => simp [Udp.Host.Ev.below]
  | deliverError _ => simp [Udp.Host.Ev.up]
  | upperRefusal => simp [Udp.Host.Ev.above]

/-- A sub-log whose only visible items are one `above` call `w` (which always
produces a non-empty `up`) and one `up` item `u` consists of a single event. -/
theorem single_above_up {M : Type} {es : List (Udp.Host.Ev M)} {w : Udp.Host.Call}
    {u : Udp.Host.Up M}
    (hb : es.flatMap Udp.Host.Ev.below = [])
    (ha : es.flatMap Udp.Host.Ev.above = [w])
    (hu : es.flatMap Udp.Host.Ev.up = [u])
    (hd : es.flatMap Udp.Host.Ev.down = [])
    (hw : ∀ e : Udp.Host.Ev M, e.above = [w] → e.up ≠ []) :
    ∃ e, es = [e] ∧ e.below = [] ∧ e.above = [w] ∧ e.up = [u] ∧ e.down = [] := by
  induction es with
  | nil => simp at ha
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at hb hd
    simp only [List.flatMap_cons] at ha hu
    cases hea : e.above with
    | nil =>
      rw [hea, List.nil_append] at ha
      cases heu : e.up with
      | nil =>
        rcases ev_side_nonempty e with h | h | h | h
        · exact absurd hb.1 h
        · exact absurd hea h
        · exact absurd heu h
        · exact absurd hd.1 h
      | cons u1 us1 =>
        rw [heu, List.cons_append, List.cons.injEq] at hu
        obtain ⟨-, hus⟩ := hu
        rw [List.append_eq_nil_iff] at hus
        have hmem : ∃ e' ∈ rest, e'.above = [w] := by
          have : w ∈ rest.flatMap Udp.Host.Ev.above := by rw [ha]; simp
          obtain ⟨e', he', hwe'⟩ := List.mem_flatMap.1 this
          have hsub : e'.above = [w] := by
            cases h1 : e'.above with
            | nil => simp [h1] at hwe'
            | cons a ws =>
              have hlen : (rest.flatMap Udp.Host.Ev.above).length = 1 := by rw [ha]; rfl
              have hle : e'.above.length ≤ (rest.flatMap Udp.Host.Ev.above).length := by
                clear this ih ha hb hd hus hwe' h1 hlen
                induction rest with
                | nil => cases he'
                | cons x xs ixs =>
                  simp only [List.flatMap_cons, List.length_append]
                  rcases List.mem_cons.1 he' with rfl | hmem'
                  · omega
                  · have := ixs hmem'; omega
              rw [h1] at hwe' hle
              cases ws with
              | nil => simp at hwe'; subst hwe'; rfl
              | cons _ _ =>
                simp only [List.length_cons] at hle
                omega
          exact ⟨e', he', hsub⟩
        obtain ⟨e', he', hwe'⟩ := hmem
        have heu' : e'.up = [] := List.flatMap_eq_nil_iff.1 hus.2 e' he'
        exact absurd heu' (hw e' hwe')
    | cons w1 ws1 =>
      rw [hea, List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, hws⟩ := ha
      rw [List.append_eq_nil_iff] at hws
      have hea1 : e.above = [w1] := by rw [hea, hws.1]
      have hne := hw e hea1
      cases heu : e.up with
      | nil => exact absurd heu hne
      | cons u1 us1 =>
        rw [heu, List.cons_append, List.cons.injEq] at hu
        obtain ⟨rfl, hus⟩ := hu
        rw [List.append_eq_nil_iff] at hus
        cases rest with
        | nil => exact ⟨e, rfl, hb.1, hea1, by rw [heu, hus.1], hd.1⟩
        | cons e2 rest2 =>
          simp only [List.flatMap_cons, List.append_eq_nil_iff] at hb hd hws hus
          rcases ev_side_nonempty e2 with h | h | h | h
          · exact absurd hb.2.1 h
          · exact absurd hws.2.1 h
          · exact absurd hus.2.1 h
          · exact absurd hd.2.1 h

/-- A sub-log whose only visible item is one `below` input `b` consists of a
single event. -/
theorem single_below {M : Type} {es : List (Udp.Host.Ev M)} {b : Udp.Host.FromIp M}
    (hb : es.flatMap Udp.Host.Ev.below = [b])
    (ha : es.flatMap Udp.Host.Ev.above = [])
    (hu : es.flatMap Udp.Host.Ev.up = [])
    (hd : es.flatMap Udp.Host.Ev.down = []) :
    ∃ e, es = [e] ∧ e.below = [b] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [] := by
  cases es with
  | nil => simp at hb
  | cons e rest =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at ha hu hd
    simp only [List.flatMap_cons] at hb
    cases heb : e.below with
    | nil =>
      rcases ev_side_nonempty e with h | h | h | h
      · exact absurd heb h
      · exact absurd ha.1 h
      · exact absurd hu.1 h
      · exact absurd hd.1 h
    | cons b1 bs1 =>
      rw [heb, List.cons_append, List.cons.injEq] at hb
      obtain ⟨rfl, hbs⟩ := hb
      rw [List.append_eq_nil_iff] at hbs
      cases rest with
      | nil => exact ⟨e, rfl, by rw [heb, hbs.1], ha.1, hu.1, hd.1⟩
      | cons e2 rest2 =>
        simp only [List.flatMap_cons, List.append_eq_nil_iff] at ha hu hd hbs
        rcases ev_side_nonempty e2 with h | h | h | h
        · exact absurd hbs.2.1 h
        · exact absurd ha.2.1 h
        · exact absurd hu.2.1 h
        · exact absurd hd.2.1 h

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
  · obtain ⟨h, hp, -, -, hbad⟩ := hrej
    rw [he, Option.some.injEq] at hp; subst hp
    exact hbad (by decide +kernel)
  · obtain ⟨h, hp, hz, -⟩ := hrej
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hz (by decide)
  · obtain ⟨h, hp, hz, -⟩ := hrej
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hz (by decide)
  · obtain ⟨h, hp, hz, -⟩ := hrej
    rw [he, Option.some.injEq] at hp; subst hp; exact absurd hz (by decide)
  · revert hrej; decide +kernel

theorem ex_arrival_eq : Udp.Host.udpArrivalOf exDg = exArrivalTop := by
  unfold Udp.Host.udpArrivalOf Udp.Host.udpOptionsOf Udp.Host.udpOcts
  simp [exDg, exPacket, exBytes, exArrivalTop, exArrival, sl, Slice.length, Slice.from_val]

#rfc_acceptance UdpLayerTop.udp_meets_rfc
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, memory.Addresses, memOne, lawfulS Meta, lawfulS U8,
    oneRow_lawful, defaultConfig, defaultHost, defaultArenas, initLayer, udp_new_net_default, trivial⟩)
  (mutant Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple :=
    fun {X M P R AD} inst =>
      { Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple inst with
        arrive := fun self _ _ => ok (.Done, self) })
  (refutes := fun claim => by
    obtain ⟨Rel, hRel0, hMeets⟩ := claim memOne (lawfulS Meta) (lawfulS U8) oneRow_lawful
      defaultConfig defaultHost defaultArenas initLayer udp_new_net_default
    -- Step 1: bind port 53 on handle 0.
    let qBind : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8 :=
      (.Bind ⟨none, 53#u16, none⟩, emptySl)
    obtain ⟨ans1, s1, es1, hcall1, hRel1, -, -⟩ := hMeets.call 0#u64 qBind trivial hRel0
    dsimp only [qBind] at hcall1
    rw [show Udp.call memOne initLayer 0#u64 (.Bind ⟨none, 53#u16, none⟩) emptySl =
      ok (some (.Bound (.Bound ⟨none, 53#u16, none⟩) (some 0#usize)), bound53Layer, emptySl) from init_bind53] at hcall1
    simp only [bind_ok] at hcall1
    change ok ((some (.Bound (.Bound ⟨none, 53#u16, none⟩) (some 0#usize)), emptySl), bound53Layer) =
      ok (ans1, s1) at hcall1
    rw [Result.ok.injEq, Prod.mk.injEq] at hcall1
    obtain ⟨rfl, rfl⟩ := hcall1
    -- Step 2: deliver the worked datagram; the mutant silently drops it.
    let b2 : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport 17#u8 exDg)
    obtain ⟨a2, s2, harr2, -, hor2⟩ := hMeets.arrive 0#u64 b2 hRel1
    rw [Result.ok.injEq, Prod.mk.injEq] at harr2
    obtain ⟨rfl, rfl⟩ := harr2
    rcases hor2 with ⟨es2, hRel2, -, -, -, -⟩ | ⟨-, hOwes, -⟩
    swap
    · exact bound53_not_owes hOwes
    have hRel2 := hRel2 (by intro c; cases c)
    -- Step 3: receive on handle 0 returns `none`.
    let qRecv : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8 :=
      (.Receive 0#usize, emptySl)
    obtain ⟨ans3, s3, es3, hcall3, hRel3, -, -⟩ := hMeets.call 0#u64 qRecv trivial hRel2
    dsimp only [qRecv] at hcall3
    rw [show Udp.call memOne bound53Layer 0#u64 (.Receive 0#usize) emptySl =
      ok (some (.Received 0#usize none), bound53Layer, emptySl) from bound53_recv_none] at hcall3
    simp only [bind_ok] at hcall3
    change ok ((some (.Received 0#usize none), emptySl), bound53Layer) = ok (ans3, s3) at hcall3
    rw [Result.ok.injEq, Prod.mk.injEq] at hcall3
    obtain ⟨rfl, rfl⟩ := hcall3
    -- Extract the three step traces from Kept.
    have k0 := hMeets.kept hRel0
    have k1 := hMeets.kept hRel1
    have k2 := hMeets.kept hRel2
    have k3 := hMeets.kept hRel3
    obtain ⟨hb1, ha1, hu1, hd1⟩ := Machines.Calls.Kept.step k0 k1
    obtain ⟨hb2, ha2, hu2, hd2⟩ := Machines.Calls.Kept.step k1 k2
    obtain ⟨hb3, ha3, hu3, hd3⟩ := Machines.Calls.Kept.step k2 k3
    -- Pin es1 = [e1], es2 = [e2], es3 = [e3].
    have hu1' : es1.flatMap Udp.Host.Ev.up = [.result (.bind (.bound port53))] := by
      obtain ⟨u1, h1, hhead⟩ := forall₂_singleton_left hu1
      have hhead' : u1 = .result (.bind (.bound port53)) := hhead
      exact Eq.trans h1 (congrArg (fun x => [x]) hhead')
    have hd1' : es1.flatMap Udp.Host.Ev.down = [] := forall₂_nil_left hd1
    have hb1' : es1.flatMap Udp.Host.Ev.below = [] := hb1
    have ha1' : es1.flatMap Udp.Host.Ev.above = [.bind ⟨none, 53, none⟩] := ha1
    obtain ⟨e1, rfl, -, hae1, hue1, -⟩ := single_above_up hb1' ha1' hu1' hd1' (fun e he => by
      cases e with
      | step ev r => cases ev <;> simp [Udp.Host.Ev.above, Udp.Host.Ev.up] at he ⊢
      | _ => simp [Udp.Host.Ev.above] at he)
    have hb2' : es2.flatMap Udp.Host.Ev.below = [.arrival exArrivalTop] := by
      have h2 : es2.flatMap Udp.Host.Ev.below = [.arrival (Udp.Host.udpArrivalOf exDg)] := hb2
      rw [h2, ex_arrival_eq]
    have ha2' : es2.flatMap Udp.Host.Ev.above = [] := ha2
    have hu2' : es2.flatMap Udp.Host.Ev.up = [] := forall₂_nil_left hu2
    have hd2' : es2.flatMap Udp.Host.Ev.down = [] := forall₂_nil_left hd2
    obtain ⟨e2, rfl, hbe2, -, -, -⟩ := single_below hb2' ha2' hu2' hd2'
    have hu3' : es3.flatMap Udp.Host.Ev.up = [.result (.received none)] := by
      obtain ⟨u3, h3, hhead⟩ := forall₂_singleton_left hu3
      have hhead' : u3 = .result (.received none) := hhead
      exact Eq.trans h3 (congrArg (fun x => [x]) hhead')
    have hd3' : es3.flatMap Udp.Host.Ev.down = [] := forall₂_nil_left hd3
    have hb3' : es3.flatMap Udp.Host.Ev.below = [] := hb3
    have ha3' : es3.flatMap Udp.Host.Ev.above = [.receive port53 (some 0)] := by
      have h3 : es3.flatMap Udp.Host.Ev.above = [.receive port53 (some 0)] := ha3
      exact h3
    obtain ⟨e3, rfl, -, hae3, hue3, -⟩ := single_above_up hb3' ha3' hu3' hd3' (fun e he => by
      cases e with
      | step ev r => cases ev <;> simp [Udp.Host.Ev.above, Udp.Host.Ev.up] at he ⊢
      | _ => simp [Udp.Host.Ev.above] at he)
    -- Invert the 3-step run of `Udp.Host.form`.
    obtain ⟨q3, hrun3⟩ := k3.allowed
    simp only [List.nil_append] at hrun3
    obtain ⟨q0, q1, q2, ⟨-, rfl⟩, hst1, hst2, hst3⟩ := runs_triple hrun3
    -- Step 1: bind puts port53 in q1.host.ports, leaving held = [].
    cases e1 with
    | step ev1 r1 =>
      cases ev1 <;> simp [Udp.Host.Ev.above] at hae1
      cases r1 <;> simp [Udp.Host.Ev.up] at hue1
      subst hue1
      obtain ⟨-, -, -, ⟨-, hq1host⟩, -, -, -⟩ := hst1
      -- Step 2: arrival must deliver to port53, putting an entry in q2.host.held.
      cases e2 with
      | step ev2 r2 =>
        cases ev2 with
        | arrival set2 a2 =>
          simp only [Udp.Host.Ev.below, List.cons.injEq, Udp.Host.FromIp.arrival.injEq,
            and_true] at hbe2
          subst hbe2
          obtain ⟨hset2, -, -, hstep2, -, -, -⟩ := hst2
          have hset2' : set2 = { receiveBuffer := some 8192 } := hset2
          subst hset2'
          cases r2 with
          | arrival ar =>
            obtain ⟨⟨ctx, hctx, hall2⟩, hq2host⟩ := hstep2
            cases ar with
            | reject e l z =>
              exact ex_arrival_no_reject ctx hctx e l z hall2
            | unclaimed _ =>
              obtain ⟨⟨d, hd, hun⟩, -⟩ := hall2
              exact hun port53 (by rw [hq1host]; simp) (port53_receives ctx d hd)
            | lost p d =>
              obtain ⟨hacc, -, -, hwait | hex⟩ := hall2
              · obtain ⟨hl, hmem, -⟩ := hwait
                rw [hq1host] at hmem
                cases hmem
              · obtain ⟨h, hp, -, -, -, -, -, hdata, -⟩ := hacc
                have he : Udp.parseHeader exArrivalTop.bytes = some ⟨1234, 53, 11, 0x4A37⟩ := by decide
                rw [he, Option.some.injEq] at hp
                subst hp
                have hdlen : d.data.length = 3 := by rw [hdata]; decide
                have hlt : 8192 < exArrivalTop.options.length + d.data.length := hex.2
                have hopt0 : exArrivalTop.options.length = 0 := rfl
                omega
            | deliver p d opts tos =>
              obtain ⟨-, hpmem, -, -, -⟩ := hall2
              rw [hq1host] at hpmem
              simp only [List.mem_singleton] at hpmem
              subst hpmem
              -- Step 3: receive port53 returned none, contradicting held ≠ [].
              cases e3 with
              | step ev3 r3 =>
                cases ev3 <;> simp [Udp.Host.Ev.above] at hae3
                obtain ⟨rfl, -⟩ := hae3
                cases r3 <;> simp [Udp.Host.Ev.up] at hue3
                subst hue3
                obtain ⟨-, -, -, ⟨held', ⟨hnone, -⟩, -⟩, -, -, -⟩ := hst3
                exact hnone ⟨port53, d, opts, tos⟩ (by
                  rw [hq2host, hq1host]
                  simp [Udp.Host.State.afterArrival]) rfl
              | _ => simp [Udp.Host.Ev.above] at hae3
          | _ => cases hstep2
        | _ => simp [Udp.Host.Ev.below] at hbe2
      | _ => simp [Udp.Host.Ev.below] at hbe2
    | _ => simp [Udp.Host.Ev.above] at hae1)
  (pin := 7425365265051271891)

end UdpLayerAcceptance

/-! The shape of the top theorem (`#stack_shape`, checks B and C of
`crm/ideas/stack-acceptance-proposal-fable-20261123.md`): accepted.
`#guard_msgs` fails this file if the shape report changes. -/

/--
info: #stack_shape UdpLayerTop.udp_meets_rfc: accepted
constructor: start, fictionet_layer_udp.Udp.new on [mem, config, host, arenas] builds s₀
form: Machines.Calls.MeetsRfc
storage: hM, Machines.Storage.SliceLawful
storage: hP, Machines.Storage.SliceLawful
storage: hRows, Machines.Storage.RowsLawful
starts: UdpLayerAcceptance.udp_starts_net_default
-/
#guard_msgs in
#stack_shape UdpLayerTop.udp_meets_rfc (starts := UdpLayerAcceptance.udp_starts_net_default)

/-! B3 on this theorem: the same statement for one closed configuration,
a `Config` written in place, is refused: the theorem is for every
configuration the constructor accepts. The memory dictionary `mem` stays a
binder. `#guard_msgs` fails this file if the refusal changes. -/

namespace UdpLayerAcceptance

theorem udp_fixed_config
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD) (s₀ : Udp X M P R AD)
    (start : Udp.new mem ⟨1#usize, 8#usize, 8192#usize⟩ host arenas = ok (some s₀)) :
    type_of% (UdpLayerTop.udp_meets_rfc mem hM hP hRows ⟨1#usize, 8#usize, 8192#usize⟩ host
      arenas s₀ start) :=
  UdpLayerTop.udp_meets_rfc mem hM hP hRows _ host arenas s₀ start

/--
error: #stack_shape UdpLayerAcceptance.udp_fixed_config refused:
B3 (every configuration): the constructor's argument { sockets := 1#usize, entries := 8#usize, payload_bytes := 8192#usize } is not a binder, so it fixes the configuration; the theorem is for every configuration the constructor accepts
B3 (every configuration): the form's argument r fixes the value 1#usize; a literal stands only as a bound
B3 (every configuration): the form's argument r fixes the value 8#usize; a literal stands only as a bound
B3 (every configuration): the form's argument r fixes the value 8192#usize; a literal stands only as a bound
-/
#guard_msgs in
#stack_shape udp_fixed_config (starts := udp_starts_net_default)

end UdpLayerAcceptance

/-! The report of checks C5, C6, C7 and of the readings' configuration (B3, E):
`#stack_shape_report` (`RfcAcceptance.lean`, "The shape report";
`crm/ideas/spec-hole-classes-sweep-20261124.md`). Report only: it prints its
findings and fails no build, so it has no `#guard_msgs`. -/
#stack_shape_report UdpLayerTop.udp_meets_rfc
