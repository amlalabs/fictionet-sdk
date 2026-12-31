import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Lemmas.V6.Icmp.V6Transport
import IpLayer.Top.Admission.Taken6AsHeld
import IpLayer.Top.Routed.Arrival6

/-! # An IPv6 packet for a transport arrives, or one with no next header -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

open scoped Classical

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {offset : Usize}
  {link : fictionet_interface_packets.LinkCast}

/-- `v6::deliver` of a packet for a transport. -/
theorem deliver_transport6 {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (upper : header.tail = .Upper protocol offset) (other : protocol ≠ 58#u8) :
    v6.deliver mem host now header link false p =
      if U32.max < header.end.val then ok (fictionet_core.layer.Arrival.Done, host)
      else (do
        let up ← v6.transport header protocol offset link p
        ok (fictionet_core.layer.Arrival.Up up, host)) := by
  have most : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
    rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
  unfold v6.deliver
  rw [upper]
  simp only [lift, bind_ok, gt_iff_lt, UScalar.lt_equiv, most]
  rw [ite_eq_right (show ¬ protocol = v6.ICMP6 by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; exact other)]

/-- `v6::transport` of a packet the host accepts with an address taken in. The datagram is the packet up to its end. -/
theorem transport_taking {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (ok_ : RoutedConfigOk c e4 e6 g4 g6) {taken : TakenAddress} (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper protocol offset) (other : protocol ≠ 58#u8)
    (short : header.end.val ≤ U32.max)
    (accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) protocol.val offset.val) :
    ∃ d record, v6.transport header protocol offset link p = ok (.Upward (.Transport protocol d)) ∧
      Recv6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) (link != .Unicast)
        (.transport protocol.val record) ∧
      ReadUp6 (.Upward (.Transport protocol d)) (.upward (.transport protocol.val record)) ∧
      (d.link = link ∧ wire d.packet.val = (wire p.val).take (limit6 (wire p.val))) ∧
      destination6 (wire d.packet.val) = destination6 (wire p.val) ∧
      ∃ position, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire d.packet.val)
        protocol.val position := by
  let c1 : Config := { c with mtu := 1280#usize, any_ip := false }
  obtain ⟨whole, -, -, -, -, jumbo, walk⟩ := decode6_readback p header decode
  rw [upper] at walk
  have placed := Placed6.of_decode decode upper short
  have addressed := accepted.2.1
  obtain ⟨up, record, sent⟩ := v6_transport_spec c1 e4 (withTaken6 e6 taken) g4 g6 (configOk_withTaken6 ok_ unicast) header
    protocol offset link p placed.long whole.2.1 placed.after placed.fits placed.inside short placed.limit placed.source
    placed.destination jumbo walk (addressed6_withTaken6 addressed rfl) ((accepted6_withTaken6 (c' := c1) addressed rfl).2 accepted)
    fun same => other (UScalar.eq_of_val_eq same)
  obtain ⟨d, rfl⟩ : ∃ d, up = .Upward (.Transport protocol d) := by
    have read := sent.read_up
    rcases up with (⟨protocol1, d⟩ | _) | _ <;> try exact read.elim
    exact ⟨d, by rw [UScalar.eq_of_val_eq read.1]⟩
  have delivered := sent.delivered protocol d rfl
  have ends : 40 ≤ limit6 (wire p.val) := by unfold limit6; omega
  have there : destination6 (wire d.packet.val) = destination6 (wire p.val) := by
    unfold destination6
    rw [delivered.packet_eq, IpLayerWireFacts.slice_take _ _ 24 16 (by omega)]
  have from_ : source6 (wire d.packet.val) = source6 (wire p.val) := by
    unfold source6
    rw [delivered.packet_eq, IpLayerWireFacts.slice_take _ _ 8 16 (by omega)]
  have still : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire d.packet.val) := by
    unfold Addressed6 at addressed ⊢
    rwa [there, from_]
  exact ⟨d, record, sent.transport_ok, recv6_withTaken6 (c' := c1) addressed rfl sent.recv, sent.read_up,
      ⟨delivered.link_eq, delivered.packet_eq⟩, there, _,
    (accepted6_withTaken6 (c' := c1) still rfl).1 delivered.accepted⟩

/-- **A whole IPv6 packet for a transport arrives, or one with no next header.** It is dropped, or the call hands it up: the
packet to its end, which the host accepts for that protocol. -/
theorem arrive_transport6 {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (now : U64) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8) (group : Bool)
    {header : fictionet_proto_ip.ipv6.Packet}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : (∃ offset, header.tail = .NoNext offset) ∨
      ∃ protocol offset, header.tail = .Upper protocol offset ∧ protocol ≠ 58#u8) :
    let taken := st.takenFor6 c₀ (callNow now) (wire p.val)
    ∃ a s' st0 out, (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s') ∧
      Answered6 mem c₀ h (callNow now) s st (.recv6 (wire p.val) group out) taken none st0 s' st0 ∧
      ((a = .Done ∧ out = .none) ∨
        ∃ protocol d record, a = .Up (.Upward (.Transport protocol d)) ∧ out = .transport protocol.val record ∧
          protocol ≠ 58#u8 ∧
          ReadUp6 (.Upward (.Transport protocol d)) (.upward out) ∧
          destination6 (wire d.packet.val) = destination6 (wire p.val) ∧
          ∃ position, Accepted6 (hostConfigTaking h.host taken) (wire d.packet.val) protocol.val position) := by
  intro taken
  rcases at_.arrive_decoded6 now forward group decode (by rcases tail with ⟨_, is⟩ | ⟨_, _, is, _⟩ <;> rw [is] <;> nofun)
    with ⟨s', st0, run, answered⟩ | ⟨s1, at1, clock, -, redirect, idle, -, addressed, names, called⟩
  · exact ⟨.Done, s', st0, .none, run, answered, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨whole, limit, -, -, to_, -, -⟩ := decode6_readback p header decode
  have there : destination6 (wire p.val) = natBytes 16 header.destination.val := by rw [destination6_eq _ whole.1, to_]
  rcases tail with ⟨offset, none_⟩ | ⟨protocol, offset, upper, other⟩
  · have walk : walked (hostConfigTaking h.host taken) (wire p.val) = .noNext := by
      rw [walked, walkFrom_taking]; exact noNext_of_decode decode none_
    obtain ⟨st0, answered⟩ := at1.silent6 (now := callNow now) clock redirect idle group there
      (fun _ => recv6_silent (fun _ _ accepted => by cases walk.symm.trans accepted.2.2) fun _ input => by
        obtain ⟨_, here⟩ := input.2.2.1; cases walk.symm.trans here)
      (.inl (.inr (.inr (.inr (.inr (.inl walk))))))
    refine ⟨.Done, s1, st0, .none, called.trans ?_, answered, .inl ⟨rfl, rfl⟩⟩
    rw [none_]
    unfold v6.deliver
    rw [none_]
    dsimp only
    rw [bind_ok]
    rfl
  rw [upper] at called
  dsimp only at called
  rw [deliver_transport6 upper other] at called
  by_cases long : U32.max < header.end.val
  · rw [ite_eq_left long, bind_ok] at called
    obtain ⟨st0, answered⟩ := at1.long6 clock redirect idle group decode upper long
    exact ⟨.Done, s1, st0, .none, called, answered, .inl ⟨rfl, rfl⟩⟩
  rw [ite_eq_right long] at called
  have accepted : Accepted6 (hostConfigTaking h.host taken) (wire p.val) protocol.val offset.val :=
    accepted6_taking.mpr ⟨whole, addressed, walked_of_decode decode upper⟩
  obtain ⟨d, record, run, received, read, -, kept⟩ := transport_taking (link := if group then .Multicast else .Unicast)
    at_.inv.cfgOk (fun d named => (names d named).2) decode upper other (by omega) accepted
  rw [run, bind_ok, bind_ok] at called
  have grouped : ((if group then .Multicast else .Unicast : fictionet_interface_packets.LinkCast) != .Unicast) = group := by
    cases group <;> simp
  rw [grouped] at received
  obtain ⟨st0, answered⟩ := at1.answers_recv6 (now := callNow now) clock redirect idle group there
    (out := .transport protocol.val record)
    (fun _ => ⟨.inl ⟨received, fun ⟨_, icmp⟩ => other (UScalar.eq_of_val_eq (Walk.upper.inj (accepted.2.2.symm.trans icmp.2.2)).1),
      fun position kept => (Whole.Accepted6.not_fragment accepted position kept).elim⟩, rfl⟩)
    fun q loopback _ => by
      dsimp only [Reason6]
      rw [loopback, at_.inv.loopback]
      refine accepted.not_dropped ?_
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      omega
  exact ⟨_, s1, st0, _, called, answered, .inr ⟨protocol, d, record, rfl, rfl, other, read, kept⟩⟩

end IpLayerTop
