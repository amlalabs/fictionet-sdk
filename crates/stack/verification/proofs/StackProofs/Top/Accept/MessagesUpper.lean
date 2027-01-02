import StackProofs.Top.Accept.MessagesUdp
import UdpLayer.Top.RowsAged
import StackProofs.Top.Glue.PollPublicUdpUnclaimed

/-! # The sockets refuse a plain packet that is for none of them

`plain_refused`: a UDP datagram for a port that no row of UDP is bound to, and a packet of a protocol that is none of
ICMP, IGMP, TCP and UDP, come back to IP with the datagram it handed up. TCP does not hear of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open Machines.Storage
open StackGlue.Poll
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

/-- No row of UDP is bound to this port. -/
def PortFree {UM U P Rows Addr : Type} (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (rows : Rows)
    (port : Nat) : Prop :=
  ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some row) → row.port ≠ 0#u16 →
    row.port.val ≠ port

/-- Rows that only aged are bound as before. -/
theorem PortFree.aged {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : Rows} {port : Nat} (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (free : PortFree mem before port) (aged : UdpRowsAged mem before after) : PortFree mem after port := by
  intro i row read bound
  obtain ⟨o, _, was, _⟩ := law.1 before i
  cases o with
  | none => cases Library.ok_inj ((aged.none_ i was).symm.trans read)
  | some old =>
    obtain ⟨_, now, one⟩ := aged.some_ i old was
    cases Library.ok_inj (now.symm.trans read)
    rw [one.port] at bound ⊢
    exact free i old was bound

/-- A plain packet that is for no socket: a UDP datagram with a right checksum, or none, for a port that no row is bound
to, or a packet of another protocol. -/
def ForNone {UM U P Rows Addr : Type} (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (rows : Rows)
    (held : List (Nat × Nat)) (most : Nat) (b : List U8) : Prop :=
  PlainPacket held most b ∧
    ((octet b 9 = 17 ∧ 28 ≤ b.length ∧ word b 24 = b.length - 20 ∧
        (word b 26 = 0 ∨ (sum16 ((b.drop 12).take 8) + 17 + (b.length - 20) + sum16 (b.drop 20)) % 65535 = 0) ∧
        PortFree mem rows (word b 22)) ∨
      octet b 9 ∉ [1, 2, 6, 17])

variable {p : PublicProfile} {m : PublicModel p} {set : p.Sockets} {h : List PublicUdpHistoryItem}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {most : Nat} {b : Slice U8}

theorem plain_refused (on : PublicUdpOn m set.udp.udp h) (ok_ : RoutedConfigOk c e4 e6 g4 g6)
    (none_ : ForNone p.udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows (netsOf e4) most b.val)
    {proto : U8} (carries : proto.val = octet b.val 9) {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (up : HandsUp4 c e4 e6 g4 g6 b .Unicast dg) (now : U64) :
    ∃ why after, (socketUpper p.tcp p.udp).arrive set now (.Upward (.Transport proto dg)) = ok (some why, after) ∧
      refusal_of why = ok (some (dg, if octet b.val 9 = 17 then .Port else .Protocol)) ∧ after.tcp = set.tcp := by
  obtain ⟨plain, ⟨udp, least, length, sum, free⟩ | other⟩ := none_
  · obtain ⟨own, evidence, ctx, d, at_, accepted, port, single⟩ := udp_reads ok_ plain least length sum up
    obtain ⟨_, _, _, _, _, _, _, udpAt⟩ := on
    obtain ⟨next, refused⟩ := udpAt.state.arrive_unclaimed p.storage.udpLayer m.base.udpLayer now own (evidence proto)
      at_ accepted single (by rw [port]; exact free)
    refine ⟨_, _, socket_arrive_unclaimed p.tcp p.udp set now (UScalar.eq_of_val_eq (carries.trans (udp.trans (by simp [fictionet_layer_udp.PROTOCOL])))) refused, ?_, rfl⟩
    rw [udp]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    have apart : ∀ n : U8, octet b.val 9 ≠ n.val → proto ≠ n := fun n ne same => ne (by rw [← carries, same])
    refine ⟨_, _, socket_arrive_neither p.tcp p.udp set now (apart _ (by simpa [fictionet_layer_udp.PROTOCOL] using other.2.2.2))
      (apart _ (by simpa [fictionet_layer_tcp.PROTOCOL] using other.2.2.1)), ?_, rfl⟩
    rw [ite_eq_right other.2.2.2]; rfl

#print axioms plain_refused

end StackAccept
