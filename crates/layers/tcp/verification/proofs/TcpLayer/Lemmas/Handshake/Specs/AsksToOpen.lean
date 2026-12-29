import PzBe
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import FictionetLayerTcp.Groups.asks_to_open

/-! # The segment that asks to open, and its ports, as the RFC reads its header -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSpecs

variable {bytes : Slice U8}

private theorem octet_read (i : Usize) (inside : i.val < bytes.length) :
    ∃ x : U8, Slice.index_usize bytes i = ok x ∧ x.val = byteAt (tcpOcts bytes.val) i.val :=
  ⟨bytes.val[i.val], by simp [Slice.index_usize, inside], (TcpLayerTopHandshakeIcmpSpecs.byteAt_tcpOcts inside).symm⟩

private theorem syn_alone (x : BitVec 8) :
    x &&& 22#8 = 2#8 ↔ x.toNat.testBit 1 = true ∧ x.toNat.testBit 2 = false ∧ x.toNat.testBit 4 = false := by
  revert x; decide

/-- A segment asks to open when it has a whole header with SYN, without RST and without ACK. -/
theorem asks_to_open_spec (bytes : Slice U8) :
    ∃ asks, asks_to_open bytes = ok asks ∧ (asks = true ↔ fixedHeaderLen ≤ bytes.length ∧
      (parseHeader (tcpOcts bytes.val)).flags.syn = true ∧ (parseHeader (tcpOcts bytes.val)).flags.rst = false ∧
      (parseHeader (tcpOcts bytes.val)).flags.ack = false) := by
  have size := Slice.len_val bytes
  have fixed : fictionet_proto_tcp.segment.FIXED_LEN.val = fixedHeaderLen := by
    simp [fictionet_proto_tcp.segment.FIXED_LEN_eq, fixedHeaderLen]
  unfold asks_to_open
  by_cases long : Slice.len bytes ≥ fictionet_proto_tcp.segment.FIXED_LEN
  · have whole : fixedHeaderLen ≤ bytes.length := by
      have : fictionet_proto_tcp.segment.FIXED_LEN.val ≤ (Slice.len bytes).val := long
      omega
    obtain ⟨x, read, is⟩ := octet_read (bytes := bytes) 13#usize (by simp [fixedHeaderLen] at whole; scalar_tac)
    refine ⟨_, by simp only [long, ↓reduceIte, read, lift, bind_ok]; rfl, ?_⟩
    have flags := syn_alone x.bv
    simp only [parseHeader, Flags.ofNat, ← show x.val = byteAt (tcpOcts bytes.val) 13 from is, decide_eq_true_eq, whole, true_and]
    have bits : arrive.SYN.bv = 2#8 ∧ (arrive.SYN ||| arrive.RST ||| arrive.ACK).bv = 22#8 := by
      simp only [arrive.SYN_eq, arrive.RST_eq, arrive.ACK_eq]; decide
    rw [← bits.1, ← bits.2] at flags
    exact Iff.trans ⟨congrArg UScalar.bv, fun same => UScalar.eq_of_val_eq (congrArg BitVec.toNat same)⟩ flags
  · refine ⟨false, by simp only [long, ↓reduceIte], ⟨nofun, fun ⟨whole, _⟩ => absurd ?_ long⟩⟩
    show fictionet_proto_tcp.segment.FIXED_LEN.val ≤ (Slice.len bytes).val
    omega

/-- An acknowledgment asks to open nothing: it arrives at once. -/
theorem arrive_of_ack {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (ack : (parseHeader (tcpOcts bytes.val)).flags.ack = true) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      Tcp.arrive_ready mem s now (.Upward (.Transport protocol d)) := by
  obtain ⟨asks, run, opens⟩ := asks_to_open_spec bytes
  refine TcpEffect.takes_arrive_plain ?_ fun _ _ same => ?_
  · rintro _ _ ⟨_, _, same, rfl, read, asked⟩
    cases same
    cases Library.ok_inj (data.symm.trans read)
    cases Library.ok_inj (run.symm.trans asked)
    exact Bool.noConfusion (ack.symm.trans (opens.mp rfl).2.2.2)
  · cases same
    exact ⟨bytes, asks, data, run⟩

/-- The ports it is read with are those of its header. -/
theorem portsOf_spec (long : 4 ≤ bytes.length) :
    ∃ source destination, TcpEffect.portsOf bytes = ok (source, destination) ∧
      UInt16.ofNat source.val = (parseHeader (tcpOcts bytes.val)).srcPort ∧
      UInt16.ofNat destination.val = (parseHeader (tcpOcts bytes.val)).dstPort := by
  obtain ⟨a, ra, va⟩ := octet_read (bytes := bytes) 0#usize (by scalar_tac)
  obtain ⟨b, rb, vb⟩ := octet_read (bytes := bytes) 1#usize (by scalar_tac)
  obtain ⟨c, rc, vc⟩ := octet_read (bytes := bytes) 2#usize (by scalar_tac)
  obtain ⟨d, rd, vd⟩ := octet_read (bytes := bytes) 3#usize (by scalar_tac)
  refine ⟨_, _, by simp only [TcpEffect.portsOf, ra, rb, rc, rd, bind_ok]; rfl, ?_, ?_⟩
  · rw [Pz.be16_val, va, vb]; rfl
  · rw [Pz.be16_val, vc, vd]; rfl

end TcpLayerTopHandshakeSpecs
