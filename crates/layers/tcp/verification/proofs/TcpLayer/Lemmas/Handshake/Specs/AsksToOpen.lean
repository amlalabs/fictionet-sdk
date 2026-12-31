import PzBe
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import FictionetLayerTcp.Groups.Tcp_may_open

/-! # The segment that may open a connection, and its ports, as the RFC reads its header -/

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

private theorem ack_alone (x : BitVec 8) : x &&& 22#8 = 16#8 → x.toNat.testBit 2 = false ∧ x.toNat.testBit 4 = true := by
  revert x; decide

private theorem fixed : fictionet_proto_tcp.segment.FIXED_LEN.val = fixedHeaderLen := by
  simp [fictionet_proto_tcp.segment.FIXED_LEN_eq, fixedHeaderLen]

/-- A segment asks to open when it has a whole header with SYN, without RST and without ACK. -/
theorem asks_to_open_spec (bytes : Slice U8) :
    ∃ asks, asks_to_open bytes = ok asks ∧ (asks = true ↔ fixedHeaderLen ≤ bytes.length ∧
      (parseHeader (tcpOcts bytes.val)).flags.syn = true ∧ (parseHeader (tcpOcts bytes.val)).flags.rst = false ∧
      (parseHeader (tcpOcts bytes.val)).flags.ack = false) := by
  have size := Slice.len_val bytes
  have fixed := fixed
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

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}

/-- A segment may open a connection when it asks to, or when it has a whole header with ACK, without RST and without SYN,
and a cookie was sent. -/
theorem may_open_spec (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (bytes : Slice U8) :
    ∃ may asks, Tcp.may_open mem s bytes = ok may ∧ asks_to_open bytes = ok asks ∧ (asks = true → may = true) ∧
      (may = true → fixedHeaderLen ≤ bytes.length ∧ (parseHeader (tcpOcts bytes.val)).flags.rst = false ∧
        (asks = false → (parseHeader (tcpOcts bytes.val)).flags.ack = true ∧ s.cookie_sent_at ≠ none)) := by
  have fixed := fixed
  have size := Slice.len_val bytes
  obtain ⟨asks, asked, opens⟩ := asks_to_open_spec bytes
  unfold Tcp.may_open
  cases asks with
  | true =>
    exact ⟨true, true, by simp only [asked, bind_ok, ↓reduceIte], asked, id, fun _ =>
      ⟨(opens.mp rfl).1, (opens.mp rfl).2.2.1, nofun⟩⟩
  | false =>
  simp only [asked, bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases sent : s.cookie_sent_at with
  | none => exact ⟨false, false, rfl, rfl, nofun, nofun⟩
  | some sentAt =>
  by_cases long : Slice.len bytes ≥ fictionet_proto_tcp.segment.FIXED_LEN
  · have whole : fixedHeaderLen ≤ bytes.length := by
      have : fictionet_proto_tcp.segment.FIXED_LEN.val ≤ (Slice.len bytes).val := long
      omega
    obtain ⟨x, read, is⟩ := octet_read (bytes := bytes) 13#usize (by simp [fixedHeaderLen] at whole; scalar_tac)
    refine ⟨_, false, by simp only [core.option.Option.is_some, long, ↓reduceIte, read, lift, bind_ok]; rfl, rfl, nofun,
      fun acks => ⟨whole, ?_⟩⟩
    have flags := ack_alone x.bv (by
      have := congrArg UScalar.bv (of_decide_eq_true acks)
      have bits : arrive.ACK.bv = 16#8 ∧ (arrive.SYN ||| arrive.RST ||| arrive.ACK).bv = 22#8 := by
        simp only [arrive.SYN_eq, arrive.RST_eq, arrive.ACK_eq]; decide
      rw [← bits.1, ← bits.2]; exact this)
    simp only [parseHeader, Flags.ofNat, ← show x.val = byteAt (tcpOcts bytes.val) 13 from is]
    exact ⟨flags.1, fun _ => ⟨flags.2, nofun⟩⟩
  · exact ⟨false, false, by simp only [long, ↓reduceIte, ite_self], rfl, nofun, nofun⟩

/-- A segment with an ACK opens nothing at a host that sent no cookie. -/
theorem may_open_of_ack (never : s.cookie_sent_at = none) (ack : (parseHeader (tcpOcts bytes.val)).flags.ack = true) :
    Tcp.may_open mem s bytes = ok false := by
  obtain ⟨may, asks, run, asked, -, opens⟩ := may_open_spec mem s bytes
  obtain ⟨_, asked', syn⟩ := asks_to_open_spec bytes
  cases Library.ok_inj (asked.symm.trans asked')
  have no : asks = false := Bool.eq_false_iff.mpr fun yes => Bool.noConfusion (ack.symm.trans (syn.mp yes).2.2.2)
  have no : may = false := Bool.eq_false_iff.mpr fun yes => ((opens yes).2.2 no).2 never
  exact no ▸ run

/-- While no cookie was sent, an acknowledgment opens nothing: it arrives at once. -/
theorem arrive_of_ack {now : U64} {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    (never : s.cookie_sent_at = none)
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (ack : (parseHeader (tcpOcts bytes.val)).flags.ack = true) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      Tcp.arrive_ready mem s now (.Upward (.Transport protocol d)) := by
  refine TcpEffect.takes_arrive_plain fun _ _ same => ?_
  cases same
  exact ⟨bytes, data, may_open_of_ack never ack⟩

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
