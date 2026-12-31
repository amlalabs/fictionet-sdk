import TcpSegment
import RfcFormTcpReading
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake

/-! # A received SYN takes the general path

A segment the wire accepts carries its flags in octet 13 (RFC 9293 section
3.1), so for a SYN the SYN bit is set there and `Tcp::take` tries no
header-predicted path.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerListenMtu

/-- A segment the wire accepts with SYN set has the SYN bit in octet 13. -/
private theorem syn_octet_of_received {net : TcpProtoSpec.Network} {bytes : Slice U8}
    {seg : TcpProtoSpec.Segment}
    (received : TcpProtoSpec.Received net (TcpProtoSpec.HostCalls.tcpOcts bytes.val) (.accept seg))
    (syn : seg.header.flags.syn = true) (long : 20 ≤ bytes.val.length) :
    (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := by
  intro zero
  have flags := congrArg (fun header => header.flags.syn) received.2.2.2.2.2.1
  simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.Flags.ofNat] at flags
  rw [syn] at flags
  change true = (TcpProtoSpec.byteAt (TcpSegmentRfc.tb bytes.val) 13).testBit 1 at flags
  rw [TcpSegmentRfc.byteAt_tb bytes.val 13 (by omega), getElem!_pos bytes.val 13 (by omega)] at flags
  have bit : ((bytes.val[13]'(by omega)).val &&& 2).testBit 1 = Nat.testBit 0 1 := congrArg (Nat.testBit · 1) zero
  rw [Nat.testBit_and, ← flags] at bit
  exact absurd bit (by decide)

/-- **A received SYN takes the general path.** -/
theorem take_of_syn {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (syns : Syns) (traffic : U8) (now : U64) (mtu : U32)
    {wire : TcpProtoSpec.Network} {bytes : Slice U8} {seg : TcpProtoSpec.Segment}
    (received : TcpProtoSpec.Received wire (TcpProtoSpec.HostCalls.tcpOcts bytes.val) (.accept seg))
    (syn : seg.header.flags.syn = true) :
    Tcp.take mem s net bytes syns traffic now mtu =
      TcpEffect.takeGeneral mem s net bytes syns traffic now mtu := by
  obtain ⟨eff, clock, general⟩ := TcpLayerTopHandshakeArriveBase.take_falls_to_general_of_syn (mtu := mtu)
    mem s net bytes syns traffic now (syn_octet_of_received received syn)
  obtain ⟨rfl, -⟩ := TcpLayerStepClock.step_clock_ok mem clock
  rw [general, ← TcpLayerTakeGeneral.take_general_step mem s]

end TcpLayerListenMtu
