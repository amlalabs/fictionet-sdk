import TcpLayer.Lemmas.Handshake.Arrive.Base.SynRoute
import TcpLayer.Lemmas.Close.Arrive.Common.FlagsOctet
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Effect.Tcp.StepClock

/-! # A segment to a found row that reads no MTU

The callers of the arrival glue that take a SYN know its row before the clock
step: found, in a state that is neither LISTEN, TIME-WAIT nor CLOSED, with no
timer due at the stepped clock and no TIME-WAIT deadline. That is `RowQuiet`
on the clock-stepped host (`rowQuiet_of_slot`), and `SynQuiet` for a SYN
(`synQuiet_of_slot`), and the flags octet of the
decoded SYN carries the SYN bit, so the layer's arrival answers what
`take_with_ce` answers at the host's device MTU
(`takes_arrive_of_take_with_ce_syn_slot`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral
open TcpLayerTopInv (TcpStorageLaws tcpTakes SlotSome)

set_option autoImplicit false

namespace TcpLayerArriveSynMtu

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A decoded segment whose row was found before the clock step, is neither
LISTEN, TIME-WAIT nor CLOSED, has no timer due at the stepped clock and no
TIME-WAIT deadline, is `RowQuiet` on the stepped host, whatever its flags. -/
theorem rowQuiet_of_slot {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {slot : Usize} {row : conn.Conn Bf Rn}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row)
    (notListen : row.incarnation.state ≠ .Listen) (notTw : row.incarnation.state ≠ .TimeWait)
    (notClosed : row.incarnation.state ≠ .Closed)
    (wake : ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) →
      ¬ (row.incarnation.timers.wake.val ≤ eff.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val))
    (far : ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) →
      ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)) :
    ∀ eff s1 decoded' (sg : arrive.Seg), Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg → RowQuiet mem s1 net decoded' eff := by
  intro eff s1 decoded' sg clock decode' _
  have same : decoded' = decoded := by
    cases Result.ok_injective (decode'.symm.trans decode); rfl
  subst same
  obtain ⟨-, s1Eq⟩ := TcpLayerStepClock.step_clock_ok mem clock
  obtain ⟨count, countRun, -, rowRun⟩ := selected
  refine ⟨slot, row, ?_, ?_, notListen, notTw, notClosed, wake eff s1 clock, far eff s1 clock⟩
  · subst s1Eq
    exact TcpLayerTopDataTake.find_for_congr mem s _ net _ _ rfl (fun _ => rfl) _ find
  · subst s1Eq; exact rowRun

/-- A decoded SYN whose row was found before the clock step, is neither
LISTEN, TIME-WAIT nor CLOSED, has no timer due at the stepped clock and no
TIME-WAIT deadline, is `SynQuiet` on the stepped host. -/
theorem synQuiet_of_slot {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {slot : Usize} {row : conn.Conn Bf Rn}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row)
    (notListen : row.incarnation.state ≠ .Listen) (notTw : row.incarnation.state ≠ .TimeWait)
    (notClosed : row.incarnation.state ≠ .Closed)
    (wake : ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) →
      ¬ (row.incarnation.timers.wake.val ≤ eff.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val))
    (twFar : row.incarnation.tw_at_far = false) :
    ∀ eff s1 decoded' sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg → SynQuiet mem s1 net decoded' sg eff := by
  intro eff s1 decoded' sg clock decode' seg
  refine ⟨?_, rowQuiet_of_slot decode find selected notListen notTw notClosed wake
    (fun _ _ _ ⟨_, far⟩ => Bool.false_ne_true (twFar ▸ far)) eff s1 decoded' sg clock decode' seg⟩
  have same : decoded' = decoded := by
    cases Result.ok_injective (decode'.symm.trans decode); rfl
  subst same
  obtain ⟨-, -, -, dataFits, -⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded' decode
  obtain ⟨sg', segRead, -, -, flagsEq, -⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded' bytes dataFits
  obtain rfl := Library.ok_inj (seg.symm.trans segRead)
  rw [flagsEq]; simpa using synSet

/-- **The layer's arrival of a unicast SYN to a found row that reads no MTU
answers what `take_with_ce` answers, at the host's device MTU.** -/
theorem takes_arrive_of_take_with_ce_syn_slot (laws : TcpStorageLaws mem)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {r : Arrived}
    {decoded : fictionet_proto_tcp.segment.Decoded} {slot : Usize} {row : conn.Conn Bf Rn}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : TcpEffect.dgCe dg = ce)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row)
    (notListen : row.incarnation.state ≠ .Listen) (notTw : row.incarnation.state ≠ .TimeWait)
    (notClosed : row.incarnation.state ≠ .Closed)
    (wake : ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) →
      ¬ (row.incarnation.timers.wake.val ≤ eff.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val))
    (twFar : row.incarnation.tw_at_far = false)
    (ht : Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s'))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false) :
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') :=
  takes_arrive_of_take_with_ce_syn laws s s' now proto dg haddr hnet hbytes hsy hce
    (TcpLayerTimeWaitRoute.flags_octet decode) (by simpa using synSet)
    (synQuiet_of_slot decode synSet find selected notListen notTw notClosed wake twFar) ht unicast

end TcpLayerArriveSynMtu
