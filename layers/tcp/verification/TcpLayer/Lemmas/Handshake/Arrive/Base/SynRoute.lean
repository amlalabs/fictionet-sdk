import TcpLayer.Lemmas.Handshake.Arrive.Base.SynMtuFree
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakeWithCe

/-! # The arrival of a SYN at the device MTU

`take_with_mtu` sends a SYN at a nonzero MTU to `take_general_with_mtu`; at
MTU 0 it is `take_with_ce`, which takes a SYN on the general path as well
(`take_falls_to_general_of_syn`). When the SYN's row reads no MTU
(`SynQuiet`), both are the same run (`run_syn_quiet`), so a `take_with_ce`
answer is the `take_with_mtu` answer at every MTU
(`take_with_mtu_of_take_with_ce_syn`), and the layer's arrival answers it
(`takes_arrive_of_take_with_ce_syn`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerArriveSynMtu

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A `Run` reads its host and call time only through the clock step. -/
theorem run_restep {s s' : Tcp M Bf Rn Rw Ow} {now now' : U64}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (same : Tcp.step_clock mem s now = Tcp.step_clock mem s' now')
    (run : Run mem s network bytes syns ce now mtu r t) :
    Run mem s' network bytes syns ce now' mtu r t := by
  cases run with
  | dropped c decode => exact .dropped (same.symm.trans c) decode
  | ignored c decode seg ignore => exact .ignored (same.symm.trans c) decode seg ignore
  | kept c decode seg keep found => exact .kept (same.symm.trans c) decode seg keep found

/-- The SYN bit in octet 13, as `take_falls_to_general_of_syn` reads it. -/
theorem syn_octet {bytes : Slice U8} {b : U8}
    (flags : Slice.index_usize bytes 13#usize = ok b) (syn : b &&& arrive.SYN ≠ 0#u8) :
    ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := by
  intro h20
  obtain ⟨b', read, value⟩ := TcpLayerAcceptable.ok_of_spec
    (Slice.index_usize_spec bytes 13#usize (by simp [Slice.length]; omega))
  rw [flags] at read
  obtain rfl := Library.ok_inj read
  intro zero
  apply syn
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  have get : bytes.val[13]! = bytes.val[13]'(by omega) := getElem!_pos bytes.val 13 (by omega)
  rw [value, get]
  simpa [arrive.SYN_eq] using zero

/-- On a SYN, `take_with_ce` is the general path at MTU 0. -/
theorem take_general_of_take_with_ce_syn {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {r : Arrived} {b : U8}
    (flags : Slice.index_usize bytes 13#usize = ok b) (syn : b &&& arrive.SYN ≠ 0#u8)
    (h : Tcp.take_with_ce mem s network bytes syns ce now = ok (r, s')) :
    Run mem s network bytes syns ce now 0#u32 r s' := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at h
  cases ce with
  | true => exact to_run mem h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨eff, hclk, htake⟩ := TcpLayerTopHandshakeArriveBase.take_falls_to_general_of_syn mem s
      network bytes syns now (syn_octet flags syn)
    rw [htake] at h
    refine run_restep ?_ (to_run mem h)
    rw [hclk]
    exact TcpLayerStepClock.step_clock_at_clock mem rfl

/-- **A `take_with_ce` answer to a SYN whose row reads no MTU is the
`take_with_mtu` answer at every MTU.** -/
theorem take_with_mtu_of_take_with_ce_syn (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {r : Arrived} {b : U8} (mtu : U32)
    (flags : Slice.index_usize bytes 13#usize = ok b) (syn : b &&& arrive.SYN ≠ 0#u8)
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → SynQuiet mem s1 network decoded sg eff)
    (h : Tcp.take_with_ce mem s network bytes syns ce now = ok (r, s')) :
    fictionet_layer_tcp.Tcp.take_with_mtu mem s network bytes syns ce now mtu = ok (r, s') := by
  by_cases zero : mtu = 0#u32
  · rw [zero, TcpEffect.Tcp.take_with_mtu_zero]; exact h
  · rw [TcpEffect.Tcp.take_with_mtu_general mem s network bytes syns ce now mtu zero
      (Or.inr ⟨b, flags, syn⟩)]
    exact of_run_with_mtu mem
      (run_syn_quiet laws quiet (take_general_of_take_with_ce_syn flags syn h))

/-- The layer's arrival of a unicast SYN whose row reads no MTU answers what
`take_with_ce` answers, at the host's device MTU. -/
theorem takes_arrive_of_take_with_ce_syn (laws : TcpStorageLaws mem)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {r : Arrived} {b : U8}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : TcpEffect.dgCe dg = ce)
    (flags : Slice.index_usize bytes 13#usize = ok b) (syn : b &&& arrive.SYN ≠ 0#u8)
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → SynQuiet mem s1 net decoded sg eff)
    (ht : Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s'))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false) :
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') :=
  TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s s' now proto dg haddr hnet hbytes
    hsy hce (take_with_mtu_of_take_with_ce_syn laws s.device_mtu flags syn quiet ht) unicast

end TcpLayerArriveSynMtu
