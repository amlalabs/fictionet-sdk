import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_574c2b8d3bf1093c
import TcpLayer.Effect.Tcp.ArriveSlow
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.DestinationGroup

/-! # `Tcp::arrive`, the one place proofs read it

`Tcp.takes_arrive_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The specialized IPv4 arrival has the same result as the common typed arrival,
at the supplied path MTU. -/
theorem Tcp.arrive_with_mtu_eq
    {M B E R O : Type _} (mem : memory.Memory M B E R O) (self : Tcp M B E R O)
    (now : U64) (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) (mtu : U32) :
    Tcp.arrive_with_mtu mem self now below mtu = Tcp.arrive_slow mem self now below mtu := by
  unfold Tcp.arrive_with_mtu
  cases below with
  | ProbeDue _ _ => rfl
  | Upward up =>
    cases up with
    | Error _ _ => rfl
    | Transport protocol d =>
      obtain ⟨packet, endpoints, traffic, delivery, sourceClass, start, finish, specific, link, reply, directed, sourceDirected, outside, anycast⟩ := d
      cases endpoints with
      | V6 _ _ => rfl
      | V4 src dst =>
        cases delivery with
        | Multicast | Broadcast =>
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        | Unicast =>
          simp only [Tcp.arrive_slow_eq]
          obtain ⟨i, hi, -⟩ := Library.ok_of_spec
            (UScalar.ShiftRight_IScalar_spec dst 28#i32 (by decide) (by decide))
          have group : destination_group (.V4 src dst) =
              ok ((i = 14#u32) || (dst = core.num.U32.MAX)) := by
            simp only [destination_group, hi, bind_ok]
          simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, hi, group, lift]
          by_cases g14 : i = 14#u32
          · simp [g14]
          · by_cases gmax : dst = core.num.U32.MAX
            · simp [g14, gmax]
            · by_cases ce : traffic &&& 3#u8 = 3#u8
              · simp [g14, gmax, ce]
              · simp [g14, gmax, ce, transport_network]

/-- `Tcp::arrive` agrees with the typed datagram arrival. -/
theorem Tcp.takes_arrive_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (below : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice Std.U8)) (fictionet_interface_datagrams.Errored (Slice Std.U8))) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive memoryMemoryInst self now below =
      Tcp.arrive_slow memoryMemoryInst self now below self.device_mtu :=
  Tcp.arrive_with_mtu_eq memoryMemoryInst self now below self.device_mtu

/-- A transport datagram's typed delivery class and destination determine
whether the generated TCP entry takes its bytes or only advances the clock:
a unicast datagram to a group destination (RFC 1122 4.2.3.14) only advances
the clock. -/
theorem Tcp.takes_arrive_transport_eq
    {M B E R O : Type _} (mem : memory.Memory M B E R O) (self : Tcp M B E R O)
    (now : U64) (protocol : U8) (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
        self now (.Upward (.Transport protocol d)) =
      (match d.delivery with
        | .Unicast => do
          let group ← destination_group d.endpoints
          if group then do
            let (_, next) ← Tcp.step_clock mem self now
            ok (.Done, next)
          else do
            let network ← transport_network d.endpoints
            let syns ← source_syns d.source_class
            let traffic ← lift (d.traffic_class &&& 3#u8)
            let bytes ← fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d
            let (_, next) ← Tcp.take_with_mtu mem self network bytes syns (traffic = 3#u8) now self.device_mtu
            ok (.Done, next)
        | _ => do
          let (_, next) ← Tcp.step_clock mem self now
          ok (.Done, next)) := by
  -- Reduce the trait projection without unfolding the underlying arrival.
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive mem self now
    (.Upward (.Transport protocol d)) = _
  rw [Tcp.takes_arrive_eq, Tcp.arrive_slow_eq]
  cases h : d.delivery with
  | Unicast =>
    have kept : { d with delivery := .Unicast } = d := by rw [← h]
    simp only [h, bind_ok, uncurry_apply_pair, ↓reduceIte, kept]
  | Broadcast | Multicast =>
    simp only [h, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- At device MTU zero (the value `Tcp::new` sets and the shipping stack
keeps), `Tcp::arrive` takes a unicast transport datagram through
`take_with_ce` on its typed endpoints, source class and ECN bits, and only
steps the clock for any other delivery. -/
theorem Tcp.takes_arrive_zero_eq
    {M B E R O : Type _} (mem : memory.Memory M B E R O) (self : Tcp M B E R O)
    (now : U64) (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (zero : self.device_mtu = 0#u32) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive mem self now below =
      (match below with
      | .Upward (.Transport _ d) =>
        match d.delivery with
        | .Unicast => do
          let group ← destination_group d.endpoints
          if group then do
            let (_, next) ← Tcp.step_clock mem self now
            ok (.Done, next)
          else do
            let network ← transport_network d.endpoints
            let syns ← source_syns d.source_class
            let bytes ← fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d
            let (_, next) ← Tcp.take_with_ce mem self network bytes syns
              (decide (d.traffic_class &&& 3#u8 = 3#u8)) now
            ok (.Done, next)
        | _ => do
          let (_, next) ← Tcp.step_clock mem self now
          ok (.Done, next)
      | .Upward (.Error _ e) => do
        let (_, next) ← Tcp.step_clock mem self now
        let reported ← Tcp.report mem next e
        ok (.Done, reported)
      | .ProbeDue _ _ => do
        let (_, next) ← Tcp.step_clock mem self now
        ok (.Done, next)) := by
  simp only [Tcp.takes_arrive_eq, zero]
  rw [Tcp.arrive_slow_eq]
  cases below with
  | ProbeDue _ _ => rfl
  | Upward up =>
    cases up with
    | Error _ _ => rfl
    | Transport protocol d =>
      cases h : d.delivery with
      | Unicast =>
        have kept : { d with delivery := .Unicast } = d := by rw [← h]
        simp only [h, bind_ok, uncurry_apply_pair, ↓reduceIte, kept]
        rw [destination_group_eq]
        cases endpointsGroup d.endpoints <;> simp [lift, TcpEffect.Tcp.take_with_mtu_zero]
      | Broadcast | Multicast =>
        simp only [h, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- `Tcp::arrive` takes a unicast transport datagram through `take_with_mtu`
at the host's device MTU, on its typed endpoints, source class and ECN bits,
and only steps the clock for any other delivery. -/
theorem Tcp.takes_arrive_mtu_eq
    {M B E R O : Type _} (mem : memory.Memory M B E R O) (self : Tcp M B E R O)
    (now : U64) (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive mem self now below =
      (match below with
      | .Upward (.Transport _ d) =>
        match d.delivery with
        | .Unicast => do
          let group ← destination_group d.endpoints
          if group then do
            let (_, next) ← Tcp.step_clock mem self now
            ok (.Done, next)
          else do
            let network ← transport_network d.endpoints
            let syns ← source_syns d.source_class
            let bytes ← fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d
            let (_, next) ← Tcp.take_with_mtu mem self network bytes syns
              (decide (d.traffic_class &&& 3#u8 = 3#u8)) now self.device_mtu
            ok (.Done, next)
        | _ => do
          let (_, next) ← Tcp.step_clock mem self now
          ok (.Done, next)
      | .Upward (.Error _ e) => do
        let (_, next) ← Tcp.step_clock mem self now
        let reported ← Tcp.report mem next e
        ok (.Done, reported)
      | .ProbeDue _ _ => do
        let (_, next) ← Tcp.step_clock mem self now
        ok (.Done, next)) := by
  simp only [Tcp.takes_arrive_eq]
  rw [Tcp.arrive_slow_eq]
  cases below with
  | ProbeDue _ _ => rfl
  | Upward up =>
    cases up with
    | Error _ _ => rfl
    | Transport protocol d =>
      cases h : d.delivery with
      | Unicast =>
        have kept : { d with delivery := .Unicast } = d := by rw [← h]
        simp only [h, bind_ok, uncurry_apply_pair, ↓reduceIte, kept]
        rw [destination_group_eq]
        cases endpointsGroup d.endpoints <;> simp [lift]
      | Broadcast | Multicast =>
        simp only [h, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
