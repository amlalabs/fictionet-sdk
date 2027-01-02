import UdpLayer.Top.CallForm
import UdpLayer.Top.Form.Configured
import UdpLayer.Top.QueuesFit

/-! # The call `Udp::refit` in UDP's form

`refitApi` has the calls of UDP's user and `Udp::refit`, and `udpRefitReading` reads them as events of
`udpConfiguredForm`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The two queues of `queues` have one size, with no place exactly when they have no octet, and neither is longer than
half of `usize`. -/
def Matched (queues : memory.RowMemory M P) : Prop :=
  ∃ entries octets, HasSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst queues entries octets ∧ (entries = 0 ↔ octets = 0) ∧
    entries ≤ Usize.max / 2 ∧ octets ≤ Usize.max / 2

/-- The size of the receive queue of `queues`, which is that of the send queue when they are `Matched`. -/
def queueSizeOf (queues : memory.RowMemory M P) : Udp.Host.QueueSize where
  datagrams := (Udp.Host.readOr (mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref queues.rx.meta) (Slice.new Meta)).length
  octets := (Udp.Host.readOr (mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref queues.rx.payload) (Slice.new U8)).length

/-- A call of UDP's user, or `Udp::refit` with its place and its queues. -/
abbrev RefitCall (M P : Type) := Sum Qy (Usize × memory.RowMemory M P)

/-- The answer to it as `udpPullReading` has it. -/
def refitTold : Told Ab (Sum An Bool) Nr → Told Ab UdpPullAnswer Nr
  | .record report => .record report
  | .answer (.inl answer) => .answer (.inl answer)
  | .answer (.inr done) => .answer (.inr (.refitted done))
  | .never why => .never why

/-- UDP's reading, with `Udp::refit` as the call `.refit`. -/
def udpRefitReading :
    Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput) (Sum (Udp.Host.Up Msg) UdpSaid)
      (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp (Took Bl Nr) (Told Ab (Sum An Bool) Nr)
      (Asked fictionet_core.layer.NoUnit Ur (RefitCall M P)) (Item Rd Rf) where
  below := udpPullReading.below
  above past
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .call (.inl q) => udpPullReading.above (past.map refitTold) (.call (.inl q))
    | .call (.inr (slot, queues)) => .inr (.refit slot.val (queueSizeOf mem queues))
    | .refusal why => udpPullReading.above (past.map refitTold) (.refusal why)
  up heard := udpPullReading.up (refitTold heard)
  down := udpPullReading.down
  deferred := udpPullReading.deferred
  failed := udpPullReading.failed
  waiting := udpPullReading.waiting

/-- The calls of UDP's user, and `Udp::refit` with `Matched` queues. -/
def refitApi : Api (Udp X M P R AD) (RefitCall M P) (Sum An Bool) where
  call s now
    | .inl (command, out) => do
      let (answer, s', out') ← Udp.call mem s now command out
      ok (.inl (answer, out'), s')
    | .inr (slot, queues) => do
      let (done, s') ← Udp.refit mem s slot queues
      ok (.inr done, s')
  admits _ ask := ∀ slot queues, ask = .inr (slot, queues) → Matched mem queues

/-- The host's settings stay. -/
def KeepsSettings : UdpConfiguredEvent → Prop
  | .configure _ => False
  | _ => True

end UdpLayerTop
