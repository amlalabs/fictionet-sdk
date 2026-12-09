import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_c55109f799daa171
import UdpLayer.Effect.Take
import Library

/-! # `Takes.arrive` on `Udp`, the one place proofs read it

`Takes.arrive mem self now below` dispatches arrivals from IP:
- `Up.Upward (Upward.Transport _ d)` runs `Udp.take mem self d`;
- `Up.Upward (Upward.Error _ e)` runs `Udp.report mem self e` and leaves `self`
  unchanged;
- `Up.ProbeDue _ _` returns `(Arrival.Done, self)`.

`arrive_effect` states its run as `ArriveRun`.take`. This is the only file that unfolds `Takes.arrive` on `Udp`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `Takes.arrive` on `Udp` answers. -/
inductive ArriveRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) :
    fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) →
    (TakeArrival × Udp X M P R AD) → Prop
  /-- Transport datagram arrival: delegates to `Udp.take`. -/
  | transport {proto : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {out : TakeArrival × Udp X M P R AD}
      (take_run : TakeRun mem self d out) :
      ArriveRun mem self (.Upward (.Transport proto d)) out
  /-- ICMP error arrival: delegates to `Udp.report` and keeps `self`. -/
  | error {proto : U8} {e : fictionet_interface_datagrams.Errored (Slice U8)}
      {a : TakeArrival}
      (report_ok : Udp.report mem self e = ok a) :
      ArriveRun mem self (.Upward (.Error proto e)) (a, self)
  /-- Path probe notification: returns `Arrival.Done` and keeps `self`. -/
  | probe_due {proto : U8} {pn : fictionet_interface_datagrams.PathNotice} :
      ArriveRun mem self (.ProbeDue proto pn) (.Done, self)

theorem arrive_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {now : U64}
    {below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {out : TakeArrival × Udp X M P R AD}
    (h : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem self now below = ok out) :
    ArriveRun mem self below out := by
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive at h
  cases below with
  | Upward u =>
    cases u with
    | Transport proto d =>
      exact .transport (take_to_run h)
    | Error proto e =>
      obtain ⟨a, hrep, hret⟩ := Library.bind_ok_inv h
      cases Library.ok_inj hret
      exact .error hrep
  | ProbeDue proto pn =>
    cases Library.ok_inj h
    exact .probe_due

theorem arrive_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {now : U64}
    {below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {out : TakeArrival × Udp X M P R AD}
    (run : ArriveRun mem self below out) :
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem self now below = ok out := by
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
  match run with
  | .transport (take_run := ht) => exact take_of_run ht
  | .error (report_ok := hr) =>
    dsimp only
    rw [hr, bind_ok]
  | .probe_due => rfl

/-- `Takes.arrive` on `Udp` returns `out` if and only if an `ArriveRun` yields `out`. -/
theorem arrive_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (now : U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (out : TakeArrival × Udp X M P R AD) :
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem self now below = ok out ↔
      ArriveRun mem self below out :=
  ⟨arrive_to_run, arrive_of_run⟩

end UdpEffect
