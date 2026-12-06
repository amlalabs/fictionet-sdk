import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_c55109f799daa171
import UdpLayer.Effect.Take
import Library

/-! # `Takes.arrive` on `Udp`, the one place proofs read it

`Takes.arrive mem self now below` dispatches arrivals from IP:
- `Up.Upward (Upward.Transport _ d)` runs `Udp.take mem self d`;
- `Up.Upward (Upward.Error _ e)` runs `Udp.report mem self e` and leaves `self`
  unchanged;
- `Up.ProbeDue _ _` returns `(Arrival.Done, self)`.

`arrive_effect` states its run as `ArriveRun`, summing the call step with
`Udp.take`. This is the only file that unfolds `Takes.arrive` on `Udp`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `Takes.arrive` on `Udp` answers and the steps it takes. -/
inductive ArriveRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) :
    fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) →
    (TakeArrival × Udp X M P R AD) → Nat → Prop
  /-- Transport datagram arrival: delegates to `Udp.take`. -/
  | transport {proto : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {out : TakeArrival × Udp X M P R AD} {w_take : Nat}
      (take_run : TakeRun mem self d out w_take) :
      ArriveRun mem self (.Upward (.Transport proto d)) out (1 + w_take)
  /-- ICMP error arrival: delegates to `Udp.report` and keeps `self`. -/
  | error {proto : U8} {e : fictionet_interface_datagrams.Errored (Slice U8)}
      {a : TakeArrival}
      (report_ok : Udp.report mem self e = ok a) :
      ArriveRun mem self (.Upward (.Error proto e)) (a, self) 1
  /-- Path probe notification: returns `Arrival.Done` and keeps `self`. -/
  | probe_due {proto : U8} {pn : fictionet_interface_datagrams.PathNotice} :
      ArriveRun mem self (.ProbeDue proto pn) (.Done, self) 1

/-- Every run of `Takes.arrive` produces the same result and step count. -/
theorem ArriveRun.det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD}
    {below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {o1 o2 : TakeArrival × Udp X M P R AD} {s1 s2 : Nat}
    (r1 : ArriveRun mem self below o1 s1) (r2 : ArriveRun mem self below o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .transport (take_run := ht1) =>
    match r2 with
    | .transport (take_run := ht2) =>
      obtain ⟨rfl, rfl⟩ := TakeRun.det ht1 ht2
      exact ⟨rfl, rfl⟩
  | .error (report_ok := hr1) =>
    match r2 with
    | .error (report_ok := hr2) =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      exact ⟨rfl, rfl⟩
  | .probe_due =>
    match r2 with
    | .probe_due => exact ⟨rfl, rfl⟩

/-- Exact step count of `Takes.arrive` on `Udp` from its inputs. -/
noncomputable def arriveSteps {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Nat :=
  match below with
  | .Upward (.Transport _ d) => 1 + takeSteps mem self d
  | .Upward (.Error _ _) => 1
  | .ProbeDue _ _ => 1

theorem arrive_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {now : U64}
    {below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {out : TakeArrival × Udp X M P R AD}
    (h : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem self now below = ok out) :
    ArriveRun mem self below out (arriveSteps mem self below) := by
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
    {out : TakeArrival × Udp X M P R AD} {steps : Nat}
    (run : ArriveRun mem self below out steps) :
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
      ArriveRun mem self below out (arriveSteps mem self below) :=
  ⟨arrive_to_run, arrive_of_run⟩

end UdpEffect
