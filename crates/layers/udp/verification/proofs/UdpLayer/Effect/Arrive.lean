import DatagramsInterface.Effect.TooBig
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_a61f0ab9bec1dcb5
import UdpLayer.Effect.Take
import Library

/-! # `Takes.arrive` on `Udp`, the one place proofs read it

`Takes.arrive mem self now below` dispatches arrivals from IP:
- `Up.Upward (Upward.Transport _ d)` runs `Udp.take mem self d`;
- Error arrivals use the UDP report and store any decoded path notice.
- `Up.ProbeDue _ _` returns `(Arrival.Done, self)`.

`arrive_effect` states its run as `ArriveRun`. This is the only file that unfolds `Takes.arrive` on `Udp`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- An ICMP notice installs the path report carried by the error. -/
def reportSlot (old : Option fictionet_interface_datagrams.TooBig)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (a : TakeArrival) :
    Result (Option fictionet_interface_datagrams.TooBig) :=
  match a with
  | .Up (.Icmp _ _ _) => fictionet_interface_datagrams.ErroredSharedASliceU8.too_big e
  | _ => ok old

theorem reportSlot_total (old : Option fictionet_interface_datagrams.TooBig)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (a : TakeArrival) :
    ∃ slot, reportSlot old e a = ok slot := by
  cases a with
  | Up up =>
    cases up with
    | Icmp _ _ _ => exact DatagramsEffect.errored_too_big_total e
    | _ => exact ⟨old, rfl⟩
  | _ => exact ⟨old, rfl⟩

theorem report_taken_of_slot {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {s : Udp X M P R AD} {e a slot}
    (rep : Udp.report mem s e = ok a) (read : reportSlot s.too_big e a = ok slot) :
    Udp.report_taken mem s e = ok (a, {s with too_big := slot}) := by
  unfold Udp.report_taken
  rw [rep, bind_ok]
  cases a with
  | Up up =>
    cases up with
    | Icmp _ _ _ =>
      simp only [reportSlot] at read
      rw [read, bind_ok]
    | _ => cases Library.ok_inj read; rfl
  | _ => cases Library.ok_inj read; rfl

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
  /-- ICMP error arrival: stores the path report from `Udp.report`. -/
  | error {proto : U8} {e : fictionet_interface_datagrams.Errored (Slice U8)}
      {a : TakeArrival} {slot : Option fictionet_interface_datagrams.TooBig}
      (report_ok : Udp.report mem self e = ok a)
      (read : reportSlot self.too_big e a = ok slot) :
      ArriveRun mem self (.Upward (.Error proto e)) (a, {self with too_big := slot})
  /-- Path probe notification: returns `Arrival.Done` and keeps `self`. -/
  | probe_due {proto : U8} {pn : fictionet_interface_datagrams.PathNotice} :
      ArriveRun mem self (.ProbeDue proto pn) (.Done, self)

theorem arrive_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {now : U64}
    {below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {out : TakeArrival × Udp X M P R AD}
    (h : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      mem self now below = ok out) :
    ArriveRun mem self below out := by
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive at h
  cases below with
  | Upward u =>
    cases u with
    | Transport proto d =>
      exact .transport (take_to_run h)
    | Error proto e =>
      change Udp.report_taken mem self e = ok out at h
      have unfolded := h
      unfold Udp.report_taken at unfolded
      obtain ⟨a,hrep,_⟩ := Library.bind_ok_inv unfolded
      obtain ⟨slot,read⟩ := reportSlot_total self.too_big e a
      rw [report_taken_of_slot hrep read] at h
      cases Library.ok_inj h
      exact .error hrep read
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
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      mem self now below = ok out := by
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
  match run with
  | .transport (take_run := ht) => exact take_of_run ht
  | .error (report_ok := hr) (read := read) => exact report_taken_of_slot hr read
  | .probe_due => rfl

/-- `Takes.arrive` on `Udp` returns `out` if and only if an `ArriveRun` yields `out`. -/
theorem arrive_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (now : U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (out : TakeArrival × Udp X M P R AD) :
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      mem self now below = ok out ↔
      ArriveRun mem self below out :=
  ⟨arrive_to_run, arrive_of_run⟩

#print axioms reportSlot_total
#print axioms report_taken_of_slot
#print axioms arrive_effect

end UdpEffect
