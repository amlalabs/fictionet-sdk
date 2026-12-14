import IpLayer.Top.Join.ToldAsCall
import LayerJoin.Recorded

/-! # IP told `TooBig`, recorded as its `pathTooBig` call

Telling IP a `TooBig` is IP's `pathTooBig` call (`IpLayerTop.ip_told_as_call`):
IP's relation holds after it on the history grown by the call and its
answer `taken`. A join reads IP by its relation with those lesson events
taken out (`Machines.Calls.Unlessoned ipLessonCall ipLessonAnswer`), and
there telling IP keeps the relation on the same history: the `told` clause
of `Machines.Calls.Lessons` (`Machines.Calls.told_recorded`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open Machines Machines.Calls

set_option autoImplicit false

namespace StackIpTold

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP's lesson calls: `pathTooBig`. -/
def ipLessonCall : RfcFormIpReading.IpCall → Bool
  | .pathTooBig _ => true
  | .maxSizes _ => false

/-- IP's lesson answers: `taken`. -/
def ipLessonAnswer : RfcFormIpReading.IpAnswer → Bool
  | .taken => true
  | .sizes _ => false

/-- **IP told `TooBig` keeps its relation read with the lesson events taken
out**, for every `TooBig` and every time: the `Lessons.told` clause for IP
below a join. -/
theorem ip_told_recorded {E B U W D : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : Machines.Rfc E B U W D}
    {rd : Machines.Reading B U W D
      (Machines.Calls.Took (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Told
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Asked
        (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_core.layer.PairRefusal
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice U8))))
        RfcFormIpReading.IpCall)
      (Machines.Calls.Item (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken)}
    {bound : Nat} {back backUp sized sizedDown} {al : Bool} {ev}
    {Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List E → List IpLayerTop.IpEv → Prop}
    (m : Machines.Calls.MeetsRfc
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem)
      ({ call := fun s now qy => match qy with
           | .maxSizes q => do
               let x ← Ip.max_sizes4 mem s now q
               ok (RfcFormIpReading.IpAnswer.sizes x, s)
           | .pathTooBig t => do
               let s' ← Ip.path_too_big mem s now t
               ok (RfcFormIpReading.IpAnswer.taken, s')
         admits := fun _ _ => True } :
        Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) RfcFormIpReading.IpCall
          RfcFormIpReading.IpAnswer)
      r rd bound back backUp Rel sized sizedDown al ev)
    {okT : U64 → Prop} {valid : fictionet_interface_datagrams.TooBig → Prop} :
    ∀ {s h now x}, okT now →
      Unlessoned ipLessonCall ipLessonAnswer (fun s h => ∃ l, Rel s l h) s h → valid x →
      ∃ s', (Ip.Insts.Fictionet_coreLayerToldTooBig mem).told s now x = ok s' ∧
        Unlessoned ipLessonCall ipLessonAnswer (fun s h => ∃ l, Rel s l h) s' h :=
  told_recorded (fun {s h now x} _ ⟨l, rel⟩ _ => by
    obtain ⟨s', es, e, rel', -⟩ := IpLayerTop.ip_told_as_call m rel now x
    exact ⟨s', .pathTooBig x, .taken, e, ⟨_, rel'⟩, rfl, rfl⟩)

end StackIpTold

#print axioms StackIpTold.ip_told_recorded
