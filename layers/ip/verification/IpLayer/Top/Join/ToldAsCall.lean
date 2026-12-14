import IpLayer.Top.Rfc.Reasm6Delivers
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerToldTooBig_told
import Library

/-! # Telling IP `TooBig` is IP's `pathTooBig` call

`impl Told<TooBig> for Ip` (`layers/ip/src/lib.rs`) is `self.path_too_big(now,
lesson)`, the same function IP's API call `pathTooBig` makes. So in every
state IP's relation relates, telling IP a `TooBig` answers the state the call
answers, related to the history grown by that call and its answer. The
history must grow: the RFC event that lowers a path's estimate on a
transport's report (`Whole.Ev.pathTooBig`) takes that report from above. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **Told `TooBig` is the `pathTooBig` call**: from any state a relation of
IP's `MeetsRfc` relates (IP's `ip_meets_rfc` gives one), telling IP `t` at
`now` answers a state related to the history grown by the call
`pathTooBig t` and its answer `taken`. -/
theorem ip_told_as_call {E B U W D : Type}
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
    {Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List E → List IpEv → Prop}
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
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List E} {h : List IpEv}
    (rel : Rel s l h) (now : U64) (t : fictionet_interface_datagrams.TooBig) :
    ∃ s' es, (Ip.Insts.Fictionet_coreLayerToldTooBig mem).told s now t = ok s' ∧
      Rel s' (l ++ es) (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧
      Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨x, s', es, call, rel', at', on⟩ := m.call now (.pathTooBig t) trivial rel
  obtain ⟨s₁, ptb, done⟩ := Library.bind_ok_inv call
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj done
  exact ⟨s₁, es, ptb, rel', at', on⟩

#print axioms ip_told_as_call

end IpLayerTop
