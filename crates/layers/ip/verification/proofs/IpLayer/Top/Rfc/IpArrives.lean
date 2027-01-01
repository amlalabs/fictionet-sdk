import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.HeldRests

/-! # What `Machines.Calls.MeetsRfc` asks of one arrival at IP (`IpArrives`)

`IpArrives` is the `arrive` clause of `Machines.Calls.MeetsRfc` for the translated `Ip`, `rfc/ip`'s
host `Whole.wholeAnyIds4 H ipChoices` and the relation `IpRelHosts`, and one fact more: an arrival
that answers `Held` leaves a log from which the host comes to rest (`IpHeldRests`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The `arrive` clause of `Machines.Calls.MeetsRfc` for the arrival `b` at IP in state `s`,
related to the log `l` and the calls `h`, with `IpHeldRests` of a held one. -/
def IpArrives (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (ct : Whole.State → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (now : U64)
    (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  ∃ a s', (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem).arrive s now b = ok (a, s') ∧
    Machines.Calls.Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, ArriveGoal
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem)
        (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp (IpRelHosts mem H c₀ e4 g4 g6 ct) s' a b now l h
        (IpHeldRests mem H c₀ e4 g4 g6 ct now) es) ∨
     (a = .Done ∧
      (Machines.Calls.OwesPrepare
          (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem) s now ∨
        Machines.Calls.HeldBack
          (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem) s now) ∧
      (Whole.wholeAnyIds4 H ipChoices).controlOnly l
        (RfcFormIpReading.ipReading.below (Machines.Calls.downs h) (.record b)) ∧
      ∃ es, IpRelHosts mem H c₀ e4 g4 g6 ct s' (l ++ es) (h ++ [.offered b]) ∧
        (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock l now) es ∧
        Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es ((Whole.wholeAnyIds4 H ipChoices).clock l now)
          ((Whole.wholeAnyIds4 H ipChoices).clock l now)))

end IpLayerTop
