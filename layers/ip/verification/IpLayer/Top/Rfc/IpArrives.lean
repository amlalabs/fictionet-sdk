import IpLayer.Top.Rfc.IpRelCore

/-! # What `Machines.Calls.MeetsRfc` asks of one arrival at IP (`IpArrives`)

`IpArrives` is the `arrive` clause of `Machines.Calls.MeetsRfc`, word for word, for the
translated `Ip`, `rfc/ip`'s host `Whole.whole H ipChoices` and the relation `IpRelHosts`: the
cases of `ip_meets_rfc_aux` that live in their own files (the link's notices) prove it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The `arrive` clause of `Machines.Calls.MeetsRfc` for the arrival `b` at IP in state `s`,
related to the log `l` and the calls `h`. -/
def IpArrives (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (ct : Whole.State → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (now : U64)
    (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  ∃ a s', (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).arrive s now b = ok (a, s') ∧
    Machines.Calls.Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → IpRelHosts mem H c₀ e4 g4 g6 ct s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a)) ∧
      (Whole.whole H ipChoices).At ((Whole.whole H ipChoices).clock l now) es ∧
      Machines.Calls.OnTime (Whole.whole H ipChoices) l es ((Whole.whole H ipChoices).clock l now)
        ((Whole.whole H ipChoices).clock l now) ∧
      (a = .Held → Machines.Calls.HeldThen
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
        (Whole.whole H ipChoices) RfcFormIpReading.ipBackUp (IpRelHosts mem H c₀ e4 g4 g6 ct) s' (l ++ es)
        (h ++ [.below b]) now) ∧
      ∀ x, a = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x → ∃ s'' es',
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).refused s' now why = ok s'' ∧
        IpRelHosts mem H c₀ e4 g4 g6 ct s'' (l ++ es ++ es')
          (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
        (Whole.whole H ipChoices).At ((Whole.whole H ipChoices).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (Whole.whole H ipChoices) (l ++ es) es'
          ((Whole.whole H ipChoices).clock (l ++ es) now) ((Whole.whole H ipChoices).clock (l ++ es) now)) ∨
     (a = .Done ∧
      (Machines.Calls.OwesPrepare
          (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem) s now ∨
        Machines.Calls.HeldBack
          (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem) s now) ∧
      (Whole.whole H ipChoices).controlOnly l
        (RfcFormIpReading.ipReading.below (Machines.Calls.downs h) (.record b)) ∧
      ∃ es, IpRelHosts mem H c₀ e4 g4 g6 ct s' (l ++ es) (h ++ [.offered b]) ∧
        (Whole.whole H ipChoices).At ((Whole.whole H ipChoices).clock l now) es ∧
        Machines.Calls.OnTime (Whole.whole H ipChoices) l es ((Whole.whole H ipChoices).clock l now)
          ((Whole.whole H ipChoices).clock l now)))

end IpLayerTop
