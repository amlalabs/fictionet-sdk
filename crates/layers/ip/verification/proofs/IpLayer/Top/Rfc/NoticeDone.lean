import IpLayer.Top.Rfc.IpArrives
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Effect.Ip.Unblocked

/-! # What a link notice IP answers `Done` leaves, exactly (`NoticeDone`)

`NoticeDone`: IP answers the link's notice `b` exactly `Done`, the RFC host takes exactly the one
event `ev`, at the call's time and on time, and the IP state after the call is related to the log
grown by `ev`, the calls grown by `b` and its answer, and the RFC state `q'` the theorem names. The
notice theorems of `NoticeDoneLink` name `ev` and `q'` as terms of the state before the call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP in state `s`, related to the log `l` and the calls `h`, answers the notice `b` at `now`
exactly `Done` with `s'`; the RFC host takes exactly the event `ev`, at the call's time and on
time; and `s'` is related, under the configuration `c` and the IPv6 addresses `e6`, to the log
`l ++ [ev]`, the calls `h` with `b` and the answer `Done`, and the RFC state `q'`. -/
structure NoticeDone (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev)
    (h : List IpEv) (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) (ev : Whole.Ev)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  arrive : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem).arrive s now b = ok (.Done, s')
  at_ : (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock l now) [ev]
  onTime : Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l [ev]
    ((Whole.wholeAnyIds4 H ipChoices).clock l now) ((Whole.wholeAnyIds4 H ipChoices).clock l now)
  rel : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s'
    (l ++ [ev]) (h ++ .below b :: Machines.Calls.answer .Done) q'

/-- A notice answered `Done` keeps IP related to the hosts of `c₀` when `c` is `c₀` with its own
IPv6 gateway. -/
theorem NoticeDone.hosts {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} {now : U64} {b : fictionet_interface_packets.ToIp (Slice U8)} {ev : Whole.Ev}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q' : Whole.State}
    (d : NoticeDone mem H c e4 e6 g4 g6 ct s l h now b ev s' q') (hc : GatewayOf c₀ c) :
    IpRelHosts mem H c₀ e4 g4 g6 ct s' (l ++ [ev]) (h ++ .below b :: Machines.Calls.answer .Done) :=
  ⟨c, e6, hc, q', d.rel⟩

/-- A notice answered `Done` meets the `arrive` clause. -/
theorem NoticeDone.arrives {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} {now : U64} {b : fictionet_interface_packets.ToIp (Slice U8)} {ev : Whole.Ev}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q' : Whole.State}
    (d : NoticeDone mem H c e4 e6 g4 g6 ct s l h now b ev s' q') (hc : GatewayOf c₀ c) :
    IpArrives mem H c₀ e4 g4 g6 ct s l h now b :=
  ⟨.Done, s', d.arrive, trivial, Or.inl ⟨[ev], ⟨fun _ => d.hosts hc, d.at_, d.onTime,
    (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩⟩⟩

/-- `Ip::lower_progress` changes at most the deferral and its retry. -/
theorem lower_progress_shape (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s = ok s') :
    s' = { s with deferred_at := s'.deferred_at, retry := s'.retry } := by
  rcases IpEffect.ip_lower_progress_effect mem s with kept | cleared
  · rw [kept, ok.injEq] at run
    subst run
    rfl
  · rw [cleared, ok.injEq] at run
    subst run
    rfl

end IpLayerTop
