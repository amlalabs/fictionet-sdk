import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Lemmas.Id4.DrawnLog

/-! # The code draws an IPv4 Identification where the record of draws does

`wholeExceptIds4` reads its rule over the record of draws (`Draws4`), which the steps of the spec
decide. The code keeps 64 counters. Here the two are tied together: after every call, each counter
of the host gives the Identification after that of the last datagram the record drew from it, and a
counter the record never drew from is as it was made (`IpRelHosts.follows4`). A draw of the code that
the record has not, or one the record has and the code has not, would break this at that call. The
counter a datagram draws from is the one the host picks under its own key (`ipIdCounter`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- In every related state, for every run of its log, the host's counters follow the draws. -/
theorem IpRelHosts.follows4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (rel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h)
    {keeps : Whole.State → Whole.Draws4 → Prop} {p : Whole.State × Whole.Draws4}
    (run : Machines.Rfc.Runs (Whole.StartDraws4 H) (Whole.StepDraws4 keeps H ipChoices) l p) (b : Nat) :
    Ipv4IdFollows (IpLayerId4.counters s.host.ident4 b) (lastDraw4 (ipIdCounter c₀) b p.2.drawn) := by
  obtain ⟨c, e6, hc, q, hrq⟩ := rel
  obtain ⟨a, own, -, counted⟩ := hrq.runs
  have drawn := Whole.drawn_of_steps (fun _ s => s.1.2.2) (fun _ _ _ s => ⟨s.1, s.2.1⟩) own
  rw [Whole.drawn_of_runs run, ← drawn, ← ipIdCounter_eq hc]
  exact counted.follows b

/-- **Every host `Ip.build` makes draws its IPv4 Identifications where the spec's record does.** One
relation holds of the built host, meets `rfc/ip` with the counters' rule, and in each of its states the
counters of the host follow the draws of every run of the log. -/
theorem ip_draws4_with_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst
      mem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hGrow : Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      mem.more_message_bytes)
    (hP4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧ Ip.Calls.LossesRefused mem s₀ Rel ∧
      Machines.Calls.MeetsRfc
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
          mem)
        (IpLayerTop.ipTransportApi mem)
        (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
          (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
            config.reassembly_timeout_ms config.loopback
            (addrs4.val.map fun e => (e.address, e.«prefix»))
            (addrs6.val.map fun e => (e.address, e.«prefix»))
            groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
          RfcFormIpReading.ipHostChoices)
        RfcFormIpReading.ipReading
        RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack
        RfcFormIpReading.ipBackUp
        Rel
        (fun rq n => n = rq.payload.val)
        (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val) ∧
      ∀ {s l h}, Rel s l h →
        ∀ {keeps : Whole.State → Whole.Draws4 → Prop} {p : Whole.State × Whole.Draws4},
          Machines.Rfc.Runs
            (Whole.StartDraws4 (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
            config.reassembly_timeout_ms config.loopback
            (addrs4.val.map fun e => (e.address, e.«prefix»))
            (addrs6.val.map fun e => (e.address, e.«prefix»))
            groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true)))
            (Whole.StepDraws4 keeps (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
            config.reassembly_timeout_ms config.loopback
            (addrs4.val.map fun e => (e.address, e.«prefix»))
            (addrs6.val.map fun e => (e.address, e.«prefix»))
            groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
              RfcFormIpReading.ipHostChoices) l p →
          ∀ b, Ipv4IdFollows (IpLayerId4.counters s.host.ident4 b)
            (lastDraw4 (EndpointsProofs.ipv4IdCounter (EndpointsProofs.foldKey config.ipv4_id_key)
              id4.BUCKETS.val) b p.2.drawn) := by
  have hlaws : MemLaws mem :=
    { law4 := hA4, law6 := hA6, lawR4 := hR4, lawR6 := hR6, lawSl := hSl, lawRe := hRe, lawM := hMs,
      lawB := hMb, growsB := hGrow, lawP4 := hP4, lawP6 := hP6 }
  obtain ⟨g4', g6', hb⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  let H := RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
    config.reassembly_timeout_ms config.loopback (addrs4.val.map fun e => (e.address, e.«prefix»))
    (addrs6.val.map fun e => (e.address, e.«prefix»)) groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true)
  have hH : HostsOf H config addrs4.val g4' g6' := fun held router gateway4 _ _ =>
    (ipHostAt_groups_congr _ _ _ _ _ _ _ _ _ hb.groups4_any hb.groups6_any held router gateway4).symm
  exact ⟨IpRelHosts mem H config addrs4.val g4' g6' (StartRefused mem s₀),
    ⟨config, ⟨addrs6.val, addrs6.val, []⟩, by unfold GatewayOf; rfl,
      ip_built_rel hb (fun _ _ _ => id) hH id rfl rfl rfl rfl (congrArg UScalar.val hb.slots_eq.symm)⟩, IpRelHosts.losses fun _ => id,
    ip_meets_rfc_exceptIds4 mem H config addrs4.val g4' g6' hH, fun rel _ _ run => rel.follows4 run⟩

#print axioms ip_draws4_with_rfc

end IpLayerTop
