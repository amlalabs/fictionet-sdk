import IpLayer.Top.Rfc.AcquisitionCompletionArrive
import IpLayer.Top.Rfc.AcquisitionCompletionCall
import IpLayer.Top.Rfc.AcquisitionCompletionHeader
import IpLayer.Top.Rfc.AcquisitionCompletionNonCall
import IpLayer.Top.Rfc.AcquisitionCompletionPrepare
import IpLayer.Top.Rfc.Reasm6Delivers

/-! Ordinary IP refinement with every native IP request and its actual completion. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerBuild IpLayerSend
open FictionetSpec.Ip.Host Machines Machines.Calls RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem ip_meets_rfc_with_acquisition_aux
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    (configured : HostsOf hosts c₀ e4 g4 g6) :
    MeetsRfc (ipCompletionNativeLayer mem) (ipTotalApi mem)
      (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) ipReadingWithCompletion ipMaxPacketLen ipBack ipBackUp
      (IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val) := by
  have old := ip_meets_rfc_aux mem hosts c₀ e4 g4 g6 (ct := ct) configured
  refine {
    kept := fun live => live.2
    arrive := fun now b => ipRelWithCompletion_arrive configured now b
    call := fun now q _ => ipRelWithCompletion_call configured now q
    pull := fun now => ipRelWithCompletion_pull configured now
    header := fun rq => ipRelWithCompletion_header configured rq
    want := fun now rq => ipRelWithCompletion_want configured now rq
    prepare := fun now => ipRelWithCompletion_prepare now
    unblocked := fun live => ipRelWithCompletion_unblocked configured live
    wake := ?_
    progress := ?_ }
  · intro s l h live
    obtain ⟨wake, ran, bound⟩ := old.wake live.1
    refine ⟨wake, ran, ?_⟩
    intro recover
    rw [ipRfcWithCompletion_latest] at recover
    exact bound recover
  · obtain ⟨rank, burst, taken, nothing, quiet, later, emit, unsent⟩ := old.progress
    refine ⟨rank, burst, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s l h now next live ran
      exact taken now next live.1 ran
    · intro s l h now next live ran
      exact nothing now next live.1 ran
    · intro s l h now next live ran
      exact quiet now next live.1 ran
    · intro s l h now prep next wake live ranPrep ranPull ranWake finite limit
      rw [ipRfcWithCompletion_clock] at limit ⊢
      exact later now prep next wake live.1 ranPrep ranPull ranWake finite limit
    · intro s l h now hd prep out next out' live ran len writes
      exact emit now hd prep out next out' live.1 ran len writes
    · intro s l h now hd prep reason after live ran rejects
      exact unsent now hd prep reason after live.1 ran rejects

/-- `ip_meets_rfc_with_acquisition_aux` with the counters' rule for the IPv4 Identification. -/
private theorem ip_meets_rfc_with_acquisition_exceptIds4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    (configured : HostsOf hosts c₀ e4 g4 g6) :
    MeetsRfc (ipCompletionNativeLayer mem) (ipTotalApi mem)
      (ipRfcWithCompletion (ipRfcIds4 c₀ hosts)) ipReadingWithCompletion ipMaxPacketLen ipBack ipBackUp
      (IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val) :=
  (ip_meets_rfc_with_acquisition_aux (mem := mem) (ct := ct) configured).withRuns
    (fun live => live.1.restable.allowed) ipRfcIds4_fewer
    (fun {s l h w} live wake never rec quiet => by
      obtain ⟨c, e6, hc, q, hrq⟩ := live.1
      rw [ipRfcWithCompletion_latest] at rec
      exact ip_quiet_end mem hrq.inv wake never fun owed reasm =>
        finished_of_draws (ipIdCounter_eq hc ▸ hrq.runs) owed reasm hrq.inv.heldNone
          (not_overdue_of_recoverable mem hosts c e4 e6 g4 g6 s l q hrq.runsInit hrq.inv _ rec).1)
    ipRfcIds4_controls (fun live => live.1.restable.finish)
    (fun {s l h s'} now b live ran => by
      obtain ⟨es, at', time, H⟩ := ip_arrives_held mem hosts c₀ e4 g4 g6 configured now b live.1 ran
      refine ⟨es, ?_, ?_, ipRelWithCompletion_replay_held live H⟩
      · rw [ipRfcWithCompletion_clock]; exact at'
      · rw [ipRfcWithCompletion_clock]; exact time)

/-- Every successful native IP build supplies an initial state of the ordinary
form whose total API includes the actual unit return of the setter calls. The
layer built has no static route and its calls add none, so the theorem covers
hosts without static routes; there `any_ip` takes in no address.

The octets of the ICMP messages may be of a memory that grows and refuses. Then the host may lose a message. If the memory keeps a
record of what it refused, `Ip.Calls.LossesRefused` ties each lost message to its own refusal. With one that never grows the rules are those of a host that loses none
(`RfcFormIpReading.ipHostsOf_never_grows`, `Ip.Calls.LossesRefused.none`). -/
theorem ip_meets_rfc_with_acquisition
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
        { call := fun state now request =>
            match request with
            | .maxSizes q => do
              let sizes ← Ip.max_sizes4 mem state now q
              ok (.inl (.sizes sizes), state)
            | .pathTooBig report => do
              let next ← Ip.path_too_big mem state now report
              ok (.inl .taken, next)
            | .acquiring enabled => do
              let next ← Ip.set_acquiring4 mem state enabled
              ok (.inr (), next)
            | .loopback on => do
              let next ← Ip.set_loopback mem state on
              ok (.inr (), next)
            | .anyIp on => do
              let next ← Ip.set_any_ip mem state now on
              ok (.inr (), next)
            | .gateway4 g learned => do
              let next ← Ip.set_gateway4 mem state now g (learned.map fun (s, d, t, g, r) => (⟨s, d, t, g, r⟩ : Redirect4))
              ok (.inr (), next)
            | .reassemblyTimeout ms => do
              let (accepted, next) ← Ip.set_reassembly_timeout_ms mem state ms
              if accepted then ok (.inr (), next) else ok (.inl .refused, next) }
        (RfcFormIpReading.ipRfcWithCompletion (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
          (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
            config.reassembly_timeout_ms config.loopback
            (addrs4.val.map fun e => (e.address, e.«prefix»))
            (addrs6.val.map fun e => (e.address, e.«prefix»))
            groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true)) RfcFormIpReading.ipHostChoices))
        RfcFormIpReading.ipReadingWithCompletion
        RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack
        RfcFormIpReading.ipBackUp
        Rel
        (fun rq n => n = rq.payload.val)
        (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val) := by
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
  have initial : IpRelHosts mem H config addrs4.val g4' g6' (StartRefused mem s₀) s₀ [] [] :=
    ⟨config, ⟨addrs6.val, addrs6.val, []⟩, by unfold GatewayOf; rfl,
      ip_built_rel hb (fun _ _ _ => id) hH id rfl rfl rfl rfl (congrArg UScalar.val hb.slots_eq.symm)⟩
  exact ⟨IpRelWithCompletion mem H config addrs4.val g4' g6' (StartRefused mem s₀),
    ⟨initial, ⟨(ipRelHosts_kept initial).allowed, rfl, rfl, .nil, .nil⟩⟩, fun recorded s l _ rel => IpRelHosts.losses (fun _ => id) recorded s l _ rel.1,
    ip_meets_rfc_with_acquisition_exceptIds4 hH⟩

end IpLayerTop
