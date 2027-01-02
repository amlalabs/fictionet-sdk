import UdpLayer.Top.Carried
import UdpLayer.Top.NewRelated

/-! # The UDP layer in the call form

The top theorem of `crates/layers/udp` (`udp_meets_rfc`): the translated UDP layer
(`FictionetLayerUdp`) meets `rfc/udp` (`Udp.Host.formWithResolution`) in the call form
(`Machines.Calls.MeetsRfc`), from any state built by the translated constructor
`Udp.new`, for every lawful storage instance (`Machines.Storage.SliceLawful`,
`Machines.Storage.RowsLawful`), with an API admitting every call
(`admits := fun _ _ => True`), the shared reading `Udp.Host.udpResolutionReading`,
and `backUp := fun _ _ => True` (any upper-layer refusal of an asynchronous
upcall is handled by `Takes.refused`).

* `pads_nothing`: UDP's header answers no least length beyond its own, in
  every state (`Calls.PadsNothing`), which the joins need of every layer
  above the link. UDP takes no unit from above through the trait (its
  request is core's `NoUnit`, which has no value), so it never answers a
  header at all.
* `udp_meets_rfc`: `Machines.Calls.MeetsRfc` against `Udp.Host.form` with
  bound `Udp.maxLength`, passing both `#rfc_acceptance` and `#stack_shape`
  (Checks B and C). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP pads nothing behind it: no request reaches its `header`. -/
theorem pads_nothing
    (Pr : Udp X M P R AD → Prop) :
    PadsNothing
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
        mem) Pr :=
  fun _ _ rq _ _ _ => nomatch rq

#print axioms pads_nothing

/-- The concrete call relation retained for composition with IP. The count `n` of the rows is one through every run of
these calls. A table that grows does so between them: `udp_meets_rfc_refits` and `sizes_in_force` have the sockets then,
those of the arena and one more for each `.grow`, never less, and as many as before where the memory makes none. -/
theorem udp_meets_rfc_with_relation
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c : Cfg) (n : Usize) (facts : Udp.Host.Facts),
      facts = Udp.Host.udpLayerFacts s4 host.source6 v4 v6
        host.ephemeral_key (socketsMade mem arenas.rows) ephemeral_draw ∧
      facts.sendFacts = sendFactsOf c ∧
      (∃ q tagged, StableCallRel mem c facts n s₀ [] [] q tagged) ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage facts)
        Udp.Host.udpResolutionReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        (fun s l h => ∃ q tagged, StableCallRel mem c facts n s l h q tagged)
        (arrivalEvidence := some Udp.Host.udpArrivalEvidence) := by
  intro v4 v6 s4
  have made := udp_new_made mem config host arenas s₀ start
  obtain ⟨n, related⟩ := udp_new_related mem hRows start
  exact ⟨_, n, _, rfl, made.layerFacts.send_facts, related,
    udp_meets_rfc_carried (Carries.new mem _ _) (fun _ asked _ _ => .inl ⟨asked, rfl, rfl⟩) (Lawful.of_chain hM)
      (Lawful.of_chain hP) (rows_ok hRows) made.cfgOk made.layerFacts⟩

#print axioms udp_meets_rfc_with_relation

/-- `udp_meets_rfc` with what its relation says of a related state: the
layer's configuration `c`, the rows' count `n` and the RFC spec's `facts`
(their send facts `c`'s), and each related state simulating a run state of `rfc/udp` (`Sim`). `udp_no_hangs` reads it. -/
theorem udp_meets_rfc_sim
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 v4 v6
            host.ephemeral_key (socketsMade mem arenas.rows) ephemeral_draw))
        Udp.Host.udpResolutionReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) ∧
      ∃ (c : Cfg) (n : Usize) (facts : Udp.Host.Facts),
        facts.sendFacts = sendFactsOf c ∧
        ∀ s l h, Rel s l h → ∃ q ups, Sim mem c s q ups n := by
  intro v4 v6 s4
  obtain ⟨c, n, facts, e, send, start', meets⟩ :=
    udp_meets_rfc_with_relation mem hM hP hRows config host arenas s₀ start
  subst facts
  exact ⟨_, start', meets, c, n, _, send, fun _ _ _ ⟨q, _, r, _⟩ => ⟨q.udp, _, r.sim⟩⟩

/-- The translated UDP layer (`FictionetLayerUdp`) meets `rfc/udp`
(`Udp.Host.formWithResolution`) in the call form (`Machines.Calls.MeetsRfc`) from any state
built by `Udp.new`, for every lawful storage instance. The RFC spec's facts
read the host's other addresses from the configured arena, as `Udp::new` reads
them through `AddressList`: the IPv4 and IPv6 lists of any length (`v4`,
`v6`), and the interface's IPv4 source as `Udp::new` takes it (`s4`,
`source4_of`): the configured one, or while that is 0 the first held IPv4
address. The `sockets` are those of the arena, each with the size of its queues. See `udp_meets_rfc_sim` for the proof. -/
theorem udp_meets_rfc
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    let sockets := Udp.Host.udpSocketsMade mem.fictionet_corelayerRowsSelf_RowsSocketInst
      (fun socket => mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref socket.rx.meta)
      (fun socket => mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref socket.rx.payload) arenas.rows
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 v4 v6
            host.ephemeral_key sockets ephemeral_draw))
        Udp.Host.udpResolutionReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) := by
  intro v4 v6 s4 _
  obtain ⟨Rel, h0, hm, -⟩ := udp_meets_rfc_sim mem hM hP hRows config host arenas s₀ start
  exact ⟨Rel, h0, hm⟩

#print axioms udp_meets_rfc_sim
#print axioms udp_meets_rfc

end UdpLayerTop
