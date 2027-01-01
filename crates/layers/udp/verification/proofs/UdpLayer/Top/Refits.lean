import UdpLayer.Top.NewRelated
import UdpLayer.Top.NewWas
import UdpLayer.Top.Refit.Related

/-! # Runs in which sockets get other queues

`udp_meets_rfc` is about the calls of a user of UDP. The stack also calls `Udp::refit`, which gives a socket other
queues, and makes one more socket when all are taken. `udp_meets_rfc_refits` is the same statement with both among
the others, in any order and any number: the call is `.refit slot octets` of `udpConfiguredForm`, with the octets of
the queues handed over, the new socket is its `.grow`, and after every step the table has the sockets that `rfc/udp`
judges by (`Tied`), of the sizes last asked for. The settings of the host stay in these runs; `sizes_in_force` is
over runs in which they change too. `udp_refit_refuses` is about queues that no socket can have. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls
open Machines.Storage (RowsGrown)

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP meets `rfc/udp` in every run of its calls with `Udp::refit` and new sockets among them. After every step the
table has the sockets of the run, and each has the octets asked for by its last `Udp::refit` that was done, or those
it had when it was given to `Udp::new`, or none if it was made in the run. And each send queue is as `send_rfc` assumes
(`txInv`): no datagram waits that is longer than the Length fields can say, whichever call queued it. -/
theorem udp_meets_rfc_refits
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {s₀ : Udp X M P R AD}
    (start : Udp.new mem config host arenas = ok (some s₀)) (c : Cfg) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    let facts := Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.ephemeral_key
      (socketsMade mem arenas.rows) ephemeral_draw
    ∃ Rel, Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
          mem)
        (refitApi mem) (udpConfiguredForm facts c) (udpRefitReading mem) Udp.maxLength Udp.Host.udpBack
        (fun _ _ => True) Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) ∧
      (∀ {s log history rows added}, Rel s log history →
        RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows rows added →
        (∀ row ∈ added, UnboundRow mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst ⟨0#usize, 0#usize⟩ row) →
        Rel { s with rows } (log ++ .replicate added.length .grow) history) ∧
      ∀ s log history, Rel s log history → (∀ event ∈ log, KeepsSettings event) ∧
        ∃ q, Rfc.Runs (udpConfiguredInit facts) (UdpConfiguredEvent.step facts c) log q ∧ Tied mem s.rows q.res.udp ∧
          q.res.udp.sockets.map (·.octets) = octetsNow (socketsMade mem arenas.rows) (log.map .configured) ∧
          ∀ slot socket, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some socket) →
            txInv mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst socket.tx := by
  intro v4 v6 s4 facts
  have made := udp_new_made mem config host arenas s₀ start
  have ok := rows_ok rows
  have ⟨_, had, has, _⟩ := udp_new_closes rows start
  refine ⟨RefitRel mem (udpNewCfg mem host arenas s₀) c facts, ?_,
    udp_meets_rfc_carried RefitRel.carries (RefitRel.calls metas payloads ok) (Lawful.of_chain metas)
      (Lawful.of_chain payloads) ok made.cfgOk made.layerFacts,
    fun related grown bare => related.grown ok grown bare, fun _ _ _ related => related.told ok⟩
  obtain ⟨_, _, _, related, sound⟩ := udp_new_related mem rows start
  exact .new related sound ((socketsMade_length had).trans
    (congrArg UScalar.val (Library.ok_inj (has.symm.trans related.sim.count))))

/-- `Udp::refit` refuses every other pair of queues, and nothing changes. -/
theorem udp_refit_refuses
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (s : Udp X M P R AD) (slot : Usize) {queues : memory.RowMemory M P} (none_ : ¬ Matched mem queues) :
    Udp.refit mem s slot queues = ok (false, s) := by
  have ⟨_, reads⟩ := ReadAs.of_lawful metas payloads queues.rx queues.tx
  exact refit_unfit s slot reads fun fit => none_ (.of_fit reads fit)

end UdpLayerTop
