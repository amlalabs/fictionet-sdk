import StackProofs.Top.Glue.PollUdpRetainedBundleRecovery
import StackProofs.Top.Glue.PollUdpArriveTxFrame

/-! Native incoming datagrams and ICMP reports on `RetainedUdpBundleState`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedArrive

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsArr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Incoming IP datagram or ICMP notice on `RetainedUdpBundleState` under the
live effective configuration. -/
theorem RetainedUdpBundleState.arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsArr mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (b : Bl) (evidence : Udp.Host.udpArrivalEvidence b) :
    ∃ a next q' es,
      (UdpTakes mem).arrive s now b = ok (a, next) ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es) (h ++ .below b :: answer a) q' tagged ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst := by
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨a, next0, native⟩ :=
    arrive_sim mem metaLaw payload rows st.body.config.cfg_ok sim0 now b fLive
      lfLive.settings lfLive.host_addresses lfLive.send_tunnel_ports evidence
  obtain ⟨ev, udp0, result⟩ := native.event
  obtain ⟨next, hArr, hSame', hSQ, hCfg⟩ := arrive_sameNonTx rows hSame0 native.arrive
  obtain ⟨hFact, hStep⟩ := arrive_ev_lift_sending result.above result.factual result.step
  let udp' : Udp.Host.Run := { udp0 with sending := q.res.udp.sending }
  let afterRes : Udp.Host.RunWithResolution := { q.res with udp := udp' }
  let q' : RunWithConfig := { res := afterRes, live := q.live }
  have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary ev) afterRes :=
    ⟨st.body.agrees, st.body.agrees, hFact, hStep, result.pending _⟩
  have hRun' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary ev)))) q' from ⟨rfl, hResStep⟩)
  let xs : List UdpPullHistoryItem := .below b :: answer a
  have hKept' := kept_append_retained_arrival st.kept ⟨q', hRun'⟩
    result.below result.above result.up result.down
  have sim0' : Sim mem (cfgWithLive c₀ q.live) next0 { udp' with sending := [] }
      (ups (projectUdpHistory (h ++ xs))) n := by
    have hEqU : { udp' with sending := ([] : List Udp.Host.Taken) } = udp0 := by
      cases udp0; dsimp only [udp'] at *; simp only [Udp.Host.Run.mk.injEq, true_and, and_true]
      exact result.sending.symm
    rw [hEqU, projectUdpHistory_append, ups_append]
    cases a <;> exact result.sim
  have body' := st.body.of_nonTxSim rows sim0' hSame' hSQ rfl hCfg
  exact ⟨a, next, q', [.configured (.pull (.base (.ordinary ev)))], hArr, native.not_held, native.hands,
    ⟨hRun', hKept', body', st.slotSound.ordinary hResStep result.noDelivery⟩, rfl,
    RetainedUdpEvent.went_one ⟨rfl, hResStep⟩ trivial⟩

/-- Exact `MeetsRfc.arrive` clause for `RetainedUdpBundleRel` over
`retainedUdpForm facts₀ c₀`, `udpPullReading`, and `udpArrivalEvidence`. -/
theorem retainedUdpBundleRel_arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsArr mem)) (lf : LayerFactsOf c₀ facts₀)
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (now : U64) (b : Bl) (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    let r := retainedUdpForm facts₀ c₀
    withArrivalEvidence (some Udp.Host.udpArrivalEvidence) b
      (∃ a s', (UdpTakes mem).arrive s now b = ok (a, s') ∧ Hands Udp.Host.udpBack b a ∧
        ((∃ es, (a ≠ .Held → RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen (UdpTakes mem) r (fun _ _ => True)
            (RetainedUdpBundleRel mem c₀ facts₀ n) s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why : Ur, True → ∃ s'' es', (UdpTakes mem).refused s' now why = ok s'' ∧
            RetainedUdpBundleRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare (UdpTakes mem) s now ∨ HeldBack (UdpTakes mem) s now) ∧
          r.controlOnly l (udpPullReading.below (downs h) (.record b)) ∧
          ∃ es, RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))) := by
  intro r received
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨a, next, q', es, hArr, notHeld, hands, st', _⟩ :=
    st.arrive metaLaw payload rows lf now b received
  refine ⟨a, next, hArr, hands, Or.inl ⟨es, fun _ => ⟨q', tagged, st'⟩,
    retainedUdpForm_at _ _ _ _, st'.onTime lf.send_facts _ _,
    (fun hH => (notHeld hH).elim), fun x _ why _ => ?_⟩⟩
  have refused := (st'.upper_refusal why).1
  exact ⟨next, [.configured (.pull (.base (.ordinary .upperRefusal)))], rfl,
    ⟨q', tagged, by simpa only [List.append_assoc] using refused⟩,
    retainedUdpForm_at _ _ _ _, refused.onTime lf.send_facts _ _⟩

end RetainedArrive

#print axioms RetainedUdpBundleState.arrive
#print axioms retainedUdpBundleRel_arrive

end StackGlue.Poll
