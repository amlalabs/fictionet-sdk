import StackProofs.Top.Glue.PollUdpRetainedBundleBind
import StackProofs.Top.Glue.PollUdpConfiguredPull
import StackProofs.Top.Glue.PollUdpRetainedBundleBindAt
import StackProofs.Top.Glue.PollUdpRetainedBundleBoot
import StackProofs.Top.Glue.PollUdpRetainedBundleSendCore
import StackProofs.Top.Driven.Seams

/-! Evolved-configuration UDP ingress (`arrive`), all seven ordinary `ToUdp`
calls (`Bind`, `Close`, `Send`, `Receive`, `Query`, `PermitBootstrap`,
`EndBootstrap`), and the complete `MeetsRfc.arrive` / `MeetsRfc.call` clauses
for `udpApiWithPull mem (StackDriven.udpApi mem)` over `UdpConfiguredStableRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredCalls

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsCall (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Incoming IP datagram or ICMP notice on `UdpConfiguredStable` under the
live effective configuration (including acquiring-mode bootstrap datagrams and
port-unreachable refusals). -/
theorem UdpConfiguredStable.arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (b : Bl) (evidence : Udp.Host.udpArrivalEvidence b) :
    ∃ a next q' es,
      (UdpTakes mem).arrive s now b = ok (a, next) ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es) (h ++ .below b :: answer a) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨a, next, q', es, run, notHeld, hands, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).arrive metaLaw payload rows lf now b evidence
  exact ⟨a, next, q', _, run, notHeld, hands, st.went after (.inr lf.send_facts) went, live⟩

/-- Exact `MeetsRfc.arrive` clause for `UdpConfiguredStableRel` over
`udpConfiguredForm facts₀ c₀`, `udpPullReading`, and `udpArrivalEvidence`. -/
theorem udpConfiguredStableRel_arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (now : U64) (b : Bl) (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    let r := udpConfiguredForm facts₀ c₀
    withArrivalEvidence (some Udp.Host.udpArrivalEvidence) b
      (∃ a s', (UdpTakes mem).arrive s now b = ok (a, s') ∧ Hands Udp.Host.udpBack b a ∧
        ((∃ es, (a ≠ .Held → UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen (UdpTakes mem) r (fun _ _ => True)
            (UdpConfiguredStableRel mem c₀ facts₀ n) s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why : Ur, True → ∃ s'' es', (UdpTakes mem).refused s' now why = ok s'' ∧
            UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare (UdpTakes mem) s now ∨ HeldBack (UdpTakes mem) s now) ∧
          r.controlOnly l (udpPullReading.below (downs h) (.record b)) ∧
          ∃ es, UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))) := by
  intro r received
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨a, next, q', es, hArr, notHeld, hands, st', _⟩ :=
    st.arrive metaLaw payload rows lf now b received
  refine ⟨a, next, hArr, hands, Or.inl ⟨es, fun _ => ⟨q', tagged, st'⟩,
    udpConfiguredForm_at _ _ _ _, st'.onTime lf.send_facts _ _,
    (fun hH => (notHeld hH).elim), fun x _ why _ => ?_⟩⟩
  have refused := st'.upper_refusal why
  exact ⟨next, [.pull (.base (.ordinary .upperRefusal))], rfl,
    ⟨q', tagged, by simpa only [List.append_assoc] using refused⟩,
    udpConfiguredForm_at _ _ _ _, refused.onTime lf.send_facts _ _⟩

/-- `ToUdp.Bind` on `UdpConfiguredStable` under live host addresses and ephemeral draw. -/
theorem UdpConfiguredStable.bind {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ answer next q' es,
      Udp.call mem s now (.Bind req) out = ok (answer, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (answer, out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨answer, next, q', es, run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).bind metaLaw rows lf now req out
  exact ⟨answer, next, q', _, run, st.went_plain after went, live⟩

/-- A bind on the native selected row uses the same configured call history,
including the effective address configuration and the actual ephemeral draw. -/
theorem UdpConfiguredStable.bind_at {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    {slot : Usize} (free : Free (uRowsCall mem) s.rows slot)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ answer next q' es, Udp.bind_at mem s slot req = ok (answer, next) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Bind req, out))),
          .up (.answer (.inl (some (.Bound answer (boundHandle slot answer)), out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨answer, next, q', es, run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).bind_at metaLaw rows lf free req out
  exact ⟨answer, next, q', _, run, st.went_plain after went, live⟩

/-- `ToUdp.Close` on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.close {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.Close hd) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Close hd, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, q', es, run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).close rows now hd out
  exact ⟨x, next, q', _, run, st.went_plain after went, live⟩

/-- `ToUdp.Query` on `UdpConfiguredStable` under live `hostViewOf`. -/
theorem UdpConfiguredStable.query {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (query : fictionet_interface_datagrams.Query fictionet_core.addresses.Address)
    (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.Query query) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Query query, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, q', es, run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).query rows lf now query out
  exact ⟨x, next, q', _, run, st.went_plain after went, live⟩

/-- `ToUdp.Receive` on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.receive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next out' q' es,
      Udp.call mem s now (.Receive hd) out = ok (x, next, out') ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Receive hd, out))), .up (.answer (.inl (x, out')))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, out', q', es, run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).receive rows now hd out
  exact ⟨x, next, out', q', _, run, st.went_plain after went, live⟩

/-- `ToUdp.Send` on `UdpConfiguredStable` under live `sendFactsOf` and slot count. -/
theorem UdpConfiguredStable.send {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8) :
    ∃ x next q' es nextTagged,
      Udp.call mem s now (.Send req) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (x, out)))]) q' nextTagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, q', tagged', es, run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).send metaLaw payload rows
      lf.send_facts lf.max_ports now req out
  exact ⟨x, next, q', _, tagged', run, st.went after (.inr lf.send_facts) went, live⟩

/-- `ToUdp.PermitBootstrap` on `UdpConfiguredStable`, preserving exact bootstrap
permit lifetime bookkeeping (`PendingSend.after` / `permitTaken`) across all
queued datagrams under the live configuration. -/
theorem UdpConfiguredStable.permit_bootstrap {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es tagged',
      Udp.call mem s now (.PermitBootstrap hd) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.PermitBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged' ∧
      q'.live = q.live := by
  obtain ⟨x, next, q', es, tagged', run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).permit_bootstrap metaLaw rows now hd out
  exact ⟨x, next, q', _, tagged', run, st.went_plain after went, live⟩

/-- `ToUdp.EndBootstrap` on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.end_bootstrap {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.EndBootstrap hd) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.EndBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, q', es, run, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).end_bootstrap rows now hd out
  exact ⟨x, next, q', _, run, st.went_plain after went, live⟩

/-- Exact `MeetsRfc.call` clause for `udpApiWithPull mem (StackDriven.udpApi mem)`
over `UdpConfiguredStableRel`, covering all seven ordinary `ToUdp` commands and
the addressed report pull `.inr ()`. -/
theorem udpConfiguredStableRel_call {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (now : U64) (req : UdpPullCall)
    (_admitted : (udpApiWithPull mem (StackDriven.udpApi mem)).admits s req)
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    let r := udpConfiguredForm facts₀ c₀
    ∃ ans s' es,
      (udpApiWithPull mem (StackDriven.udpApi mem)).call s now req = ok (ans, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call req), .up (.answer ans)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨q, tagged, st⟩ := rel
  cases req with
  | inl command =>
    rcases command with ⟨cmd, out⟩
    have called : ∃ x next out' q' es tagged',
        Udp.call mem s now cmd out = ok (x, next, out') ∧
        UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (cmd, out))), .up (.answer (.inl (x, out')))]) q' tagged' := by
      cases cmd with
      | Bind bReq =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.bind metaLaw rows lf now bReq out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
      | Close hd =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.close rows now hd out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
      | Send sReq =>
        obtain ⟨x, next, q', es, tagged', run, st', _⟩ := st.send metaLaw payload rows lf now sReq out
        exact ⟨x, next, out, q', es, tagged', run, st'⟩
      | Receive hd =>
        obtain ⟨x, next, out', q', es, run, st', _⟩ := st.receive rows now hd out
        exact ⟨x, next, out', q', es, tagged, run, st'⟩
      | Query qReq =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.query rows lf now qReq out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
      | PermitBootstrap hd =>
        obtain ⟨x, next, q', es, tagged', run, st', _⟩ := st.permit_bootstrap metaLaw rows now hd out
        exact ⟨x, next, out, q', es, tagged', run, st'⟩
      | EndBootstrap hd =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.end_bootstrap rows now hd out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
    obtain ⟨x, next, out', q', es, tagged', run, st'⟩ := called
    refine ⟨.inl (x, out'), next, es, ?_, ⟨q', tagged', st'⟩,
      udpConfiguredForm_at _ _ _ _, st'.onTime lf.send_facts _ _⟩
    dsimp only [udpApiWithPull, StackDriven.udpApi]
    simp [run]
  | inr marker =>
    cases marker
    obtain ⟨report, next, es, q', tagged', hPull, st', _⟩ :=
      st.pull_addressed metaLaw rows lf.send_facts now
    refine ⟨.inr report, next, (udpAddressedPullEvents report es).map .pull, ?_, ⟨q', tagged', st'⟩,
      udpConfiguredForm_at _ _ _ _, st'.onTime lf.send_facts _ _⟩
    change (do
      let (x, next) ← (UdpTakes mem).pull s now
      ok (Sum.inr x, next)) = ok (.inr report, next)
    rw [hPull, bind_ok]; rfl

end ConfiguredCalls

#print axioms UdpConfiguredStable.arrive
#print axioms udpConfiguredStableRel_arrive
#print axioms UdpConfiguredStable.bind
#print axioms UdpConfiguredStable.bind_at
#print axioms UdpConfiguredStable.close
#print axioms UdpConfiguredStable.query
#print axioms UdpConfiguredStable.receive
#print axioms UdpConfiguredStable.send
#print axioms UdpConfiguredStable.permit_bootstrap
#print axioms UdpConfiguredStable.end_bootstrap
#print axioms udpConfiguredStableRel_call

end StackGlue.Poll
