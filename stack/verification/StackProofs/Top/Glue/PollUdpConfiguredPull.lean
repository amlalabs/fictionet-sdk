import StackProofs.Top.Glue.PollUdpConfiguredStable
import StackProofs.Top.Glue.PollUdpRetainedBundleReportPull

/-! # A pull, and a pull told as a call to the report handle, on `UdpConfiguredStable` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsPull (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A pull answers, and leads to this state again. It adds events of `rfc/udp`; one that answers
`Nothing` adds none. -/
theorem UdpConfiguredStable.pull {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64) :
    ∃ (p : layer.Pulled Ab) (next : UdpState) (es : List (Udp.Host.ResolutionEvent Msg))
      (q' : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)),
      (UdpTakes mem).pull s now = ok (p, next) ∧ p ≠ .Taken ∧
      Rfc.Runs (fun r => r = q) (UdpConfiguredEvent.step facts₀ c₀)
        (es.map (fun e => .pull (.base e))) q' ∧
      UdpConfiguredStable mem c₀ facts₀ n next
        (l ++ es.map (fun e => .pull (.base e))) (h ++ pulled p) q' tagged' ∧
      q'.live = q.live ∧
      (p = .Nothing → es = [] ∧ q' = q ∧ tagged' = tagged) := by
  obtain ⟨p, next, es, q', tagged', run, notTaken, nothing, after, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).pull metaLaw rows hSendFacts now
  have sized := went.imp_right fun told e inside => (told e inside).1
  obtain ⟨base, reads⟩ := PulledEvent.base went.2
  have named : es.map RetainedUdpEvent.toConfigured = base.map (fun e => .pull (.base e)) :=
    reads.trans List.map_map
  obtain ⟨projects, _, _⟩ :=
    RetainedUdpEvent.went_projects (.inr hSendFacts) st.body.config.cfg_ok st.sources.suit sized
  have steps := RetainedUdpEvent.went_toConfigured (start := fun r => r = q) (.nil rfl) went.1 projects
  have stable := st.went after (.inr hSendFacts) sized
  rw [List.nil_append, named] at steps
  rw [named] at stable
  refine ⟨p, next, base, q', tagged', run, notTaken, steps, stable, live, fun idle => ?_⟩
  obtain ⟨rfl, kept⟩ := nothing idle
  exact ⟨List.map_eq_nil_iff.mp named.symm, kept⟩

/-- Exact `MeetsRfc.pull` clause for `UdpConfiguredStableRel` over
`udpConfiguredForm facts₀ c₀` and `udpPullReading`. -/
theorem udpConfiguredStableRel_pull {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} (now : U64)
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    let r := udpConfiguredForm facts₀ c₀
    ∃ p s' es, (UdpTakes mem).pull s now = ok (p, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why : Ur, True → ∃ s'' es', (UdpTakes mem).refused s' now why = ok s'' ∧
        UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨p, next, es, q', tagged', hPull, _, _, st', _⟩ := st.pull metaLaw rows hSendFacts now
  refine ⟨p, next, es.map (fun e => .pull (.base e)), hPull, ⟨q', tagged', st'⟩,
    udpConfiguredForm_at _ _ _ _, st'.onTime hSendFacts _ _, fun x hp why _ => ?_⟩
  subst hp
  have refused := st'.upper_refusal why
  refine ⟨next, [.pull (.base (.ordinary .upperRefusal))], rfl,
    ⟨q', tagged', by simpa only [pulled, List.append_assoc, List.singleton_append] using refused⟩,
    udpConfiguredForm_at _ _ _ _, refused.onTime hSendFacts _ _⟩

/-- The same pull as a call to the report handle (`udpApiWithPull`'s `.inr ()`) and its answer; it adds
the events of `udpAddressedPullEvents`. -/
theorem UdpConfiguredStable.pull_addressed {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64) :
    ∃ report next es q' tagged',
      (UdpTakes mem).pull s now = ok (report, next) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ (udpAddressedPullEvents report es).map .pull)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) q' tagged' ∧
      q'.live = q.live := by
  obtain ⟨report, next, _, q', tagged', run, after, live, went, base, reads⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).reportPull metaLaw rows hSendFacts now
  exact ⟨report, next, base, q', tagged', run, by rw [← reads]; exact st.went after (.inr hSendFacts) went, live⟩

end ConfiguredPull

#print axioms UdpConfiguredStable.pull
#print axioms udpConfiguredStableRel_pull
#print axioms UdpConfiguredStable.pull_addressed

end StackGlue.Poll
