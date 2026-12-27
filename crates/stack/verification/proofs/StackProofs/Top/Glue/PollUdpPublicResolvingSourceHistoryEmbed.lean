import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay

/-! # The state there was before, inside the one with every public SEND

`PublicSourceHistory.Embeds history old` says that `history` is `old` read in the
new types: the same ordinary run, the old layer items, the old wildcard and lookup
events, each in its old order, and the same wildcards. It leaves open how the
three old logs interleave, since `old` does not say.

`publicSourceState_wildcards_iff` is the state, both ways. The history theorems go
on the old domain from the old relation and the rows' own checks, for the stage
with lookups and for the ordinary and owing stages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The old owed wildcard refusal. -/
def publicSourceRefusalOf :
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) →
      Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal) :=
  Option.map fun r => (.wildcard r.1, r.2)

/-- The layer history names the same ports. -/
theorem publicUdpPortHistory_layer (h : List UdpPullHistoryItem) :
    publicUdpPortHistory (h.map PublicUdpHistoryItem.layerEvent) = ups (projectUdpHistory h) := by
  rw [publicUdpPortHistory_eq, publicUdpLayerItems_layer]

/-- The public reading of a layer history says no more than the old one. -/
theorem publicUdpReading_layer_iff {facts : Udp.Host.Facts} {cfg : Cfg}
    {events : List RetainedUdpEvent} {h : List UdpPullHistoryItem} :
    Kept (retainedUdpForm facts cfg) publicUdpReading events (h.map PublicUdpHistoryItem.layerEvent) ↔
      Kept (retainedUdpForm facts cfg) udpPullReading events h := by
  have below : tookBelow publicUdpReading [] (h.map PublicUdpHistoryItem.layerEvent) =
      tookBelow udpPullReading [] h := publicUdpReading_below_layer [] h
  have above : tookAbove publicUdpReading [] (h.map PublicUdpHistoryItem.layerEvent) =
      tookAbove udpPullReading [] h := publicUdpReading_above_layer [] h
  exact ⟨fun k => ⟨k.allowed, k.below.trans below, k.above.trans above, publicUdpReading_up_layer.mp k.up,
      downs_layer h ▸ k.down⟩,
    fun k => ⟨k.allowed, k.below.trans below.symm, k.above.trans above.symm, publicUdpReading_up_layer.mpr k.up,
      (downs_layer h).symm ▸ k.down⟩⟩

section State

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- No entry of a send queue is one from 0.0.0.0, and behind a wrap no octets are free. The old types have no word for
either. -/
def UdpSendQueuesSound (mem : memory.Memory UM U P Rows Addr) (u : UdpState) : Prop :=
  ∀ (n i : Usize) sock es met pay, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n → i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
    (∀ m ∈ es, ¬ IsBootstrapMeta m) ∧ UdpRing.Packed pay.length (es.map run)

theorem publicSourceBody_wildcards_iff {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} :
    PublicSourceBody mem c s q ups n tagged (tracked.map .wildcard) lookups (publicSourceRefusalOf refusal) ↔
      ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal ∧ UdpSendQueuesSound mem s := by
  have at_ := publicSourceAt_wildcards tracked
  have report : PublicSourceReport mem s q.udp.errors n (publicSourceRefusalOf refusal) ↔
      ColdWildcardManyReport mem s q.udp.errors n refusal := by cases refusal <;> rfl
  have fifo : ∀ i sock, PublicSourceRow mem c q.udp ups (tracked.map .wildcard) i sock (pendingAtRow i tagged) ↔
      ColdWildcardManyRow mem c q.udp ups tracked i sock (pendingAtRow i tagged) ∧
        ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx es met pay → (∀ m ∈ publicOrdinaryFrom (tracked.map .wildcard) i 0 es, ¬ IsBootstrapMeta m) ∧
            UdpRing.Packed pay.length (es.map run) := by
    intro i sock
    constructor
    · rintro ⟨handle, rx, es, met, pay, tx⟩
      refine ⟨⟨handle, rx, es, met, pay, tx.view, tx.cap, fun t ht slot => ?_,
        publicOrdinaryFrom_wildcards tracked i 0 es ▸ tx.ordinary⟩, fun es' met' pay' view => by
          obtain ⟨rfl, rfl, rfl⟩ := view_det tx.view view; exact ⟨tx.plain, tx.packed⟩⟩
      obtain ⟨m, at_, check, checked, entry⟩ := tx.tracked _ (List.mem_map_of_mem ht) slot
      exact ⟨m, check, at_, checked, entry⟩
    · rintro ⟨⟨handle, rx, es, met, pay, tx⟩, sound⟩
      refine ⟨handle, rx, es, met, pay, tx.view, tx.cap, fun e he slot => ?_,
        (publicOrdinaryFrom_wildcards tracked i 0 es).symm ▸ tx.ordinary, (sound es met pay tx.view).1,
        (sound es met pay tx.view).2⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      obtain ⟨m, check, at_, checked, entry⟩ := tx.wildcards t ht slot
      exact ⟨m, at_, check, checked, entry⟩
  constructor
  · intro b
    refine ⟨{ b with
      report := report.mp b.report
      ordered := List.pairwise_map.mp b.ordered
      queuedPhase := fun t ht => b.queuedPhase _ (List.mem_map_of_mem ht)
      present := fun t ht => b.present _ (List.mem_map_of_mem ht)
      heads := fun i sock hi hR hLen => at_ i 0 ▸ b.heads i sock hi hR hLen
      fifo := fun i sock hi hR => ((fifo i sock).mp (b.fifo i sock hi hR)).1
      tailsReady := fun i p hp => b.tailsReady i p ((at_ i 0).symm ▸ hp)
      lookupHead := fun i some_ => by
        obtain ⟨e, he, slot, pos, v6⟩ := b.lookupHead i some_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
        exact ⟨t, ht, slot, pos, v6⟩ }, fun n' i sock es met pay count inside read view => ?_⟩
    obtain rfl := Library.ok_inj (b.count.symm.trans count)
    obtain ⟨es', met', pay', tx⟩ := (b.fifo i sock inside read).tx
    obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
    refine ⟨fun m there => ?_, tx.packed⟩
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem there
    cases here : publicSourceAt (tracked.map .wildcard) i k with
    | true =>
      obtain ⟨e, he, slot, pos⟩ := publicSourceAt_iff.mp here
      obtain ⟨m, get, entry⟩ := tx.tracked e he slot
      rw [pos, List.getElem?_eq_getElem lt] at get
      obtain rfl := Option.some.inj get
      refine entry.not_bootstrap (b.queuedPhase e he) fun t no => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; cases no
    | false =>
      refine tx.plain _ (List.mem_map.mpr ⟨(es[k], k), List.mem_filter.mpr ⟨?_, by simp [here]⟩, rfl⟩)
      exact List.mem_zipIdx_iff_getElem?.mpr (by simp [lt])
  · rintro ⟨b, sound⟩
    exact { b with
      report := report.mpr b.report
      ordered := List.pairwise_map.mpr b.ordered
      queuedPhase := fun e he => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; exact b.queuedPhase t ht
      present := fun e he => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he; exact b.present t ht
      heads := fun i sock hi hR hLen => (at_ i 0).symm ▸ b.heads i sock hi hR hLen
      fifo := fun i sock hi hR => (fifo i sock).mpr ⟨b.fifo i sock hi hR, fun es met pay view =>
        (sound n i sock es met pay b.count hi hR view).imp_left fun plain m there => plain m (mem_of_publicOrdinaryFrom there)⟩
      tailsReady := fun i p hp => b.tailsReady i p (at_ i 0 ▸ hp)
      lookupHead := fun i some_ => by
        obtain ⟨t, ht, slot, pos, v6⟩ := b.lookupHead i some_
        exact ⟨_, List.mem_map_of_mem ht, slot, pos, v6⟩ }

/-- The old state with true row checks is the new state with only wildcards and
only layer items. -/
theorem publicSourceState_wildcards_iff {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} :
    PublicSourceState mem c₀ facts₀ n u l (h.map PublicUdpHistoryItem.layerEvent) q tagged
        (tracked.map .wildcard) lookups (publicSourceRefusalOf refusal) ↔
      ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal ∧
        UdpTableChecksTrue mem (cfgWithLive c₀ q.live) u ∧ UdpSendQueuesSound mem u ∧ allTaken h = true := by
  constructor
  · intro st
    obtain ⟨body, sound⟩ := publicSourceBody_wildcards_iff.mp (publicUdpPortHistory_layer h ▸ st.body)
    exact ⟨⟨st.run, publicUdpReading_layer_iff.mp st.kept.toKept, body, st.slotSound, st.lookupSound⟩,
      st.checks, sound, (allTaken_layer h).symm.trans st.kept.tookAll⟩
  · rintro ⟨st, checks, sound, taken⟩
    exact ⟨st.run, .of_layer st.kept taken,
      (publicUdpPortHistory_layer h).symm ▸ publicSourceBody_wildcards_iff.mpr ⟨st.body, sound⟩, st.slotSound,
      st.lookupSound, checks⟩

end State

/-- `history` is `old`, read in the new types. -/
structure PublicSourceHistory.Embeds (history : PublicSourceHistory) (old : ColdWildcardResolvingHistory) :
    Prop where
  ordinary : history.ordinary = old.base.events.ordinary
  model : history.log.model = old.base.events.pulls.map PublicUdpHistoryItem.layerEvent
  sources : history.log.sources = old.base.events.wildcards.map .wildcard
  lookupLog : history.log.lookups = old.log.map .ofWildcard
  entries : history.entries = old.base.tracked.map .wildcard
  refusal : history.refusal = publicSourceRefusalOf old.base.refusal
  lookups : history.lookups = old.lookups

/-- Every old history has one. -/
theorem ColdWildcardResolvingHistory.embedded (old : ColdWildcardResolvingHistory) :
    ∃ history : PublicSourceHistory, history.Embeds old := by
  refine ⟨⟨old.base.events.ordinary,
    (old.base.events.pulls.map fun e => .model (PublicUdpHistoryItem.layerEvent e)) ++
      ((old.base.events.wildcards.map fun e => .source (.wildcard e)) ++
        old.log.map fun e => .lookup (.ofWildcard e)),
    old.base.tracked.map .wildcard, publicSourceRefusalOf old.base.refusal, old.lookups⟩, rfl, ?_, ?_, ?_, rfl, rfl,
    rfl⟩ <;>
  simp [PublicUdpLog.model, PublicUdpLog.sources, PublicUdpLog.lookups, List.filterMap_map]

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The stage with lookups. The row checks are read at the run's configuration. -/
theorem PublicSourceHistory.Embeds.at_iff {history : PublicSourceHistory} {old : ColdWildcardResolvingHistory}
    (same_ : history.Embeds old) {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {set : Sockets} :
    history.At udp c₀ facts₀ n set ↔
      set.udp.count = n ∧ ColdWildcardLookupsLogged old.base.tracked old.lookups old.log ∧
      ∃ q tagged, ColdWildcardManyResolvingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp
        old.base.events.ordinary old.base.events.pulls q tagged old.base.tracked old.lookups old.base.refusal ∧
        UdpTableChecksTrue udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ q.live) set.udp.udp ∧
        UdpSendQueuesSound udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp ∧
        allTaken old.base.events.pulls = true := by
  have logged : PublicSourceLookupsLogged history.entries history.lookups history.log.lookups ↔
      ColdWildcardLookupsLogged old.base.tracked old.lookups old.log := by
    rw [same_.entries, same_.lookups, same_.lookupLog]
    constructor <;> intro h i hop some_
    · obtain ⟨e, he, slot, pos, source, mem⟩ := h i hop some_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      obtain ⟨event, inLog, eq⟩ := List.mem_map.mp mem
      cases event with
      | waits occ source' hop' => cases eq; exact ⟨t, ht, slot, pos, source, inLog⟩
      | failed | refused => cases eq
    · obtain ⟨t, ht, slot, pos, source, mem⟩ := h i hop some_
      exact ⟨_, List.mem_map_of_mem ht, slot, pos, source,
        List.mem_map_of_mem (f := PublicSourceLookupEvent.ofWildcard) mem⟩
  unfold PublicSourceHistory.At PublicSourceHistory.OnRows
  rw [logged, same_.ordinary, same_.model, same_.entries, same_.refusal, same_.lookups]
  simp only [publicSourceState_wildcards_iff]

/-- The ordinary and owing stages: no lookup is active. -/
theorem PublicSourceHistory.Embeds.of_ordinary {history : PublicSourceHistory} {base : ColdWildcardEgressHistory}
    {log : List ColdWildcardLookupEvent} (same_ : history.Embeds ⟨base, fun _ => .none, log⟩)
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {set : Sockets} (at_ : base.At udp c₀ facts₀ n set)
    (checks : ∀ q : RunWithConfig, Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        base.events.ordinary q →
      UdpTableChecksTrue udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ q.live) set.udp.udp)
    (sound : UdpSendQueuesSound udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp)
    (taken : allTaken base.events.pulls = true) :
    history.At udp c₀ facts₀ n set := by
  obtain ⟨count, logged, q, tagged, st⟩ := coldWildcardResolving_at_none_iff (log := log).mpr at_
  exact same_.at_iff.mpr ⟨count, logged, q, tagged, st, checks q st.run, sound, taken⟩

#print axioms publicSourceState_wildcards_iff
#print axioms PublicSourceHistory.Embeds.at_iff
#print axioms PublicSourceHistory.Embeds.of_ordinary

end StackGlue.Poll
