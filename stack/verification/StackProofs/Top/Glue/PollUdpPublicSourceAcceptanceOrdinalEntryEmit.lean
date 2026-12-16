import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicUdpOrdinalEntry.source_head_cleared {entry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    (tracked : entry.sourceEntry = some e) (head : e.pos = 0) :
    entry.sourceHeadLeft e.slot = { entry with queued := none } := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => cases tracked
    | some queue =>
      cases queue with
      | ordinary | bootstrap => cases tracked
      | source source =>
        have eq : source = e := Option.some.inj tracked
        subst source
        have slot : e.settled.slot = e.slot := e.settled_slot
        have pos : e.settled.pos = 0 := e.settled_pos.trans head
        suffices empty : (if e.settled.slot = e.slot ∧ e.settled.pos = 0 then none
            else some (e.settled.onRow e.slot fun o => o.at_ (o.pos - 1))).map
              PublicUdpOrdinalPosition.source = none by
          simp only [PublicUdpOrdinalEntry.sourceHeadLeft, Option.bind_some]
          congr
        simp [slot, pos]

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Literal native prepare and emit for a queued source entry (named or
wildcard). The accepted ID comes from the selected native physical FIFO head. -/
theorem publicSource_prepare_emit_entry_retires_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {before ready after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {now emittedAt : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {out wire : Slice U8}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (prepare : udpPrepare mem before now = ok (some unit, ready))
    (source : publicSourceAt history.entries ready.chosen 0 = true)
    (size : out.length = unit.len.val) (emit : udpEmit mem ready emittedAt out = ok (after, wire)) :
    ∃ (e : PublicSourceEntry) (addrs : Udp.IpAddrs),
      e ∈ history.entries ∧ e.pos = 0 ∧ e.slot = ready.chosen ∧
      e.Asked (cfgWithLive c₀ q.live) ready unit ∧
      SameIp unit.requested.source unit.requested.destination addrs ∧
      UdpHeadEmitted mem ready after e.datagram addrs wire ∧
      let nextHistory := history.entrySent e (e.sendSource before) wire.val
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model q tagged
        nextHistory.entries nextHistory.lookups nextHistory.refusal ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
        ledger[id]? = some entry ∧ entry.sourceEntry = some e ∧
        (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (source' : PublicSourceEntry),
          ledger[j]? = some other → other.sourceEntry = some source' →
          source'.slot = e.slot → source'.pos = 0 → id = j) ∧
        PublicUdpOrdinalAlignment next nextHistory tagged ∧
        next[id]? = some { entry with queued := none } ∧ next.length = ledger.length ∧
        (∀ j : Nat, next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft e.slot)) := by
  obtain ⟨noReport, ⟨_, prepared⟩, _, _, _, _, state⟩ := initial.prepare_front (udpRowsOkOfLawful storage.rows) prepare
  obtain ⟨e, queued, slot, head⟩ := publicSourceAt_iff.mp source
  have asked := state.body.entry_asked queued head prepared.ready slot.symm
  obtain ⟨⟨addrs, localRemote, emitted⟩, nextState⟩ :=
    state.emit_entry storage queued head slot.symm prepared.ready asked size emit
  obtain ⟨id, entry, atId, selected, unique⟩ := aligned.queued_source_id initial.body.ordered queued
  have ⟨nextAlignment, length, get⟩ := aligned.source_head_left
    (after := history.entrySent e (e.sendSource before) wire.val) e.slot rfl noReport.symm
      (by simp [PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl)
  refine ⟨e, addrs, queued, head, slot, asked, localRemote, emitted, ?_,
    id, entry, _, atId, selected, ?_, nextAlignment, ?_, length, get⟩
  · cases e <;> simpa [PublicSourceHistory.entrySent, PublicSourceHistory.next, PublicUdpLog.model,
      List.filterMap_append] using nextState
  · exact fun j other tracked read source' i pos => unique j other tracked read source' i (pos.trans head.symm)
  · simp only [get, atId, Option.map_some, PublicUdpOrdinalEntry.source_head_cleared selected head]

#print axioms publicSource_prepare_emit_entry_retires_ordinal

end StackGlue.Poll
