import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalEntryEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPullRow

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem publicSourceRechecks_no_sends (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c back entries).sends = [] := by
  induction entries with
  | nil => rfl
  | cons e rest ih => rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> exact ih

/-- Native pull can consume and report an oversized wildcard immediately.
Its original ordinal is retired by that same call. -/
theorem publicSource_pull_wildcard_unfit_retires_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before selected after : UdpState}
    {history : PublicSourceHistory} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {ledger : List PublicUdpOrdinalEntry} {t : ColdWildcardTracked} {now : U64}
    (state : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (free : before.send_error = none) (queued : .wildcard t ∈ history.entries) (head : t.pos = 0)
    (pick : UdpSelectRun mem n before now selected (some t.occ.slot))
    (run : udpPull mem before now = ok (.Up (.Sent (.Refused .DoesNotFit)), after)) :
    let c := cfgWithLive c₀ q.live
    let phase := PublicSourceEntry.onRow t.occ.slot (·.rechecked c.s4 c.s6 c.addrs)
    let nextLog := .source (.refuseWildcard t.occ t.pos .DoesNotFit) ::
      publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)
    let afterHistory := history.next [] nextLog
      (publicSourceDropped c history.entries t.occ.slot) history.refusal (history.lookups.set t.occ.slot .none)
    (∀ len : Usize, len.val = t.occ.payload.length →
      fits_family t.occ.remote len before.size4_max before.size6_max = ok false) ∧
    PublicSourceState mem c₀ facts₀ n after afterHistory.ordinary afterHistory.log.model q tagged
      afterHistory.entries afterHistory.lookups afterHistory.refusal ∧
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.sourceEntry = some (.wildcard t) ∧
      (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (source : PublicSourceEntry), ledger[j]? = some other →
        other.sourceEntry = some source → source.slot = t.occ.slot → source.pos = 0 → id = j) ∧
      PublicUdpOrdinalAlignment next afterHistory tagged ∧
      next[id]? = some { entry with queued := none } ∧ next.length = ledger.length ∧
      (∀ j : Nat, next[j]? = ledger[j]?.map
        (fun old => (old.sourceHeadLeft t.occ.slot).mapSource phase)) := by
  have ⟨noReport, _⟩ := state.body.free free
  obtain ⟨id, entry, atId, tracked, unique⟩ := aligned.queued_source_id state.body.ordered queued
  rw [noReport] at state
  rcases state.pull_wildcard storage free queued head pick run with caseStay | caseWait | ⟨_, unfit, nextState⟩
  · cases caseStay.1
  · cases caseWait.1
  let c := cfgWithLive c₀ q.live
  let phase := PublicSourceEntry.onRow t.occ.slot (·.rechecked c.s4 c.s6 c.addrs)
  let log : PublicUdpLog := .source (.refuseWildcard t.occ t.pos .DoesNotFit) ::
    publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)
  let intermediate := history.next [] log (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot)
    history.refusal (history.lookups.set t.occ.slot .none)
  let afterHistory := history.next [] log (publicSourceDropped c history.entries t.occ.slot)
    history.refusal (history.lookups.set t.occ.slot .none)
  have sameSends : intermediate.log.sends = history.log.sends := by
    have silent : log.sends = [] := publicSourceRechecks_no_sends c 1 (publicSourceBehind history.entries t.occ.slot)
    simp only [intermediate, PublicSourceHistory.next, PublicUdpLog.sends_append, silent, List.append_nil]
  have ⟨left, length, get⟩ := aligned.source_head_left t.occ.slot
    (after := intermediate) rfl rfl sameSends
  have final := left.of_source_map (after := afterHistory) phase rfl rfl rfl
  refine ⟨unfit, ?_, id, entry, _, atId, tracked, ?_, final, ?_, ?_, ?_⟩
  · obtain ⟨noModel, _⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries t.occ.slot)
    have noRead : log.model = [] := noModel
    change PublicSourceState mem c₀ facts₀ n after afterHistory.ordinary afterHistory.log.model q tagged
      afterHistory.entries afterHistory.lookups afterHistory.refusal
    have sameModel : afterHistory.log.model = history.log.model := by
      change (history.log ++ log).model = _
      rw [PublicUdpLog.model_append, noRead, List.append_nil]
    rw [sameModel]
    simpa only [afterHistory, PublicSourceHistory.next, List.append_nil, noReport] using nextState
  · exact fun j other e read source i rank => unique j other e read source i (rank.trans head.symm)
  · have gone : entry.sourceHeadLeft t.occ.slot = { entry with queued := none } :=
      PublicUdpOrdinalEntry.source_head_cleared tracked head
    simp only [List.getElem?_map, get, atId, Option.map_some, gone]
    rfl
  · exact (List.length_map _).trans length
  · intro j
    rw [List.getElem?_map, get, Option.map_map]
    rfl

#print axioms publicSource_pull_wildcard_unfit_retires_ordinal

end StackGlue.Poll
