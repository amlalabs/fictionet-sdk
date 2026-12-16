import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingSelect
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingWrite

/-! # A table with lookups and the old relation without them

`ColdWildcardManyResolvingState.ready` takes the lookups off, and
`ColdWildcardResolvingHistory.At.of_ready` puts them back after a native call.
`coldWildcardResolving_prepare_some` reads a native `prepare` that has a SEND. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingReady

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The state on the table with the lookups taken off. -/
theorem ColdWildcardManyResolvingState.ready {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSt mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal) :
    ∃ p, UdpLookupsCleared mem lookups u p ∧
      ColdWildcardManyOwingState mem c₀ facts₀ n p l h q tagged tracked refusal := by
  obtain ⟨p, cleared⟩ := UdpLookupsCleared.exists_ rows st.body.count (lookups := lookups)
    fun i sock => st.body.waiting
  have body := st.body.ready rows cleared
  refine ⟨p, cleared, st.run, st.kept, ?_, body, fun empty => st.slotSound ?_⟩
  · rw [cleared.frame]; exact st.notUnfit
  · rw [cleared.frame] at empty; exact empty

/-- The lookups put back. -/
theorem ColdWildcardManyOwingState.of_ready {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSt mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u p : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n p l h q tagged tracked refusal)
    (cleared : UdpLookupsCleared mem lookups u p)
    (lookupHead : ∀ i, lookups i ≠ .none → ∃ t ∈ tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6)
    (lookupSound : u.send_error = none → ∀ i hop, lookups i ≠ .failed hop) :
    ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal := by
  have notUnfit := st.notUnfit
  have slotSound := st.slotSound
  rw [cleared.frame] at notUnfit slotSound
  exact ⟨st.run, st.kept, notUnfit, st.body.of_ready rows cleared lookupHead, slotSound, lookupSound⟩

end ResolvingReady

/-- The first entry of row `i` is tracked by `tracked'` whenever it was by
`tracked`, as the same occurrence. -/
def ColdWildcardHeadsKept (tracked tracked' : List ColdWildcardTracked) (lookups : ColdWildcardLookups) : Prop :=
  ∀ i, lookups i ≠ .none → ∀ t ∈ tracked, t.occ.slot = i → t.pos = 0 →
    ∃ t' ∈ tracked', t'.occ = t.occ ∧ t'.pos = 0

theorem ColdWildcardHeadsKept.settled (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups) :
    ColdWildcardHeadsKept tracked (tracked.map (·.settled)) lookups :=
  fun _ _ _ ht _ pos => ⟨_, List.mem_map_of_mem ht, rfl, pos⟩

theorem ColdWildcardHeadsKept.lookupHead {tracked tracked' : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups} (kept : ColdWildcardHeadsKept tracked tracked' lookups)
    (old : ∀ i, lookups i ≠ .none → ∃ t ∈ tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6) :
    ∀ i, lookups i ≠ .none → ∃ t ∈ tracked', t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6 := by
  intro i some_
  obtain ⟨t, ht, slot, pos, family⟩ := old i some_
  obtain ⟨t', ht', occ, pos'⟩ := kept i some_ t ht slot pos
  exact ⟨t', ht', by rw [occ]; exact slot, pos', by rw [occ]; exact family⟩

theorem ColdWildcardHeadsKept.logged {tracked tracked' : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups} {log : List ColdWildcardLookupEvent}
    (kept : ColdWildcardHeadsKept tracked tracked' lookups)
    (old : ColdWildcardLookupsLogged tracked lookups log) (more : List ColdWildcardLookupEvent) :
    ColdWildcardLookupsLogged tracked' lookups (log ++ more) := by
  intro i hop some_
  obtain ⟨t, ht, slot, pos, source, logged⟩ := old i hop some_
  obtain ⟨t', ht', occ, pos'⟩ := kept i (fun h => by rw [h] at some_; cases some_) t ht slot pos
  exact ⟨t', ht', by rw [occ]; exact slot, pos', source, by rw [occ]; exact List.mem_append_left _ logged⟩

/-- The wildcard at the front of row `occ.slot` left with its lookup. Every other
row keeps its first entry. -/
theorem ColdWildcardHeadsKept.left {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {phase : ColdWildcardPhase} (lookups : ColdWildcardLookups)
    (f : ColdWildcardTracked → ColdWildcardTracked) (same_ : ∀ t, (f t).occ = t.occ ∧ (f t).pos = t.pos) :
    ColdWildcardHeadsKept (before ++ ⟨occ, 0, phase⟩ :: after)
      ((before ++ after).map fun t => (f t).behindHead occ.slot) (lookups.set occ.slot .none) := by
  intro i some_ t ht slot pos
  have other : i ≠ occ.slot := fun h => some_ (by rw [h]; exact ColdWildcardLookups.set_same ..)
  have keep : t ∈ before ++ after := by
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact (other slot.symm).elim
      · exact List.mem_append_right _ h
  refine ⟨_, List.mem_map.mpr ⟨t, keep, rfl⟩, ?_⟩
  unfold ColdWildcardTracked.behindHead
  rw [ite_eq_right (by rw [(same_ t).1, slot]; exact other)]
  exact ⟨(same_ t).1, (same_ t).2.trans pos⟩

theorem ColdWildcardHeadsKept.prepared {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {phase : ColdWildcardPhase} (phase' : ColdWildcardPhase) (lookups : ColdWildcardLookups) :
    ColdWildcardHeadsKept (before ++ ⟨occ, 0, phase⟩ :: after)
      (before.map (·.settled) ++ ⟨occ, 0, phase'⟩ :: after.map (·.settled)) lookups := by
  intro i _ t ht _ pos
  rcases List.mem_append.mp ht with h | h
  · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem h), rfl, pos⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h)), rfl, pos⟩

/-- A row that still has a lookup is another row, with the lookup it had. -/
theorem ColdWildcardLookups.set_none_some {lookups : ColdWildcardLookups} {i j : Usize}
    (some_ : lookups.set i .none j ≠ .none) : j ≠ i ∧ lookups.set i .none j = lookups j := by
  have other : j ≠ i := fun h => some_ (by rw [h]; exact ColdWildcardLookups.set_same ..)
  exact ⟨other, ColdWildcardLookups.set_other _ other⟩

theorem ColdWildcardLookups.set_none_sound {lookups : ColdWildcardLookups}
    (sound : ∀ i hop, lookups i ≠ .failed hop) (k : Usize) : ∀ i hop, lookups.set k .none i ≠ .failed hop := by
  intro i hop failed
  rw [(ColdWildcardLookups.set_none_some (by rw [failed]; intro h; cases h)).2] at failed
  exact sound i hop failed

theorem ColdWildcardLookupsLogged.set_none {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {log : List ColdWildcardLookupEvent} (logged : ColdWildcardLookupsLogged tracked lookups log) (k : Usize) :
    ColdWildcardLookupsLogged tracked (lookups.set k .none) log := by
  intro i hop some_
  rw [(ColdWildcardLookups.set_none_some (lookups := lookups) (i := k) (j := i)
    (fun h => by rw [h] at some_; cases some_)).2] at some_
  exact logged i hop some_

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The history at `set'` from the old relation on its table without the
lookups. -/
theorem ColdWildcardResolvingHistory.At.of_ready
    (rows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {after : ColdWildcardResolvingHistory} {set' : Sockets} {p : UdpState}
    (count : set'.udp.count = n)
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n p after.base.events.ordinary
      after.base.events.pulls after.base.tracked after.base.refusal after.base.events.wildcards)
    (cleared : UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst after.lookups set'.udp.udp p)
    (lookupHead : ∀ i, after.lookups i ≠ .none →
      ∃ t ∈ after.base.tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6)
    (lookupSound : ∀ i hop, after.lookups i ≠ .failed hop)
    (logged : ColdWildcardLookupsLogged after.base.tracked after.lookups after.log) :
    after.At udp c₀ facts₀ n set' := by
  obtain ⟨q, tagged, st⟩ := rel
  exact ⟨count, logged, q, tagged, ColdWildcardManyOwingState.of_ready rows
    ⟨st.run, st.kept, st.notUnfit, st.body, fun _ => st.slotSound⟩ cleared lookupHead fun _ => lookupSound⟩

/-- Native `prepare` of the wildcard tracked at index 0, in either phase. -/
theorem coldWildcard_prepare_either {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {s ready : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {tick : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (prepare : udpPrepare mem s tick = ok (some header, ready)) (selected : ready.chosen = occ.slot) :
    ColdWildcardManyRel mem c₀ facts₀ n ready l h
      (before.map (·.settled) ++ ⟨occ, 0, phase.afterPrepare (coldWildcardSource occ s)⟩ :: after.map (·.settled))
      none (wcLog ++ [.prepareSelectSource occ (coldWildcardSource occ s)]) := by
  cases phase with
  | unchecked =>
    obtain ⟨_, _, _, _, _, _, next⟩ := coldWildcardMany_prepare_unchecked_of_run storage rel prepare selected
    exact next
  | pendingUnsentRefusal _ =>
    obtain ⟨_, _, st⟩ := rel
    exact (st.body.queuedPhase _ (List.mem_append_right _ List.mem_cons_self)).elim
  | _ =>
    obtain ⟨_, _, _, _, _, next⟩ := coldWildcardMany_prepare_selected_of_run storage rel rfl prepare selected
    exact next

/-- What native `prepare` did when it took the wildcard `occ`, first on the row
it chose, whatever that row waited for. `p` and `readyP` are the tables without
the lookups. -/
structure ColdWildcardResolvingHead (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64)
    (history : ColdWildcardResolvingHistory) (s ready p readyP : UdpState)
    (before after : List ColdWildcardTracked) (occ : ColdWildcardOccurrence) (phase : ColdWildcardPhase)
    (header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n s ready now
    history.base before after occ phase header
  prepareP : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst p now = ok (some header, readyP)
  sameP : p = { s with rows := p.rows } ∧ readyP = { ready with rows := readyP.rows }
  inside : occ.slot.val < n.val
  countR : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count ready.rows = ok n
  row : ∃ sock m rest met check, ∃ pay : Slice U8,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row ready.rows occ.slot =
      ok (some sock) ∧ sock.tx.len ≠ 0#usize ∧
    View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay ∧
    (check = .Unchecked ∨ check = .Held) ∧ ColdWildcardEntryMatch occ check pay.val m
  family : history.lookups occ.slot ≠ .none → occ.family = .v6

/-- The state a step that prepared a SEND started from, and what it prepared. -/
theorem coldWildcardResolving_prepare_some
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {set : Sockets} {ready : UdpState} {tick : U64} {history : ColdWildcardResolvingHistory}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (initial : history.At udp c₀ facts₀ n set)
    (prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp tick = ok (some header, ready)) :
    history.base.refusal = none ∧ (∀ i hop, history.lookups i ≠ .failed hop) ∧ ready.send_error = none ∧
    ∃ p readyP, UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst history.lookups ready readyP ∧
      ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n p history.base.events.ordinary
        history.base.events.pulls history.base.tracked history.base.refusal history.base.events.wildcards ∧
      ((∃ before after occ phase, ColdWildcardResolvingHead udp c₀ facts₀ n tick history set.udp.udp ready p
          readyP before after occ phase header) ∨
        (OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready tick
            history.base.tracked ready.chosen header ∧ history.lookups ready.chosen = .none ∧
          ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n readyP
            history.base.events.ordinary history.base.events.pulls (history.base.tracked.map (·.settled)) none
            history.base.events.wildcards)) := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨_, _, q, tagged, st⟩ := initial
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  obtain ⟨readyP, prepareP, clearedR⟩ := udp_prepare_cleared rows st.body.count cleared prepare
  have freeP : p.send_error = none := Classical.byContradiction fun owed => by
    cases (stP.prepare_owed owed prepareP).1
  have free : set.udp.udp.send_error = none := by rw [cleared.frame] at freeP; exact freeP
  have rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n p history.base.events.ordinary
      history.base.events.pulls history.base.tracked history.base.refusal history.base.events.wildcards :=
    ⟨q, tagged, stP.run, stP.kept, stP.notUnfit, stP.body, stP.slotSound freeP⟩
  obtain ⟨clear, taken⟩ := coldWildcardMany_prepare_some_of_run rows rel prepareP
  obtain ⟨s1, o, sel⟩ := udp_select_run rows st.body.count tick
  obtain ⟨i, rfl, state⟩ := prepare_chose free sel prepare
  have chosenR : ready.chosen = i := by rw [state]
  have sameChosen : readyP.chosen = ready.chosen := by rw [clearedR.frame]
  have freeR : ready.send_error = none := by
    have frame := sel.frame
    unfold UdpPullFrame at frame
    rw [state]; change s1.send_error = none
    rw [frame]; exact free
  refine ⟨clear, st.lookupSound free, freeR, p, readyP, clearedR, rel, ?_⟩
  rcases taken with ⟨before, after, occ, phase, split_, selected⟩ | ⟨head, next⟩
  · refine .inl ⟨before, after, occ, phase, ?_⟩
    rw [sameChosen] at selected
    have member : (⟨occ, 0, phase⟩ : ColdWildcardTracked) ∈ history.base.tracked := by
      rw [split_]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨check, queued⟩ : ∃ check, phase.queuedCheck = some check := by
      have := st.body.queuedPhase _ member
      cases phase with
      | pendingUnsentRefusal _ => exact this.elim
      | _ => exact ⟨_, rfl⟩
    obtain ⟨inside, sock, read⟩ := st.body.present _ member
    dsimp only at inside read
    obtain ⟨es, met, pay, tx⟩ := (st.body.fifo _ sock inside read).tx
    obtain ⟨m, check', at_, checked, entry⟩ := tx.wildcards _ member rfl
    obtain rfl := Option.some.inj (checked.symm.trans queued)
    obtain ⟨rest, rfl⟩ : ∃ rest, es = m :: rest := by
      cases es with
      | nil => cases at_
      | cons m0 rest => obtain rfl := Option.some.inj at_; exact ⟨rest, rfl⟩
    have checks := ColdWildcardPhase.queuedCheck_cases queued
    obtain ⟨s0, prepared, _⟩ := coldWildcard_prepare_head_of_run rows st.body.count inside read tx.view checks
      entry prepare selected
    obtain ⟨d, readR⟩ := (sel.rows _ inside).2 sock read
    have sameRows : ready.rows = s1.rows := by rw [state]
    have nonempty : sock.tx.len ≠ 0#usize := fun h0 => by
      have := tx.view.len; rw [h0] at this; simp at this
    exact ⟨⟨split_, clear, prepare, selected, s0, prepared⟩, prepareP, ⟨cleared.frame, clearedR.frame⟩, inside,
      by rw [sameRows]; exact sel.count,
      ⟨{ sock with deferred := d }, m, rest, met, _, pay, by rw [sameRows]; exact readR, nonempty, tx.view, checks, entry⟩,
      fun some_ => by
        obtain ⟨t, ht, slot, pos, family⟩ := st.body.lookupHead _ some_
        obtain ⟨_, _, at_', _, entry'⟩ := tx.wildcards t ht slot
        rw [pos] at at_'
        obtain rfl := Option.some.inj at_'
        have same_ := entry.localEq.symm.trans entry'.localEq
        rw [family] at same_
        cases fam : occ.family with
        | v6 => rfl
        | v4 => rw [fam] at same_; cases same_⟩
  · rw [sameChosen] at head
    have idle : history.lookups ready.chosen = .none := by
      by_contra some_
      obtain ⟨t, ht, slot, pos, _⟩ := st.body.lookupHead _ some_
      have := head.ordinary
      rw [coldWildcardAt_iff.mpr ⟨t, ht, slot, pos⟩] at this; cases this
    obtain ⟨sock, read, nonempty⟩ := head.row
    exact .inr ⟨⟨prepare, rfl, head.inside, ⟨sock, by rw [← clearedR.same_row rows idle]; exact read, nonempty⟩,
      head.ordinary, free, freeR⟩, idle, next⟩

end StackGlue.Poll
