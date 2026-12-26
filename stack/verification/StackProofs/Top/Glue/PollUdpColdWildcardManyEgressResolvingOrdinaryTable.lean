import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendWaits
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmitNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady

/-! # Reading an ordinary send's facts back at the table with lookups

The earlier results speak of the table with its lookups taken off. The chosen
row is the same in both. On any other row only `wait_v6` differs, and a call that
keeps the row keeps its lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingOrdinaryTable

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

variable {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}
variable {s s' p p' : Udp UM U P Rows Addr}

/-- A row kept on the tables without lookups is kept on the tables with them. -/
theorem UdpLookupsCleared.row_kept (laws : RowsOk (uRowsOt mem))
    (before : UdpLookupsCleared mem lookups s p) (after : UdpLookupsCleared mem lookups s' p') {j : Usize}
    (there : (uRowsOt mem).row p'.rows j = (uRowsOt mem).row p.rows j) :
    (uRowsOt mem).row s'.rows j = (uRowsOt mem).row s.rows j := by
  by_cases idle : lookups j = .none
  · rw [← after.same_row laws idle, there, before.same_row laws idle]
  · obtain ⟨o, _, acc⟩ := laws.law.agree s.rows j
    obtain ⟨o', _, acc'⟩ := laws.law.agree s'.rows j
    have now_ := after.row j
    rw [there, before.row, acc.row, acc'.row] at now_
    rw [acc.row, acc'.row]
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some _ => simp at now_
    | some old =>
      cases o' with
      | none => simp at now_
      | some new =>
        simp only [Std.bind_ok, Option.map_some] at now_
        have eq := Option.some.inj (Library.ok_inj now_)
        have waits := (after.waits j new idle acc'.row).trans (before.waits j old idle acc.row).symm
        cases l : lookups j with
        | none => exact (idle l).elim
        | resolving _ | failed _ =>
          rw [l] at eq
          simp only [ColdWildcardLookup.clear] at eq
          cases new
          cases old
          simp only [Socket.mk.injEq] at eq waits ⊢
          grind

theorem ColdWildcardOrdinarySelected.put_back {c₀ : Cfg} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {out : Udp.Host.IpSend}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} (laws : RowsOk (uRowsOt mem))
    (cleared : UdpLookupsCleared mem lookups s p) (idle : lookups s.chosen = .none)
    (sel : ColdWildcardOrdinarySelected mem c₀ p q tagged earlier later packet src addrs out header) :
    ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later packet src addrs out header := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  obtain ⟨sock, m, rest, met, pay, row, entry⟩ := sel.entry
  exact { sel with entry := ⟨sock, m, rest, met, pay, (cleared.same_row laws idle).symm.trans row, entry⟩ }

theorem UdpHeadEmitted.put_back {d : Udp.Datagram} {addrs : Udp.IpAddrs} {wire : Slice U8}
    (laws : RowsOk (uRowsOt mem)) (before : UdpLookupsCleared mem lookups s p)
    (after : UdpLookupsCleared mem lookups s' p') (idle : lookups s.chosen = .none)
    (emitted : UdpHeadEmitted mem p p' d addrs wire) : UdpHeadEmitted mem s s' d addrs wire := by
  have chosen := before.choice.1
  have turn : s'.turn = p'.turn := by rw [after.frame]
  obtain ⟨sock, tx', m, rest, met, pay, read, read', view, entry⟩ := emitted.row
  rw [chosen, before.same_row laws idle] at read
  rw [chosen, after.same_row laws idle] at read'
  exact
    { emitted with
      frame := by
        have a := after.frame
        rw [emitted.frame, before.frame] at a
        cases s'
        cases s
        simp only [Udp.mk.injEq, true_and] at a ⊢
        grind
      turn := by rw [turn, ← chosen]; exact emitted.turn
      count := after.count.symm.trans (emitted.count.trans before.count)
      row := ⟨sock, tx', m, rest, met, pay, read, read', view, entry⟩
      other := fun j hj => before.row_kept laws after (emitted.other j (by rw [chosen]; exact hj)) }

theorem ColdWildcardTracked.Kept.put_back {t : ColdWildcardTracked} (before : UdpLookupsCleared mem lookups s p)
    (after : UdpLookupsCleared mem lookups s' p') (kept : t.Kept mem p.rows p'.rows) :
    t.Kept mem s.rows s'.rows := by
  obtain ⟨old, new, es, met, pay, m, check, readOld, readNew, tx, wait, view, rest⟩ := kept
  obtain ⟨old0, hOld, rfl⟩ := before.back readOld
  obtain ⟨new0, hNew, rfl⟩ := after.back readNew
  rw [ColdWildcardLookup.clear_tx] at tx view
  rw [ColdWildcardLookup.clear_tx] at tx
  refine ⟨old0, new0, es, met, pay, m, check, hOld, hNew, tx, ?_, view, rest⟩
  by_cases idle : lookups t.occ.slot = .none
  · rw [idle] at wait; exact wait
  · rw [before.waits _ _ idle hOld, after.waits _ _ idle hNew]

theorem ColdWildcardTracked.KeptQueued.put_back {t : ColdWildcardTracked}
    (before : UdpLookupsCleared mem lookups s p) (after : UdpLookupsCleared mem lookups s' p')
    (kept : t.KeptQueued mem p.rows p'.rows) : t.KeptQueued mem s.rows s'.rows := by
  obtain ⟨old, new, es, met, m, check, pay, readOld, readNew, tx, view, rest⟩ := kept
  obtain ⟨old0, hOld, rfl⟩ := before.back readOld
  obtain ⟨new0, hNew, rfl⟩ := after.back readNew
  rw [ColdWildcardLookup.clear_tx] at tx view
  rw [ColdWildcardLookup.clear_tx] at tx
  exact ⟨old0, new0, es, met, m, check, pay, hOld, hNew, tx, view, rest⟩

/-- The first entry of row `i` left. A wildcard is the same entry, one index
nearer the front on that row. -/
theorem ColdWildcardManyResolvingBody.kept_behind_head {c : Cfg} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n i : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} {after : Rows}
    {sock new : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (read : (uRowsOt mem).row s.rows i = ok (some sock)) (read' : (uRowsOt mem).row after i = ok (some new))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      new.tx rest met pay)
    (other : ∀ j, j ≠ i → (uRowsOt mem).row after j = (uRowsOt mem).row s.rows j)
    {t : ColdWildcardTracked} (ht : t ∈ tracked) (behind : t.occ.slot = i → 0 < t.pos) :
    t.KeptBehindHead mem s.rows after i := by
  obtain ⟨inside, old, hOld⟩ := b.present t ht
  obtain ⟨es, metT, payT, tx⟩ := (b.fifo _ old inside hOld).tx
  obtain ⟨mT, check, at_, checked, entry⟩ := tx.wildcards t ht rfl
  by_cases here : t.occ.slot = i
  · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans (here ▸ hOld)))
    obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
    refine ⟨_, _, _, _, _, mT, check, _, hOld, by rw [here]; exact read', tx.view, view', at_, ?_, checked, entry⟩
    unfold ColdWildcardTracked.behindHead
    rw [ite_eq_left here]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (behind here))
    rw [hk] at at_ ⊢
    simpa using at_
  · refine ⟨old, old, es, es, metT, mT, check, payT, hOld, (other _ here).trans hOld, tx.view, tx.view, at_,
      ?_, checked, entry⟩
    unfold ColdWildcardTracked.behindHead
    rw [ite_eq_right here]; exact at_

theorem NoFailedLookupBelow.put_back {k : Nat} (laws : RowsOk (uRowsOt mem))
    (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    (none_ : NoFailedLookupBelow mem p.rows k) : NoFailedLookupBelow mem s.rows k := by
  intro i sock inside read queued failed
  by_cases idle : lookups i = .none
  · exact none_ i sock inside ((cleared.same_row laws idle).trans read) queued failed
  · have waits := (cleared.waits i sock idle read).symm.trans failed
    cases l : lookups i with
    | none => exact idle l
    | resolving _ => rw [l] at waits; cases waits
    | failed hop => exact sound i hop l

/-- An ordinary packet left or stayed first on row `i`. Each wildcard with a lookup
is still first on its own row. -/
theorem ColdWildcardHeadsKept.behind_idle {i : Usize} (idle : lookups i = .none)
    (tracked : List ColdWildcardTracked) :
    ColdWildcardHeadsKept tracked (tracked.map fun t => t.settled.behindHead i) lookups := by
  intro j some_ t ht slot pos
  refine ⟨_, List.mem_map_of_mem ht, ?_⟩
  unfold ColdWildcardTracked.behindHead
  rw [ite_eq_right (show t.settled.occ.slot ≠ i from fun h => some_ (by rw [← slot]; exact h ▸ idle))]
  exact ⟨rfl, pos⟩

end ResolvingOrdinaryTable

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Native `prepare` took an ordinary packet. `p` and `readyP` are the tables
without the lookups, before and after it. -/
theorem coldWildcardResolving_prepare_ordinary
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {set : Sockets} {ready : UdpState} {tick : U64} {history : ColdWildcardResolvingHistory}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (initial : history.At udp c₀ facts₀ n set)
    (prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp tick = ok (some header, ready))
    (ordinary : coldWildcardAt history.base.tracked ready.chosen 0 = false) :
    history.base.refusal = none ∧ (∀ i hop, history.lookups i ≠ .failed hop) ∧
    history.lookups ready.chosen = .none ∧
    OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready tick
      history.base.tracked ready.chosen header ∧
    ∃ q tagged p readyP,
      UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst history.lookups set.udp.udp p ∧
      UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst history.lookups ready readyP ∧
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst p tick = ok (some header, readyP) ∧
      ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n p
        history.base.events.ordinary history.base.events.pulls q tagged history.base.tracked none
        history.base.events.wildcards ∧
      ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n readyP
        history.base.events.ordinary history.base.events.pulls q tagged (history.base.tracked.map (·.settled)) none
        history.base.events.wildcards ∧
      RetainedReady udp.fictionet_layer_udpmemoryMemoryInst readyP n header ∧
      coldWildcardAt (history.base.tracked.map (·.settled)) readyP.chosen 0 = false := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨clear, sound, _, _, _, _, _, ⟨before, after, occ, phase, taken⟩ | ⟨head, idle, _⟩⟩ :=
    coldWildcardResolving_prepare_some storage initial prepare
  · rw [taken.head.tracked, taken.head.selected,
      coldWildcardAt_iff.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩] at ordinary
    cases ordinary
  obtain ⟨_, _, q, tagged, st⟩ := initial
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  obtain ⟨readyP, prepareP, clearedR⟩ := udp_prepare_cleared rows st.body.count cleared prepare
  have start := stP.toTableState (cleared.choice.2.trans head.noError.1) history.base.events.wildcards
  have ordinaryP : coldWildcardAt history.base.tracked readyP.chosen 0 = false := by
    rw [clearedR.choice.1]; exact ordinary
  obtain ⟨_, ⟨_, prepared⟩, _, _, next, _⟩ := coldWildcardMany_prepare_ordinary_state storage start prepareP ordinaryP
  rw [clear] at start
  exact ⟨clear, sound, idle, head, q, tagged, p, readyP, cleared, clearedR, prepareP, start, next, prepared.ready,
    by rw [coldWildcardAt_map (f := (·.settled)) ColdWildcardTracked.settled_same]; exact ordinaryP⟩

#print axioms coldWildcardResolving_prepare_ordinary
#print axioms ColdWildcardManyResolvingBody.kept_behind_head

end StackGlue.Poll
