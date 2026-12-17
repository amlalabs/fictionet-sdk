import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheck
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop

/-! # The state after a native step that keeps the model's run and history -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Move

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPm (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem PublicSourceState.moved {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups}
    {refusal refusal' : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (body : PublicSourceBody mem (cfgWithLive c₀ q.live) u' q.res (publicUdpPortHistory h) n tagged entries'
      lookups' refusal')
    (error : u'.send_error = u.send_error) (at_ : u'.send_error_at = u.send_error_at)
    (sound : ∀ i hop, lookups' i = .failed hop → lookups i = .failed hop)
    (checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) u') :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged entries' lookups' refusal' :=
  ⟨st.run, st.kept, by rw [error, at_]; exact st.notUnfit, body, by rw [error]; exact st.slotSound,
    fun free i hop failed => st.lookupSound (error.symm.trans free) i hop (sound i hop failed), checks⟩

theorem set_none_failed {lookups : ColdWildcardLookups} {k i : Usize} {hop : U64}
    (failed : lookups.set k .none i = .failed hop) : lookups i = .failed hop := by
  by_cases here : i = k
  · subst here
    rw [show lookups.set i .none i = .none from Function.update_self ..] at failed; cases failed
  · rwa [show lookups.set k .none i = lookups i from Function.update_of_ne here ..] at failed

/-- The sender selection, deferral marks included. -/
theorem PublicSourceState.with_selection {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsPm mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (frame : UdpPullFrame u u') (count : (uRowsPm mem).count u'.rows = ok n)
    (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups refusal := by
  have body := st.body.settled.with_selection (deferredAt := u'.deferred_at) (turn := u'.turn)
    (chosen := u'.chosen) laws count rows
  have eq : u' = { u with rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen } :=
    frame
  rw [← eq] at body
  refine st.moved body (by rw [eq]) (by rw [eq]) (fun _ _ h => h) fun i sock read => ?_
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.past _ _ i count (Nat.le_of_not_lt past)))
  obtain ⟨o, _, access⟩ := laws.law.agree u.rows i
  cases o with
  | none => cases Library.ok_inj (((rows i inside).1 access.row).symm.trans read)
  | some old =>
    obtain ⟨d, now⟩ := (rows i inside).2 old access.row
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact st.checks i old access.row

/-- A settled entry stays settled when the first entry of its row leaves. -/
theorem publicSourceLeft_settled (entries : List PublicSourceEntry) (i : Usize) :
    (publicSourceLeft (entries.map (·.settled)) i).map (·.settled) =
      publicSourceLeft (entries.map (·.settled)) i := by
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  obtain ⟨o, ho, _, rfl⟩ := mem_publicSourceLeft.mp he
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp ho
  have at_ : ∀ p, (o.settled.at_ p).settled = o.settled.at_ p := fun p => by
    cases o with
    | named _ | bootstrap _ | late _ _ => rfl
    | wildcard t => obtain ⟨occ, pos, phase⟩ := t; cases phase <;> rfl
  unfold PublicSourceEntry.onRow
  split
  · exact at_ _
  · exact o.settled_settled

/-- A report is now owed for `occ`, which already left row `occ.slot`. No entry
is in the phase that reads the sender selection. -/
theorem PublicSourceBody.owes {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {occ : PublicSourceOccurrence}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups none) (idle : s.send_error = none)
    (settled : entries.map (·.settled) = entries) (inside : occ.slot.val < n.val)
    (live : ∃ sock, (uRowsPm mem).row s.rows occ.slot = ok (some sock)) (turn chosen : Usize)
    (why : fictionet_interface_datagrams.SendRefusal) :
    PublicSourceBody mem c
      { s with turn := turn, chosen := chosen, send_error := some why, send_error_at := occ.slot } q ups n tagged
      entries lookups (some (occ, why)) := by
  have noErrors : q.udp.errors = [] := by have := b.report; unfold PublicSourceReport at this; rwa [idle] at this
  have row : occ.slot ≠ UNFIT := by
    intro eq
    have top : UNFIT.val = Usize.max := by unfold UNFIT; rfl
    rw [eq, top] at inside
    scalar_tac
  exact { b with
    config := { b.config with send_error := .inr row }
    report := ⟨rfl, rfl, noErrors, inside, live⟩
    queuedPhase := fun e he => by
      rw [← settled] at he
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
      exact o.settled_phase (b.queuedPhase o ho) }

/-- A row's checks and the others' after one row was written. -/
theorem UdpTableChecksTrue.written {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u u' : UdpState}
    {slot : Usize} {row row' : Socket U P} (checks : UdpTableChecksTrue mem c u)
    (w : UdpSendRowWritten mem u u' slot row row') (here : UdpRowChecksTrue c row') :
    UdpTableChecksTrue mem c u' := by
  intro i sock read
  by_cases at_ : i = slot
  · subst at_
    obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans read))
    exact here
  · exact checks i sock ((w.other i at_).symm.trans read)

/-- The row after native code checked its sources again, as the last part of
`unsendable`. -/
theorem udp_row_rechecked {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (uRowsPm mem)) {c : Cfg} {u : UdpState} {slot : Usize} {rows' : Rows} {sock : Socket U P}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (s4 : u.source4 = c.s4) (s6 : u.source6 = c.s6)
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses c.addrs)
    (read : (uRowsPm mem).row u.rows slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay)
    (ran : Rechecked mem u slot rows') :
    ∃ sock' es' met', UdpSendRowWritten mem u { u with rows := rows' } slot sock sock' ∧
      sock'.wait_v6 = sock.wait_v6 ∧
      ((sock.bootstrap = .Acquiring → c.boot = .Acquiring) → UdpRowChecksTrue c sock') ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) es es' := by
  obtain ⟨o, back, access⟩ := laws.law.agree u.rows slot
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  cases ran with
  | none row => cases (Library.ok_pair_inj (row.symm.trans access.row_mut)).1
  | @some back' old sock' row check =>
    obtain ⟨same_, rfl⟩ := Library.ok_pair_inj (row.symm.trans access.row_mut)
    obtain rfl := Option.some.inj same_
    have write := laws.law.write u.rows slot _ _ access.row_mut sock'
    have checked := socketCheckSource_checked hM reads check
    obtain ⟨es', met', view', entries⟩ := checked.entries es met pay view
    rw [s4, s6] at entries
    have fields := checked.fields
    refine ⟨sock', es', met', ⟨rfl, write.count, read, by simpa using write.rows slot,
      fun j other => by simpa [other] using write.rows j, by rw [fields], by rw [fields], by rw [fields],
      by rw [fields], by rw [fields]⟩, by rw [fields], fun allowed => socketCheckSource_checks reads allowed s4 s6 check, view', entries⟩

end Move

end StackGlue.Poll
