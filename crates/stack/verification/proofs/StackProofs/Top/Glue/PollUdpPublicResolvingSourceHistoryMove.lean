import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheck
import UdpLayer.Top.RowsOk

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

/-- Whatever lookup one of `entries'` says failed, one of `entries` says failed. -/
def NoNewFailure (entries entries' : List PublicSourceEntry) : Prop :=
  ∀ e' ∈ entries', ∀ hop, e'.wait = .failed hop → ∃ e ∈ entries, e.wait = .failed hop

theorem NoNewFailure.refl (entries : List PublicSourceEntry) : NoNewFailure entries entries :=
  fun e he _ failed => ⟨e, he, failed⟩

theorem NoNewFailure.left (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    NoNewFailure entries (publicSourceLeft entries i k) := by
  intro e' he hop failed
  obtain ⟨o, ho, _, rfl⟩ := mem_publicSourceLeft.mp he
  refine ⟨o, ho, ?_⟩
  unfold PublicSourceEntry.onRow at failed
  split at failed
  · rwa [PublicSourceEntry.at_wait] at failed
  · exact failed

theorem NoNewFailure.rechecked (entries : List PublicSourceEntry) (i : Usize) (s4 : U32) (s6 : U128)
    (a : UdpEffect.AddressLists) : NoNewFailure entries (entries.map (.onRow i (·.rechecked s4 s6 a))) := by
  intro e' he hop failed
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
  refine ⟨o, ho, ?_⟩
  unfold PublicSourceEntry.onRow at failed
  split at failed
  · rwa [PublicSourceEntry.rechecked_wait] at failed
  · exact failed

theorem NoNewFailure.waits (entries : List PublicSourceEntry) (i : Usize) (k : Nat) (hop : U128) :
    NoNewFailure entries (publicSourceWaits entries i k (.resolving hop)) := by
  intro e' he hop' failed
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
  split at failed
  · cases o <;> cases failed
  · exact ⟨o, ho, failed⟩

theorem PublicSourceState.moved {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {entries entries' : List PublicSourceEntry}
    {refusal refusal' : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (body : PublicSourceBody mem (cfgWithLive c₀ q.live) u' q.res (publicUdpPortHistory h) n tagged entries' refusal')
    (error : u'.send_error = u.send_error)
    (sound : NoNewFailure entries entries')
    (checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) u') :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged entries' refusal' :=
  ⟨st.run, st.kept, body, by rw [error]; exact st.slotSound,
    fun free e' he hop failed =>
      let ⟨e, old, was⟩ := sound e' he hop failed; st.lookupSound (error.symm.trans free) e old hop was, checks⟩

/-- The sender selection, and how many datagrams wait for the layer below. -/
theorem PublicSourceState.with_selection {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsPm mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (frame : UdpPullFrame u u') (count : (uRowsPm mem).count u'.rows = ok n)
    (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged entries refusal := by
  have body := st.body.with_selection (deferredAt := u'.deferred_at) (turn := u'.turn)
    (chosen := u'.chosen) laws count rows
  have eq : u' = { u with rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen } :=
    frame
  rw [← eq] at body
  refine st.moved body (by rw [eq]) (.refl _) fun i sock read => ?_
  have inside := laws.inside count read
  obtain ⟨o, _, access⟩ := laws.law.agree u.rows i
  cases o with
  | none => cases Library.ok_inj (((rows i inside).1 access.row).symm.trans read)
  | some old =>
    obtain ⟨d, now⟩ := (rows i inside).2 old access.row
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact st.checks i old access.row

/-- A report is now owed for `occ`, which already left row `occ.slot`. -/
theorem PublicSourceBody.owes {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {occ : PublicSourceOccurrence}
    (b : PublicSourceBody mem c s q ups n tagged entries none) (idle : s.send_error = none)
    (inside : occ.slot.val < n.val)
    (live : ∃ sock, (uRowsPm mem).row s.rows occ.slot = ok (some sock)) (turn chosen : Usize)
    (why : fictionet_interface_datagrams.SendRefusal) :
    PublicSourceBody mem c
      { s with turn := turn, chosen := chosen, send_error := some why, send_error_at := occ.slot } q ups n tagged
      entries (some (occ, why)) := by
  have noErrors : q.udp.errors = [] := by have := b.report; unfold PublicSourceReport at this; rwa [idle] at this
  exact { b with
    config := b.config
    report := ⟨rfl, rfl, noErrors, inside, live⟩ }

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

/-- A row's checks stay when only its send queue and the count of what waits there were written. -/
theorem UdpTableChecksTrue.queue_written {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u u' : UdpState}
    {slot : Usize} {row : Socket U P} {tx : Queue U P} {waiting : Usize} (checks : UdpTableChecksTrue mem c u)
    (w : UdpSendRowWritten mem u u' slot row { row with tx, waiting }) : UdpTableChecksTrue mem c u' :=
  checks.written w (checks _ _ w.read :)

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
    refine ⟨sock', es', met', ⟨⟨rfl, write.count, read, by simpa using write.rows slot,
      fun j other => by simpa [other] using write.rows j⟩, by rw [fields], by rw [fields], by rw [fields],
      by rw [fields], by rw [fields]⟩, fun allowed => socketCheckSource_checks reads allowed s4 s6 check, view', entries⟩

end Move

end StackGlue.Poll
