import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFilled
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # The source history over the octets a caller writes into its room

The history, its run, its log, its entries, its lookups and its owed report are the same
terms after the write. `PublicSourceState` also keeps `tagged`, the ordinary datagrams by
row, so an acceptance ledger aligned with them before is aligned after, entry by entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section State

variable {UM U P Rows Addr : Type}
private abbrev uRowsLf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst
variable {mem : memory.Memory UM U P Rows Addr}

private theorem RetainedSendOf.same_octets {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay pay' : List U8}
    {m : Meta} {ps : Udp.Host.PendingSend} (h : RetainedSendOf c ports boots pay m ps)
    (same_ : octetsOf pay' m = octetsOf pay m) : RetainedSendOf c ports boots pay' m ps :=
  { h with data := by rw [same_]; exact h.data }

private theorem PublicSourceTxQueue.filled {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {entries : List PublicSourceEntry} {i : Usize} {q q' : Queue U P} {pending : List Udp.Host.PendingSend}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (tx : PublicSourceTxQueue mem c ports boots entries i q pending es met pay) (filled : UdpTxFilled mem q q') :
    ∃ pay', PublicSourceTxQueue mem c ports boots entries i q' pending es met pay' := by
  obtain ⟨pay', view, size, same_⟩ := filled.octets es met pay tx.view
  refine ⟨pay', view, by rw [size]; exact tx.cap, fun e he at_ => ?_, ?_, tx.plain⟩
  · obtain ⟨m, get, entry⟩ := tx.tracked e he at_
    exact ⟨m, get, entry.octets (same_ m (List.mem_of_getElem? get))⟩
  · refine (List.forall₂_iff_get.mpr ?_)
    obtain ⟨size_, each⟩ := List.forall₂_iff_get.mp tx.ordinary
    exact ⟨size_, fun k h₁ h₂ => (each k h₁ h₂).same_octets (same_ _ (mem_of_publicOrdinaryFrom (List.getElem_mem h₁)))⟩

private theorem PublicSourceBody.filled (laws : RowsLawful (uRowsLf mem)) {c : Cfg} {s s' : Udp UM U P Rows Addr}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (filled : UdpFilled mem s s') :
    PublicSourceBody mem c s' q ups n tagged entries lookups refusal := by
  have back : ∀ {i s1}, (uRowsLf mem).row s'.rows i = ok (some s1) →
      ∃ s0 tx, (uRowsLf mem).row s.rows i = ok (some s0) ∧ s1 = { s0 with tx := tx } ∧ UdpTxFilled mem s0.tx tx := by
    intro i s1 h1
    obtain ⟨o, _, read, _⟩ := laws.1 s.rows i
    cases o with
    | none => cases Library.ok_inj (h1.symm.trans (filled.none_ i read))
    | some s0 =>
      obtain ⟨tx, now, one⟩ := filled.some_ i s0 read
      exact ⟨s0, tx, read, Option.some.inj (Library.ok_inj (h1.symm.trans now)), one⟩
  have backNone : ∀ {i}, (uRowsLf mem).row s'.rows i = ok none → (uRowsLf mem).row s.rows i = ok none := by
    intro i h1
    obtain ⟨o, _, read, _⟩ := laws.1 s.rows i
    cases o with
    | none => exact read
    | some s0 => obtain ⟨_, now, _⟩ := filled.some_ i s0 read; cases Library.ok_inj (h1.symm.trans now)
  have live : ∀ {i}, (∃ s0, (uRowsLf mem).row s.rows i = ok (some s0)) → ∃ s1, (uRowsLf mem).row s'.rows i = ok (some s1) :=
    fun ⟨s0, h0⟩ => let ⟨_, h, _⟩ := filled.some_ _ s0 h0; ⟨_, h⟩
  have len : ∀ {a tx : Queue U P}, UdpTxFilled mem a tx → tx.len = a.len := fun h => by rw [h.queue]
  have count := filled.count.trans b.count
  rw [filled.fields]
  refine
    { b with
      count := count
      slots := (udpSlotCount_replace (uRowsLf mem) b.count count fun i hi =>
        ⟨fun ⟨_, h1⟩ => let ⟨s0, _, h0, _⟩ := back h1; ⟨s0, h0⟩, live⟩).trans b.slots
      ports := fun p => (b.ports p).trans ⟨?_, ?_⟩
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      report := ?_
      boot := boot_congr b.boot rfl
        (fun i s0 hi h0 => let ⟨tx, h1, _⟩ := filled.some_ i s0 h0; ⟨_, h1, ⟨rfl, rfl, rfl, rfl⟩⟩)
        (fun i s1 hi h1 => let ⟨s0, _, h0, e, _⟩ := back h1; ⟨s0, h0, by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩⟩)
      present := fun t ht => let ⟨hi, old⟩ := b.present t ht; ⟨hi, live old⟩
      heads := fun i s1 hi h1 hLen => ?_
      emptyRow := fun i hi h => b.emptyRow i hi (backNone h)
      fifo := fun i s1 hi h1 => ?_
      tagPresent := fun e he => let ⟨hi, old⟩ := b.tagPresent e he; ⟨hi, live old⟩
      emptyReady := fun i s1 hi h1 hEmpty => ?_ }
  · rintro ⟨i, s0, hb, rfl⟩
    obtain ⟨_, h, _⟩ := filled.some_ i s0 hb.row
    exact ⟨i, _, ⟨hb.lt, h, hb.bound⟩, rfl⟩
  · rintro ⟨i, s1, hb, rfl⟩
    obtain ⟨s0, _, h0, rfl, _⟩ := back hb.row
    exact ⟨i, s0, ⟨hb.lt, h0, hb.bound⟩, rfl⟩
  · obtain ⟨si0, _, hi0, rfl, _⟩ := back hRi
    obtain ⟨sj0, _, hj0, rfl, _⟩ := back hRj
    exact b.apart i j si0 sj0 hi hj hi0 hj0 hPi hPj hNe
  · have old := b.report
    cases refusal with
    | none => exact old
    | some r =>
      obtain ⟨err, errAt, errors, lt, rowLive⟩ := old
      exact ⟨err, errAt, errors, lt, live rowLive⟩
  · obtain ⟨s0, _, h0, rfl, one⟩ := back h1
    exact b.heads i s0 hi h0 (by rw [← len one]; exact hLen)
  · obtain ⟨s0, _, h0, rfl, one⟩ := back h1
    obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i s0 hi h0
    obtain ⟨pay', tx'⟩ := tx.filled one
    exact ⟨handle, RxQueue.socket rx rfl rfl rfl rfl, es, met, pay', tx'⟩
  · obtain ⟨s0, _, h0, rfl, one⟩ := back h1
    exact b.emptyReady i s0 hi h0 (by rw [← len one]; exact hEmpty)

end State

theorem PublicSourceState.filled {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : Udp UM U P Rows Addr}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) (filled : UdpFilled mem u u') :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged entries lookups refusal := by
  have error : u'.send_error = u.send_error := by rw [filled.fields]
  have at_ : u'.send_error_at = u.send_error_at := by rw [filled.fields]
  refine ⟨st.run, st.kept, by rw [error, at_]; exact st.notUnfit, st.body.filled storage.rows filled,
    by rw [error]; exact st.slotSound, by rw [error]; exact st.lookupSound, fun i sock read => ?_⟩
  obtain ⟨o, _, was, _⟩ := storage.rows.1 u.rows i
  cases o with
  | none => cases Library.ok_inj (read.symm.trans (filled.none_ i was))
  | some old =>
    obtain ⟨_, now, _⟩ := filled.some_ i old was
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact st.checks i old was

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem PublicSourceHistory.OnRows.filled {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set set' : Sockets} (initial : history.OnRows udp c₀ facts₀ n set)
    (filled : UdpFilled udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp set'.udp.udp) :
    history.OnRows udp c₀ facts₀ n set' := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  exact ⟨logged, q, tagged, st.filled storage filled⟩

end StackGlue.Poll
