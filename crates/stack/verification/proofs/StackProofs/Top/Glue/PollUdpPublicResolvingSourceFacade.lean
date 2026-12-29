import StackProofs.Top.Glue.PollUdpPublicResolvingSourceClose
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseLayer
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceGrown

/-! # Public UDP `close` and `add` on the public source history

Both can leave or free a Leaving row. The one write that is not the layer's own is
the deferral of an empty row, which the history does not read. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- What an accepted close of a row adds to the model's run. A place with no row adds nothing. -/
def udpCloseRun {U P : Type} : Option (Socket U P) → List RetainedUdpEvent
  | none => []
  | some row => udpClosedRun row

/-- What it adds at the UDP boundary. -/
def udpCloseCalls {U P : Type} (slot : Usize) : Option (Socket U P) → List UdpPullHistoryItem
  | none => []
  | some _ => udpClosedCalls slot (Slice.new U8)

/-- They are a call from above and its answer. -/
theorem udpCloseCalls_host {U P : Type} (slot : Usize) (row : Option (Socket U P)) :
    ∀ item ∈ udpCloseCalls slot row, (∃ call, item = .above (.call call)) ∨ ∃ answer, item = .up (.answer answer) := by
  cases row with
  | none => exact fun _ here => nomatch here
  | some _ =>
    intro item here
    rcases List.mem_pair.mp here with rfl | rfl
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

/-- Every accepted public close: Free or Leaving after it, deferred or not before it. -/
theorem UdpCloseOutcome.source_state
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (udpRowsOf udp))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : UdpSocks} {h : sockets.UdpHandle}
    {slot : Usize} {slots : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot slots entry row)
    {l : List RetainedUdpEvent} {items : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n before.udp l items q tagged entries refusal) :
    ∃ q', PublicSourceState (udpMemOf udp) c₀ facts₀ n after.udp (l ++ udpCloseRun row)
      (items ++ (udpCloseCalls slot row).map PublicUdpHistoryItem.layerEvent) q' tagged entries refusal := by
  have rows := udpRowsOkOfLawful laws
  obtain ⟨layer, call, fields, count, reads⟩ := closed.layer_call laws 0#u64 (Slice.new U8)
  have host : layer = { before.udp with rows := layer.rows } := by
    have native := congrArg (fun us : UdpSocks => us.udp) closed.fields
    let back (u : UdpState) : UdpState := { u with rows := layer.rows }
    have whole := congrArg back (fields.symm.trans native)
    exact whole
  have frame : UdpSourceFrame (udpMemOf udp) n layer after.udp := by
    refine ⟨by rw [fields], count, fun i _ => ?_⟩
    by_cases here : i = slot
    · subst here
      have now := closed.rows i
      have raw := reads i
      rw [ite_eq_left rfl] at now raw
      refine ⟨fun none_ => ?_, fun sock read => ?_⟩
      · cases row with
        | none => exact now
        | some old => cases Library.ok_inj (raw.symm.trans none_)
      · cases row with
        | none => cases Library.ok_inj (raw.symm.trans read)
        | some old =>
          obtain rfl := Option.some.inj (Library.ok_inj (raw.symm.trans read))
          change (udpRowsOf udp).row after.udp.rows i = ok (some (udpRowAfterClose old)) at now
          unfold udpRowAfterClose at now
          split at now
          · exact ⟨0#usize, now⟩
          · exact ⟨(UdpQueue.closed old).waiting, now⟩
    · have raw := reads i
      rw [ite_eq_right here] at raw
      exact ⟨fun none_ => raw.symm.trans none_, fun sock read => ⟨sock.waiting, raw.symm.trans read⟩⟩
  have settle : ∀ {run : List RetainedUdpEvent} {calls : List PublicUdpHistoryItem} {q' : RunWithConfig},
      PublicSourceState (udpMemOf udp) c₀ facts₀ n layer run calls q' tagged entries refusal →
      PublicSourceState (udpMemOf udp) c₀ facts₀ n after.udp run calls q' tagged entries refusal :=
    fun mid => mid.framed rows frame
  have others : ∀ i, i ≠ slot → (udpRowsOf udp).row layer.rows i = (udpRowsOf udp).row before.udp.rows i :=
    fun i here => by rw [reads, ite_eq_right here, closed.rows, ite_eq_right here]
  have layerCount := count.symm.trans closed.rowCount
  have written := reads slot
  rw [ite_eq_left rfl] at written
  cases row with
  | none =>
    have kept : UdpSourceFrame (udpMemOf udp) n before.udp layer := by
      refine UdpRowsExtEq.sourceFrame ⟨host, layerCount, fun i => ?_⟩ n
      by_cases here : i = slot
      · rw [here]; exact written.trans closed.priorRow.symm
      · exact others i here
    refine ⟨q, settle ?_⟩
    simpa [udpCloseRun, udpCloseCalls] using st.framed rows kept
  | some old =>
    obtain ⟨q', mid⟩ := st.close rows ⟨host, layerCount, closed.priorRow, written, others⟩ (Slice.new U8)
    exact ⟨q', settle mid⟩

/-- A search for a free row writes nothing the history reads. -/
theorem UdpAddScan.source_state {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {capacity at_ : Usize}
    {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before at_ answer after) (done : UdpSocketOccupiedTable udp after capacity)
    {l : List RetainedUdpEvent} {items : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ capacity before.udp l items q tagged entries refusal) :
    PublicSourceState (udpMemOf udp) c₀ facts₀ capacity after.udp l items q tagged entries refusal := by
  have added := scan.added laws entriesLaw
  refine st.framed (udpRowsOkOfLawful laws) ⟨by rw [added.layer], done.rowCount.trans st.body.count.symm, fun i _ =>
    ⟨fun none_ => (added.none_ i none_).resolve_right fun grew => (nomatch grew.1), fun sock read => ?_⟩⟩
  obtain ⟨_, now, one⟩ := added.some_ i sock read
  obtain ⟨waiting, rfl⟩ := one.waiting
  exact ⟨waiting, now⟩

/-- Every public add, full or not, with any rows freed on the way: the same history, with one more place when the table
grew. -/
theorem UdpTableAdd.source_state {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {capacity more : Usize}
    {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (add : UdpTableAdd udp capacity before more answer after) (done : UdpSocketOccupiedTable udp after more)
    (queues : before.queue_entries.val ≠ 0 ∧ c₀.cap ≤ before.queue_bytes.val)
    {l : List RetainedUdpEvent} {items : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ capacity before.udp l items q tagged entries refusal) :
    ∃ q', PublicSourceState (udpMemOf udp) c₀ facts₀ more after.udp (l ++ udpGrowRun (more ≠ capacity)) items q' tagged
      entries refusal := by
  cases add with
  | free scan => exact ⟨q, by simpa [udpGrowRun] using scan.source_state laws entriesLaw done st⟩
  | full scan table kept =>
    have queues := (scan.added laws entriesLaw).sizes.queues queues
    obtain ⟨_, q', st⟩ := kept.source_state queues.1 queues.2 (scan.source_state laws entriesLaw table st)
    cases Library.ok_inj (st.body.count.symm.trans done.rowCount)
    exact ⟨q', by simpa [udpGrowRun] using st⟩
  | made scan table grown one room last =>
    have queues := (scan.added laws entriesLaw).sizes.queues queues
    obtain ⟨_, q', st⟩ := grown.source_state queues.1 queues.2 (scan.source_state laws entriesLaw table st)
    cases Library.ok_inj (st.body.count.symm.trans room.rowCount)
    have other : more ≠ capacity := by rintro rfl; omega
    exact ⟨q', by simpa [udpGrowRun, other] using last.source_state laws entriesLaw done st⟩

#print axioms UdpCloseOutcome.source_state
#print axioms UdpTableAdd.source_state

end StackGlue.Poll
