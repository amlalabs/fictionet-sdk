import StackProofs.Top.Glue.PollUdpPublicResolvingSourceClose
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseLayer
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddLayerFrame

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
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n before.udp l items q tagged entries lookups refusal) :
    ∃ q', PublicSourceState (udpMemOf udp) c₀ facts₀ n after.udp (l ++ udpCloseRun row)
      (items ++ (udpCloseCalls slot row).map PublicUdpHistoryItem.layerEvent) q' tagged entries lookups refusal := by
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
          · exact ⟨false, now⟩
          · exact ⟨(UdpQueue.closed old).deferred, now⟩
    · have raw := reads i
      rw [ite_eq_right here] at raw
      exact ⟨fun none_ => raw.symm.trans none_, fun sock read => ⟨sock.deferred, raw.symm.trans read⟩⟩
  have settle : ∀ {run : List RetainedUdpEvent} {calls : List PublicUdpHistoryItem} {q' : RunWithConfig},
      PublicSourceState (udpMemOf udp) c₀ facts₀ n layer run calls q' tagged entries lookups refusal →
      PublicSourceState (udpMemOf udp) c₀ facts₀ n after.udp run calls q' tagged entries lookups refusal :=
    fun mid => (mid.framed rows frame).2 (by rw [fields])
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
    simpa [udpCloseRun, udpCloseCalls] using (st.framed rows kept).2 (by rw [host])
  | some old =>
    obtain ⟨q', mid⟩ := st.close rows ⟨host, layerCount, closed.priorRow, written, others⟩ (Slice.new U8)
    exact ⟨q', settle mid⟩

/-- The rows a public add can change, as a step that writes nothing the history reads. -/
theorem UdpAddLayerFrame.sourceFrame {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) (n : Usize) : UdpSourceFrame (udpMemOf udp) n before after := by
  refine ⟨by rw [frame.fields], frame.count, fun i _ => ⟨fun none_ => ?_, fun sock read => ?_⟩⟩
  · rcases frame.row i with unchanged | ⟨old, original, _, _⟩
    · exact unchanged.trans none_
    · cases Library.ok_inj (none_.symm.trans original)
  · rcases frame.row i with unchanged | ⟨old, original, _, cleared⟩
    · exact ⟨sock.deferred, unchanged.trans read⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans original))
      exact ⟨false, cleared⟩

/-- Every public add, full or not, with any rows freed on the way: the same history. -/
theorem UdpAddLayerFrame.source_state
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (udpRowsOf udp))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after)
    {l : List RetainedUdpEvent} {items : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n before l items q tagged entries lookups refusal) :
    PublicSourceState (udpMemOf udp) c₀ facts₀ n after l items q tagged entries lookups refusal := by
  exact (st.framed (udpRowsOkOfLawful laws) (frame.sourceFrame n)).2 (by rw [frame.fields])

#print axioms UdpCloseOutcome.source_state
#print axioms UdpAddLayerFrame.sourceFrame
#print axioms UdpAddLayerFrame.source_state

end StackGlue.Poll
