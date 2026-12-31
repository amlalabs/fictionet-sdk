import StackProofs.Top.Glue.PollUdpPublicResolvingSourceClose
import StackProofs.Top.Glue.PollPublicUdpRefitTold
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceReused

/-! # Public UDP `close` and `add` on the public source history

Both can leave a row on which nothing waits to be sent, and take or give back its queues. `rfc/udp` hears of the queues
and of nothing else. -/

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

/-- Every accepted public close: the layer's own, and then its row may be left. -/
theorem UdpCloseOutcome.source_state
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (udpRowsOf udp))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : UdpSocks} {h : sockets.UdpHandle}
    {slot : Usize} {slots : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot slots entry row)
    {l : List RetainedUdpEvent} {items : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n before.udp l items q tagged entries refusal) :
    ∃ n' run refits q', n'.val = n.val + rowsMade run ∧
      UdpRefits (UdpRefitTold udp after fun _ _ => False) run refits ∧
      PublicSourceState (udpMemOf udp) c₀ facts₀ n' after.udp (l ++ (udpCloseRun row ++ run))
        (items ++ (udpCloseCalls slot row ++ refits).map PublicUdpHistoryItem.layerEvent) q' tagged entries refusal := by
  have rows := udpRowsOkOfLawful laws
  obtain ⟨layer, _, host, count, written, reused⟩ := closed.layer_call laws 0#u64 (Slice.new U8)
  obtain ⟨q', st⟩ : ∃ q', PublicSourceState (udpMemOf udp) c₀ facts₀ n layer (l ++ udpCloseRun row)
      (items ++ (udpCloseCalls slot row).map PublicUdpHistoryItem.layerEvent) q' tagged entries refusal := by
    have here := written slot
    rw [ite_eq_left rfl] at here
    cases row with
    | none =>
      have same_ : UdpRowsExtEq (udpMemOf udp) before.udp layer := ⟨host, count, fun i => ?_⟩
      · exact ⟨q, by simpa [udpCloseRun, udpCloseCalls] using st.framed rows (same_.sourceFrame n)⟩
      rw [written]
      split
      · next same_ => rw [same_]; exact closed.priorRow.symm
      · rfl
    | some old =>
      exact st.close rows ⟨host, count, closed.priorRow, here, fun i other => by rw [written, ite_eq_right other]⟩ _
  obtain ⟨n', run, refits, q', made, are, st⟩ := reused.source_state laws st
  exact ⟨n', run, refits, q', made, are.imp fun _ _ => closed.told written,
    by simpa only [List.append_assoc, List.map_append] using st⟩

/-- Every public add, whatever it answers: free places may be left, made or have other queues. -/
theorem UdpTableAdd.source_state {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (layer : StackEffect.StorageSliceVec.UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : StackEffect.StorageSliceVec.UdpMemoryLaws udp)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : UdpSocks} {buffers : sockets.layout.UdpBuffers}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} (table : UdpSocketOccupiedTable udp before n)
    (add : UdpTableAdd udp before buffers answer after)
    {l : List RetainedUdpEvent} {items : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n before.udp l items q tagged entries refusal) :
    ∃ n' run refits q', n'.val = n.val + rowsMade run ∧
      UdpRefits (UdpRefitTold udp after (UdpOpenedOn buffers answer)) run refits ∧
      PublicSourceState (udpMemOf udp) c₀ facts₀ n' after.udp (l ++ run)
        (items ++ refits.map PublicUdpHistoryItem.layerEvent) q' tagged entries refusal := by
  have told := fun slot octets => add.told (slot := slot) (octets := octets) entriesLaw layer memory table
  suffices ∃ n' run refits q', n'.val = n.val + rowsMade run ∧
      UdpRefits (UdpRowRefitted udp before.udp.rows after.udp.rows) run refits ∧
      PublicSourceState (udpMemOf udp) c₀ facts₀ n' after.udp (l ++ run)
        (items ++ refits.map PublicUdpHistoryItem.layerEvent) q' tagged entries refusal from
    this.imp fun _ is => is.imp fun _ is => is.imp fun _ is => is.imp fun _ is => ⟨is.1, is.2.1.imp told, is.2.2⟩
  cases add with
  | misfit => exact ⟨n, [], [], q, rfl, ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩, by simpa using st⟩
  | full _ _ _ _ _ _ reused => exact reused.source_state layer.rows st
  | named _ _ _ _ _ reused _ named =>
    cases named with
    | named => exact reused.source_state layer.rows st

#print axioms UdpCloseOutcome.source_state
#print axioms UdpTableAdd.source_state

end StackGlue.Poll
