import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressArrivalNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressEntries

/-! # The public history over an ingress

`PublicSourceHistory.ingress` adds what UDP took and answered for received
records. The queued entries, their checks, the lookups and an owed refusal are
the ones before. `PublicSourceIngress` is the receipt of the socket callbacks of
received frames, with the native UDP calls in order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The history after received records: `events` of the model's run, and `pulls` at
the boundary. -/
def PublicSourceHistory.ingress (history : PublicSourceHistory) (events : List RetainedUdpEvent)
    (pulls : List UdpPullHistoryItem) : PublicSourceHistory :=
  history.next events (pulls.map fun item => .model (PublicUdpHistoryItem.layerEvent item)) history.entries
    history.refusal history.lookups

/-- The history with nothing added. -/
theorem PublicSourceHistory.ingress_nothing (history : PublicSourceHistory) : history.ingress [] [] = history := by
  simp [PublicSourceHistory.ingress, PublicSourceHistory.next]

theorem PublicSourceHistory.ingress_ingress (history : PublicSourceHistory) (events more : List RetainedUdpEvent)
    (pulls later : List UdpPullHistoryItem) :
    (history.ingress events pulls).ingress more later = history.ingress (events ++ more) (pulls ++ later) := by
  simp [PublicSourceHistory.ingress, PublicSourceHistory.next]

/-- What the two readings of the log gain. No send, no source event and no lookup is
logged. -/
theorem PublicSourceHistory.ingress_log (history : PublicSourceHistory) (events : List RetainedUdpEvent)
    (pulls : List UdpPullHistoryItem) :
    (history.ingress events pulls).log.model = history.log.model ++ pulls.map PublicUdpHistoryItem.layerEvent ∧
    (history.ingress events pulls).log.sends = history.log.sends ∧
    (history.ingress events pulls).log.sources = history.log.sources ∧
    (history.ingress events pulls).log.lookups = history.log.lookups := by
  have model : PublicUdpLog.model (pulls.map fun item => .model (PublicUdpHistoryItem.layerEvent item)) =
      pulls.map PublicUdpHistoryItem.layerEvent := by
    simp [PublicUdpLog.model, List.filterMap_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change PublicUdpLog.model (history.log ++ _) = _
    rw [PublicUdpLog.model_append, model]
  · change PublicUdpLog.sends (history.log ++ _) = _
    rw [PublicUdpLog.sends_append]; simp [PublicUdpLog.sends]
  · change PublicUdpLog.sources (history.log ++ _) = _
    rw [PublicUdpLog.sources_append]; simp [PublicUdpLog.sources]
  · change PublicUdpLog.lookups (history.log ++ _) = _
    rw [PublicUdpLog.lookups_append]; simp [PublicUdpLog.lookups]

variable {UM U P Rows Addr : Type}

/-- The same queued entry before and after: its row has the same native send queue
and the same wait, and the entry at its index is its own, octets and check
included. -/
def PublicSourceEntry.StillQueued (mem : memory.Memory UM U P Rows Addr) (before after : Rows)
    (e : PublicSourceEntry) : Prop :=
  ∃ old new es met m, ∃ pay : Slice U8,
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before e.slot = ok (some old) ∧
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after e.slot = ok (some new) ∧
    new.tx = old.tx ∧ new.wait_v6 = old.wait_v6 ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst new.tx es met pay ∧
    es[e.pos]? = some m ∧ e.Match pay.val m

end StackGlue.Poll
