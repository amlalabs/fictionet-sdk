import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Frame.ToListen

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveRfc

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  simpa [withPrefix] using withPrefixAux_snoc [] p e

theorem activeClose_snoc_received (a : Agreed) (p : List Event) (r : Rx) :
    activeClose a (p ++ [.received r]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc, List.find?_append]
  cases List.find? (fun pe => match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) (withPrefix p) <;>
    simp

theorem receiveState_finDone_snoc_received (a : Agreed) (p : List Event) (r : Rx)
    {rs : ReceiveState} (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) :
    ∃ rs', receiveState a (p ++ [.received r]) = some rs' ∧
      rs'.next = rs.next ∧ rs'.fin = rs.fin ∧ rs'.finDone = true := by
  unfold receiveState at hrs ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hrs]
  unfold receiveStep receiveArrival
  have hf : rs.fin.filter (fun _ => true) = rs.fin := by cases rs.fin <;> rfl
  by_cases ht : r.taken = true
  · simp [ht, hdone, hf]
  · have htf : r.taken = false := by cases h0 : r.taken <;> simp [h0] at ht ⊢
    simp [htf, hdone, hf]

/-! ## `twAnchor` across `.received r` -/

theorem twAnchor_snoc_received_enter (a : Agreed) (p : List Event) (r : Rx)
    (hpre : timeWait a p = false) (hpost : timeWait a (p ++ [.received r]) = true) :
    twAnchor a (p ++ [.received r]) = r.t := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hpre, hpost, Event.time]

theorem twAnchor_snoc_received_stay (a : Agreed) (p : List Event) (r : Rx)
    (hpre : timeWait a p = true) (hpost : timeWait a (p ++ [.received r]) = true) :
    twAnchor a (p ++ [.received r]) =
      if restartsTimeWait a p r then r.t else twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hpre, hpost]

/-- An arrival leaves the TIME-WAIT anchor where it was or moves it to the
arrival's time (entering TIME-WAIT, or a restart). -/
theorem twAnchor_snoc_received_cases (a : Agreed) (p : List Event) (r : Rx) :
    twAnchor a (p ++ [.received r]) = r.t ∨ twAnchor a (p ++ [.received r]) = twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases h1 : timeWait a (p ++ [.received r]) <;> by_cases h2 : timeWait a p <;>
    by_cases h3 : restartsTimeWait a p r <;> simp [h1, h2, h3, Event.time]

end TcpLayerTopCloseArriveRfc
