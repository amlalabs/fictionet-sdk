import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.Loss.Host.RecReadsSnocLastCwndReduced
import TcpLayer.Lemmas.Data.Rfc.Loss.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcLoss
open TcpLayerTopRecoverable (extendLast hostReads_snoc incOk_snoc_no_receive HandoffIssChange)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcLossHost

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Message : Type}

/-- Append a congestion-window reduction to the existing record, given the extended
log's endpoint rules read with the host observations of `last` before the event. -/
theorem hostReads_snoc_conn_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hreopen : ∀ prev, init.getLast? = some prev → last.start = .reopened →
      ∀ net, network prev.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed
          (last.proto ++ [.cwndReduced t]) [])
    (hresumed : ∀ pre prev, init.drop (init.length - 2) = [pre, prev] →
      prev.start = .reopened → last.start.isResumed = true →
      ∀ net, network pre.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm pre.agreed pre.proto prev.agreed prev.proto
          (proj (entries last.own) ++ [.cwndReduced t]))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.wire (.cwndReduced t)]) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) (cookie := last.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.wire (.cwndReduced t))⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  intro ev cs'
  let tag : Tagged Message := ⟨none, none, .entry (.wire (.cwndReduced t))⟩
  have reads := hhr.1 nm hmem
  rw [hcs_nm] at reads
  obtain ⟨net, hnet, hown, -⟩ := reads.incOk last (by simp)
  have extendedProto : (extendLast last tag.ev).proto = last.proto ++ [.cwndReduced t] := by
    change proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) = _
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
    rfl
  have before : (extendLast last tag.ev).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro x member
      rcases List.mem_append.mp member with old | new
      · exact hown x old
      · rw [List.mem_singleton.mp new]
        trivial
    · change EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))])))
        last.start.isReopened (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last)
        ((last.own ++ [Ev.entry (.wire (.cwndReduced t))]).any Ev.isRebuilt)
      rw [← List.append_assoc, entries_snoc_entry]
      exact (hlast_ok net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have noReceive : ∀ rx more, Entry.received rx more ∉ entries [tag.ev] := by
    intro rx more
    simp [tag, entries]
  have nextOk := incOk_snoc_no_receive hhr hmem hcs_nm tag noReceive complete before
  refine hostReads_snoc hhr hmem hcs_nm tag htime rfl ?_ rfl rfl
    (fun _ _ => trivial) ?_ ?_ complete (fun _ same => nomatch same)
    (HandoffIssChange.of_eq ?_) nextOk ?_
  · simp [tag, TagOk, Fits, Ev.ends, Ev.addressed, Ev.openCall, OpensOk]
  · intro endedAfter
    rw [show (extendLast last tag.ev).toConn.proto = last.proto ++ [.cwndReduced t] from extendedProto,
      ended_snoc_cwndReduced, hend] at endedAfter
    cases endedAfter
  · intro p member
    simpa only [tag, extendLast, TcpLayerTopRecoverable.total,
      stateOf_append_last_snoc_cwndReduced_end init last t] using member
  · change (sndState last.agreed (extendLast last tag.ev).proto).iss = (sndState last.agreed last.proto).iss
    rw [extendedProto, sndState_snoc_cwndReduced]
  · exact incReopens_snoc_last_cwndReduced reads.2.2.2.1 hreopen hresumed

#print axioms hostReads_snoc_conn_cwndReduced

end TcpLayerTopDataRfcLossHost
