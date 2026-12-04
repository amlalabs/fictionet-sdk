import TcpProtoSpec.ResetProgress
import RfcFormTcpHost
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakePreEstRxTrace
open TcpLayerTopHandshakeUserTrace (prefixes_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDropSpec

theorem any_drop_snoc {α : Type} (P : α → Bool) (b : α) (hb : P b = false) :
    ∀ (A : List α) (n : Nat), (List.drop n (A ++ [b])).any P = (List.drop n A).any P
  | [], 0 => by simp [hb]
  | [], _ + 1 => by simp
  | _ :: _, 0 => by simp [List.any_append, hb]
  | _ :: A, n + 1 => by
    simp only [List.cons_append, List.drop_succ_cons]
    exact any_drop_snoc P b hb A n

section
variable {x : Rx} (hne : x.d.action ≠ .process)
include hne

theorem sentBefore_snoc_np (a : Agreed) (p : List Event) (y : UInt32) :
    sentBefore a (p ++ [.received x]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [sndState_snoc_np hne a p, lt32_self_false, Bool.false_eq_true, ↓reduceIte]

theorem keepAlivesUnanswered_snoc_np (a : Agreed) (p : List Event) :
    keepAlivesUnanswered a (p ++ [.received x]) = keepAlivesUnanswered a p := by
  unfold keepAlivesUnanswered
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [beq_process_false hne]

theorem lastKeepAliveTime_snoc_np (a : Agreed) (p : List Event) :
    lastKeepAliveTime a (p ++ [.received x]) = lastKeepAliveTime a p := by
  unfold lastKeepAliveTime
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [beq_process_false hne]

theorem peerAckWindow_snoc_np (a : Agreed) (p : List Event) :
    peerAckWindow a (p ++ [.received x]) = peerAckWindow a p := by
  unfold peerAckWindow; rw [sndState_snoc_np hne]

theorem probesAnswered_snoc_np (a : Agreed) (p : List Event) :
    probesAnswered a (p ++ [.received x]) = probesAnswered a p := by
  unfold probesAnswered adoptedZero effectiveWindow
  rw [sndState_snoc_np hne, Progress.withPrefix_append, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  congr 1
  split
  · rfl
  · exact any_drop_snoc _ _ (by simp [beq_process_false hne]) _ _

end

section
variable {M : Type} {x : Rx} (hact : x.d.action = .dropSilent)
include hact

theorem ends_false_of_drop :
    (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen) = false := by
  rw [hact]; rfl

theorem listening_snoc_drop (tr : List (Entry M)) (m : RecvMore) :
    listening (tr ++ [.received x m]) = listening tr := by
  unfold listening
  rw [lastCall_snoc_rx, proj_snoc_rx, ended_snoc_rx, ends_false_of_drop hact, Bool.or_false,
    peerSyn_snoc_np (ne_process_of_drop hact), ourSyns_snoc_rx]

theorem connectionLive_snoc_drop (a : Agreed) (tr : List (Entry M)) (re : Bool) (m : RecvMore) :
    connectionLive a (tr ++ [.received x m]) re = connectionLive a tr re := by
  unfold connectionLive
  rw [proj_snoc_rx, ended_snoc_rx, ends_false_of_drop hact, Bool.or_false,
    phase_snoc_np (ne_process_of_drop hact), List.any_append]
  simp [Entry.openCall]

theorem probeTransmissions_snoc_drop (a : Agreed) (tr : List (Entry M)) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.received x m]) y = probeTransmissions a tr y := by
  have hne := ne_process_of_drop hact
  unfold probeTransmissions
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, proj_snoc_rx,
    sndState_snoc_np hne, hout, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    beq_process_false hne, Bool.and_false, Bool.false_and, Bool.or_false]

end

theorem listens_snoc_rx {M : Type} (l : List (Ev M)) (x : Rx) (m : RecvMore) :
    listens (l ++ [.entry (.received x m)]) = listens l := by
  unfold listens; rw [TcpLayerTopDataRfc.entries_snoc_entry, lastCall_snoc_rx]

end TcpLayerTopHandshakeSynSentDropSpec
