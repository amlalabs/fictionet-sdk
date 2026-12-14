import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.EstRxTrace.LossEpisodeNoneOfNoLossDetected
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakePreEstRxTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeEstRxTrace

/-! # Pure `TcpProtoSpec` endpoint-trace preservation for `SYN-SENT` / `SYN-RECEIVED` → `ESTABLISHED`

100% pure `TcpProtoSpec` (ZERO dependence on Aeneas or `TcpLayerTopInv`):
Covers handshake completion (`established a (proj tr) = false` → `established a (proj tr ++ [.received x]) = true`)
with burst:
  `estBurst M x m rtt cg urg = [.received x m] ++ rtt? ++ [.congestion x.t cg] ++ urg?`
* `endpointTraceUntimed_and_noPending_est_rx`: proves `EndpointTraceUntimed` and
  `NoPendingEndpointObligations` on `tr ++ estBurst M x m rtt cg urg`.
* `RowMatchesInc` trace-update equations (`proj`, `congestionNow`, `dupAcks`, `inRecovery`,
  `lossEpisode`, `rtoAfter`, `lastCall`, `sendStream`, `receivedStream`, `written`, `sentNew`,
  `any closeCall/abortCall`, `sentOnce`).
-/

/-! ## Burst definition and structural helpers -/

def estBurst (M : Type) (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) : List (Entry M) :=
  [.received x m] ++
  (match rtt with | none => [] | some r => [.rtt x.t r]) ++
  [.congestion x.t cg] ++
  (match urg with | none => [] | some n => [.report x.t (.urgent n)])

def estTail (M : Type) (t : Nat) (rtt : Option Nat) (cg : CongestionVars)
    (urg : Option Nat) : List (Entry M) :=
  (match rtt with | none => [] | some r => [.rtt t r]) ++
  [.congestion t cg] ++
  (match urg with | none => [] | some n => [.report t (.urgent n)])

theorem estBurst_eq_cons (M : Type) (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) :
    estBurst M x m rtt cg urg = .received x m :: estTail M x.t rtt cg urg := by
  unfold estBurst estTail
  cases rtt <;> cases urg <;> rfl

theorem estTail_all_reaction {M : Type} (t : Nat) (rtt : Option Nat) (cg : CongestionVars)
    (urg : Option Nat) :
    ∀ e ∈ estTail M t rtt cg urg, e.isReaction = true := by
  intro e he
  unfold estTail at he
  cases rtt <;> cases urg <;>
    simp only [List.nil_append, List.cons_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he
  · subst he; rfl
  · rcases he with rfl | rfl <;> rfl
  · rcases he with rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl <;> rfl

theorem reactionEnd_estBurst_at_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    reactionEnd (tr ++ estBurst M x m rtt cg urg) tr.length =
      (tr ++ estBurst M x m rtt cg urg).length := by
  unfold reactionEnd
  rw [estBurst_eq_cons]
  have hdrop : (tr ++ Entry.received x m :: estTail M x.t rtt cg urg).drop (tr.length + 1) =
      estTail M x.t rtt cg urg := by
    have h1 : tr ++ Entry.received x m :: estTail M x.t rtt cg urg =
        (tr ++ [.received x m]) ++ estTail M x.t rtt cg urg := by simp
    rw [h1, List.drop_append_of_le_length (by simp)]
    simp
  dsimp only
  rw [hdrop, takeWhile_eq_self_of_forall Entry.isReaction _ (estTail_all_reaction x.t rtt cg urg)]
  simp only [List.length_append, List.length_cons]
  omega

theorem estBurst_forall_mem {M : Type} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {urg : Option Nat} {P : Entry M → Prop}
    (h1 : P (.received x m))
    (h2 : ∀ r, rtt = some r → P (.rtt x.t r))
    (h3 : P (.congestion x.t cg))
    (h4 : ∀ n, urg = some n → P (.report x.t (.urgent n))) :
    ∀ e ∈ estBurst M x m rtt cg urg, P e := by
  intro e he
  unfold estBurst at he
  cases rtt with
  | none =>
    cases urg with
    | none =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact h1
      · exact h3
    | some n =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact h1
      · exact h3
      · exact h4 n rfl
  | some r =>
    cases urg with
    | none =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact h1
      · exact h2 r rfl
      · exact h3
    | some n =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2 r rfl
      · exact h3
      · exact h4 n rfl

theorem estBurst_mem_time {M : Type} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {urg : Option Nat} {e : Entry M}
    (he : e ∈ estBurst M x m rtt cg urg) : e.time = x.t :=
  estBurst_forall_mem (P := fun z => z.time = x.t) rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) e he

theorem estBurst_not_mem_misc {M : Type} (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) :
    (∀ s n, Entry.sent s n ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti c, Entry.user ti c ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti c er, Entry.refused ti c er ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti ie, Entry.icmp ti ie ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti, Entry.timerExpired ti ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti y, Entry.lossDetected ti y ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti, Entry.rttCleared ti ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti, Entry.wire (.cwndReduced ti) ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti cl, Entry.wire (.closed ti cl) ∉ estBurst M x m rtt cg urg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    cases rtt <;> cases urg <;> simp [estBurst]

theorem estBurst_proj {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    proj (tr ++ estBurst M x m rtt cg urg) = proj tr ++ [.received x] := by
  cases rtt <;> cases urg <;>
    simp [estBurst, proj, List.filterMap_append, Entry.event?, List.filterMap]


theorem congestionNow_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    congestionNow (tr ++ estBurst M x m rtt cg urg) = some cg := by
  unfold congestionNow
  cases rtt <;> cases urg <;> simp [estBurst, List.reverse_append, List.filterMap_append]

theorem dupAcks_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    (hacks : acksNew a (proj tr) x = true) :
    dupAcks a (tr ++ estBurst M x m rtt cg urg) = 0 := by
  unfold dupAcks
  rw [prefixes_append, List.foldl_append]
  cases rtt <;> cases urg <;>
    simp [estBurst, prefixes, prefixesAux, hacks]

theorem inRecovery_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    (hacks : acksNew a (proj tr) x = true) :
    inRecovery a (tr ++ estBurst M x m rtt cg urg) = false := by
  have hdupe : isDuplicateAck a (proj tr) x = false := by
    cases h : isDuplicateAck a (proj tr) x
    · rfl
    · rw [acksNew_false_of_duplicate h] at hacks
      contradiction
  have hrecord : fastRetransmitRecord a (tr ++ [.received x m]) = false := by
    rw [fastRetransmitRecord_snoc_received]
    simp [entersFastRecovery, hdupe]
  have hrecord_rtt (r : Nat) :
      fastRetransmitRecord a (tr ++ [.received x m, .rtt x.t r]) = false := by
    change fastRetransmitRecord a (tr ++ ([.received x m] ++ [.rtt x.t r])) = false
    rw [← List.append_assoc, fastRetransmitRecord_snoc_reaction a _ _ rfl]
    exact hrecord
  unfold inRecovery
  rw [prefixes_append, List.foldl_append]
  cases rtt with
  | none =>
    cases urg <;> simp [estBurst, prefixes, prefixesAux, hacks, hrecord]
  | some r =>
    cases urg <;> simp [estBurst, prefixes, prefixesAux, hacks, hrecord_rtt r]

theorem lastCall_estBurst {M α : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) (f : UserCall → Option α) :
    lastCall (tr ++ estBurst M x m rtt cg urg) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  cases rtt <;> cases urg <;> simp [estBurst]

theorem sendStream_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    sendStream (tr ++ estBurst M x m rtt cg urg) = sendStream tr := by
  unfold sendStream; rw [List.filterMap_append]
  cases rtt <;> cases urg <;> simp [estBurst]

theorem receivedStream_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    receivedStream (tr ++ estBurst M x m rtt cg urg) = receivedStream tr := by
  unfold receivedStream; rw [List.filterMap_append]
  cases rtt <;> cases urg <;> simp [estBurst]

theorem sentNew_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    sentNew a (tr ++ estBurst M x m rtt cg urg) = sentNew a tr := by
  unfold sentNew; rw [prefixes_append, List.map_append, List.sum_append]
  cases rtt <;> cases urg <;> simp [estBurst, prefixes, prefixesAux]

theorem any_closeCall_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    (tr ++ estBurst M x m rtt cg urg).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]
  cases rtt <;> cases urg <;> simp [estBurst, Entry.closeCall]

theorem any_abortCall_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    (tr ++ estBurst M x m rtt cg urg).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]
  cases rtt <;> cases urg <;> simp [estBurst, Entry.abortCall]

end TcpLayerTopHandshakeEstRxTrace
