import TcpLayerTopHandshakeSynSentAgreedRttPrefix
import TcpLayerTopDataAgreedIndep

/-! # SYN-SENT `Agreed` independence: the RTO state and loss recovery of the endpoint log

Under `NoProc (proj q)` (no received segment of the endpoint log `q` was
processed, RFC 9293 §3.10.7.3), `f a q = f a' q` for the functions of
`rfc/tcp` that the RTT, RTO and retransmission rules read on an endpoint log:

* RFC 6298: `rtoStep`, `rtoAfter`, `lastSend`.
* RFC 5681 §§3.1, 3.2, 4.3: `dupAcks`, `inRecovery`, `outstandingSegments`,
  `lossEpisode`, `episodeRetransmitted`, `fastRetransmit`.
* RFC 2018 §5.1, RFC 6675 §4: no SACK block was taken from a processed ACK
  (`sackedBlocksSinceRto q = []`), so `sackIsLost a q y = false` for every
  `a`; this is the one place a field of `Agreed` (`sendMss`) is read.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedRttPrefix

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedRttFns

variable {Message : Type} (a a' : Agreed)

/-! ## RFC 6298: the RTO -/

theorem rtoStep_noProc (p : RtoProfile) (st : RtoState) {pe : List (Entry Message) × Entry Message}
    (h : NoProc (proj pe.1)) : rtoStep p a st pe = rtoStep p a' st pe := by
  unfold rtoStep
  simp only [earliestOutstanding_noProc a a' h, awaitingSynAck_noProc a a' h,
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a' (proj (pe.1 ++ [pe.2])),
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a' (proj pe.1)]

theorem rtoAfter_noProc (p : RtoProfile) {q : List (Entry Message)} (h : NoProc (proj q)) :
    rtoAfter p a q = rtoAfter p a' q := by
  unfold rtoAfter
  apply foldl_congr_mem
  intro pe hpe acc
  exact rtoStep_noProc a a' p acc (noProc_pe1 h hpe)

theorem lastSend_noProc (p : RtoProfile) {q : List (Entry Message)} (h : NoProc (proj q))
    (y : UInt32) : lastSend p a q y = lastSend p a' q y := by
  unfold lastSend
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  have h2 : NoProc (proj (r ++ [e])) := noProc_pe h hpe
  cases e <;> simp only [streamSend_noProc a a' h1, rtoAfter_noProc a a' p h1,
    rtoAfter_noProc a a' p h2]

/-! ## RFC 5681: duplicate ACKs, fast recovery and loss recovery -/

theorem dupAcks_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    dupAcks a q = dupAcks a' q := by
  unfold dupAcks
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [acksNew_noProc a a' h1, isDuplicateAck_noProc a a' h1]

theorem inRecovery_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    inRecovery a q = inRecovery a' q := by
  unfold inRecovery
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [acksNew_noProc a a' h1, dupAcks_noProc a a' h1]

theorem outstandingSegments_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    outstandingSegments a q = outstandingSegments a' q := by
  unfold outstandingSegments
  simp only [sndState_agreed_noProc a a' (proj q) h]
  congr 2
  apply filterMap_congr_mem
  intro pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [streamSend_noProc a a' h1]

theorem lossEpisode_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    lossEpisode a q = lossEpisode a' q := by
  unfold lossEpisode
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  have h2 : NoProc (proj (r ++ [e])) := noProc_pe h hpe
  cases e <;> simp only [sndState_agreed_noProc a a' (proj r) h1,
    sndState_agreed_noProc a a' _ h2, outstandingSegments_noProc a a' h1,
    streamSend_noProc a a' h1, acksNew_noProc a a' h1]

theorem episodeRetransmitted_noProc {q : List (Entry Message)} (h : NoProc (proj q)) (y : UInt32) :
    episodeRetransmitted a q y = episodeRetransmitted a' q y := by
  unfold episodeRetransmitted
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [lossEpisode_noProc a a' h1, retransmits_noProc a a' h1]

theorem fastRetransmit_noProc {q : List (Entry Message)} (h : NoProc (proj q)) (x : Tx) :
    fastRetransmit a q x = fastRetransmit a' q x := by
  unfold fastRetransmit
  simp only [inRecovery_noProc a a' h, sndState_agreed_noProc a a' (proj q) h]
  congr 2
  apply any_congr_mem
  · apply takeWhile_congr_mem
    intro pe hpe
    rw [List.mem_reverse] at hpe
    obtain ⟨r, e⟩ := pe
    have h1 : NoProc (proj r) := noProc_pe1 h hpe
    cases e <;> simp only [acksNew_noProc a a' h1]
  · intro pe hpe
    have hpe' := List.mem_reverse.mp ((List.takeWhile_sublist _).subset hpe)
    obtain ⟨r, e⟩ := pe
    have h1 : NoProc (proj r) := noProc_pe1 h hpe'
    cases e <;> simp only [sndState_agreed_noProc a a' (proj r) h1, retransmits_noProc a a' h1]

/-! ## RFC 2018 §5.1, RFC 6675 §4: no SACK information before a segment is processed -/

theorem sackedBlocksSinceRto_nil :
    ∀ {q : List (Entry Message)}, NoProc (proj q) → sackedBlocksSinceRto q = [] := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton q e ih =>
    intro h
    have hq : NoProc (proj q) := noProc_proj_prefix (List.prefix_append q [e]) h
    unfold sackedBlocksSinceRto at ih ⊢
    rw [List.foldl_append, ih hq]
    cases e with
    | received r m =>
      have hr := received_not_process h (List.mem_append_right q (List.mem_singleton_self _))
      have hb : (r.d.action == .process) = false := beq_false_of_ne hr
      simp [hb]
    | _ => simp

theorem sackIsLost_false {q : List (Entry Message)} (h : NoProc (proj q)) (y : UInt32) :
    sackIsLost a q y = false := by
  unfold sackIsLost
  rw [sackedBlocksSinceRto_nil h]
  simp [mergeSackIntervals]

theorem sackIsLost_noProc {q : List (Entry Message)} (h : NoProc (proj q)) (y : UInt32) :
    sackIsLost a q y = sackIsLost a' q y := by
  rw [sackIsLost_false a h, sackIsLost_false a' h]

end TcpLayerTopHandshakeSynSentAgreedRttFns
