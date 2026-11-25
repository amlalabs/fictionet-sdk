import TcpLayerTopHandshakeSynRecvEndNextRel
import TcpLayerTopHandshakeSynRecvEndNextArrive
import TcpLayerTopHandshakeSynRecvEndNextListenSlot
import TcpLayerTopHandshakeSynRecvEndNextRestoreSlot

/-! # A SYN-RECEIVED row's `toListen` arrival: the two `TcpTopRel` steps

RFC 9293 §3.10.7.4 (second and fourth checks), RFC 6191 and §3.6.1 MAY-2.

* `arrive_toListen_listen_step_rel`: a passive SYN-RECEIVED row goes back to
  LISTEN (`arrive.Conn.listen_again`); the record's next log is `listenNext`.
* `arrive_toListen_restore_step_rel`: a SYN-RECEIVED row reopened from
  TIME-WAIT goes back to TIME-WAIT (`arrive.Conn.restore_time_wait`); the next
  log is `resumedNext`, the TIME-WAIT log without the SYN that reopened it.

Both conclude `TcpTopRel`, `At` and `OnTime` after the arrival's host event.
The next log's ACK deadlines: none for the LISTEN log (`listenNext_ack`); the
TIME-WAIT log's own for the resumed one (`resumedNext_ack`), from the closed
TIME-WAIT log's deadlines and its ACKs.

The hypotheses after `hrecv` are the open items on the board (Worker 2, 18:05,
18:15 and 18:27): the invariant facts `TcpLayerTopInv` does not keep yet and
the fields `restore_time_wait` does not set yet.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvEndNextHost
open TcpLayerTopHandshakeSynRecvEndNextRows TcpLayerTopHandshakeSynRecvToListen
open TcpLayerTopHandshakeSynRecvResumed TcpLayerTopHandshakeSynRecvEndNextListen
open TcpLayerTopHandshakeSynRecvEndNextListenSlot TcpLayerTopHandshakeSynRecvEndNextResumed
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot TcpLayerTopHandshakeSynRecvEndNextRel
open TcpLayerTopHandshakeSynRecvEndNextArrive TcpLayerTopDataKept TcpLayerTopDataRfc
open TcpLayerTopDataRelOnTime

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextCases

/-! ## The next log's ACK deadlines -/

theorem listenNext_ack {l : List (CallsEv Msg)} {nm t : Nat} (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (hP : (listenNext inc x m).proto = []) :
    AckDeadlinesOkCalls l nm (listenNext inc x m).agreed (listenNext inc x m).proto ∧
    ∀ idx r, (listenNext inc x m).proto[idx]? = some (.received r) →
      needsAck (listenNext inc x m).agreed ((listenNext inc x m).proto.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (listenNext inc x m).proto.length ∧
        (listenNext inc x m).proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx (listenNext inc x m).agreed
          ((listenNext inc x m).proto.take idx) r tx = true) ∨
      AckDeferredBelow l nm r := by
  rw [hP]
  exact ⟨fun i _ _ _ hi => by simp at hi, fun idx _ hidx => by simp at hidx⟩

/-- The resumed TIME-WAIT log meets its ACK deadlines: every arrival in it that
needs an ACK has one (`hnoack`), and the TIME-WAIT log before the reopening
SYN met its deadlines (`hprev`). -/
theorem resumedNext_ack {l l' : List (CallsEv Msg)} {nm t : Nat} (prev inc : Inc Msg)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hsub : ∀ e ∈ l, e ∈ l')
    (hprev : AckDeadlinesOkCalls l nm prev.agreed prev.proto)
    (hnoack : ∀ idx rx, prev.proto.dropLast[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck prev.agreed (prev.proto.dropLast.take idx) rx = true →
      ∃ k tx, idx < k ∧ prev.proto.dropLast[k]? = some (.sent tx) ∧
        TcpProtoSpec.acksRx prev.agreed (prev.proto.dropLast.take idx) rx tx = true) :
    AckDeadlinesOkCalls l' nm (resumedNext prev inc).agreed (resumedNext prev inc).proto ∧
    ∀ idx r, (resumedNext prev inc).proto[idx]? = some (.received r) →
      needsAck (resumedNext prev inc).agreed ((resumedNext prev inc).proto.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (resumedNext prev inc).proto.length ∧
        (resumedNext prev inc).proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx (resumedNext prev inc).agreed
          ((resumedNext prev inc).proto.take idx) r tx = true) ∨
      AckDeferredBelow l' nm r := by
  have hP : (resumedNext prev inc).proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hA : (resumedNext prev inc).agreed = prev.agreed := rfl
  rw [hP, hA]
  set p := prev.proto.dropLast with hp_def
  have hsplit : prev.proto = p ++ [prev.proto.getLast?.getD (.received y)] := by
    have hne : prev.proto ≠ [] := by
      intro h0
      have : prev.proto.dropLast = (proj (entries prev.log)).dropLast := rfl
      have hpl := proj_entries_dropLast_rx prev.log y my hlast
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
      have : proj (entries prev.log) = proj (entries ys) ++ [.received y] := by
        rw [hys, Uniq.entries_append, Uniq.proj_append]; simp [entries, proj, Entry.event?]
      have h1 : prev.proto = proj (entries prev.log) := rfl
      rw [h1, this] at h0; simp at h0
    rw [hp_def, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact (List.dropLast_append_getLast hne).symm
  have hget : ∀ {k : Nat}, k < p.length → prev.proto[k]? = p[k]? := by
    intro k hk; rw [hsplit]; exact List.getElem?_append_left hk
  have htake : ∀ {k : Nat}, k ≤ p.length → prev.proto.take k = p.take k := by
    intro k hk; rw [hsplit]; exact List.take_append_of_le_length hk
  have hdead : ∀ i j r, i < j → j < p.length → p[i]? = some (.received r) →
      needsAck prev.agreed (p.take i) r = true →
      (∃ e, p[j]? = some e ∧ r.t + ackDelayMs ≤ e.time) →
      (∃ k t, i < k ∧ k < j ∧ p[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx prev.agreed (p.take i) r t = true) ∨
      AckDeferredBelow l' nm r := by
    intro i j r hij hjl hi hneeds ⟨e, he, hle⟩
    have hil : i < p.length := Nat.lt_trans hij hjl
    rcases hprev i j r hij (by rw [hget hil]; exact hi) (by rw [htake (Nat.le_of_lt hil)]; exact hneeds)
        ⟨e, by rw [hget hjl]; exact he, hle⟩ with ⟨k, tx, hik, hkj, hk, htx, hacks⟩ | hdb
    · left
      exact ⟨k, tx, hik, hkj, by rw [← hget (Nat.lt_trans hkj hjl)]; exact hk, htx,
        by rw [← htake (Nat.le_of_lt hil)]; exact hacks⟩
    · exact Or.inr (ackDeferredBelow_mono hsub hdb)
  refine ⟨?_, ?_⟩
  · intro i j r hij hi hneeds hd
    obtain ⟨e, he, hle⟩ := hd
    have hjl : j < p.length := (List.getElem?_eq_some_iff.mp he).1
    exact hdead i j r hij hjl hi hneeds ⟨e, he, hle⟩
  · intro idx r hidx hneeds _
    obtain ⟨k, tx, hik, hk, hacks⟩ := hnoack idx r hidx hneeds
    have hkl : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
    by_cases htx : tx.t < r.t + ackDelayMs
    · exact Or.inl ⟨k, tx, hik, hkl, hk, htx, hacks⟩
    · rcases hdead idx k r hik hkl hidx hneeds ⟨.sent tx, hk, by simp only [Event.time]; omega⟩ with
        ⟨k', tx', hik', hk'k, hk', htx', hacks'⟩ | hdb
      · exact Or.inl ⟨k', tx', hik', Nat.lt_trans hk'k hkl, hk', htx', hacks'⟩
      · exact Or.inr hdb

end TcpLayerTopHandshakeSynRecvEndNextCases
