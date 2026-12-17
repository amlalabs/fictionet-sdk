import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Inv.TopInv.RowDefs.RowEnd
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess

/-! # What was received stays the same while a log grows

`SameReceived` for the entries a closing step logs: entries of this side
(`SameReceived.of_local`), and a segment that is not processed, a reset among them
(`SameReceived.of_nonProcess`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataRecv

/-- The readings of the received data at one protocol log. -/
private def reads (a : Agreed) (p : List Event) :=
  (rcvdData a p, peerOctets a p, acceptedBytes a p, peerFinSeq a p)

private theorem reads_snoc_local (a : Agreed) (p : List Event) (e : Event)
    (other : ∀ x, e ≠ .received x) : reads a (p ++ [e]) = reads a p := by
  have data : rcvdData a (p ++ [e]) = rcvdData a p := by
    unfold rcvdData
    rw [withPrefix_snoc_inv, List.map_append, List.sum_append]
    cases e <;> first | exact (other _ rfl).elim | simp
  have octets : peerOctets a (p ++ [e]) = peerOctets a p := by
    unfold peerOctets recvOctets
    rw [withPrefix_snoc_inv, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | received x => exact (other x rfl).elim
    | sent t =>
      unfold recvOctetStep
      dsimp only
      split <;> rfl
    | _ => rfl
  have accepted : acceptedBytes a (p ++ [e]) = acceptedBytes a p := by
    unfold acceptedBytes
    rw [withPrefix_snoc_inv, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e <;> first | exact (other _ rfl).elim | rfl
  have fin : peerFinSeq a (p ++ [e]) = peerFinSeq a p := by
    unfold peerFinSeq
    rw [receiveState_snoc_inv]
    cases e with
    | received x => exact (other x rfl).elim
    | sent t => cases receiveState a p <;> simp [receiveStep]
    | _ => rfl
  unfold reads
  rw [data, octets, accepted, fin]

private theorem reads_append_local (a : Agreed) (p q : List Event)
    (other : ∀ e ∈ q, ∀ x, e ≠ .received x) : reads a (p ++ q) = reads a p := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q e ih =>
    rw [← List.append_assoc, reads_snoc_local a _ e (other e (by simp))]
    exact ih fun e' listed => other e' (List.mem_append_left _ listed)

private theorem reads_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (action : x.d.action ≠ .process)
    (queued : ∀ rs, receiveState a p = some rs → x.d.queued = rs.queued) :
    reads a (p ++ [.received x]) = reads a p := by
  open TcpLayerTopDataArriveRfcCore in
  cases state : receiveState a p with
  | some rs =>
    unfold reads
    rw [rcvdData_snoc_nonProcess a p x rs action state (queued rs state),
      peerOctets_snoc_nonProcess a p x rs action state (queued rs state),
      acceptedBytes_snoc_nonProcess a p x action,
      peerFinSeq_snoc_nonProcess a p x rs action state (queued rs state)]
  | none =>
    have after := receiveState_snoc_nonProcess_none a p x action state
    have data : rcvdData a (p ++ [.received x]) = rcvdData a p := by
      unfold rcvdData
      rw [withPrefix_snoc_inv, List.map_append, List.sum_append]
      simp [after]
    have octets : peerOctets a (p ++ [.received x]) = peerOctets a p := by
      unfold peerOctets recvOctets
      rw [withPrefix_snoc_inv, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [recvOctetStep, after]
    unfold reads
    rw [data, octets, acceptedBytes_snoc_nonProcess a p x action,
      peerFinSeq_snoc_nonProcess_gen a p x action queued]

private theorem of_reads {inc inc' : Inc Msg}
    (same : reads inc'.agreed inc'.proto = reads inc.agreed inc.proto)
    (given : receivedStream (entries inc'.log) = receivedStream (entries inc.log)) :
    SameReceived inc inc' := by
  unfold reads at same
  simp only [Prod.mk.injEq] at same
  exact ⟨same.1, same.2.1, same.2.2.1, same.2.2.2, given⟩

theorem receivedStream_append_none {tr es : List (Entry Msg)}
    (ungiven : receivedStream es = []) : receivedStream (tr ++ es) = receivedStream tr := by
  rw [receivedStream_append', ungiven, List.append_nil]

/-- The log grows by entries of this side. -/
theorem SameReceived.of_local {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (other : ∀ e ∈ proj es, ∀ x, e ≠ .received x) (ungiven : receivedStream es = []) :
    SameReceived inc inc' := by
  refine of_reads ?_ (by rw [log]; exact receivedStream_append_none ungiven)
  unfold Conn.proto
  rw [agreed, log, show proj (entries inc.log ++ es) = proj (entries inc.log) ++ proj es from
    List.filterMap_append]
  exact reads_append_local _ _ _ other

/-- The log grows by a segment that is not processed and entries of this side. -/
theorem SameReceived.of_nonProcess {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)} (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (action : x.d.action ≠ .process)
    (queued : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (other : ∀ e ∈ proj es, ∀ y, e ≠ .received y) (ungiven : receivedStream es = []) :
    SameReceived inc inc' := by
  refine of_reads ?_ (by rw [log]; exact receivedStream_append_none ungiven)
  unfold Conn.proto at queued ⊢
  rw [agreed, log, show proj (entries inc.log ++ .received x m :: es) =
    (proj (entries inc.log) ++ [.received x]) ++ proj es by
      unfold proj; rw [List.filterMap_append]; simp [Entry.event?]]
  rw [reads_append_local _ _ _ other]
  exact reads_snoc_nonProcess _ _ x action queued

/-- After the peer's FIN a processed segment, with entries of this side after it, gives
nothing new. -/
theorem SameReceived.of_after_fin {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)} {rs : ReceiveState} (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (state : receiveState inc.agreed inc.proto = some rs) (over : rs.finDone = true)
    (finSeq : (peerFinSeq inc.agreed inc.proto).isSome = true) (queued : x.d.queued = rs.queued)
    (other : ∀ e ∈ proj es, ∀ y, e ≠ .received y) (ungiven : receivedStream es = []) :
    SameReceived inc inc' := by
  refine of_reads ?_ (by rw [log]; exact receivedStream_append_none ungiven)
  obtain ⟨_, _, fin, data, octets, accepted, _⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto x rs state over finSeq queued
  unfold Conn.proto at fin data octets accepted ⊢
  rw [agreed, log, show proj (entries inc.log ++ .received x m :: es) =
    (proj (entries inc.log) ++ [.received x]) ++ proj es by
      unfold proj; rw [List.filterMap_append]; simp [Entry.event?]]
  rw [reads_append_local _ _ _ other]
  unfold reads peerOctets
  rw [data, octets, accepted, fin]

#print axioms SameReceived.of_local
#print axioms SameReceived.of_nonProcess
end TcpLayerTopDataRecv
