import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.RowClauses
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Proto

/-!
# The `RowReads` clauses that read the seated row's log

The seated record's protocol log is the rebuilt <SYN> `r` and the rebuilt
<SYN,ACK> `s` (`[.received r, .sent s]`): our one SYN is the <SYN,ACK>
(no initial SYN of ours), nothing is owed, no SYN or <SYN,ACK> went twice,
and the <SYN,ACK> carries no text, so no zero-window probe was sent.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerCookieSeatedPremises.SeatedFacts

variable {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg} {r : Rx} {s : Tx} {y : Rx}

theorem synAcks_rs (sh : TcpLayerCookieTrace.Shape r s y) :
    (ourSyns [Event.received r, .sent s]).any (·.isSynAck) = true := by
  rw [ourSyns_rs sh]
  simp [TcpLayerCookieTrace.s_isSynAck sh]

theorem initialSyns_rs (sh : TcpLayerCookieTrace.Shape r s y) :
    (ourSyns [Event.received r, .sent s]).any (·.isInitialSyn) = false := by
  rw [ourSyns_rs sh]
  simp [TcpLayerCookieTrace.s_isInitialSyn sh]

theorem synLost_rs (sh : TcpLayerCookieTrace.Shape r s y) :
    synLost [Event.received r, .sent s] = false := by
  unfold synLost
  rw [ourSyns_rs sh, rxs_rs]
  have h1 : ∀ {α : Type} (x : α) (q : α → Bool), ([x].filter q).length ≤ 1 :=
    fun x q => List.length_filter_le q [x]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  exact ⟨⟨⟨h1 _ _, h1 _ _⟩, h1 _ _⟩, h1 _ _⟩

variable (f : SeatedFacts c) (sh : TcpLayerCookieTrace.Shape r s y)
  (proto : inc.proto = [.received r, .sent s])
include f sh proto

theorem probe_sync :
    HasFourTuple c.state →
      (c.retrans.probe_seen = true ↔
        ((withPrefix inc.proto).any fun pe => match pe.2 with
          | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
      (c.probe_answered = conn.Answered.Yes → c.retrans.probe_seen = true) := fun _ => by
  rw [f.probeSeen, f.probeAnswered, proto, TcpLayerCookieTrace.withPrefix_rs]
  refine ⟨?_, fun h => by cases h⟩
  simp [isEffProbe, sh.s_data]

omit sh in
theorem awaited_quiet (ect : s.ect = false) : AwaitedQuiet c inc :=
  awaitedQuiet_of_not_awaited f.crossing (by rw [proto]; exact ectEver_rs ect)

omit f in
theorem crossing_taken : CrossingTaken c inc :=
  crossingTaken_of_no_initialSyn (by rw [proto]; exact initialSyns_rs sh)

omit f in
theorem synack_head :
    HasFourTuple c.state → c.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc := by
  intro _ _
  unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
  have owed : owedReplies inc.agreed inc.proto = [] := by rw [proto]; exact owedReplies_rs _ sh
  exact
    { before_fin := fun h => by rw [owed] at h; cases h
      first_order := fun _ h => by rw [owed] at h; cases h }

theorem syn_recv_lost : SynRecvLost c inc := fun _ =>
  ⟨fun _ => f.iss_lt, fun lost => by rw [proto, synLost_rs sh] at lost; cases lost⟩

theorem first_syn_ack : FirstSynAckOwed c inc := fun _ =>
  ⟨fun _ _ _ => by rw [proto, synAcks_rs sh, f.firstSynAck]; rfl,
    fun owed => by rw [f.firstSynAck] at owed; cases owed⟩

end TcpLayerCookieSeatedPremises.SeatedFacts
