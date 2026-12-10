import TcpLayer.Lemmas.Handshake.Cookie.Seated.Run
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Opening
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen

/-!
# Two `RowReads` clauses the seated cookie row does not meet

The seated row (`cookieSynAckSent seatedRow sent`, before the confirming
<ACK> is taken) is SYN-RECEIVED with SND.UNA = ISS < SND.MAX = ISS + 1, its
<SYN,ACK> logged (`[.received r, .sent s]`), nothing owed on the log
(`owedReplies_rs`), every timer FAR (`AcceptedSynTimers`) and its ACK owed
when it has receive room (`cookieAckOwed`; native: `ack_owed = true` on all
18,310 seated rows of the check run).

* `synack_ack` with `first_syn_ack` (`SynAckAckOwed`, `FirstSynAckOwed`):
  with the ACK owed, the two cannot both hold. `FirstSynAckOwed` forces
  `first_syn_ack = Gone` (our <SYN,ACK> is on the log), and `SynAckAckOwed`
  then asks for an `ack` reply on the log's owed list, which is empty.
* `rto_armed` (`RtoArmed`): SND.UNA < SND.MAX with the retransmission timer
  FAR, at a clock below FAR - 1000 (RTO = 1000 on the accepted row).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- With its ACK owed, the seated row meets `synack_ack` and `first_syn_ack`
of `RowReads` not both. -/
theorem seated_not_synAckAck_and_first
    (run : Run mem laws config key cookieKey s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    (owed : ackOwed = true) :
    ¬ (TcpLayerTopRowReads.SynAckAckOwed (TcpEffect.cookieSynAckSent seatedRow sent)
          (seatInc inc p a r rm s sm) ∧
        TcpLayerTopRowReads.FirstSynAckOwed (TcpEffect.cookieSynAckSent seatedRow sent)
          (seatInc inc p a r rm s sm)) := by
  rintro ⟨hack, hfirst⟩
  obtain ⟨start, -, hsent, hc⟩ := run.closed
  rw [hc] at hack hfirst
  have facts := run.rowFacts
  have state : (seatRow accepted ackOwed start sent).state = .SynReceived := facts.state
  have una : (seatRow accepted ackOwed start sent).send.una =
      (seatRow accepted ackOwed start sent).send.iss := rfl
  have lt : (seatRow accepted ackOwed start sent).send.iss.val <
      (seatRow accepted ackOwed start sent).send.max.val := by
    show start.val < sent.val
    omega
  have ne : (seatRow accepted ackOwed start sent).send.max ≠
      (seatRow accepted ackOwed start sent).send.iss := by
    intro h
    have hv := congrArg UScalar.val h
    omega
  have sh := op.shape
  have synAcks : (ourSyns (seatInc inc p a r rm s sm).proto).any (·.isSynAck) = true := by
    rw [op.proto, ourSyns_rs sh]
    simp [TcpLayerCookieTrace.s_isSynAck sh]
  have owedNil : owedReplies (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto
      = [] := by
    rw [op.proto]
    exact owedReplies_rs _ sh
  have unacked : TcpLayerTopRowReads.SynUnackedState (seatRow accepted ackOwed start sent).state :=
    Or.inl state
  have four : HasFourTuple (seatRow accepted ackOwed start sent).state := by
    rw [state]; trivial
  have gone := (hfirst four).1 unacked una lt
  rw [synAcks] at gone
  simp only [↓reduceIte] at gone
  have owed' : (seatRow accepted ackOwed start sent).ack_owed = true := owed
  obtain ⟨n, hn⟩ := (hack unacked una).2 ne gone state owed'
  rw [owedNil] at hn
  cases hn

/-- The seated row does not meet `rto_armed` of `RowReads` at a clock below
FAR - 1000: SND.UNA < SND.MAX and the retransmission timer is FAR. -/
theorem seated_not_rtoArmed
    (run : Run mem laws config key cookieKey s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (clock : eff.val + 1000 < seq.FAR.val) :
    ¬ TcpLayerTopRowReads.RtoArmed (TcpEffect.cookieSynAckSent seatedRow sent) := by
  intro h
  obtain ⟨start, -, hsent, hc⟩ := run.closed
  rw [hc] at h
  have facts := run.rowFacts
  have acc := run.acceptedFacts
  have four : HasFourTuple (seatRow accepted ackOwed start sent).state := by
    rw [show (seatRow accepted ackOwed start sent).state = .SynReceived from facts.state]; trivial
  have hold : (seatRow accepted ackOwed start sent).ecn.timer_hold = false := facts.ecnHoldOff
  have lt : (seatRow accepted ackOwed start sent).send.una.val <
      (seatRow accepted ackOwed start sent).send.max.val := by
    show start.val < sent.val
    omega
  rcases h four hold lt with armed | far
  · exact armed facts.timers.1
  · have now : (seatRow accepted ackOwed start sent).now = eff := facts.now_eq
    have rto : (seatRow accepted ackOwed start sent).rtt.rto.val = 1000 := acc.rto
    rw [now, rto] at far
    omega

/-- Hence no `RowReads` of the seated row with its ACK owed. -/
theorem seated_not_rowReads_of_owed
    (run : Run mem laws config key cookieKey s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    (owed : ackOwed = true) :
    ¬ TcpLayerTopRowReads.RowReads (TcpEffect.cookieSynAckSent seatedRow sent)
        (seatInc inc p a r rm s sm) :=
  fun h => seated_not_synAckAck_and_first run op owed ⟨h.synack_ack, h.first_syn_ack⟩

/-- Hence no `RowReads` of the seated row at a clock below FAR - 1000. -/
theorem seated_not_rowReads_of_clock
    (run : Run mem laws config key cookieKey s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (clock : eff.val + 1000 < seq.FAR.val) (inc' : Inc Msg) :
    ¬ TcpLayerTopRowReads.RowReads (TcpEffect.cookieSynAckSent seatedRow sent) inc' :=
  fun h => seated_not_rtoArmed run clock h.rto_armed

end

end TcpLayerCookieSeatedPremises

#print axioms TcpLayerCookieSeatedPremises.seated_not_rowReads_of_owed
#print axioms TcpLayerCookieSeatedPremises.seated_not_rowReads_of_clock
