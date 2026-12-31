import TcpLayer.Lemmas.Handshake.Cookie.Final.AcceptR1
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match
import TcpLayer.Lemmas.Frame.ButKarn
import TcpLayer.Effect.Tcp.EndsOf
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Main
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.GoReads

/-!
# The seated row's facts the SYN-RECEIVED go lemmas read

RFC 4987 section 3.6: `open_cookie_listener` seats the connection a cookie
stood for on the LISTEN row `find_for` named (`TcpLayerCookieSeatedPremises.Run`),
and the same call gives the seated row the confirming <ACK>. The go lemmas of
SYN-RECEIVED read of the seated row `c` = `cookieSynAckSent seatedRow sent`:

* `seated_localPort`: the confirmation's ends carry the listener's port
  (`ends_of` puts the destination port local; the row `find_for` named
  listens on it);
* `Run.r1`: the accepted row owes no R1 advice (`accept_syn_r1_advised`);
* `Run.karnOff`: the seated row's Karn timer is off (`accept_syn` clears it;
  the rebuilt <SYN,ACK>'s send time is not kept);
* `Run.wakeFar`, `seated_wake`: no timer is armed on the seated row, so none
  is due when the <ACK> arrives (the `hwake` premise of
  `TcpLayerCookieSeatedAck.seated_arrival`);
* `seated_butKarn`: every field of the seated row's match against the seated
  log but `karn_sync` (`seat_field`), as `RowMatchesIncButKarn`;
* `seated_goReads`: the four row reads the go lemmas read.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerCookieSeatedPremises

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieFinal

variable {M Bf Rn Rw Ow : Type}

/-- The confirmation's ends carry the port of the LISTEN row it was found
for: `ends_of` puts the segment's destination port local, and `find_for`
names a LISTEN row on that port (`MatchesPeerListen`). -/
theorem seated_localPort {network : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {ends : conn.Ends} {row : conn.Conn Bf Rn}
    (readEnds : ends_of network sp dp = ok ends) (listens : row.ends.local_port = dp) :
    ends.local_port = row.ends.local_port := by
  rw [TcpEffect.ends_of_eq] at readEnds
  cases network <;>
    (obtain rfl := Result.ok_injective readEnds
     exact listens.symm)

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- The accepted row owes no R1 advice. -/
theorem _root_.TcpLayerCookieSeatedPremises.Run.r1
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    accepted.retrans.r1_advised = false :=
  accept_syn_with_mtu_r1_advised run.accept

/-- The seated row's Karn timer is off. -/
theorem _root_.TcpLayerCookieSeatedPremises.Run.karnOff
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    (TcpEffect.cookieSynAckSent seatedRow sent eff).karn.active = false := by
  obtain ⟨start, -, -, heq⟩ := run.closed
  rw [heq]
  exact run.acceptedFacts.karn

/-- The seated row's wake is its retransmit deadline `saturating_add eff (rtoMs accepted)`. -/
theorem _root_.TcpLayerCookieSeatedPremises.Run.wakeEq
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.timers.wake =
      core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted) := by
  obtain ⟨start, -, -, heq⟩ := run.closed
  rw [heq]
  obtain ⟨-, t2, t3, t4, t5, -⟩ := run.acceptedFacts.facts.timers
  apply UScalar.eq_of_val_eq
  show (TcpEffect.wakeOf _).val = _
  rw [TcpEffect.wakeOf_val]
  change min (core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted)).val
    (min accepted.timers.ack.val (min accepted.timers.time_wait.val
      (min accepted.timers.persist.val accepted.timers.idle.val))) = _
  rw [t2, t3, t4, t5, seq.FAR_val]
  have hb : (core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted)).val ≤ 18446744073709551615 := by
    have := (core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted)).hBounds
    simp [UScalarTy.numBits] at this
    omega
  omega

/-- No timer is due on the seated row at any clock `now ≤ eff`
(the `hwake` premise of `TcpLayerCookieSeatedAck.seated_arrival`). -/
theorem seated_wake
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) (now : U64) (hnow : now.val ≤ eff.val) :
    ¬ ((TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.timers.wake ≤ now ∧
      (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.timers.wake < seq.FAR) := by
  rw [run.wakeEq]
  intro ⟨hle, hlt⟩
  have hval : (core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted)).val =
      min (eff.val + 1000) 18446744073709551615 := by
    rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val, run.acceptedFacts.rto, seq.FAR_val]
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by simp [U64.max, U64.numBits]
    rw [hmax]
    omega
  have hle' : (core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted)).val ≤ now.val := hle
  have hlt' : (core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted)).val < 18446744073709551615 := by
    simpa [seq.FAR_val] using hlt
  omega

/-- Every field of the seated row's match against the seated log but
`karn_sync` (`seat_field`, part (a)). -/
theorem seated_butKarn
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (localPort : ends.local_port = row.ends.local_port) :
    RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) (seatCalls l nm p r rm s sm) nm
      (TcpEffect.cookieSynAckSent seatedRow sent eff) (seatInc inc p a r rm s sm) := by
  obtain ⟨start, hstart, hsent, heq⟩ := run.closed
  rw [heq]
  exact seat_field (run.seat op.toSeating hstart hsent localPort) run.r1

/-- The four row reads of the seated row the go lemmas read. -/
theorem seated_goReads
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y) :
    TcpLayerTopRowReads.SynRecvGoReads (TcpEffect.cookieSynAckSent seatedRow sent eff)
      (seatInc inc p a r rm s sm) :=
  ⟨seated_ka_off_probes run, seated_probe_sync run op.toSeating, seated_synrecv_max run,
    seated_first_syn_ack run op.toSeating⟩

#print axioms seated_localPort
#print axioms TcpLayerCookieSeatedPremises.Run.r1
#print axioms TcpLayerCookieSeatedPremises.Run.karnOff
#print axioms TcpLayerCookieSeatedPremises.Run.wakeEq
#print axioms seated_wake
#print axioms seated_butKarn
#print axioms seated_goReads

end

end TcpLayerCookieFinal
