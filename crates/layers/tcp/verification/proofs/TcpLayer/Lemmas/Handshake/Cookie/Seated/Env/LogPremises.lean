import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Segs
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Inv.TopInv.SynAckHeld

/-!
# The seated row's premises on the record's log

`SeatedLog c a p incB l nm` collects the premises of `synRecv_go_procRowOk`
that read the record's log (`hph`, `hshift`, `old_owed`, `old_armed`), word
for word with `c` for the old row, `a` and `p` for the log's agreement and
protocol events and `incB` for its last log; `seated_log` proves them for the
row a cookie confirmation seats (RFC 4987 §3.6) and the log of the rebuilt
<SYN> and <SYN,ACK>:

* the log is in SYN-RECEIVED (`phase_rs`);
* no send window shift is in force or agreed (`Opening.agreedSnd`);
* nothing is owed (`owedReplies_rs`): the <SYN,ACK> the <SYN> demanded is
  logged as sent;
* no delayed ACK is due: the one segment received, the <SYN>, is
  acknowledged by the <SYN,ACK> after it (`acksRx_rs`), so `AckArmed` holds
  for every call log, record and clock.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieTrace

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

/-- The log premises of `synRecv_go_procRowOk` for the old row `c`, the
log's agreement `a` and protocol events `p`, its last log `incB`, the call
log `l` and the record `nm` (the owed replies for every host clock, the ACK
deadlines for every clock). -/
structure SeatedLog (c : conn.Conn Bf Rn) (a : Agreed) (p : List Event) (incB : Inc Msg)
    (l : List (CallsEv Msg)) (nm : Nat) : Prop where
  hph : phase a p = .synReceived
  hshift : sndShiftNow a p = c.agreed.send_shift.val
  old_owed : ∀ clk : U64, TcpProtoSpec.owedReplies incB.agreed incB.proto ≠ [] →
    RowReadyOrDeferred c ∨ SynAckHeld c incB clk
  old_armed : ∀ clk : Nat, TcpLayerTopCloseArriveClosingGoMatch.AckArmed c a p l nm clk

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- The seated row and the log of the rebuilt <SYN> and <SYN,ACK> meet the
log premises, for every call log `l'` and record `nm'`. -/
theorem seated_log
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    (op : Seating deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    {l' : List (CallsEv Msg)} {nm' : Nat} :
    SeatedLog (TcpEffect.cookieSynAckSent seatedRow sent eff) a [.received r, .sent s]
      (seatInc inc p a r rm s sm) l' nm' := by
  have acc := run.acceptedFacts
  have sh := op.shape
  have acks := acksRx_rs a sh op.synAccepted op.synQueued op.synAckAck
  refine
    { hph := phase_rs a sh
      hshift := ?_
      old_owed := fun _ owed => (owed (by rw [op.proto]; exact owedReplies_rs a sh)).elim
      old_armed := ?_ }
  · obtain ⟨_, _, _, heq⟩ := run.closed
    rw [heq, sndShiftNow_zero a _ op.agreedSnd]
    exact acc.sendShift.symm
  · intro clk idx rx hidx _ unacked
    match idx, hidx with
    | 0, h =>
      have hr : rx = r := by
        simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at h
        exact h.symm
      rw [hr] at unacked
      have none : acksRx a ([Event.received r, .sent s].take 0) r s = false :=
        unacked 1 s (by decide) rfl
      rw [List.take_zero, acks] at none
      cases none
    | 1, h => simp at h
    | n + 2, h => simp at h

#print axioms seated_log

end TcpLayerCookieSeatedPremises
