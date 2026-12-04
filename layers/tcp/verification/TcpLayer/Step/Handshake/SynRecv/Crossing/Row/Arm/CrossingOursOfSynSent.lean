import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvCrossingRowArm

/-- **`AwaitedFresh` at the SYN-SENT crossing step** (RFC 9293 section
3.10.7.3, fourth check: a bare SYN in SYN-SENT moves the row to SYN-RECEIVED
with RCV.NXT = IRS + 1 and Last.ACK.sent = RCV.NXT, the SYN's text not taken).
The SYN-SENT row's `SynSentFresh` gives no data sent and the timestamp byte
count; the log before is unprocessed, so the timestamp state after the
crossing SYN is the one it starts (`tsInitFrom`), none when the SYN carries no
TSval (`htsv`: Timestamps left off with our offer on, RFC 7323 section 3.2);
our SYNs' TSopt is the pinned offer (`hours`). -/
theorem awaitedFresh_of_crossing {Bf Rn : Type} {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (fresh : TcpLayerTopRowReads.SynSentFresh row inc)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hlas : after.last_ack_sent = after.recv.next)
    (hnx : after.recv.next.val = after.recv.irs.val + 1)
    (hts : after.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (hat : after.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (hnow : row.now.val ≤ after.now.val)
    (htsv : after.agreed.stamps = .Off → TcpLayerUser.connSynTimestampOffer after = true →
      x.d.tsVal = none)
    (hours : TcpLayerUser.connSynTimestampOffer after = true →
      (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true) :
    TcpLayerTopRowReads.AwaitedFresh after inc' := by
  intro _ _ _ hoff hoffer
  have hbytes : ∀ t, bytesSent inc'.proto t = 0 := fun t => by
    rw [hproto, TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
    exact fresh.bytes_zero t
  have hsmall : after.send_cold.ts_bytes.val < 2147483648 := by
    rw [hts]; exact fresh.ts_bytes_small
  have hle : after.send_cold.ts_bytes_at.val ≤ after.now.val := by
    rw [hat]; have := fresh.ts_bytes_at_le; omega
  have hnone : tsState inc'.agreed inc'.proto = none := by
    rw [hproto, TcpLayerTopDataGeneralRx.tsState_snoc_received,
      TcpLayerTopHandshakeSynSentAgreedEventCommon.tsState_none _ _ hnp]
    unfold rxEffect
    simp [TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp, hsyn, hact, tsInitFrom,
      htsv hoff hoffer]
  have hsyns : (ourSyns inc'.proto).any (fun s => !s.tsValues.isEmpty) = true := by
    rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received]
    exact hours hoffer
  exact ⟨hlas, hnx, hbytes, hsmall, hle, hnone, hsyns⟩

#print axioms awaitedFresh_of_crossing

/-- `hours` of `awaitedFresh_of_crossing` from the SYN-SENT row's match
(`RowMatchesInc.syn_sent_syns`: every SYN of ours carries a TSopt exactly when
the row's offer is on) and a SYN of ours on the log, with the offer kept by
the crossing SYN. -/
theorem crossing_ours_of_synSent {Bf Rn : Type} {row after : conn.Conn Bf Rn} {p : List Event}
    (hsyns : ∀ s ∈ ourSyns p, (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row)
    (hsent : ourSyns p ≠ [])
    (hoffer : TcpLayerUser.connSynTimestampOffer after = TcpLayerUser.connSynTimestampOffer row) :
    TcpLayerUser.connSynTimestampOffer after = true →
      (ourSyns p).any (fun s => !s.tsValues.isEmpty) = true := by
  intro hon
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hsent
  exact List.any_eq_true.mpr ⟨s, hs, by rw [hsyns s hs, ← hoffer, hon]⟩

#print axioms crossing_ours_of_synSent

end TcpLayerTopHandshakeSynRecvCrossingRowArm
