import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitSpec
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Row.Reads.Awaited.AwaitedOpenOfCrossing
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.SendColdEmpty

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerTopRowReadsAwaited

section logs
variable {Bf Rn : Type}

/-! ## Frames over the log -/

/-- Arrivals that process no initial SYN keep the peer's first processed initial SYN. -/
theorem peerSynIrs_append {row row' : conn.Conn Bf Rn} {p q : List Event}
    (old : PeerSynIrs row p) (irs : row'.recv.irs = row.recv.irs)
    (hq : ∀ r ∈ rxs q, (r.seg.isInitialSyn && r.d.action == .process) = false) :
    PeerSynIrs row' (p ++ q) := by
  intro theirs h
  have hnone : (rxs q).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simp [hq r hr]
  rw [TcpLayerTopHandshakeSynSentAgreedBase.rxs_append', List.find?_append, hnone,
    Option.or_none] at h
  rw [irs]
  exact old theirs h

/-- Transmissions without SYN keep our first initial SYN and the span of its copies. -/
theorem ourSynIss_append_noSyn {row row' : conn.Conn Bf Rn} {p q : List Event}
    (old : OurSynIss row p) (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (hq : ∀ t ∈ txs q, t.seg.isSyn = false) : OurSynIss row' (p ++ q) := by
  have hnone : (txs q).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro t ht
    have hs := hq t ht
    unfold Segment.isSyn at hs
    simp [Segment.isInitialSyn, hs]
  have hfilter : ∀ s : UInt32,
      (txs q).filter (fun t => t.seg.isSyn && t.seg.header.seq == s) = [] := by
    intro s
    rw [List.filter_eq_nil_iff]
    intro t ht
    simp [hq t ht]
  intro ours h
  rw [txs_append, List.find?_append, hnone, Option.or_none] at h
  rw [txs_append, List.filter_append, hfilter, List.append_nil, iss, smax]
  exact old ours h

/-- A SYN-RECEIVED step whose log gains no processed initial SYN and no SYN of ours, on a
row that keeps its state, marker, IRS, ISS and SND.MAX (a dropped or challenged arrival, an
ACK this end sends) keeps `awaited_syns` when it keeps the peer's OPEN marker. -/
theorem awaitedSyns_append {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {q : List Event}
    (old : AwaitedSyns row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (irs : row'.recv.irs = row.recv.irs) (iss : row'.send.iss = row.send.iss)
    (smax : row'.send.max = row.send.max) (hproto : inc'.proto = inc.proto ++ q)
    (hrx : ∀ r ∈ rxs q, (r.seg.isInitialSyn && r.d.action == .process) = false)
    (htx : ∀ t ∈ txs q, t.seg.isSyn = false)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto) : AwaitedSyns row' inc' := by
  refine awaitedSyns_of_same old state marker passive (fun syns => ?_)
  rw [hproto]
  exact ⟨peerSynIrs_append syns.1 irs hrx, ourSynIss_append_noSyn syns.2 iss smax htx⟩

end logs

section crossing
variable {Bf Rn : Type}

/-- **`reopened_settled` at the SYN-SENT crossing step**: the active open's row is not
reopened from TIME-WAIT (`crossing_syn_recv_fields`'s `htw`). -/
theorem reopenedSettled_of_crossing {after : conn.Conn Bf Rn}
    (htw : after.reopen.from_tw = false) : ReopenedSettled after :=
  reopenedSettled_of_not_from_tw htw

end crossing

section reopen
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## The TIME-WAIT reopen step -/

/-- The row `reopen_from_time_wait` leaves awaits no crossing SYN,ACK: its cold send
state is `SendCold::EMPTY` (but the timestamp offset), whose marker is `Settled`. -/
theorem reopen_not_awaited (lwB : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.incarnation.send_cold.crossing ≠ .Awaited := by
  obtain ⟨d, hd, facts⟩ :=
    TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  rw [h] at hd
  obtain rfl := TcpLayerArrive.ok_inj hd
  have hsc := facts.send_cold
  change c'.send_cold.crossing ≠ .Awaited
  rw [hsc]
  simp [conn.SendCold.EMPTY_eq]

/-- **`reopened_settled` at the TIME-WAIT reopen step.** -/
theorem reopenedSettled_of_reopen (lwB : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    ReopenedSettled c' :=
  reopenedSettled_of_not_awaited (reopen_not_awaited iR iM eR eM lwB c c' decoded seg ends now h)

/-- **`awaited_syns` at the TIME-WAIT reopen step**, against any log. -/
theorem awaitedSyns_of_reopen (lwB : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c')
    (inc : Inc Msg) : AwaitedSyns c' inc :=
  awaitedSyns_of_not_awaited (reopen_not_awaited iR iM eR eM lwB c c' decoded seg ends now h)

end reopen

end TcpLayerTopRowReadsAwaited

#print axioms TcpLayerTopRowReadsAwaited.peerSynIrs_append
#print axioms TcpLayerTopRowReadsAwaited.ourSynIss_append_noSyn
#print axioms TcpLayerTopRowReadsAwaited.awaitedSyns_append
#print axioms TcpLayerTopRowReadsAwaited.reopenedSettled_of_crossing
#print axioms TcpLayerTopRowReadsAwaited.reopen_not_awaited
#print axioms TcpLayerTopRowReadsAwaited.reopenedSettled_of_reopen
#print axioms TcpLayerTopRowReadsAwaited.awaitedSyns_of_reopen
