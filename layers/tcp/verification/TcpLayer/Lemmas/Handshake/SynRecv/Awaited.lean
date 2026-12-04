import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Scoreboard

/-! # A SYN-RECEIVED row awaiting the crossing SYN,ACK (`TcpLayerTopHandshakeSynRecvAwaited`)

On a SYN-RECEIVED row of a simultaneous open whose crossing SYN,ACK is still
awaited (`Crossing::Awaited`), `arrive_open_with` runs
`arrive_open_general_with` and then `crossing_syn_ack`, which takes the
SYN,ACK's options when the run marked it `Arrived` (RFC 9293 section
3.10.7.4, RFC 7323 sections 2.2 and 3.2):

* `arrive_open_with_awaited_run`: the run, as that composition;
* `awaited_split`: a completed run is a completed `arrive_open_general_with`
  followed by `crossing_syn_ack` on its row;
* `unmarked_final`: on a row not marked `Arrived`, `crossing_syn_ack` changes
  nothing;
* `GeneralKeepsAwaited`: the native fact that a run on a SYN-RECEIVED row of a
  segment with neither SYN nor RST does not mark the row (only the SYN check
  and the out-of-window ACK mark it, and only an RST or a SYN restores a saved
  incarnation);
* `outcome_unmarked`: every classifier outcome other than the marking one
  leaves the row unmarked: a dropped segment, a reset, a return to LISTEN and
  the reset answer keep the awaited marker, a row reopened from TIME-WAIT
  awaits no crossing (so it does not return to TIME-WAIT here), and a
  processed segment has neither SYN nor RST.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeSynRecvClassifyEnv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvAwaited

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `arrive_open_with` on a SYN-RECEIVED row awaiting the crossing SYN,ACK:
`arrive_open_general_with` (with the segment's SACK blocks and CE mark, or none
of them), then `crossing_syn_ack` on its row. -/
theorem arrive_open_with_awaited_run (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64)
    (hsr : c.incarnation.state = .SynReceived)
    (pending : c.incarnation.send_cold.crossing = .Awaited) :
    ∃ (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool),
      arrive.Conn.arrive_open_with iR iM eR eM c decoded sg bytes ends ce now =
        (do
          let (reply, row) ← arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce'
          let next ← arrive.Conn.crossing_syn_ack iR iM eR eM row sg
          ok (reply, next)) ∧
      (ce' = true → ce = true) ∧ (c.incarnation.agreed.ecn = .On → ce' = ce) := by
  obtain ⟨sack, len, mark, run, readMark⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_run iR iM eR eM c decoded sg bytes ends
      ce now hsr
  refine ⟨sack, len, mark, ?_, readMark⟩
  rw [run, pending]

/-- A completed run of that composition: `arrive_open_general_with` completed
with the reply, and `crossing_syn_ack` on its row gave the final row. -/
theorem awaited_split {m : Result (arrive.Reply × conn.Conn B E)}
    {sg : arrive.Seg} {reply : arrive.Reply} {c' : conn.Conn B E}
    (h : (do
          let (reply, row) ← m
          let next ← arrive.Conn.crossing_syn_ack iR iM eR eM row sg
          ok (reply, next)) = ok (reply, c')) :
    ∃ c1 : conn.Conn B E, m = ok (reply, c1) ∧
      arrive.Conn.crossing_syn_ack iR iM eR eM c1 sg = ok c' := by
  obtain ⟨⟨r1, c1⟩, hm, rest⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨c2, hc2, fin⟩ := TcpLayerScoreboard.bind_ok_inv rest
  obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj fin)
  subst e1 e2
  exact ⟨c1, hm, hc2⟩

/-- `crossing_syn_ack` on a row not marked `Arrived` gives the row back. -/
theorem unmarked_final {c1 c' : conn.Conn B E} {sg : arrive.Seg}
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c1 sg = ok c')
    (unmarked : c1.incarnation.send_cold.crossing ≠ .Arrived) : c' = c1 :=
  TcpLayerArrive.ok_inj
    (h.symm.trans (TcpLayerArrive.crossing_syn_ack_inactive iR iM eR eM c1 sg unmarked))

/-- The native fact: a run of `arrive_open_general_with` on a SYN-RECEIVED row
not marked `Arrived`, of a segment with neither SYN nor RST, leaves the row
unmarked. `crossing_syn_ack_arrived` runs only on the SYN check and on an
unacceptable SYN,ACK, `restore_time_wait` only on an RST or a SYN. -/
def GeneralKeepsAwaited : Prop :=
  ∀ {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (reply : arrive.Reply),
    c.incarnation.state = .SynReceived → c.incarnation.send_cold.crossing ≠ .Arrived →
    (Flags.ofNat sg.flags.val).syn = false → (Flags.ofNat sg.flags.val).rst = false →
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce = ok (reply, c1) →
    c1.incarnation.send_cold.crossing ≠ .Arrived

/-- Every classifier outcome leaves an awaited row unmarked, given that a row
reopened from TIME-WAIT awaits no crossing SYN,ACK (it is reopened by a bare
SYN, `reopen_from_time_wait`, never through SYN-SENT) and
`GeneralKeepsAwaited` for a processed segment. -/
theorem outcome_unmarked {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c c1 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {t : Nat} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply}
    (hseg : SegRel sg arv.segment)
    (hsr : c.incarnation.state = .SynReceived)
    (pending : c.incarnation.send_cold.crossing = .Awaited)
    (reopened : c.reopen.from_tw = true → c.incarnation.send_cold.crossing ≠ .Awaited)
    (keeps : GeneralKeepsAwaited)
    (hgen : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce = ok (reply, c1))
    (hO : Outcome iR iM eR eM rb key net c c1 a p rs t bts arv sg sack sack_len reply) :
    c1.incarnation.send_cold.crossing ≠ .Arrived := by
  have awaitedNot : c.incarnation.send_cold.crossing ≠ .Arrived := by rw [pending]; nofun
  cases hO with
  | nonProc _ _ _ _ _ _ hrow =>
    rw [hrow.eq]
    exact awaitedNot
  | reset _ _ _ _ _ _ hrow =>
    obtain ⟨-, -, _, _, hc, -⟩ := hrow
    rw [hc]
    exact awaitedNot
  | toListenPassive _ _ _ _ hrow =>
    obtain ⟨_, -, -, hnr, hr⟩ := hrow
    cases hrst : arv.segment.header.flags.rst with
    | false =>
      rw [hnr hrst]
      exact awaitedNot
    | true =>
      obtain ⟨_, hc, -⟩ := hr hrst
      rw [hc]
      unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
      dsimp only
      by_cases queued : UScalar.cast .U64 c.send_buffer.len > 0#u64
      all_goals
        simp only [queued, ↓reduceIte]
        exact awaitedNot
  | toListenRestore _ _ hreopen _ =>
    exact absurd pending (reopened hreopen)
  | replyRst _ _ _ hrow =>
    rw [hrow]
    exact awaitedNot
  | process _ hflags _ _ hsyn _ =>
    refine keeps iR iM eR eM c c1 sg bytes sack sack_len ce reply hsr awaitedNot ?_ ?_ hgen
    · rw [← hseg.flags]; exact hsyn
    · rw [← hseg.flags]; exact hflags.1

end TcpLayerTopHandshakeSynRecvAwaited
