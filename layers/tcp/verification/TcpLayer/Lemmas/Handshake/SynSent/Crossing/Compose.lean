import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow
import TcpLayer.Lemmas.RowsInvPlus.Accept
import TcpLayer.Lemmas.Row.Reads.Awaited
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Arm
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Row.Recovery.R1.Agreed
/-! # SYN-SENT crossing `<SYN>`: the row clauses of the SYN-RECEIVED row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without RST and
without ACK, on a SYN-SENT connection whose SYN was sent, sets RCV.NXT =
SEG.SEQ + 1 and IRS = SEG.SEQ and enters SYN-RECEIVED (simultaneous open,
section 3.5 figure 7).

`crossingRowOk_of`: `CrossingRowOk` (`TcpLayerTopHandshakeSynSentCrossingArrive`)
from two named inputs:

* `SynSentFactsOk` (`TcpLayerTopHandshakeSynSentEstArrive`): what OPEN zeroes
  and SYN-SENT never sets, on the SYN-SENT row;
* `CrossingSynSentExtra`: four more such facts, Timestamps and ECN not agreed,
  no zero-window probe running, and the open active.

The match of the new row is `crossing_rowMatchesInc` with the native frame
(`crossing_hrow`), the kept log reads (`crossing_fieldKept`) and the fields
the case proves (`crossing_hrest`, its five sync fields from
`TcpLayerTopHandshakeSynSentCrossingSync`); the other clauses of `ProcRowOk`
are `TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_procRowOk` on that
match.

* `crossing_more_native`: the agreement facts of the native row the fields
  read (our MSS, scaling, the effective send MSS, Timestamps, ECN), and the
  receive parts `heard` and `agree` keep.
* `rcvUpOffset_crossing`: no receive urgent pointer before establishment.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentCrossingArrive (SynSentCrossingGuard crossingRx crossingAgreed
  CrossingRowOk)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingCompose

/-! ## The native row -/

/-- `RowReads.iss_guard` across the crossing SYN (SYN-SENT -> SYN-RECEIVED, `agree`). The hold
and the marker are kept (`ecnState`), as are SND.UNA, the ISS and the data end; the SYN-SENT row
holds no hold (`SynSentFresh.hold_clear`). `win`: a crossing window of at most one SMSS comes
from a SYN-SENT window of at most one SMSS (`agree` opens at `initialWindow v`, above one SMSS
for `v ≠ 0`, unless the SYN was resent, and then the SYN-SENT row was at one SMSS by
`RowReads.syn_sent_timeout`), whose guard gives the marker. -/
theorem issGuard_of_crossing {B E : Type} {row after : conn.Conn B E}
    (old : TcpLayerTopRowReads.IssGuard row) (clear : row.ecn.timer_hold = false)
    (hold : after.ecn.timer_hold = row.ecn.timer_hold)
    (red : after.ecn.reduced_until = row.ecn.reduced_until)
    (st : row.state = .SynSent)
    (una : after.send.una = row.send.una) (iss : after.send.iss = row.send.iss)
    (dataEnd : TcpLayerTier1.eceDataEnd after.send = TcpLayerTier1.eceDataEnd row.send)
    (win : row.send.una = row.send.iss → after.congestion.cwnd.val ≤ after.congestion.mss.val →
      row.congestion.cwnd.val ≤ row.congestion.mss.val)
    (max : after.send.max = row.send.max) :
    TcpLayerTopRowReads.IssGuard after := by
  intro _ hu
  rw [una, iss] at hu
  obtain ⟨_, h2, h3⟩ := old (Or.inl st) hu
  refine ⟨by rw [hold]; exact clear, fun hc => ?_, fun hm hc => ?_⟩
  · rw [dataEnd, red]
    exact h2 (win hu hc)
  · rw [red, iss]
    exact h3 (by rw [← max, ← iss]; exact hm) (win hu hc)

/-- The crossing window: at most one SMSS only after a SYN RTO, from a SYN-SENT window of
at most one SMSS (`RowReads.syn_sent_timeout`); otherwise `initialWindow v` with `v ≠ 0`,
above one SMSS. -/
theorem crossing_win {B E : Type} {row after : conn.Conn B E}
    (old : TcpLayerTopRowReads.SynSentTimeoutCwnd row) (st : row.state = .SynSent)
    (hu : row.send.una = row.send.iss)
    (mssPos : 0 < after.congestion.mss.val)
    (iw : row.congestion.recovery ≠ .Timeout →
      after.congestion.cwnd.val = initialWindow after.congestion.mss.val) :
    after.congestion.cwnd.val ≤ after.congestion.mss.val →
      row.congestion.cwnd.val ≤ row.congestion.mss.val := by
  intro hc
  by_cases hto : row.congestion.recovery = .Timeout
  · exact old st hto hu
  · rw [iw hto] at hc
    have := TcpLayerTopRowReads.lt_initialWindow mssPos
    omega

/-- **The crossing row's congestion state.** `agree` opens it with the send MSS and
at most the initial window (RFC 5681 section 3.1). When the SYN-SENT row's
SYN was resent, the crossing retains timeout recovery and uses one SMSS. -/
theorem crossing_congestion_opened {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.congestion.mss = after.agreed.send_mss ∧
      after.congestion.recovery =
        (match c.incarnation.congestion.recovery with | .Timeout => .Timeout | _ => .None) ∧
      after.congestion.cwnd.val ≤ initialWindow after.congestion.mss.val ∧
      (c.incarnation.state = .SynSent → c.incarnation.congestion.recovery = .Timeout →
        after.congestion.cwnd.val ≤ after.congestion.mss.val) ∧
      (after.congestion.repair = .Sack → after.agreed.sack = .On) ∧
      after.congestion.ssthresh.val = 65535 * 2 ^ 14 ∧ after.congestion.mss.val ≤ 1460 ∧
      (c.incarnation.congestion.recovery ≠ .Timeout →
        after.congestion.cwnd.val = initialWindow after.congestion.mss.val) ∧
      after.congestion.mss.val ≤ after.congestion.cwnd.val := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      c mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift
  rw [run] at harr
  obtain rfl := (Prod.mk.inj (ok_inj harr)).2
  obtain ⟨c1', hheard', hst1, -, -, -, -, -, -, -, -, hcg1, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM { c with owes := true } c.now
  have hc1 : c1' = c1 := ok_inj (hheard'.symm.trans hheard)
  rw [hc1] at hst1 hcg1
  obtain ⟨c2', ⟨ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm1460, -, -, -,
      hmss, -, hrec, -, -, -, -⟩, -, hcw, -, hss, -, hge⟩ :=
    TcpLayerTopHandshakeConnOps.agree_full_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  have repair := TcpLayerTopHandshakeConnOps.agree_repair_sack_sync bR bM eR eM hshift hagree
  refine ⟨?_, ?_, hcw.1, fun hst hto => hcw.2.1 (hst1.trans hst)
    ((congrArg (·.recovery) hcg1).trans hto), ?_, ?_, ?_,
    fun hto => hcw.2.2 (fun h => hto ((congrArg (·.recovery) hcg1).symm.trans h.2)), hge⟩
  · show c2.incarnation.congestion.mss =
      (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
        ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else
          c2.incarnation.agreed).send_mss
    split <;> exact hmss
  · change (if c1.incarnation.congestion.recovery = .Timeout then .Timeout
      else c2.incarnation.congestion.recovery) = _
    rw [hcg1, hrec]
    cases c.incarnation.congestion.recovery <;> rfl
  · show c2.congestion.repair = .Sack →
      (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
        ({ c2.agreed with ecn := .On } : conn.Agreed) else c2.agreed).sack = .On
    split <;> exact repair
  · exact hss
  · show c2.incarnation.congestion.mss.val ≤ 1460
    exact Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hmss)) hsm1460

#print axioms crossing_congestion_opened

/-- **SACK agreed on the crossing row means repair by the scoreboard.** `agree` takes both
from the peer's SACK-permitted option (`agree_sack_repair_sync`); the crossing's ECN setup
changes only the ECN agreement. -/
theorem crossing_sack_repair {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.agreed.sack = .On → after.congestion.repair = .Sack := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      c mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift
  rw [run] at harr
  obtain rfl := (Prod.mk.inj (ok_inj harr)).2
  have repair := TcpLayerTopHandshakeConnOps.agree_sack_repair_sync bR bM eR eM hshift hagree
  show (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
      ({ c2.agreed with ecn := .On } : conn.Agreed) else c2.agreed).sack = .On →
    c2.congestion.repair = .Sack
  split <;> exact repair

#print axioms crossing_sack_repair

/-- **The budget gate's row clauses across the crossing `<SYN>`** (RFC 9293 section
3.10.7.3, fourth check). The crossing row is in SYN-RECEIVED with SND.NXT = ISS and
`recover` = ISS (`opened`), so SND.NXT below SND.MAX means our SYN at ISS went and
`recover` + 1 = SND.MAX; SACK agreed means SACK repair (`crossing_sack_repair`); the
Limited Transmit credit and its mask bit are kept (`crossing_limited_kept`); and the
crossing leaves no fast recovery (`crossing_congestion_opened`). -/
theorem crossing_fastGate {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (state : row.state = .SynSent) (unaIss : row.send.una = row.send.iss)
    (issMax : row.send.iss.val ≤ row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1)
    {inc inc' : Inc Msg} (old : TcpLayerTopRowRecovery.FastGate row inc)
    (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    TcpLayerTopRowRecovery.FastGate after inc' := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨-, -, oldL, -⟩ := old four
  obtain ⟨after', selectedRun, -, -, -, -, -, -, -, -, -, -, -, maximum, -, nextAfter, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [run] at selectedRun
  obtain rfl := (Prod.mk.inj (ok_inj selectedRun)).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, recover, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift state unaIss
      after run
  obtain ⟨-, recovery, -⟩ := crossing_congestion_opened bR bM eR eM { row with now := clock }
    mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift after run
  have notFast : after.congestion.recovery ≠ .Fast := by
    intro h
    change after.incarnation.congestion.recovery = .Fast at h
    rw [recovery] at h
    split at h <;> cases h
  obtain ⟨credit, bit⟩ := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_limited_kept bR bM eR eM
    row clock mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift after run
  have sack := crossing_sack_repair bR bM eR eM { row with now := clock } mss ws sack_perm seg bytes
    shift v noAck noRst synSet room positive hshift after run
  intro _
  refine ⟨fun ne => ?_, fun _ on => sack on, fun hc => ?_, fun f => absurd f notFast⟩
  · have n : after.send.next.val = row.send.iss.val := congrArg UScalar.val nextAfter
    have m : after.send.max.val = row.send.max.val := congrArg UScalar.val maximum
    have r : after.congestion.recover.val = row.send.iss.val := congrArg UScalar.val recover
    have ne' : after.send.next.val ≠ after.send.max.val := fun h => ne (UScalar.eq_of_val_eq h)
    omega
  · rw [bit]
    exact oldL (by rw [← credit]; exact hc)

#print axioms crossing_fastGate

/-- What the crossing branch leaves of the agreement and of the receive side,
against the SYN-SENT row (RFC 9293 section 3.7.1: our MSS for the network
and Eff.snd.MSS; RFC 7323 sections 2.2 and 3.2: scaling on exactly when the
SYN carries Window Scale, Timestamps on when both sides offer them; RFC 3168
section 6.1.1: ECN on only for an ECN-setup SYN on a row that wants ECN). -/
theorem crossing_more_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    (after.incarnation.agreed.receive_mss = conn.MSS_V4 ∨
      after.incarnation.agreed.receive_mss = conn.MSS_V6) ∧
    (after.incarnation.agreed.scaling = .On ↔ ws.isSome = true) ∧
    after.incarnation.agreed.send_mss.val =
      min (min (TcpLayerTier1.peerSendMss row.incarnation.ends.network mss)
        (TcpLayerTier1.ownMss row.incarnation.ends.network))
        row.incarnation.send_cold.path_mss.val -
      (if TcpLayerUser.connSynTimestampOffer row && seg.stamps.isSome then 12 else 0) ∧
    after.incarnation.agreed.stamps =
      (if (TcpLayerUser.connSynTimestampOffer row && seg.stamps.isSome) then .On else .Off) ∧
    after.incarnation.recv.unacknowledged = row.incarnation.recv.unacknowledged ∧
    after.incarnation.recv_cold.urgent_signaled = row.incarnation.recv_cold.urgent_signaled ∧
    after.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin ∧
    (after.incarnation.agreed.ecn = .On → row.incarnation.agreed.ecn = .On ∨
      (((seg.flags &&& arrive.ECE) != 0#u8) = true ∧ ((seg.flags &&& arrive.CWR) != 0#u8) = true)) ∧
    after.incarnation.agreed.sack = TcpLayerTopHandshakeSynSentEstFacts.sackOf sack_perm := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrcv2, -, -, -, -, -, hrmss, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  obtain ⟨-, -, furg, -, ffin, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRowOk.agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨c1', hh, h1st, h1ends, -, -, -, -, -, h1rcv, h1agr, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hh
  obtain rfl := ok_inj hh
  have hoffer : TcpLayerUser.connSynTimestampOffer c1 = TcpLayerUser.connSynTimestampOffer row := by
    obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
    rw [hheard] at hd
    obtain rfl := ok_inj hd
    cases hid : row.incarnation.idle
    · rw [hoff hid]; rfl
    · obtain ⟨tm, heq, -⟩ := hon hid
      rw [heq]; rfl
  have hcold : c1.incarnation.recv_cold.urgent_signaled = row.incarnation.recv_cold.urgent_signaled ∧
      c1.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin ∧
      c1.incarnation.send_cold = row.incarnation.send_cold := by
    obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
    rw [hheard] at hd
    obtain rfl := ok_inj hd
    cases hid : row.incarnation.idle
    · rw [hoff hid]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨tm, heq, -⟩ := hon hid
      rw [heq]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ours, smss, cg, mask', -, hsmss, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _ mss ws seg.stamps sack_perm
      shift _ _ (by show c1.incarnation.state = _; rw [h1st]; exact hst) rfl hagree
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM _ mss _ smss hsmss
  have hagr : ∀ (p : Prop) [Decidable p] (a : conn.Agreed),
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).receive_mss = a.receive_mss ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).scaling = a.scaling ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).send_mss = a.send_mss ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).stamps = a.stamps ∧
      ((if p then ({ a with ecn := .On } : conn.Agreed) else a).ecn = .On →
        a.ecn = .On ∨ p) ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).sack = a.sack := by
    intro p _ a
    by_cases hp : p
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp]
  obtain ⟨ar, asc, asm, ast, aecn, ask⟩ := hagr
    (TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true) c2.incarnation.agreed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (if _ then _ else _ : conn.Agreed).receive_mss = _ ∨ (if _ then _ else _ : conn.Agreed).receive_mss = _
    rw [ar]; exact hrmss
  · show (if _ then _ else _ : conn.Agreed).scaling = _ ↔ _
    rw [asc, hc2]
    cases ws <;> simp [TcpLayerTopHandshakeSynSentEstFacts.agreeWs]
  · show (if _ then _ else _ : conn.Agreed).send_mss.val = _
    rw [asm, hc2]
    show smss.val = _
    rw [hv]
    show min (min (TcpLayerTier1.peerSendMss c1.incarnation.ends.network mss)
        (TcpLayerTier1.ownMss c1.incarnation.ends.network)) c1.incarnation.send_cold.path_mss.val -
      (if TcpLayerUser.connSynTimestampOffer
          { c1 with
            incarnation :=
              { c1.incarnation with
                last_ack_sent := nxt
                recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
                recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } &&
          seg.stamps.isSome then 12 else 0) = _
    rw [h1ends, hcold.2.2]
    have ho : TcpLayerUser.connSynTimestampOffer
          ({ c1 with
            incarnation :=
              { c1.incarnation with
                last_ack_sent := nxt
                recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
                recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } : conn.Conn B E) =
        TcpLayerUser.connSynTimestampOffer c1 := rfl
    rw [ho, hoffer]
  · show (if _ then _ else _ : conn.Agreed).stamps = _
    rw [ast, hc2]
    show (TcpLayerTopHandshakeSynSentEstFacts.agreeTs _ _ seg.stamps).2.1 = _
    rw [TcpLayerTopHandshakeSynSentEstFacts.agreeTs_stamps]
    have ho : TcpLayerUser.connSynTimestampOffer
          ({ c1 with
            incarnation :=
              { c1.incarnation with
                last_ack_sent := nxt
                recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
                recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } : conn.Conn B E) =
        TcpLayerUser.connSynTimestampOffer c1 := rfl
    rw [ho, hoffer]
  · have e1 := congrArg conn.Receiving.unacknowledged hrcv2
    have e2 := congrArg conn.Receiving.unacknowledged h1rcv
    exact e1.trans e2
  · show c2.incarnation.recv_cold.urgent_signaled = _
    rw [furg]
    exact hcold.1
  · show c2.incarnation.recv_cold.early_fin = _
    rw [ffin]
    exact hcold.2.1
  · intro hon
    rcases aecn hon with h | h
    · left
      rw [hc2] at h
      have e := congrArg conn.Agreed.ecn h1agr
      exact e.symm.trans h
    · right
      unfold TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup at h
      simp only [Bool.and_eq_true] at h
      exact ⟨h.1.2, h.2⟩
  · show (if _ then _ else _ : conn.Agreed).sack = _
    rw [ask, hc2]

#print axioms crossing_more_native

/-- **The crossing row's send shift**: scaling is on only with the crossing `<SYN>`'s Window
Scale option, and the send shift is that option clamped to 14 (`agree`, RFC 7323
sections 2.2, 2.3). -/
theorem crossing_shift_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    after.incarnation.agreed.scaling = .On →
      ∃ sh : U8, ws = some sh ∧ after.incarnation.agreed.send_shift.val = min sh.val 14 := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  obtain ⟨c1', hh, h1st, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hh
  obtain rfl := ok_inj hh
  obtain ⟨ours, smss, cg, mask', -, -, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _ mss ws seg.stamps sack_perm
      shift _ _ (by show c1.incarnation.state = _; rw [h1st]; exact hst) rfl hagree
  have hagr : ∀ (p : Prop) [Decidable p] (a : conn.Agreed),
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).scaling = a.scaling ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).send_shift = a.send_shift := by
    intro p _ a
    by_cases hp : p <;> simp [hp]
  obtain ⟨asc, ass⟩ := hagr
    (TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true) c2.incarnation.agreed
  intro hon
  change (if _ then _ else _ : conn.Agreed).scaling = _ at hon
  rw [asc, hc2] at hon
  show ∃ sh : U8, ws = some sh ∧
    (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
      ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).send_shift.val =
      min sh.val 14
  rw [ass, hc2]
  cases hw : ws with
  | none => simp [hw, TcpLayerTopHandshakeSynSentEstFacts.agreeWs] at hon
  | some sh =>
    refine ⟨sh, rfl, ?_⟩
    show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs (some sh) shift).1.val = _
    unfold TcpLayerTopHandshakeSynSentEstFacts.agreeWs
    dsimp only
    split
    · rename_i hgt
      have : (14 : Nat) < sh.val := hgt
      have h14 : (14#u8 : U8).val = 14 := rfl
      rw [h14]; omega
    · rename_i hle
      have : ¬ (14 : Nat) < sh.val := hle
      omega

/-- **The crossing row's SMSS is positive**: it is the send MSS `v ≠ 0`
(`crossing_congestion_opened`, `crossing_more_native`, `send_mss_for_val`). -/
theorem crossing_mssPos {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64)
    (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    0 < after.congestion.mss.val := by
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock } mss ws
    sack_perm seg bytes shift v noAck noRst synSet room positive hshift after harr
  obtain ⟨-, -, smss, -⟩ := crossing_more_native bR bM eR eM row clock mss ws sack_perm seg bytes
    shift v noAck noRst synSet room positive hshift hst after harr
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM _ _ _ v room
  have hv0 : v.val ≠ 0 := fun h => positive (UScalar.eq_of_val_eq (by rw [h]; rfl))
  rw [opened.1]
  change 0 < after.incarnation.agreed.send_mss.val
  rw [smss]
  rw [hv] at hv0
  exact Nat.pos_of_ne_zero hv0

#print axioms crossing_mssPos

/-- **`RowReads.iss_guard` of the crossing row.** From the SYN-SENT row's reads: the crossing
keeps the hold, the marker, SND.UNA, the ISS, SND.MAX and the FIN (`crossing_hrow`,
`arrive_syn_sent_crossing_facts`), opens the window at `initialWindow v` with `v ≠ 0`, or at
one SMSS after a SYN RTO (`crossing_congestion_opened`), and `v` is the send MSS
(`crossing_more_native`, `send_mss_for_val`). -/
theorem crossing_issGuard {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {inc : Inc Msg} (row : conn.Conn B E) (clock : U64) (oldClock : row.now.val ≤ clock.val)
    (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after))
    (old : TcpLayerTopRowReads.RowReads row inc) :
    TcpLayerTopRowReads.IssGuard after := by
  obtain ⟨after', nativeRun, -, -, -, -, -, -, -, -, -, iss, una, maxRead, finRead, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at nativeRun
  obtain rfl := (Prod.mk.inj (ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift after harr
  have ece : Part.Same .ecnState row after := kept .ecnState (by decide)
  simp only [Part.Same] at ece
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock } mss ws
    sack_perm seg bytes shift v noAck noRst synSet room positive hshift after harr
  have mssPos := crossing_mssPos bR bM eR eM row clock mss ws sack_perm seg bytes shift v noAck
    noRst synSet room positive hshift hst after harr
  have st : row.state = .SynSent := hst
  exact issGuard_of_crossing old.iss_guard (old.syn_sent st).hold_clear ece.2.2.2 ece.2.2.1 st
    una iss (TcpLayerTier1.eceDataEnd_congr finRead maxRead)
    (fun hu => crossing_win old.syn_sent_timeout st hu mssPos opened.2.2.2.2.2.2.2.1) maxRead

#print axioms crossing_issGuard

/-! ## The log -/

/-- No receive urgent pointer is taken before establishment (RFC 9293 section
3.10.7.4, sixth check: URG is read in ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2). -/
theorem rcvUpOffset_crossing {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hest : established a' (p ++ [.received x]) = false) (hfin : ourFinSeq p = none) :
    rcvUpOffset a' (p ++ [.received x]) = none := by
  have hph : phase a' (p ++ [.received x]) ≠ .synchronized :=
    phase_ne_synchronized_of_no_fin hest (by simpa [ourFinSeq, txs, List.filterMap_append,
      Event.tx?] using hfin)
  unfold rcvUpOffset
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc] at hpe
  rcases List.mem_append.mp hpe with hpe | hpe
  · obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hb : (r.d.action == .process) = false :=
        beq_false_of_ne (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      simp [hb]
    | _ => rfl
  · simp only [List.mem_singleton] at hpe
    subst hpe
    simp [hph]

#print axioms rcvUpOffset_crossing

private theorem wire_bit (f b : U8) (k : Nat) (hb : b.val = 2 ^ k) :
    f.val.testBit k = ((f &&& b) != 0#u8) :=
  ok_inj ((TcpLayerArrive.has_bit f b k hb).symm.trans
    (TcpLayerTopCloseArriveSpec.arrive_has_spec f b))

private theorem peerSendMss_default {n : fictionet_proto_tcp.segment.Network}
    {r : fictionet_proto_tcp.segment.Network} (h : NetMatches n r) :
    TcpLayerTier1.peerSendMss r none =
      defaultSendMss (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf n)).version := by
  cases n <;> cases r <;> unfold NetMatches at h <;>
    first
      | exact False.elim h
      | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]; rfl)

/-! ## Named inputs -/

/-- Named: four more facts of a SYN-SENT row whose SYN was sent (what OPEN
zeroes and SYN-SENT never sets, `layers/tcp/src/user.rs` `start_sending`):
Timestamps and ECN not agreed, no zero-window probe running (a SYN is never
a probe), and the row opened actively (only `open_active` enters SYN-SENT). -/
def CrossingSynSentExtra : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key base l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key base cs l →
    TcpLayerTopRowsInvPlus.RecordsInv laws base cs →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    row.agreed.stamps = .Off ∧ row.agreed.ecn = .Off ∧ row.retrans.probe_since = seq.FAR ∧
      row.opened = .Active

/-! ## The row clauses -/

/-- `CrossingRowOk` from the SYN-SENT row facts: the match of the SYN-RECEIVED
row through the generic producer, then the other clauses. -/
theorem crossingRowOk_of
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (extra : CrossingSynSentExtra) : CrossingRowOk := by
  intro M Bf Rn Rw Ow mem laws config key base l h cs at_ row after init inc net bytes decoded sg
    clock x m rowsFinal rel reads rows notBefore due records slot state sent list matched baseClock oldClock
    callTime _ decode segment _ header optionsRep hx route ports harr guard netMatch
    pairNet agreedOk receive _ _ _
  -- The segment.
  obtain ⟨noAck0, noRst0, synSet0, v, room0, positive⟩ := guard
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨spec, -, header', -, -, flags, seqEq, ackEq, windowEq, -, stampsEq, flagSpec, specSeq,
    specAck, specWindow, -, -⟩ := decode_received_ok_spec_facts decode segment
  have xHeader : x.seg.header = spec.header := header.symm.trans header'
  have noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false := by rw [flags]; exact noAck0
  have noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [flags]; exact noRst0
  have synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true := by rw [flags]; exact synSet0
  have wireAck : x.seg.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : x.seg.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : x.seg.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
  have wireEce : x.seg.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact wire_bit sg.flags arrive.ECE 6 (by simp [arrive.ECE])
  have wireCwr : x.seg.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact wire_bit sg.flags arrive.CWR 7 (by simp [arrive.CWR])
  have hackf : x.seg.header.flags.ack = false := wireAck.trans noAck
  have hsynf : x.seg.header.flags.syn = true := wireSyn.trans synSet
  have hsyn : x.seg.isSyn = true := hsynf
  have hinit : x.seg.isInitialSyn = true := by
    simp [Segment.isInitialSyn, hsynf, hackf]
  have hxd := congrArg Rx.d hx
  simp only [crossingRx] at hxd
  have hact : x.d.action = .process := by rw [hxd]
  have htaken : x.taken = true := by unfold Rx.taken; rw [hxd]; rfl
  have hq : x.d.queued = [] := by rw [hxd]
  have hce : x.d.ceHonored = false := by rw [hxd]
  have htsv : x.d.tsVal = decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val := by
    rw [hxd]
  have room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact room0
  -- The SYN-SENT row.
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have := bound.iss_min
  have := bound.iss_le_una
  have := bound.una_le_next
  have := bound.next_le_max
  have := bound.max_lt_limit
  have shiftBound := bound.receive_shift_le
  obtain ⟨rfin0, rbuf0, maxBound, -, early0⟩ := (rows.pre_sync_clean at_ row slot).2.2 state
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  obtain ⟨fx, -⟩ := facts rel reads rows records slot state sent list matched
  obtain ⟨stOff, ecnOff, probeFar, openedActive⟩ := extra rel reads rows records slot state sent list matched
  have fromTw : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw
    · rfl
    · have hs := (rows.reopen_saved_sync at_ row inc
        ⟨slot, (by rw [state]; intro hc; cases hc), (by rw [list]; simp), matched⟩ hf).1
      rw [state] at hs
      cases hs
  -- The native run.
  obtain ⟨after', arrival', stateAfter, -, -, -, nowAfter, -, -, -, -, issAfter, unaAfter,
      maxAfter, finAfter, nextAfter, windowAfter, maxWindowAfter, wl1After, wl2After, irsAfter,
      rnextAfter, edgeAfter, urgentAfter, rfinAfter, rtAfter, -, -, ackTimerAfter, -, -, rbufAfter,
      earlyAfter⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound
  rw [harr] at arrival'
  obtain rfl := (Prod.mk.inj (ok_inj arrival')).2
  have hrow := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row clock oldClock decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound after harr
  obtain ⟨hoffN, honN, hlasN, hkarnN, hkactN, hkoffN, htsN, hecnAN, hecnSN, hkonN⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after
      harr
  obtain ⟨rmssN, scaleN, smssN, stampsN, unackN, urgN, efinN, ecnN, sackN⟩ :=
    crossing_more_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after
      harr
  have hsame : ∀ p, p ∉ TcpLayerTopHandshakeSynSentCrossingRowOk.crossingChanged → p.Same row after :=
    hrow
  have sameOf : ∀ p, p ∉ TcpLayerTopHandshakeSynSentCrossingRowOk.crossingChanged →
      p.Same row after := hsame
  have hecnState := sameOf .ecnState (by decide)
  have hretrans := sameOf .retransState (by decide)
  have hrxAck := sameOf .rxAckWindow (by decide)
  have hsendCold := sameOf .sendColdTs (by decide)
  simp only [Part.Same] at hecnState hretrans hrxAck hsendCold
  have hidle : after.idle = row.idle := sameOf .idle (by decide)
  have hpa : after.probe_answered = row.probe_answered := sameOf .probeAnswered (by decide)
  have houts : after.outstanding_since = row.outstanding_since :=
    sameOf .outstandingSince (by decide)
  have hrtt : after.rtt = row.rtt := sameOf .rtt (by decide)
  have hbuf : after.send_buffer = row.send_buffer := sameOf .sendBuffer (by decide)
  have hopen : after.opened = row.opened := sameOf .opened (by decide)
  have htw : after.reopen.from_tw = row.reopen.from_tw := sameOf .reopenFromTw (by decide)
  -- The log before the arrival.
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨net0, hnet0, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  rw [pairNet] at hnet0
  obtain rfl := Option.some.inj hnet0
  have eventsOld := traceOld.events_ok
  have noProc : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have noProcE : NoProc (proj (entries inc.log)) := noProc
  have oursNe : ourSyns inc.proto ≠ [] := by
    intro syns
    have ph := phaseEq
    unfold phase at ph
    rw [syns] at ph
    split at ph
    · cases ph
    · split at ph
      · cases ph
      · simp at ph
  obtain ⟨lastSyn, hlast⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr oursNe)
  have oursInit : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true :=
    fun o member => TcpLayerTopHandshakeSynSentCrossingArrive.ourSyns_initial_of_noProc _ _ _ _
      eventsOld noProc o member
  have hactOpen : x.d.activeOpen = true := by
    rw [congrArg Rx.d hx]
    rfl
  have hpass : passiveOpen (inc.proto ++ [.received x]) = false := by
    unfold passiveOpen peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      noPeer
    simp [Event.rx?, hnpNone, hsyn, hact, hactOpen]
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have hfin0 : ourFinSeq inc.proto = none :=
    TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none matched state sent maxBound una
      traceOld
  have hnotSent : ∀ at', row.send.fin ≠ conn.Fin.Sent at' := by
    intro at' hsentFin
    have h := ((matched.fin_sent_iff fourTuple).1 at' hsentFin)
    rw [hfin0] at h
    cases h
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProcE
  have hnoCong := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_take_none_of_noProc traceOld noProcE
  have hsa0 := TcpLayerTopHandshakeSynSentEstNoProc.sentAcks_nil_of_noProc _ _ _ _ eventsOld noProc
    inc.agreed
  have hs : TcpLayerTopHandshakeSynSentEstFields.SynSentSnd row inc :=
    TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matched state sent maxBound una
  -- The log after the arrival.
  let net' := TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)
  let a' : Agreed := crossingAgreed decoded.options.mss net'.version after
  have hest : established a' (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakeSynSentCrossingFields.not_established_crossing hs noProc hact hackf hinit
  have hrcv := TcpLayerTopHandshakeSynSentCrossingFields.receiveState_crossing (a' := a') noProc
    hlast htaken hq hest
  have hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none := rcvUpOffset_crossing noProc hest hfin0
  have hostTimes : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := rel.clock_inv.host_time_le e member te recorded
    rw [callTime]
    exact Nat.le_trans before baseClock
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matched.in_names inc
      incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx reads matched.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
    omega
  have hloc : ∀ n, network inc.pair = some n → m.localAddress = n.localAddress := by
    intro n hn
    rw [ports.2.2]
    unfold network at hn
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hn
    · subst hn; rfl
    · subst hn; rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      a' (entries inc.log) x := by
    rw [hx]
    simp [ChallengeArrivalOk, crossingRx]
  obtain ⟨htr', hnoNew⟩ := TcpLayerTopHandshakeSynSentSynTrace.endpointTraceUntimed_crossingSyn (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf config.receive_bytes) key a' _ rfl fx.bytes_zero)
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m traceOld matched.no_pending_obl noPeer
    (Or.inl phaseEq)
    matched.not_ended matched.not_awaiting_rst matched.not_pending_abort matched.no_abort_call
    flightBound entryTimes hact hactOpen challenge hinit (hloc _ pairNet) route hports
    (fun cap hcap => by simp [tcpLocalConfigOf] at hcap) agreedOk receive
  have hproj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
    have e := crossingInc_proto inc a' x m
    have e2 : (crossingInc inc a' x m).proto = proj (entries inc.log ++ [Entry.received x m]) := by
      show proj (entries (crossingInc inc a' x m).log) = _
      rw [crossingInc_entries]
    rw [e2] at e
    exact e
  have hv := htr'.2.2.2.2.1
  rw [hproj] at hv
  -- The new row against the new log.
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hseqb : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hackb : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hirs : x.seg.header.seq = UInt32.ofNat after.recv.irs.val := by
    show x.seg.header.seq = UInt32.ofNat after.incarnation.recv.irs.val
    rw [xHeader, specSeq, irsAfter, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hwl1 : x.seg.header.seq = UInt32.ofNat after.send.wl1.val := by
    show x.seg.header.seq = UInt32.ofNat after.incarnation.send.wl1.val
    rw [xHeader, specSeq, wl1After, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hwl2 : x.seg.header.ack = UInt32.ofNat after.send.wl2.val := by
    show x.seg.header.ack = UInt32.ofNat after.incarnation.send.wl2.val
    rw [xHeader, specAck, wl2After, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hrnext : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [rnextAfter, irsAfter]
  have hnextU : UInt32.ofNat after.recv.next.val = x.seg.header.seq + 1 := by
    show UInt32.ofNat after.incarnation.recv.next.val = _
    rw [rnextAfter, xHeader, specSeq, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]
    omega
  have hwinN : x.seg.header.window.toNat = sg.window.val := by
    rw [xHeader, specWindow, UInt16.toNat_ofNat']
    have := sg.window.hBounds
    simp only [UScalar.size_def, UScalarTy.U16_numBits_eq] at this
    omega
  have hwin : peerWindow x.seg 0 = after.send.window.val := by
    unfold peerWindow
    simp only [hsyn, ↓reduceIte]
    rw [hwinN]
    exact windowAfter.symm
  have hmw : peerWindow x.seg 0 = after.send.max_window.val := by
    unfold peerWindow
    simp only [hsyn, ↓reduceIte]
    rw [hwinN]
    exact maxWindowAfter.symm
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [efinN, fx.early_far]; unfold seq.FAR; rfl
    have hed : after.recv.edge.val < 17179869184 := by
      show after.incarnation.recv.edge.val < _
      rw [edgeAfter, rnextAfter, hcyc]
      omega
    unfold keptPeerFin
    split
    · rename_i hc
      exfalso
      obtain ⟨-, -, h3⟩ := hc
      omega
    · rfl
  have hends : after.ends = row.ends := sameOf .ends (by decide)
  have hsm : after.agreed.send_mss.val ≤
      min a'.sendMss (match after.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match after.agreed.stamps with | .On => 12 | .Off => 0) := by
    have ha : a'.sendMss = TcpLayerTier1.peerSendMss row.incarnation.ends.network
        decoded.options.mss := by
      show (match decoded.options.mss with
        | none => defaultSendMss net'.version | some mm => mm.val) = _
      cases hmo : decoded.options.mss with
      | none => exact (peerSendMss_default netMatch).symm
      | some mm => rfl
    rw [ha, hends]
    show after.incarnation.agreed.send_mss.val ≤
      min (TcpLayerTier1.peerSendMss row.incarnation.ends.network decoded.options.mss)
        (match row.incarnation.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match after.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [smssN, stampsN]
    have h4 : conn.MSS_V4.val = 1460 := by simp [conn.MSS_V4]
    have h6 : conn.MSS_V6.val = 1220 := by simp [conn.MSS_V6]
    unfold TcpLayerTier1.ownMss
    cases hn : row.incarnation.ends.network <;>
      cases hb : (TcpLayerUser.connSynTimestampOffer row && sg.stamps.isSome) <;>
      simp only [h4, h6, ↓reduceIte, Bool.false_eq_true] <;>
      exact TcpLayerTopHandshakeSynSentEstFields.sub_min_le _ _ _ _
  have hsack : after.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true := by
    have hsp : TcpSegmentRfc.isYes decoded.options.sack_permitted = x.seg.hasSackPermitted :=
      optionsRep.sp
    show after.incarnation.agreed.sack = _ ↔ _
    rw [sackN, ← hsp]
    cases decoded.options.sack_permitted <;>
      simp [TcpLayerTopHandshakeSynSentEstFacts.sackOf, TcpSegmentRfc.isYes]
  have hscale : after.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false := by
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    show after.incarnation.agreed.scaling = _ ↔ _
    rw [scaleN]
    cases hws : decoded.options.window_scale with
    | none =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => simp
      | cons _ _ => rw [hvs] at hw; cases hw
    | some sh =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => rw [hvs] at hw; cases hw
      | cons _ _ => simp
  have hecn : after.agreed.ecn = .On → x.seg.isEcnSetupSyn = true := by
    intro hon
    rcases ecnN hon with h | ⟨he, hc⟩
    · have h' : row.agreed.ecn = .On := h
      rw [ecnOff] at h'
      cases h'
    · simp [Segment.isEcnSetupSyn, hinit, wireEce, wireCwr, he, hc]
  have hstamps : after.agreed.stamps = .On →
      TcpLayerUser.connSynTimestampOffer row = true ∧ (!x.seg.tsValues.isEmpty) = true := by
    intro hon
    have h' : after.incarnation.agreed.stamps = .On := hon
    rw [stampsN] at h'
    cases hb : (TcpLayerUser.connSynTimestampOffer row && sg.stamps.isSome)
    · simp [hb] at h'
    · rw [Bool.and_eq_true] at hb
      obtain ⟨ho, hsome⟩ := hb
      refine ⟨ho, ?_⟩
      have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = x.seg.tsValues.head? :=
        optionsRep.ts
      rw [stampsEq] at hsome
      cases hd : decoded.options.timestamps with
      | none => simp [hd] at hsome
      | some t =>
        rw [hd] at hts
        cases hv : x.seg.tsValues with
        | nil => rw [hv] at hts; cases hts
        | cons _ _ => rfl
  have hshiftX : after.agreed.scaling = .On →
      ∃ sc ∈ x.seg.wsValues, after.agreed.send_shift.val = effectiveShift sc := by
    intro hon
    obtain ⟨sh, hsh, hval⟩ := crossing_shift_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row clock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound state after harr hon
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    rw [hsh] at hw
    cases hvs : x.seg.wsValues with
    | nil => rw [hvs] at hw; cases hw
    | cons h t =>
      rw [hvs] at hw
      simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hw
      refine ⟨h, List.mem_cons_self, ?_⟩
      show after.incarnation.agreed.send_shift.val = _
      rw [hval, ← hw]
      rfl
  have htsX : after.agreed.stamps = .On → x.seg.tsValues ≠ [] := by
    intro hon
    have h := (hstamps hon).2
    intro hv; rw [hv] at h; cases h
  -- The five sync fields.
  let es : List (CallsEv Msg) :=
    [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m]
  have hnowv : after.now.val = clock.val := by rw [nowAfter]
  have hTs := TcpLayerTopHandshakeSynSentCrossingSync.crossing_ts_sync (lwB := bufLaw laws)
    (lwE := runsLaw laws) (l' := l ++ es) (nm := slotRecordId at_ row) (a' := a') (m := m)
    noProc hact hsyn fx.bytes_zero
    (by show after.incarnation.send_cold.ts_bytes.val < _; rw [hsendCold.1]; exact fx.ts_bytes_small)
    (by
      show after.incarnation.send_cold.ts_bytes_at.val ≤ after.now.val
      rw [hsendCold.2, hnowv]
      exact Nat.le_trans fx.ts_bytes_at_le oldClock)
    (by
      intro hon
      obtain ⟨p, hp, hrec, hat⟩ := htsN hon
      refine ⟨p.1, ?_, hrec, by show after.incarnation.recv_cold.ts_recent_at.val = x.t; rw [hat, callTime]⟩
      rw [htsv]
      rw [stampsEq] at hp
      cases hts : decoded.options.timestamps with
      | none => rw [hts] at hp; cases hp
      | some t => rw [hts] at hp; obtain rfl := Option.some.inj hp; rfl)
    hlasN hnextU edgeAfter
  have hEcn := TcpLayerTopHandshakeSynSentCrossingSync.crossing_ecn_sync (l' := l ++ es) (a' := a')
    (m := m) matched state hs noProc hact hackf hsyn hinit hce fx.ece_clear fx.hold_clear
    hecnState.1 hecnState.2.1 hecnState.2.2.1 hecnState.2.2.2 hecnAN
    (fun he hset => by
      unfold Segment.isEcnSetupSyn at hset
      rw [wireEce, wireCwr] at hset
      simp only [Bool.and_eq_true] at hset
      exact hecnSN he hset.1.2 hset.2)
    unaAfter maxAfter finAfter issAfter
  have hAlive := TcpLayerTopHandshakeSynSentCrossingSync.crossing_alive_sync (l' := l ++ es)
    (a' := a') (x := x) (m := m) matched state noProc hact una hidle hoffN
    (fun hi => by
      obtain ⟨h1, h2, h3⟩ := honN hi
      exact ⟨h1, by show after.incarnation.last_heard.val = x.t; rw [h2, callTime],
        by show after.incarnation.keep_alive_from.val = x.t; rw [h3, callTime]⟩)
    hpa
  have hKarn := TcpLayerTopHandshakeSynSentCrossingSync.crossing_karn_sync (l' := l ++ es)
    (a' := a') (x := x) (m := m) matched state noProc unaAfter maxAfter hkarnN hkactN hkoffN stOff hkonN
  have hRetrans := TcpLayerTopHandshakeSynSentCrossingSync.crossing_retrans_sync (l' := l ++ es)
    (a' := a') (x := x) (m := m) matched state hs noProc hact hackf hinit una maxEq unaAfter hretrans.1
    hretrans.2.1 hretrans.2.2 hidle houts probeFar
  have repair := (crossing_congestion_opened
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := clock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound after harr).2.2.2.2.1
  have hrest := TcpLayerTopHandshakeSynSentCrossingFields.crossing_hrest (hnoCong := hnoCong) (l' := l ++ es) (a' := a')
    (m := m) matched state una maxEq hnotSent stateAfter noProc hact hackf hsyn hinit hq hrcv
    fx.no_owed hsa0 hrs hpass hstart hup0 hv hnoNew issAfter unaAfter maxAfter finAfter hbuf
    (nextAfter.trans issAfter.symm) hwin hmw hwl1 hwl2 hirs hrnext urgentAfter
    (rfinAfter.trans rfin0) hkf
    (by show after.incarnation.recv_cold.early_fin = _; rw [efinN, fx.early_far])
    (by show after.recv_buffer.len = _; rw [rbufAfter]; exact rbuf0)
    (by show after.early.len = _; rw [earlyAfter]; exact early0)
    (urgN.trans fx.urgent_clear) (unackN.trans fx.unacked_zero) (ackTimerAfter.trans fx.ack_far)
    hrxAck.1 hrxAck.2 rtAfter hrtt rmssN (hopen.trans openedActive) (htw.trans fromTw) hecn
    hscale hshiftX htsX hsack repair hsm rfl rfl rfl rfl hTs hEcn hAlive hKarn hRetrans hstamps
    (sameOf .offerTs (by decide)) (sameOf .probeAt (by decide))
  -- The kept log reads.
  have hlisten : listens inc.log = false := (matched.live_sync fourTuple).2 state
  have hkept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_fieldKept
    (nm := slotRecordId at_ row) (l := l) (es := es) (a' := a') (x := x) (m := m) noProc hact
    hlisten hfin0
    (Or.inl (TcpLayerTopHandshakeSynSentCrossingSync.crossing_hclose hrcv))
    (TcpLayerTopHandshakeSynSentCrossingFields.crossing_hoff hs noProc hact hackf hinit)
  have hmatch := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_rowMatchesInc
    (inc' := crossingInc inc a' x m) matched state
    stateAfter hsame ⟨rfl, rfl⟩ hkept hrest
  exact TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_procRowOk rows notBefore due slot list
    matched state sent oldClock baseClock noAck noRst synSet room positive harr
    fx.hold_clear (hecnState.2.2.2.trans fx.hold_clear) hmatch

#print axioms crossingRowOk_of

/-- The peer crossing SYN disables scaling only when its decoded Window Scale
option is absent. The native agreement sets the send shift to zero in that case. -/
theorem send_shift_off_after_active_crossing {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for br bm er em { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (state : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent br bm er em { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    after.agreed.scaling = .Off → after.agreed.send_shift.val = 0 := by
  intro off
  have nativeScaling := (TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native
    br bm er em row clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
    state after run).2.1
  have absent : ws = none := by
    cases ws with
    | none => rfl
    | some sh =>
      have on := nativeScaling.mpr rfl
      change after.incarnation.agreed.scaling = .Off at off
      rw [off] at on
      cases on
  obtain ⟨heard, agreed, _, _, _, _, _, -, -, -, -, -, accepted, -, result⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec br bm er em
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
  rw [run] at result
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj result)
  have zero := ((TcpLayerTopHandshakeSynSentCrossingArrive.agree_crossing_parts
    br bm er em _ agreed mss ws seg.stamps sack shift accepted).2.1 absent).1
  change (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup agreed seg.flags then
    ({ agreed.incarnation.agreed with ecn := .On } : conn.Agreed)
    else agreed.incarnation.agreed).send_shift.val = 0
  split <;> exact congrArg UScalar.val zero

#print axioms send_shift_off_after_active_crossing

private theorem crossing_syn_timestamp_offer {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    TcpLayerUser.connSynTimestampOffer after = TcpLayerUser.connSynTimestampOffer row := by
  obtain ⟨heard, agreed, _, _, _, _, _, -, -, -, -, heardOk, agreeOk, -, out⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst synSet room positive hshift
  rw [run] at out
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj out)
  obtain ⟨settings, cold, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRowOk.agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ agreeOk
  have agreedOffer : TcpLayerUser.connSynTimestampOffer agreed =
      TcpLayerUser.connSynTimestampOffer heard := by
    unfold TcpLayerUser.connSynTimestampOffer
    simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps]
    rw [cold, settings]
  have heardOffer : TcpLayerUser.connSynTimestampOffer heard =
      TcpLayerUser.connSynTimestampOffer row := by
    obtain ⟨heard', heardOk', off, on⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { row with now := clock, owes := true } clock
    rw [heardOk] at heardOk'
    obtain rfl := TcpLayerArrive.ok_inj heardOk'
    cases idle : row.incarnation.idle with
    | Off => rw [off idle]; rfl
    | On =>
      obtain ⟨_, eq, -⟩ := on idle
      rw [eq]; rfl
  exact agreedOffer.trans heardOffer

#print axioms crossing_syn_timestamp_offer

private theorem crossing_awaited_fresh_receipt {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore} {nativeStamps : Option (U32 × U32)}
    (matched : RowMatchesInc lwB lwE log nm row inc) (state : row.state = .SynSent)
    (noProc : NoProc inc.proto) (nonempty : ourSyns inc.proto ≠ [])
    (processed : x.d.action = .process) (syn : x.seg.isSyn = true)
    (offset : after.last_ack_sent = after.recv.next)
    (next : after.recv.next.val = after.recv.irs.val + 1)
    (empty : ∀ t, bytesSent inc.proto t = 0)
    (small : after.send_cold.ts_bytes.val < 2147483648)
    (clock : after.send_cold.ts_bytes_at.val ≤ after.now.val)
    (offer : TcpLayerUser.connSynTimestampOffer after = TcpLayerUser.connSynTimestampOffer row)
    (stamps : after.agreed.stamps =
      if TcpLayerUser.connSynTimestampOffer row && nativeStamps.isSome then .On else .Off)
    (stamp : x.d.tsVal = nativeStamps.map (fun ts => UInt32.ofNat ts.1.val))
    (off : after.agreed.stamps = .Off) (offerOn : TcpLayerUser.connSynTimestampOffer after = true) :
    after.last_ack_sent = after.recv.next ∧ after.recv.next.val = after.recv.irs.val + 1 ∧
    (∀ t, bytesSent (crossingInc inc a x more).proto t = 0) ∧
    after.send_cold.ts_bytes.val < 2147483648 ∧ after.send_cold.ts_bytes_at.val ≤ after.now.val ∧
    tsState (crossingInc inc a x more).agreed (crossingInc inc a x more).proto = none ∧
    (ourSyns (crossingInc inc a x more).proto).any (fun s => !s.tsValues.isEmpty) = true := by
  have enabled : TcpLayerUser.connSynTimestampOffer row = true := offer.symm.trans offerOn
  have missing : nativeStamps = none := by
    rw [stamps, enabled] at off
    cases nativeStamps with
    | none => rfl
    | some ts => simp at off
  refine ⟨offset, next, ?_, small, clock, ?_, ?_⟩
  · intro t
    rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]
    exact empty t
  · rw [crossingInc_proto, TcpLayerTopHandshakeSynSentEstFields.tsState_synAck noProc processed syn]
    simp [tsInitFrom, stamp, missing]
  · rw [crossingInc_proto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.any_eq_true.mpr ⟨s, hs, (matched.syn_sent_syns state s hs).2.1.trans enabled⟩

#print axioms crossing_awaited_fresh_receipt

theorem selected_crossing_awaited_reads {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {v clock : U64}
    (matched : RowMatchesInc lwB lwE log nm row inc) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (fresh : TcpLayerTopRowReads.SynSentFresh row inc) (noProc : NoProc inc.proto)
    (oursInitial : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true)
    (oldClock : row.now.val ≤ clock.val)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (header : TcpSegmentRfc.hdrOf decoded.fields = x.seg.header)
    (hx : x = TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx { row with now := clock }
      x.t x.bytes x.arrival (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : row.agreed.receive_shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift =
        ok (.None, after)) :
    TcpLayerTopRowReads.AwaitedFresh after (crossingInc inc a x more) ∧
      TcpLayerTopRowReads.AwaitedOpen after (crossingInc inc a x more) ∧
      TcpLayerTopRowReads.AwaitedQuiet after (crossingInc inc a x more) := by
  obtain ⟨spec, -, hdr, -, -, -, -, -, -, -, stampShape, flags, -⟩ :=
    TcpLayerTopCloseArriveCommon.decode_received_ok_spec_facts decode segment
  have headerRead : x.seg.header = spec.header := header.symm.trans hdr
  have syn : x.seg.isSyn = true := by
    change x.seg.header.flags.syn = true
    rw [headerRead, flags]
    exact (TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))).trans synSet
  have ack : x.seg.header.flags.ack = false := by
    rw [headerRead, flags]
    exact (TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))).trans noAck
  have initial : x.seg.isInitialSyn = true := by
    simp [Segment.isInitialSyn, show x.seg.header.flags.syn = true from syn, ack]
  have processed : x.d.action = .process := by
    rw [congrArg Rx.d hx]
    rfl
  have stampRead : x.d.tsVal = sg.stamps.map (fun t => UInt32.ofNat t.1.val) := by
    rw [congrArg Rx.d hx, stampShape, Option.map_map]
    rfl
  obtain ⟨after', nativeRun, -, -, -, -, nowRead, -, -, -, -, -, -, -, -, -, -, -, -, -,
    irsRead, nextRead, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet
      room positive shiftBound
  rw [run] at nativeRun
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  have cold := kept .sendColdTs (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at cold
  obtain ⟨-, -, ackOffset, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native bR bM eR eM row clock
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  obtain ⟨-, -, -, stamps, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native bR bM eR eM row clock
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  have offer := crossing_syn_timestamp_offer bR bM eR eM row clock decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
    v noAck noRst synSet room positive shiftBound after run
  have nonempty : ourSyns inc.proto ≠ [] := by
    intro hs
    have ph := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    unfold phase at ph
    rw [hs] at ph
    split at ph
    · cases ph
    · split at ph
      · cases ph
      · simp at ph
  have next : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [irsRead, nextRead]
  have small : after.send_cold.ts_bytes.val < 2147483648 := by
    show after.incarnation.send_cold.ts_bytes.val < _
    rw [cold.1]
    exact fresh.ts_bytes_small
  have stampClock : after.send_cold.ts_bytes_at.val ≤ after.now.val := by
    show after.incarnation.send_cold.ts_bytes_at.val ≤ after.now.val
    rw [cold.2, nowRead]
    exact Nat.le_trans fresh.ts_bytes_at_le oldClock
  have shift := send_shift_off_after_active_crossing bR bM eR eM row clock
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  have ece := kept .ecnState (by decide)
  simp only [Part.Same] at ece
  have hactive : passiveOpen (crossingInc inc a x more).proto = false := by
    have hactOpen : x.d.activeOpen = true := by
      rw [congrArg Rx.d hx]
      rfl
    rw [crossingInc_proto]
    unfold passiveOpen peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc noProc
    simp [Event.rx?, hnpNone, syn, processed, hactOpen]
  refine ⟨?_, TcpLayerTopRowReadsAwaited.awaitedOpen_of_crossing noProc
    (crossingInc_proto inc a x more) hactive initial oursInitial nonempty shift,
    TcpLayerTopHandshakeSynRecvCrossingRowArm.awaitedQuiet_of_crossing matched state fresh
      (crossingInc_proto inc a x more) ece.1⟩
  intro _ _ _ off offerOn
  exact crossing_awaited_fresh_receipt matched state noProc nonempty processed syn ackOffset next
    fresh.bytes_zero small stampClock offer stamps stampRead off offerOn

#print axioms selected_crossing_awaited_reads

theorem effProbeAny_crossing (a : Agreed) {p : List Event} {x : Rx}
    (hnp : NoProc p) :
    TcpLayerTopRowReads.effProbeAny a p = false ∧
      TcpLayerTopRowReads.effProbeAny a (p ++ [.received x]) = false := by
  have before : ∀ pe ∈ withPrefix p, (match pe.2 with
      | .sent t => isEffProbe a pe.1 t.seg
      | _ => false) = false := by
    rintro ⟨q, e⟩ mem
    have hnq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_fst_of_mem_withPrefix hnp mem
    cases e <;> simp [isEffProbe, adoptedZero, effectiveWindow,
      (TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc a q hnq).1]
  have h : TcpLayerTopRowReads.effProbeAny a p = false := by
    unfold TcpLayerTopRowReads.effProbeAny
    exact List.any_eq_false.mpr (fun pe hm hit => Bool.noConfusion ((before pe hm).symm.trans hit))
  refine ⟨h, ?_⟩
  unfold TcpLayerTopRowReads.effProbeAny at h ⊢
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append, h]
  rfl

/-- The selected bare SYN preserves the challenge counter and the native probe
mark, and can enable agreed ECN only if the row had ECN enabled. -/
private theorem crossing_read_frames {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (bytes : Slice U8)
    (v : U64) (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : row.agreed.receive_shift.val ≤ 14)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (ecnOff : row.agreed.ecn = .Off) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
       sg bytes row.agreed.receive_shift = ok (.None, after)) :
    after.challenge = row.challenge ∧ after.retrans.probe_seen = row.retrans.probe_seen ∧
      after.send_cold.crossing = .Awaited ∧ (after.agreed.ecn = .On → row.ecn.enabled = .On) := by
  obtain ⟨c1, c2, nxtIrs, nxt, _, _, _, _, _, _, _, heard, agree, _, arrival⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack sg bytes row.agreed.receive_shift v
      noAck noRst synSet room positive shiftBound
  rw [run] at arrival
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj arrival)
  obtain ⟨d, heard', idleOff, idleOn⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [heard] at heard'
  obtain rfl := ok_inj heard'
  have frame : c1.challenge = row.challenge ∧ c1.retrans.probe_seen = row.retrans.probe_seen ∧
      c1.send = row.send ∧ c1.agreed.ecn = row.agreed.ecn ∧
      c1.ecn.enabled = row.ecn.enabled ∧ c1.state = row.state := by
    cases hd : row.incarnation.idle
    · rw [idleOff hd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨tm, shape, -⟩ := idleOn hd
      rw [shape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, shape, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _
      mss ws sg.stamps sack row.agreed.receive_shift c2 _
      (by show c1.state = _; rw [frame.2.2.2.2.2, state]) rfl agree
  have c2Ecn : c2.agreed.ecn = row.agreed.ecn := by rw [shape]; exact frame.2.2.2.1
  have c2Enabled : c2.ecn.enabled = row.ecn.enabled := by rw [shape]; exact frame.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shape]; exact frame.1
  · rw [shape]; exact frame.2.1
  · change (if c2.send.iss < c2.send.max then conn.Crossing.Awaited else .Settled) = .Awaited
    rw [shape]
    change (if c1.send.iss < c1.send.max then conn.Crossing.Awaited else .Settled) = .Awaited
    rw [frame.2.2.1]
    simp [show row.send.iss < row.send.max from sent]
  · intro on
    change ((if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 sg.flags then
      { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed) : conn.Agreed).ecn = .On at on
    by_cases setup : TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 sg.flags = true
    · simp only [TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup,
        Bool.and_eq_true] at setup
      have enabled := setup.1.1
      change (match c2.ecn.enabled with | .On => true | .Off => false) = true at enabled
      rw [c2Enabled] at enabled
      cases he : row.ecn.enabled <;> simp [he] at enabled ⊢
    · simp only [setup, ↓reduceIte] at on
      change c2.agreed.ecn = .On at on
      rw [c2Ecn, ecnOff] at on
      cases on

/-- With no segment processed, the timer-resent observer reads nothing the
agreed options set. -/
theorem timerResentPosition_noProc (a a' : Agreed) (tr : List (Entry Msg))
    (h : NoProc (proj tr)) (y : UInt32) :
    timerResentPosition a tr y = timerResentPosition a' tr y := by
  unfold timerResentPosition
  apply List.foldl_rel (r := Eq) rfl
  intro pe hpe c c' hc
  subst hc
  obtain ⟨pre, e⟩ := pe
  have hnp : NoProc (proj pre) := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes h hpe
  cases e <;> first
    | rfl
    | simp only [zeroWindowRegime,
        TcpLayerTopHandshakeSynSentAgreedRttFns.earliestOutstanding_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.adoptedZero_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a a' _ hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.retransmits_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.acksNew_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.sndState_snoc_noProc a a' hnp]

/-- **The timer-resent record across a crossing `<SYN>`.** The log has processed
no segment, so the new agreed options change no reading of it; the SYN carries
no ACK, so it moves no outstanding position and keeps the timeout bit; the row
keeps its send variables and frontier, and a timeout recovery of our SYN stays
in force (`arrive_syn_sent`). -/
theorem resentSync_crossing {B E : Type} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    (h : TcpLayerTopRowRecovery.ResentSync row inc) (four : HasFourTuple row.state)
    (noProc : NoProc inc.proto)
    (iss : after.send.iss = row.send.iss) (una : after.send.una = row.send.una)
    (smax : after.send.max = row.send.max)
    (resentEnd : after.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (recovery : after.congestion.recovery = .Timeout ↔ row.congestion.recovery = .Timeout)
    (hout : ∀ y, outstanding (sndState a (inc.proto ++ [.received x])) y =
      outstanding (sndState inc.agreed inc.proto) y)
    (noAck : acksNew a inc.proto x = false) :
    TcpLayerTopRowRecovery.ResentSync after (crossingInc inc a x more) := by
  let prior : Inc Msg := { inc with agreed := a }
  have priorLog : entries prior.log = entries inc.log := rfl
  have priorAgreed : prior.agreed = a := rfl
  have sendState : sndState a inc.proto = sndState inc.agreed inc.proto :=
    TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a inc.agreed inc.proto noProc
  have sameOutstanding (y : UInt32) :
      outstanding (sndState a inc.proto) y = outstanding (sndState inc.agreed inc.proto) y :=
    congrArg (fun state => outstanding state y) sendState
  have nextOutstanding (y : UInt32) :
      outstanding (sndState a (inc.proto ++ [.received x])) y =
        outstanding (sndState a inc.proto) y :=
    (hout y).trans (sameOutstanding y).symm
  have hprior : TcpLayerTopRowRecovery.ResentSync row prior :=
    h.of_same id rfl rfl rfl rfl rfl
      (fun y => timerResentPosition_noProc a inc.agreed (entries inc.log) noProc y)
      sameOutstanding
  refine hprior.received_same (inc' := crossingInc inc a x more) (x := x) (m := more)
    (es := []) (fun _ => four) iss una smax resentEnd recovery rfl ?_ ?_ ?_ ?_ ?_
  · rw [crossingInc_entries, List.append_nil, priorLog]
  · intro y
    rw [List.append_nil]
  · rw [List.append_nil]
  · intro y
    rw [priorAgreed, priorLog]
    exact nextOutstanding y
  · rw [priorAgreed, priorLog]
    exact noAck

/-- The recovery state across a crossing `<SYN>`: timeout recovery exactly when
the SYN-SENT row was in it. -/
theorem crossing_recovery_timeout_iff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.congestion.recovery = .Timeout ↔ c.congestion.recovery = .Timeout := by
  rw [(crossing_congestion_opened bR bM eR eM c mss ws sack_perm seg bytes shift v noAck noRst
    synSet room positive hshift after run).2.1]
  show (match c.incarnation.congestion.recovery with
    | .Timeout => (.Timeout : congestion.Recovery) | _ => .None) = .Timeout ↔
      c.incarnation.congestion.recovery = .Timeout
  cases c.incarnation.congestion.recovery <;> simp

/-- Read all post-crossing fields from the selected bare SYN and its native row. -/
theorem selected_crossing_row_reads {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {v clock : U64}
    (matched : RowMatchesInc lwB lwE log nm row inc) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (old : TcpLayerTopRowReads.RowReads row inc)
    (maxEq : row.send.max.val = row.send.iss.val + 1)
    (unaIss : row.send.una = row.send.iss)
    (notReopened : row.reopen.from_tw = false) (noProc : NoProc inc.proto)
    (noFin : ourFinSeq inc.proto = none)
    (oursInitial : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true)
    (resent : 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
      row.congestion.recovery = .Timeout)
    (oldClock : row.now.val ≤ clock.val)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (header : TcpSegmentRfc.hdrOf decoded.fields = x.seg.header)
    (hx : x = TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx { row with now := clock }
      x.t x.bytes x.arrival (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : row.agreed.receive_shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift =
        ok (.None, after)) :
    TcpLayerTopRowReads.RowReads after (crossingInc inc a x more) := by
  have fresh := old.syn_sent state
  have seeds := selected_crossing_awaited_reads (a := a) (more := more)
    matched state sent fresh noProc oursInitial
    oldClock decode segment header hx noAck noRst synSet room positive shiftBound run
  obtain ⟨spec, -, hdr, _, _, _, _, _, _, _, _, flags, wireSeq, -⟩ :=
    TcpLayerTopCloseArriveCommon.decode_received_ok_spec_facts decode segment
  have headerRead : x.seg.header = spec.header := header.symm.trans hdr
  have syn : x.seg.isSyn = true := by
    change x.seg.header.flags.syn = true
    rw [headerRead, flags]
    exact (ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))).trans synSet
  have ack : x.seg.header.flags.ack = false := by
    rw [headerRead, flags]
    exact (ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))).trans noAck
  have initial : x.seg.isInitialSyn = true := by
    simp [Segment.isInitialSyn, show x.seg.header.flags.syn = true from syn, ack]
  have processed : x.d.action = .process := by rw [congrArg Rx.d hx]; rfl
  obtain ⟨after', nativeRun, st, -, -, -, nowRead, -, ackOwed, -, -, iss, una, maxRead,
    -, nextRead, -, -, _, _, irs, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet
      room positive shiftBound
  rw [run] at nativeRun
  obtain rfl := (Prod.mk.inj (ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  obtain ⟨challenge, seen, marker, enabled⟩ := crossing_read_frames bR bM eR eM row clock
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes v noAck noRst synSet room positive shiftBound state sent fresh.ecn_off after run
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hmax : after.send.max.val = after.send.iss.val + 1 := by rw [maxRead, iss]; exact maxEq
  have unsent := TcpLayerTopRowReads.unsent_of_not (row := after) (Or.inr (by
    intro he
    have hv := congrArg UScalar.val he
    omega))
  obtain ⟨probesOff, probesOn, -⟩ := TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
    bR bM eR eM row clock decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound state after run
  have probeAnswered : after.probe_answered = row.probe_answered := kept .probeAnswered (by decide)
  have ece := kept .ecnState (by decide)
  simp only [Part.Same] at ece
  have loss := kept .sendColdLoss (by decide)
  simp only [Part.Same] at loss
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock }
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
    row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  -- the crossing SYN keeps SYN-SENT's `early_fin = FAR`: no FIN is kept
  have earlyFar : after.recv_cold.early_fin = seq.FAR := by
    obtain ⟨-, -, -, -, -, -, efinN, -⟩ := crossing_more_native bR bM eR eM row clock
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state
      after run
    exact efinN.trans fresh.early_far
  have noPeerAck : crossingAckSeen (inc.proto ++ [.received x]) = false :=
    TcpProtoSpec.Progress.crossingAckSeen_false_of _ (fun r member hpr => by
      rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.mem_append] at member
      rcases member with oldRx | current
      · exact absurd hpr (noProc r oldRx)
      · obtain rfl := List.mem_singleton.mp current
        exact ack)
  -- the crossing row has sent no SYN,ACK yet: every SYN of ours is an initial SYN
  have noSynAck : (ourSyns (crossingInc inc a x more).proto).any (·.isSynAck) = false := by
    rw [crossingInc_proto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    apply List.any_eq_false.mpr
    intro s hs h
    have hi := oursInitial s hs
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hi
    simp only [Segment.isSynAck, hi.2, Bool.and_false, Bool.false_eq_true] at h
  refine TcpLayerTopRowReads.RowReads.of_states [.SynReceived] (TcpLayerTopRowReads.state_mem_single (show after.state = .SynReceived from st)) ?_
  states_rest
  case first_syn_ack =>
    -- RFC 9293 section 3.10.7.3: the crossing SYN owes the SYN,ACK, and `arrive_syn_sent` sets
    -- `first_syn_ack` Owed when our SYN has gone
    intro _
    have fsa := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_first_syn_ack bR bM eR eM row
      clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
    refine ⟨fun _ _ hlt _ => ?_, fun _ => ⟨(fun e => by cases st.symm.trans e), fun _ _ => noSynAck⟩⟩
    have h1 : after.incarnation.send.iss.val = row.incarnation.send.iss.val := congrArg UScalar.val iss
    have h2 : after.incarnation.send.max.val = row.incarnation.send.max.val :=
      congrArg UScalar.val maxRead
    have hlt' : row.incarnation.send.iss < row.incarnation.send.max := by
      show row.incarnation.send.iss.val < row.incarnation.send.max.val
      have h3 : after.incarnation.send.iss.val < after.incarnation.send.max.val := hlt
      omega
    rw [fsa, ite_eq_left hlt']
  case fin_past_iss =>
    exact TcpLayerTopRowReads.finPastIss_of_same old.fin_past_iss (fun _ => four) (kept .sendFin (by decide)) iss maxRead
  case mss_pos =>
    exact fun _ => crossing_mssPos bR bM eR eM row clock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      v noAck noRst synSet room positive shiftBound state after run
  case iss_guard =>
    exact crossing_issGuard bR bM eR eM row clock oldClock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      v noAck noRst synSet room positive shiftBound state after run old
  case fast_recover_lt_ru =>
    exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case timer_resend_cursor =>
    intro _ t
    have resendKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resend bR bM eR eM row
      clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
    have oldT : row.congestion.recovery = .Timeout := by
      rw [opened.2.1] at t
      cases hr : row.incarnation.congestion.recovery <;> simp [hr] at t ⊢
    refine ⟨by rw [resendKept]; exact (old.timer_resend_cursor four oldT).1, fun _ => ?_⟩
    change after.incarnation.send.next.val ≤ max after.incarnation.send.una.val _
    rw [nextRead, una]
    exact Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val unaIss.symm)) (Nat.le_max_left _ _)
  case fast_una_le =>
    exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case cwnd_le_largest =>
    exact TcpLayerTopRowReads.cwndLeLargest_of_iw opened.2.2.1
      (Nat.le_trans opened.2.2.2.2.2.2.1 (by decide))
      (by rw [opened.2.2.2.2.2.1]; decide)
  case cwnd_floor =>
    -- the crossing opens ssthresh at the largest window and cwnd at least SMSS; SND.UNA and the
    -- probe position are kept
    intro _
    obtain ⟨-, -, ord0⟩ := old.cwnd_floor four
    refine ⟨?_, fun _ => opened.2.2.2.2.2.2.2.2, ?_⟩
    · rw [opened.2.2.2.2.2.1]; have := opened.2.2.2.2.2.2.1; omega
    · rw [TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_probe_at bR bM eR eM row clock
        oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run, una, iss]
      exact ord0
  case ka_off_probes =>
    intro _ off
    cases hid : row.idle
    · have ka : after.keep_alive_ms = row.keep_alive_ms := kept .keepAliveMs (by decide)
      change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]
      exact old.ka_off_probes four (ka.symm.trans off)
    · exact (probesOn hid).1
  case ecn_off_quiet =>
    exact TcpLayerTopRowReads.ecnOffQuiet_of_clear (ece.1.trans fresh.ece_clear)
  case ecn_may_mark =>
    intro _ _ _ on
    have hen := enabled on
    have allSetup : ∀ s ∈ ourSyns inc.proto, s.isEcnSetup = true := by
      intro s h
      simpa [hen] using (matched.syn_sent_syns state s h).2.2.1
    have oursNe : ourSyns inc.proto ≠ [] := by
      intro empty
      have ph := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
      simp [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_noProc _ noProc, empty] at ph
    have ourSetup : (txs inc.proto).any (·.seg.isEcnSetup) = true := by
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ oursNe
      have hset := allSetup s hs
      unfold ourSyns at hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
      exact List.any_eq_true.mpr ⟨t, ht, hset⟩
    have noOurNonSetup : (txs inc.proto).any (·.seg.isNonEcnSetup) = false := by
      apply List.any_eq_false.mpr
      intro t ht
      by_cases hs : t.seg.isSyn = true
      · have hm : t.seg ∈ ourSyns inc.proto := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hs⟩
        simp [Segment.isNonEcnSetup, allSetup t.seg hm]
      · simp [Segment.isNonEcnSetup, Bool.eq_false_iff.mpr hs]
    have native := crossing_more_native bR bM eR eM row clock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes
      row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
    have bits := native.2.2.2.2.2.2.2.1 on
    rcases bits with oldOn | ⟨hece, hcwr⟩
    · rw [fresh.ecn_off] at oldOn
      cases oldOn
    have wireEce : x.seg.header.flags.ece = true := by
      rw [headerRead, flags]
      exact (wire_bit sg.flags arrive.ECE 6 (by simp [arrive.ECE])).trans hece
    have wireCwr : x.seg.header.flags.cwr = true := by
      rw [headerRead, flags]
      exact (wire_bit sg.flags arrive.CWR 7 (by simp [arrive.CWR])).trans hcwr
    have peerSetup : x.seg.isEcnSetup = true := by
      simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, initial, wireEce, wireCwr]
    rw [crossingInc_proto, ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn noProc processed syn]
    have peerNot : x.seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, peerSetup]
    simp [ourSetup, noOurNonSetup, peerSetup, peerNot]
  case challenge_sync =>
    intro _
    obtain ⟨oldWindow, count⟩ := old.challenge_sync four
    rw [challenge]
    refine ⟨by rw [nowRead]; exact oldWindow.trans oldClock, ?_⟩
    intro rb key
    have zeroBound := count rb key
    rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.challengeCountSince_noProc
      _ _ _ _ noProc] at zeroBound
    exact zeroBound.trans (Nat.zero_le _)
  case probe_sync =>
    intro _
    obtain ⟨oldSeen, oldAnswered⟩ := old.probe_sync four
    have same : TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) =
        TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto :=
      (effProbeAny_crossing a (x := x) noProc).2.trans
        (effProbeAny_crossing inc.agreed (x := x) noProc).1.symm
    rw [seen, probeAnswered, crossingInc_proto]
    refine ⟨?_, oldAnswered⟩
    change (row.retrans.probe_seen = true ↔
      TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) = true)
    rw [same]
    exact oldSeen
  case crossing_taken =>
    exact TcpLayerTopRowReads.crossingTaken_of_awaited marker
  case crossing_awaited =>
    exact TcpLayerTopRowReads.crossingAwaited_of_none (by
      rw [crossingInc_proto,
        TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn noProc processed syn]
      simp [Segment.isSynAck, ack]) (by rw [crossingInc_proto]; exact noPeerAck)
  case unsent_wnd =>
    exact unsent.1
  case unsent_crossing =>
    exact unsent.2
  case awaited_syns =>
    have seqRead : x.seg.header.seq = UInt32.ofNat sg.seq.val := by
      rw [headerRead]
      exact wireSeq
    exact TcpLayerTopRowReadsAwaited.awaitedSyns_of_crossing noProc
      (crossingInc_proto inc a x more) processed initial seqRead irs iss maxRead fresh.our_syn
  case reopened_settled =>
    exact TcpLayerTopRowReads.reopenedSettled_of_not_from_tw
      ((kept .reopenFromTw (by decide)).trans notReopened)
  case fin_ack_owed =>
    exact TcpLayerTopRowReads.finAckOwed_of_owed ackOwed
  case awaited_fresh =>
    exact seeds.1
  case synrecv_max =>
    exact TcpLayerTopRowReads.synRecvMaxLe_of_le (by omega)
  case awaited_open =>
    exact seeds.2.1
  case awaited_quiet =>
    exact seeds.2.2
  case syn_unseen =>
    exact fun _ =>
      TcpLayerTopRowSynUnacked.unseen_of_step
        (old.syn_unseen (by rw [state]; exact conn.State.noConfusion)) (fun _ => four)
        (fun same => by rw [← una, ← iss]; exact same)
        (fun probe => by rw [← seen]; exact probe)
  case synack_head =>
    exact fun _ _ => by
      change TcpLayerTopRowSynUnacked.SynAckHeadLog a (crossingInc inc a x more).proto
      rw [crossingInc_proto]
      have phaseNew : phase a inc.proto = .synSent :=
        (TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a noProc).symm.trans
          (TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent)
      have owed : owedReplies a (inc.proto ++ [.received x]) = [.synAck] := by
        rw [TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck noProc processed, fresh.no_owed]
        simp [demandedReply, processed, phaseNew, ack]
      intro _
      rw [owed]
      exact ⟨(TcpLayerTopHandshakeSynSentDropSpec.ourFinSeq_snoc_rx x inc.proto).trans noFin,
        rfl, by simp⟩
  case shift_off =>
    exact fun _ _ =>
      send_shift_off_after_active_crossing bR bM eR eM row clock decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  case synack_ack =>
    exact TcpLayerTopRowReads.synAckAck_of_ack ackOwed
  case seat_reads =>
    exact TcpLayerTopRowReads.seatReads_of_sent (by
      intro he
      have hv := congrArg UScalar.val he
      omega)
  case isn_due_passive =>
    exact TcpLayerTopRowReads.isnDuePassive_of_sent (by
      intro he
      have hv := congrArg UScalar.val he
      omega)
  case syn_recv_unheld =>
    -- the crossing keeps SYN-SENT's clear ECN hold
    exact fun _ => by
      have ecnKept : after.ecn.timer_hold = row.ecn.timer_hold := (kept .ecnState (by decide)).2.2.2
      rw [ecnKept]; exact fresh.hold_clear
  case syn_timers_quiet =>
    -- the crossing keeps SYN-SENT's delayed-ACK and persist deadlines; `heard` keeps or
    -- zeroes the probes
    intro _
    obtain ⟨ack0, per0, prb0⟩ := old.syn_timers_quiet (Or.inl state)
    have ackKept : after.timers.ack = row.timers.ack := kept .timersAck (by decide)
    have perKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_persist bR bM eR eM row
      clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
    refine ⟨ackKept.trans ack0, perKept.trans per0, ?_⟩
    cases hid : row.idle
    · change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]; exact prb0
    · exact (probesOn hid).1
  case syn_recv_fresh =>
    exact TcpLayerTopRowReads.synRecvFresh_of_cong
      { mss_eq := opened.1
        not_fast := by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide
        prev_loss_zero := loss.2.2.2.2.2.2.trans fresh.prev_loss_zero
        iw_cap := opened.2.2.1
        early_far := earlyFar
        recover_unsent := by
          intro he
          have hv := congrArg UScalar.val he
          omega }
  case rto_armed =>
    exact fun _ hold lt => by
      have ecnKept : after.ecn.ece_owed = row.ecn.ece_owed ∧
          after.ecn.cwr_owed = row.ecn.cwr_owed ∧
          after.ecn.reduced_until = row.ecn.reduced_until ∧
          after.ecn.timer_hold = row.ecn.timer_hold := kept .ecnState (by decide)
      have unaKept : after.send.una = row.send.una := kept .sendUna (by decide)
      have maxKept : after.send.max = row.send.max := kept .sendMax (by decide)
      have rtKept : after.timers.retransmit = row.timers.retransmit :=
        kept .timersRetransmit (by decide)
      have rttKept : after.rtt = row.rtt := kept .rtt (by decide)
      have nowKept : row.now.val ≤ after.now.val := kept .now (by decide)
      rw [ecnKept.2.2.2] at hold
      rw [unaKept, maxKept] at lt
      exact TcpLayerTopRowReads.rtoDisj_of_same rtKept (congrArg (·.rto) rttKept) nowKept
        (old.rto_armed four hold lt)
  case syn_recv_lost =>
    exact fun _ => by
      -- RFC 5681 section 3.1: a lost SYN is our initial SYN resent, after which `agree` opens
      -- at one SMSS
      refine ⟨fun ha => (by rw [noSynAck] at ha; cases ha), fun hl => ?_⟩
      rw [noSynAck] at hl
      have hl' : synLost (crossingInc inc a x more).proto = true := by
        rcases hl with h | ⟨_, h⟩
        · exact h
        · cases h
      rw [crossingInc_proto] at hl'
      exact opened.2.2.2.1 state
        (resent (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc oursInitial hl'))

#print axioms selected_crossing_row_reads

/-- The crossing SYN acknowledges nothing and retains the flight and its timer history,
including any origin set before the first physical handoff. -/
theorem crossing_retry_log {B E : Type} {row : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    (send : TcpLayerTopHandshakeSynSentEstFields.SynSentSnd row inc)
    (noProc : NoProc inc.proto)
    (action : x.d.action = .process) (noAck : x.seg.header.flags.ack = false)
    (initial : x.seg.isInitialSyn = true) :
    let y := UInt32.ofNat row.send.iss.val
    let after := crossingInc inc a x more
    earliestRtoPosition after.agreed (entries after.log) = some y ∧
    ordinaryRtoStallSince after.agreed (entries after.log) y =
      ordinaryRtoStallSince inc.agreed (entries inc.log) y ∧
    retransmissionTimeouts after.agreed (entries after.log) y =
      retransmissionTimeouts inc.agreed (entries inc.log) y ∧
    rtoRecoveryPoint after.agreed (entries after.log) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
  let tr := entries inc.log
  let y := UInt32.ofNat row.send.iss.val
  change NoProc (proj tr) at noProc
  have prior := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ noProc
  change sndState inc.agreed inc.proto = sndState a inc.proto at prior
  have subsequent := TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc
    (a' := a) send noProc action noAck initial
  have apart : UInt32.ofNat row.send.iss.val ≠ UInt32.ofNat row.send.iss.val + 1 := by
    intro eq
    have values := congrArg UInt32.toNat eq
    simp only [UInt32.toNat_add, UInt32.toNat_one, Nat.reducePow] at values
    have small := (UInt32.toNat_lt (UInt32.ofNat row.send.iss.val))
    omega
  have protoAfter : proj (tr ++ [.received x more]) = inc.proto ++ [.received x] := by
    rw [TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
    rfl
  have earliestBefore : earliestOutstanding a (proj tr) = some y := by
    change earliestOutstanding a inc.proto = some y
    simp [earliestOutstanding, ← prior, send.iss, send.una, send.nxt, apart, y]
  have earliestAfter : earliestOutstanding a (proj (tr ++ [.received x more])) = some y := by
    rw [protoAfter]
    simp [earliestOutstanding, subsequent, send.iss, send.una, send.nxt, apart, y]
  have deferred : deferredRtoOrigin a (tr ++ [.received x more]) = deferredRtoOrigin a tr := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [earliestBefore, earliestAfter, noAck]
  have position : earliestRtoPosition a (tr ++ [.received x more]) = some y := by
    simp [earliestRtoPosition, earliestAfter]
  have una : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una := by
    change (sndState a (inc.proto ++ [.received x])).una = (sndState a inc.proto).una
    rw [subsequent, ← prior]
  have outstandingAfter : outstanding (sndState a (proj tr ++ [.received x])) y = true :=
    TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding (protoAfter ▸ earliestAfter)
  have noNew : acksNew a (proj tr) x = false := by
    unfold acksNew
    rw [una]
    exact TcpLayerTopHandshakePreEstRxTrace.lt32_self_false _
  simp only [crossingInc_entries, TcpLayerTopHandshakeSynSentCrossingFields.crossingInc_agreed]
  refine ⟨position, ?_, ?_, ?_⟩
  · unfold ordinaryRtoStallSince
    rw [deferred, TcpLayerTopHandshakeSynSentCrossingSync.stalledSince_snoc_crossing
      a tr x more y noAck una outstandingAfter,
      ← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a noProc,
      ← TcpLayerTopHandshakeSynSentAgreedUserTimers.stalledSince_noProc inc.agreed a noProc]
  · change retransmissionTimeouts a (tr ++ [.received x more]) y =
      retransmissionTimeouts inc.agreed tr y
    simpa [retransmissionTimeouts_snoc_received, position, noAck] using
      (TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc
        inc.agreed a noProc y).symm
  · rw [TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, noNew,
      TcpLayerTopHandshakeSynSentAgreedCongFns.rtoRecoveryPoint_eqA a inc.agreed noProc]
    cases rtoRecoveryPoint inc.agreed tr <;> rfl

#print axioms crossing_retry_log

/-- The crossing SYN keeps the last native text-send clock. -/
theorem crossing_last_send_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (bytes : Slice U8)
    (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (state : row.state = .SynSent) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    after.incarnation.last_send = row.incarnation.last_send := by
  obtain ⟨heard, agreed, _, _, _, _, _, _, _, _, _, heardRun, agreeRun, _, result⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
  rw [run] at result
  have afterShape := (Prod.mk.inj (ok_inj result)).2
  have heardState := (TcpLayerArrive.heard_frame bR bM eR eM _ _ _ heardRun).2.1.trans state
  obtain ⟨_, _, _, _, _, _, _, agreeShape, _⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM
      _ mss ws seg.stamps sack shift agreed _ (by exact heardState) rfl agreeRun
  obtain ⟨c, heardResult, idleOff, idleOn⟩ :=
    TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [heardRun] at heardResult
  obtain rfl := ok_inj heardResult
  calc
    after.incarnation.last_send = heard.incarnation.last_send := by rw [afterShape, agreeShape]
    _ = row.incarnation.last_send := by
      cases idle : row.incarnation.idle with
      | Off => rw [idleOff idle]
      | On => obtain ⟨_, shape, _⟩ := idleOn idle; rw [shape]

#print axioms crossing_last_send_native

/-- Reinterpreting a pre-handshake history under the negotiated agreement and
appending its crossing SYN leaves the NewReno recovery end in the log. -/
theorem crossing_newreno_log {B E : Type} {row : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    (send : TcpLayerTopHandshakeSynSentEstFields.SynSentSnd row inc)
    (noProc : NoProc inc.proto)
    (action : x.d.action = .process) (noAck : x.seg.header.flags.ack = false)
    (initial : x.seg.isInitialSyn = true) :
    newRenoRecoveryEnd a (entries (crossingInc inc a x more).log) =
      newRenoRecoveryEnd inc.agreed (entries inc.log) := by
  let tr := entries inc.log
  change NoProc (proj tr) at noProc
  have deferred : ∀ q : List (Entry Msg), NoProc (proj q) →
      deferredRtoOrigin a q = deferredRtoOrigin inc.agreed q := by
    intro q hq
    unfold deferredRtoOrigin
    apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
    intro previous pe' hm
    obtain ⟨q', e⟩ := pe'
    obtain ⟨b, c⟩ := TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_mem_prefixes hq hm
    cases e <;> simp only [TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA a inc.agreed b,
      TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA a inc.agreed c,
      TcpLayerTopHandshakeSynSentAgreedBase.zeroWindowRegime_agreed_noProc a inc.agreed b,
      TcpLayerTopHandshakeSynSentAgreedBase.zeroWindowRegime_agreed_noProc a inc.agreed c]
  have agreed : newRenoRecoveryEnd a tr = newRenoRecoveryEnd inc.agreed tr := by
    unfold newRenoRecoveryEnd
    apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
    intro acc pe member
    have before := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes noProc member
    simp only [deferred pe.1 before,
      TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a inc.agreed _ before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.acksNew_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.isDuplicateAck_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.dupAcks_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.sndState_snoc_eqA a inc.agreed before]
  have sndBefore := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a inc.agreed _ noProc
  change sndState a inc.proto = sndState inc.agreed inc.proto at sndBefore
  have sndAfter := TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc
    (a' := a) send noProc action noAck initial
  have noNew : acksNew a (proj tr) x = false := by
    change acksNew a inc.proto x = false
    unfold acksNew
    rw [sndBefore, sndAfter]
    exact TcpLayerTopHandshakePreEstRxTrace.lt32_self_false _
  have noDup : isDuplicateAck a (proj tr) x = false := by simp [isDuplicateAck, noAck]
  rw [crossingInc_entries]
  change newRenoRecoveryEnd a (tr ++ [.received x more]) = _
  rw [TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, noNew, noDup]
  simpa using agreed

#print axioms crossing_newreno_log

/-- Karn's clause survives the crossing SYN. If Timestamps
remain off, the active marker and its native flight are kept. -/
theorem crossing_karn_unsampled {B E : Type} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    (old : TcpLayerTopRowRecovery.KarnUnsampled row inc)
    (state : row.state = .SynSent) (noProc : NoProc inc.proto)
    (oldOff : row.agreed.stamps = .Off)
    (mark : after.agreed.stamps = .Off → after.karn = row.karn)
    (una : after.send.una = row.send.una) (maximum : after.send.max = row.send.max) :
    TcpLayerTopRowRecovery.KarnUnsampled after (crossingInc inc a x more) := by
  let prior : Inc Msg := { inc with agreed := a }
  have sameAgreed : TcpLayerTopRowRecovery.KarnUnsampled row prior := by
    intro four off i s n hi stream onceI len unsettled
    change sentOnce a (entries inc.log) i s at onceI
    change streamSend a (proj ((entries inc.log).take i)) s.seg = true at stream
    change ¬ TcpLayerTopRowRecovery.KarnEv a (entries inc.log) i at unsettled
    rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.sentOnce_noProc inc.agreed a noProc] at onceI
    rw [← TcpLayerTopHandshakeSynSentAgreedUserCommon.streamSend_noProc inc.agreed a
      (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take noProc i)] at stream
    refine old four off i s n hi stream onceI len fun settled => unsettled ?_
    rcases settled with sampled | ⟨k, e, later, length, entry, reason⟩
    · exact Or.inl sampled
    · refine Or.inr ⟨k, e, later, length, entry, ?_⟩
      cases e with
      | sent z more' =>
        obtain ⟨y', retransmitsAt⟩ := reason
        refine ⟨y', ?_⟩
        rw [TcpLayerTopHandshakeSynSentAgreedUserCommon.retransmits_noProc inc.agreed a
          (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take noProc k)] at retransmitsAt
        exact retransmitsAt
      | _ => exact reason
  by_cases off : after.agreed.stamps = .Off
  · exact TcpLayerTopRowRecovery.karnUnsampled_snoc (row' := after)
      (inc' := crossingInc inc a x more) (e := .received x more) sameAgreed
      (fun _ => by rw [state]; trivial) (off.trans oldOff.symm) (mark off) una maximum rfl
      (crossingInc_entries inc a x more) (fun _ _ impossible => by cases impossible)
  · exact TcpLayerTopRowRecovery.karnUnsampled_of_stamps off

#print axioms crossing_karn_unsampled

/-- Before any processed segment the agreed options do not change which positions the loss
episode resent. -/
theorem episodeRetransmitted_noProc (a a' : Agreed) {tr : List (Entry Msg)}
    (h : NoProc (proj tr)) (y : UInt32) :
    episodeRetransmitted a tr y = episodeRetransmitted a' tr y := by
  unfold episodeRetransmitted
  apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
  intro acc pe hpe
  have hq := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes h hpe
  rw [TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a a' hq]
  cases pe.2 <;> simp only [retransmits,
    TcpLayerTopHandshakeSynSentAgreedCongFns.streamSend_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a a' _ hq]

/-- Recovery records for the selected sent SYN after processing the peer's
crossing SYN. The old row's recover value is the seated ISS. -/
theorem selected_crossing_recovery {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {clock shiftValue : U64} {shift : U8}
    (matched : RowMatchesInc lwB lwE log nm row inc)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1) (unaIss : row.send.una = row.send.iss)
    (old : TcpLayerTopRowRecovery.RowRecovery row inc)
    (oldOff : row.agreed.stamps = .Off) (recoverIss : row.congestion.recover = row.send.iss)
    (noProc : NoProc inc.proto)
    (action : x.d.action = .process) (ackOff : x.seg.header.flags.ack = false)
    (initial : x.seg.isInitialSyn = true)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok shiftValue)
    (positive : shiftValue ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after))
    (retransmitKept : after.timers.retransmit = row.timers.retransmit)
    (oursInit : ∀ s ∈ ourSyns inc.proto, s.isInitialSyn = true)
    (notFast : row.congestion.recovery ≠ .Fast) :
    TcpLayerTopRowRecovery.RowRecovery after (crossingInc inc a x more) := by
  let result := crossingInc inc a x more
  have four : HasFourTuple row.state := by rw [state]; trivial
  have send := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matched state sent maxOne unaIss
  have notEstablished := TcpLayerTopHandshakeSynSentCrossingFields.not_established_crossing
    (a' := a) send noProc action ackOff initial
  obtain ⟨after', selectedRun, stateAfter, _, _, _, _, _, _, _, _, issAfter, una, maximum, finAfter,
      nextAfter, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
      positive shiftBound
  rw [run] at selectedRun
  obtain rfl := (Prod.mk.inj (ok_inj selectedRun)).2
  obtain ⟨_, _, _, _, _, rtt, _, retrans, _, _, _, _, _, _, _, _, _, _, _, recover, _, _,
      rxtAfter, resendAfter⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss after run
  obtain ⟨position, stall, timeouts, rtoPoint⟩ := crossing_retry_log
    (a := a) (more := more) send noProc action ackOff initial
  have timers :
    TcpLayerTopRowRecovery.RtoEst after result ∧
    TcpLayerTopRowRecovery.LastSendLe after result ∧
    (earliestRtoPosition result.agreed (entries result.log) = some (UInt32.ofNat after.send.una.val) ∧
      ordinaryRtoStallSince result.agreed (entries result.log) (UInt32.ofNat after.send.una.val) =
        some after.retrans.retry_since.val ∧
      after.retrans.retransmissions.val =
        min (retransmissionTimeouts result.agreed (entries result.log) (UInt32.ofNat after.send.una.val))
          U8.max) ∧
    (∀ rp, rtoRecoveryPoint result.agreed (entries result.log) = some rp →
      rp = UInt32.ofNat (after.congestion.recover.val + 1) ∧
      after.send.una.val ≤ after.congestion.recover.val ∧
      after.congestion.recover.val + 1 ≤ after.send.max.val) := by
    refine ⟨TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync (fun _ => four) rtt ?_,
      TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync (fun _ => four)
        (crossing_last_send_native bR bM eR eM row clock mss ws sack seg bytes shift shiftValue
          noAck noRst syn room positive shiftBound state after run) ?_, ?_, ?_⟩
    · change (rtoAfter tcpEndpointConfig.rto a (entries result.log)).estimate = _
      rw [crossingInc_entries,
        TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est tcpEndpointConfig.rto a
          (entries inc.log) x more notEstablished,
        ← TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc inc.agreed a tcpEndpointConfig.rto
          (q := entries inc.log) noProc]
    · change TcpLayerTopRowRecovery.lastTextSendAt (entries (crossingInc inc a x more).log) = _
      unfold TcpLayerTopRowRecovery.lastTextSendAt
      rw [crossingInc_entries, TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
      change ((txs (inc.proto ++ [.received x])).filter _).getLast?.map _ =
        ((txs inc.proto).filter _).getLast?.map _
      have sameTx : txs (inc.proto ++ [.received x]) = txs inc.proto := by
        simp [txs, List.filterMap_append, Event.tx?]
      rw [sameTx]
    · have before := old.retrans_origin_sync four (by rw [unaIss]; exact sent)
      have selectedUna : after.send.una = row.send.iss := una.trans unaIss
      rw [selectedUna]
      refine ⟨position, stall.trans ?_, ?_⟩
      · rw [retrans, ← unaIss]; exact before.2.1
      · rw [retrans, timeouts, ← unaIss]; exact before.2.2
    · intro rp point
      rw [rtoPoint] at point
      have bound := TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint
        old state sent maxOne unaIss rp point
      rw [recover, una, maximum, unaIss]
      exact ⟨bound, Nat.le_refl _, Nat.succ_le_of_lt sent⟩
  obtain ⟨_, _, _, marker, _, active, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state after run
  have keepMarker (off : after.agreed.stamps = .Off) : after.karn = row.karn := by
    change after.incarnation.karn = row.incarnation.karn
    rw [marker, active off]
  obtain ⟨estimate, lastSend, origin, rto⟩ := timers
  have hfh : after.retrans.first_handoff = .None := by
    rw [retrans]
    exact (old.deferred_origin four).flight_no_handoff (by rw [unaIss]; exact sent)
  have deferred : TcpLayerTopRowRecovery.DeferredOriginRowInv after result := by
    refine
      { unheld_deferred := fun _ _ _ h4 _ _ => by
          rw [una, maximum, unaIss] at h4
          exact absurd (congrArg UScalar.val h4) (Nat.ne_of_lt sent)
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        fin_acked_no_handoff := fun _ => hfh
        syn_prefix_sync := ?_
        idle_probe_sync := fun _ _ hd => by rw [hfh] at hd; cases hd
        idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_flight
          (by rw [una, maximum, unaIss]; exact sent) }
    show ∀ pre, pre <+: entries (crossingInc inc a x more).log → ∀ o,
      deferredRtoOrigin a pre = some o → o.syn = !(sndState a (proj pre)).synAcked
    rw [crossingInc_entries]
    refine TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received a _ x more ?_
    intro pre hpre o ho
    have hnp' : NoProc (proj pre) :=
      TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefix noProc
        (by obtain ⟨r, hr⟩ := hpre; exact ⟨r, hr⟩)
    rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a hnp']
      at ho
    rw [← TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ hnp']
    exact (old.deferred_origin four).syn_prefix_sync pre hpre o ho
  have r1New : TcpLayerTopRowRecovery.R1Row after result := by
    obtain ⟨-, recoveryEq, -⟩ := crossing_congestion_opened bR bM eR eM { row with now := clock }
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after run
    obtain ⟨_, _, _, settingsEq, _⟩ :=
      TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
        mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss
        after run
    have afterNotFast : after.congestion.recovery ≠ .Fast := by
      intro h
      change after.incarnation.congestion.recovery = .Fast at h
      rw [recoveryEq] at h
      split at h <;> cases h
    have prior := old.r1.agreed_noProc a noProc
    have hy : TcpLayerTopRowRecovery.r1Pos after = UInt32.ofNat row.send.iss.val := by
      show UInt32.ofNat after.send.una.val = _; rw [una, unaIss]
    have hy0 : TcpLayerTopRowRecovery.r1Pos row = UInt32.ofNat row.send.iss.val := by
      show UInt32.ofNat row.send.una.val = _; rw [unaIss]
    have ent : entries result.log = entries inc.log ++ [Entry.received x more] :=
      crossingInc_entries inc a x more
    have protoAfter : proj (entries inc.log ++ [Entry.received x more]) = inc.proto ++ [.received x] := by
      rw [TcpLayerTopHandshakeListenSynTrace.proj_append_entry]; rfl
    have sndAfter := TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc
      (a' := a) send noProc action ackOff initial
    have sndPrior := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ noProc
    have issEq : after.send.iss = row.send.iss := issAfter
    have ext : ∀ k, sameR1Stall a (entries inc.log) (UInt32.ofNat row.send.iss.val) k
          (entries inc.log).length →
        sameR1Stall a (entries inc.log ++ [Entry.received x more]) (UInt32.ofNat row.send.iss.val) k
          (entries inc.log ++ [Entry.received x more]).length := by
      intro k st
      refine TcpLayerTopRowRecovery.sameR1Stall_snoc_keep (fun _ => ?_) ?_ ?_ ?_ st
      · rw [protoAfter, sndAfter]
        change (sndState inc.agreed inc.proto).una = (sndState a inc.proto).una
        rw [sndPrior]
      · rw [protoAfter, sndAfter]
        change outstanding (sndState a inc.proto) _ = true →
          outstanding { sndState inc.agreed inc.proto with
            wnd := some (x.seg.header.seq, x.seg.header.ack, peerWindow x.seg 0)
            effWnd := peerWindow x.seg 0
            maxWnd := max (sndState inc.agreed inc.proto).maxWnd (peerWindow x.seg 0) } _ = true
        rw [← sndPrior]
        exact id
      · intro r m h
        cases h
        exact fun hc => by rw [ackOff] at hc; cases hc.1
      · intro _
        have hpos := position
        have hst := stall
        change earliestRtoPosition a (entries (crossingInc inc a x more).log) = _ at hpos
        change ordinaryRtoStallSince a (entries (crossingInc inc a x more).log) _ = _ at hst
        rw [ent] at hpos hst
        refine ⟨hpos, hst.trans ?_⟩
        have e := TcpLayerTopHandshakeSynSentAgreedRttRules.take_ordinaryRtoStallSince a inc.agreed
          noProc (entries inc.log).length (UInt32.ofNat row.send.iss.val)
        rw [List.take_length] at e
        exact e.symm
    refine ⟨fun _ _ _ => ?_, fun _ _ _ _ nsa => ?_, fun _ => ?_, fun _ run adv on => ?_,
      fun _ _ acked _ _ => ?_⟩
    · rw [una, unaIss, recover]
      exact ⟨Nat.le_refl _, afterNotFast⟩
    · refine absurd ⟨by rw [una, unaIss, issEq], by rw [issEq, maximum]; exact sent, ?_, ?_⟩ nsa
      · rw [show result.proto = inc.proto ++ [.received x] from crossingInc_proto inc a x more]
        unfold peerSyn
        rw [List.find?_isSome]
        refine ⟨x, by rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx]; simp, ?_⟩
        have hsyn : x.seg.header.flags.syn = true := by
          unfold Segment.isInitialSyn at initial; simp at initial; exact initial.1
        simp [Segment.isSyn, hsyn, action]
      · rw [show result.proto = inc.proto ++ [.received x] from crossingInc_proto inc a x more]
        have same : ourSyns (inc.proto ++ [.received x]) = ourSyns inc.proto := by
          unfold ourSyns; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
        rw [same, List.any_eq_false]
        intro s hs
        have hi := oursInit s hs
        unfold Segment.isInitialSyn at hi
        unfold Segment.isSynAck
        simp at hi ⊢
        exact fun _ => hi.2
    · change TcpLayerTopRowRecovery.ReportInStall a (entries result.log)
        (TcpLayerTopRowRecovery.r1Pos after)
      rw [ent, hy]
      have old0 := prior.report four
      change TcpLayerTopRowRecovery.ReportInStall a (entries inc.log)
        (TcpLayerTopRowRecovery.r1Pos row) at old0
      rw [hy0] at old0
      exact old0.append (by simp) ext
    · have run0 : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred :=
        Or.inl (by rw [unaIss]; exact sent)
      rw [retrans] at adv
      rw [show after.settings = row.settings from settingsEq] at on
      obtain ⟨k, t, st, hr, rep⟩ := prior.advised four run0 adv on
      change sameR1Stall a (entries inc.log) (TcpLayerTopRowRecovery.r1Pos row) k
        (entries inc.log).length at st
      change reached a ((entries inc.log).take k) (TcpLayerTopRowRecovery.r1Pos row) t
        (thresholds tcpEndpointConfig a ((entries inc.log).take k)
          (TcpLayerTopRowRecovery.r1Pos row)).1 = true at hr
      change (entries inc.log)[k]? = some _ at rep
      rw [hy0] at st hr
      have hk := TcpLayerTopRowRecovery.sameR1Stall_lt st
      change ∃ k t, sameR1Stall a (entries result.log) (TcpLayerTopRowRecovery.r1Pos after) k
          (entries result.log).length ∧ _ ∧ _
      rw [ent, hy]
      exact ⟨k, t, ext k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
        by rw [List.getElem?_append_left hk]; exact rep⟩
    · exact absurd (by rw [una, unaIss, issEq]) acked
  refine
    { r1 := r1New
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        change established a (crossingInc inc a x more).proto = false
        rw [crossingInc_proto]; exact notEstablished)
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        change established a (crossingInc inc a x more).proto = false
        rw [crossingInc_proto]; exact notEstablished)
      newreno_sync := ?_
      limited_sync := ?_
      retrans_origin_sync := fun _ _ => origin
      rto_sync := fun _ _ => rto
      handoff_sync := ?_
      syn_resent_timeout := by
        intro impossible
        change after.incarnation.state = .SynSent at impossible
        rw [stateAfter] at impossible
        cases impossible
      karn_unsampled := crossing_karn_unsampled old.karn_unsampled state noProc oldOff keepMarker una maximum
      rto_est_sync := estimate
      last_send_sync := lastSend
      deferred_origin := fun _ => deferred
      rxt_high := fun _ hep z lo hi hz => by
        change (lossEpisode a (entries (crossingInc inc a x more).log)).1.isSome = true at hep
        change episodeRetransmitted a (entries (crossingInc inc a x more).log)
          (UInt32.ofNat z) = true at hz
        rw [crossingInc_entries] at hep hz
        obtain ⟨hep0, hz0⟩ := TcpLayerTopRowRecovery.episodeRetransmitted_snoc_nosent
          (fun _ _ h => by cases h) hz
        have np : NoProc (proj (entries inc.log)) := noProc
        rw [TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a inc.agreed np] at hep0
        rw [episodeRetransmitted_noProc a inc.agreed np] at hz0
        change after.incarnation.send.una.val ≤ z at lo
        change z < after.incarnation.send.max.val at hi
        rw [una] at lo
        rw [maximum] at hi
        rcases old.rxt_high four hep0 z lo hi hz0 with l | ⟨p, hp, pz, e⟩
        · left
          change z < after.incarnation.send_cold.rxt.val
          rw [show after.incarnation.send_cold.rxt = row.send_cold.rxt from rxtAfter]; exact l
        · right
          refine ⟨p, ?_, pz, ?_⟩
          · change after.incarnation.send.fin = _; rw [finAfter]; exact hp
          · change z = after.incarnation.send.una.val ∨ z = after.incarnation.send_cold.rxt.val
            rw [una, show after.incarnation.send_cold.rxt = row.send_cold.rxt from rxtAfter]
            exact e
      lost_owed := fun _ _ l => by
        change after.incarnation.resend = _ at l
        rw [resendAfter] at l
        exact absurd (old.lost_owed four (by rw [unaIss]; exact sent) l) notFast
      una_since_far := old.una_since_far.of_same (fun _ => four) (by rw [una])
        (by rw [maximum]) (by rw [retrans]) (by rw [retrans]) retransmitKept
      flight_cover := TcpLayerTopRowRecovery.flightCover_of_syn_only
        (by
          show after.incarnation.send.max.val ≤ after.incarnation.send.iss.val + 1
          rw [maximum, issAfter]; exact maxOne)
        (by
          show after.incarnation.send.iss.val ≤ after.incarnation.send.una.val
          rw [una, issAfter]; exact Nat.le_of_eq (congrArg UScalar.val unaIss).symm)
      fast_gate := crossing_fastGate bR bM eR eM row clock mss ws sack seg bytes shift shiftValue
        noAck noRst syn room positive shiftBound state unaIss (Nat.le_of_lt sent) maxOne
        old.fast_gate after run
      spec_round := by
        intro _ establishedAfter _ _
        change established a (crossingInc inc a x more).proto = true at establishedAfter
        rw [crossingInc_proto, notEstablished] at establishedAfter
        cases establishedAfter
      go_back := TcpLayerTopRowRecovery.GoBackCover.of_caught (by
        have hn : after.incarnation.send.next.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val nextAfter
        have hu : after.incarnation.send.una.val = row.incarnation.send.una.val :=
          congrArg UScalar.val una
        have w : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val unaIss
        show after.incarnation.send.next.val ≤ after.incarnation.send.una.val
        omega)
      go_back_pending := by
        intro _ z hz1 _ hz2
        have hn : after.incarnation.send.next.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val nextAfter
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have hi : after.incarnation.send.iss.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val issAfter
        change after.incarnation.send.next.val ≤ z at hz1
        change z < after.incarnation.send.max.val at hz2
        have hmo : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 := maxOne
        have peerIn : (peerSyn (crossingInc inc a x more).proto).isSome = true := by
          rw [crossingInc_proto]
          unfold peerSyn rxs
          rw [List.filterMap_append, List.find?_append]
          cases (List.filterMap Event.rx? inc.proto).find?
              (fun r => r.seg.isSyn && r.d.action == .process) with
          | some r => rfl
          | none =>
            have hs : x.seg.isSyn = true := by
              unfold Segment.isInitialSyn at initial
              unfold Segment.isSyn
              simp only [Bool.and_eq_true] at initial
              exact initial.1
            simp [Event.rx?, hs, action]
        refine Or.inr ⟨by show z = after.incarnation.send.iss.val; omega, ?_, peerIn⟩
        rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx, List.any_eq_false]
        intro s hs hsa
        have hinit := oursInit s hs
        unfold Segment.isInitialSyn at hinit
        unfold Segment.isSynAck at hsa
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinit hsa
        rw [hinit.2] at hsa
        cases hsa.2
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_flight (by
        intro e
        have v : after.incarnation.send.una.val = after.incarnation.send.max.val :=
          congrArg UScalar.val e
        have hu : after.incarnation.send.una.val = row.incarnation.send.una.val :=
          congrArg UScalar.val una
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have w : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val unaIss
        have s : row.incarnation.send.iss.val < row.incarnation.send.max.val := sent
        omega)
      resent_sync := resentSync_crossing old.resent_sync four noProc issAfter una maximum
        (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resent_end bR bM eR eM row clock mss ws
          sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after run)
        (crossing_recovery_timeout_iff bR bM eR eM { row with now := clock } mss ws sack seg bytes
          shift shiftValue noAck noRst syn room positive shiftBound after run)
        (fun y => by
          rw [TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc (a' := a) send noProc
            action ackOff initial]; rfl)
        (by
          unfold acksNew
          rw [TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc (a' := a) send noProc
              action ackOff initial,
            TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a inc.agreed _ noProc,
            TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]) }
  · intro _ _
    have same := crossing_newreno_log (a := a) (more := more) send noProc action ackOff initial
    change newRenoRecoveryEnd a (entries result.log) = _ at same
    change (∀ e, newRenoRecoveryEnd a (entries result.log) = some e → _) ∧
      (newRenoRecoveryEnd a (entries result.log) = none → _)
    rw [same, recover, una, maximum, unaIss]
    obtain ⟨someEnd, noEnd⟩ := old.newreno_sync four sent
    refine ⟨fun e h => ⟨?_, Nat.le_succ _, Or.inl (Nat.succ_le_of_lt sent)⟩, fun h => ?_⟩
    · rw [← recoverIss]
      exact (someEnd e h).1
    · have impossible := noEnd h
      rw [recoverIss, unaIss] at impossible
      omega
  · intro _ establishedAfter
    change established a (crossingInc inc a x more).proto = true at establishedAfter
    rw [crossingInc_proto, notEstablished] at establishedAfter
    cases establishedAfter
  · intro _ empty
    rw [una, maximum, unaIss] at empty
    rw [← empty] at sent
    exact (Nat.lt_irrefl _ sent).elim

#print axioms selected_crossing_recovery

/-- `CrossingSynSentExtra` holds: the four facts are the `SynSentFresh` clause of the
row's records against its record's last log (`crossingSynSentExtra_of_fresh`). -/
theorem crossingSynSentExtra_of_records : CrossingSynSentExtra := by
  intro M Bf Rn Rw Ow mem laws config key base l h cs at_ row init inc _ _ _ records slot state
    _ list _
  exact TcpLayerTopRowsInvPlusAccept.crossingSynSentExtra_of_fresh
    (((records at_ row slot).last inc (by rw [list]; simp)).2.1.syn_sent state)

#print axioms crossingSynSentExtra_of_records

end TcpLayerTopHandshakeSynSentCrossingCompose
