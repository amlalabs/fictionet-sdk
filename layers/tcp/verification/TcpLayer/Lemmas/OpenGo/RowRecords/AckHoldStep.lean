import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.OpenGo.Reads.AckTimer
import TcpLayer.Lemmas.OpenGo.RowRecords.EchoAtOne
import TcpLayer.Lemmas.OpenGo.Tail

/-! # The hold and its end over the ACK stage of an open row

An ECN-Echo at a congestion window of one segment starts a hold of one timeout (RFC 3168 section
6.1.2). Any other ACK keeps the hold and its end. With nothing in flight the timer runs out at the end
of the hold. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopRowRecovery (Timed deadline_le le_deadline)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

theorem timed_of_open {deviceMtu : Aeneas.Std.U32} {B E : Type} {c : conn.Conn B E} {a : Agreed}
    {p : List Event} {rs : ReceiveState} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {lwB : PoolProofs.Lawful iR iM}
    {lwE : PoolProofs.Lawful eR eM} (open_ : IsCloseOrOpenState c.state)
    (env : OpenEnv deviceMtu lwB lwE c a p rs) : Timed c :=
  ⟨open_.four, by rcases env.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => nomatch h⟩

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {sg : arrive.Seg}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}

/-- **The hold after the ACK stage** that leaves the row out of TIME-WAIT. `before`: the log of the row
is no later than its clock. -/
theorem ack_hold_step
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hst : IsCloseOrOpenState c.state) (hcs : cs (slotRecordId at_ c) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (sent : c.send.iss.val < c.send.max.val)
    (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (una : c2.send.una = if c.send.una.val < ack.val then ack else c.send.una)
    (high : ack.val ≤ c.send.max.val)
    (timeWait : c2.state ≠ .TimeWait) (before : ∀ e ∈ entries inc.log, e.time ≤ c.now.val) :
    (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c2.ecn.timer_hold = true ∧
      c2.ecn.hold_end = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c2) ∧
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c2.ecn.reduced_until.val ∧
      (c2.send.una = c2.send.max → c2.timers.retransmit = c2.ecn.hold_end)) ∧
    (¬ (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val) →
      c2.ecn.timer_hold = c.ecn.timer_hold ∧
      (c.ecn.timer_hold = true → c2.ecn.hold_end = c.ecn.hold_end ∧
        (c2.send.una = c2.send.max → c2.timers.retransmit = c2.ecn.hold_end)) ∧
      (c.ecn.timer_hold = false → c2.send.una = c2.send.max →
        c2.retrans.first_handoff = .Deferred →
        c.send.una = c.send.max ∧ c.retrans.first_handoff = .Deferred ∧
          c2.timers.retransmit = c.timers.retransmit ∧ c2.rtt.rto = c.rtt.rto)) := by
  have timed := timed_of_open hst henv
  have old := hrec.1.hold_start
  have origin := hrec.1.deferred_origin timed.1
  have noCut (on : c.ecn.timer_hold = true) : ¬ eceCut c sg :=
    no_cut_under_hold hR hst hcs hm hrec henv sent timed on
  have free (cut : eceCut c sg) : c.ecn.timer_hold = false :=
    Bool.eq_false_iff.mpr fun on => noCut on cut
  obtain ⟨-, -, -, -, -, -, -, smax, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  rw [una, smax]
  by_cases adv : c.send.una.val < ack.val
  · -- an ACK of new data
    obtain ⟨-, marked, -, -, starts, -, -, exact_, stays⟩ :=
      TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws)
        (fun _ => henv.cold) henv.send_buf henv.flight.planning.bounds henv.sacked henv.iss_lo
        henv.max_lim henv.cong henv.rtt_valid henv.rtt_bounded henv.flight_le henv.next_lim
        henv.send_shift timed.2 henv.iss_le_una hack lifted adv high
    have ends := (exact_ timeWait).2
    rw [ite_eq_left adv]
    refine ⟨fun ⟨cut, small⟩ => ?_, fun quiet => ⟨stays quiet, fun on => ?_, fun _ _ put => ?_⟩⟩
    · have on := starts cut small
      obtain ⟨idle, new, -⟩ := ends on
      refine ⟨on, (new cut).trans (TcpEffect.holdEndFrom_free (free cut) _), ?_, idle⟩
      rcases marked cut with ⟨-, moved⟩ | entry
      · rw [moved]
      · rw [entry.2.2.2.2]
        exact TcpLayerTier1.eceDataEnd_le_max c.send
    · obtain ⟨idle, -, kept⟩ := ends ((stays quiet).trans on)
      exact ⟨kept (noCut on), idle⟩
    · exact nomatch (handoff.symm.trans put).symm.trans
        (origin.flight_no_handoff (Nat.lt_of_lt_of_le adv high))
  · -- an ACK of nothing new
    obtain ⟨rtt, stays, starts⟩ := TcpLayerTopOpenGoReads.ack_same_una_timer (bufLaw laws)
      (runsLaw laws) henv hack timeWait lifted adv
    have deadline : TcpEffect.rtoMs c2 = TcpEffect.rtoMs c := by
      unfold TcpEffect.rtoMs
      rw [show c2.incarnation.rtt = c.incarnation.rtt from rtt]
    rw [ite_eq_right adv, deadline]
    refine ⟨fun ⟨cut, small⟩ => ?_, fun quiet => ?_⟩
    · obtain ⟨on, ends, covers, least, timer⟩ := starts cut small
      rw [TcpEffect.holdEndFrom_free (free cut)] at ends
      refine ⟨on, ends, covers, fun idle => ends ▸ timer.elim id fun ⟨same, armed⟩ => ?_⟩
      -- the timer of a segment put off runs out by the new deadline, so it is that deadline
      have put : c.retrans.first_handoff = .Deferred :=
        origin.unheld_deferred (fun e => by have four := timed.1; rw [e] at four; exact four)
          (fun e => by have four := timed.1; rw [e] at four; exact four) timed.2 idle (armed (free cut)) (free cut)
      obtain ⟨e, member, soon⟩ := old.soon timed (free cut) idle put
      refine UScalar.eq_of_val_eq (Nat.le_antisymm ?_ least)
      rw [same]
      exact le_deadline (soon.trans (Nat.add_le_add_right (before e member) _))
    · obtain ⟨timer, hold, ends⟩ := stays quiet
      exact ⟨hold, fun on => ⟨ends, fun idle => by rw [timer, ends]; exact old.timer timed on idle⟩,
        fun _ idle put => ⟨idle, handoff.symm.trans put, timer, by rw [rtt]⟩⟩

end TcpLayerTopOpenGoRowRecords
