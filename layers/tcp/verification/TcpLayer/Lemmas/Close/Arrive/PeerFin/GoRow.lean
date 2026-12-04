import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The processed row of a peer `<FIN>` on an open data row: host fields (`TcpLayerTopCloseArrivePeerFinGoRow`)

RFC 9293 section 3.10.7.4. On an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 or
CLOSE-WAIT row whose ACK check (`arrive_ack_with`) answered `Go`, the rest of
`arrive_open_general_with` runs `arrive_text`, which takes the text, holds or
takes the FIN (`arrive_fin`: CLOSE-WAIT, CLOSING or TIME-WAIT), and resets the
row only when RCV.NXT reaches `seq.LIMIT`. This module reads, from the
translated code, the fields of the processed row `c'` that
`TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs` names besides `ProcRowOk`:
its generation, ends, clock, negative-advice flag and deferred cold-mask bit
are the old row's, and its state is neither CLOSED nor LISTEN.

* `HostStep`: `TextHostFrame` plus "a synchronized state stays synchronized"
  (`Synced`: ESTABLISHED through TIME-WAIT) plus "the queued reports are kept".
* One `HostStep` lemma per callee of `arrive_text`, each a walk through the
  translated body: `refresh_host`, `arm_idle_host`, `enter_time_wait_host`,
  `write_uncovered_host`, `record_sack_recent_host`,
  `hold_early_host`, `text_taken_host`, `arrive_fin_host`,
  `join_early_held_host`, `take_text_host`; `note_urgent_host` (the urgent
  report) keeps the host fields and the state only.
* `arrive_text_host`: `arrive_text` from a synchronized row keeps the host
  fields and a synchronized state, given that the final RCV.NXT is below
  `seq.LIMIT` (then the closing `reset` did not run: `reset` keeps RCV.NXT);
  its reports are `note_urgent`'s on an URG segment that it takes, the input
  row's otherwise.
* `peerFin_go_host`: the whole run past the ACK check, through the ACK stage
  (`arrive_ack_with_sync_total_spec`) and `aogw_ack_with_text`.
* `peerFin_go_row_fields`: the same, stated as `PeerFinGoInputs` states its
  host conjuncts.

Named inputs of `peerFin_go_host`: the checks before the ACK stage passed
(`missingStamp c sg = false`, `ChecksPass`), and the processed row's RCV.NXT
is below `seq.LIMIT` (a `slot_wf` clause of `ProcRowOk`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveTextSpec (TextHostFrame)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopCloseArrivePeerFinGoRow

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- **The run's urgent report against its reports** (`urgentReport c c' sg`,
`some n` exactly when `note_urgent` signalled): from the reports the text
stage leaves (`arrive_text_reports`), a report `some n` is `UrgentSet` and
`none` keeps the row's reports. -/
theorem urgentReport_reports {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg}
    (hset : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
      c'.reports =
        { c.reports with
          urgent := true
          urgent_remaining := c'.reports.urgent_remaining
          pending := true })
    (hkeep : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false → c'.reports = c.reports) :
    (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
    (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      TcpLayerTopDataGeneralGo.UrgentSet c c' n) := by
  refine ⟨fun h0 => ?_, fun n h0 => ?_⟩
  · unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at h0
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · exact hkeep hn
    · rw [hn] at h0; simp at h0
  · unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at h0
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hn] at h0; simp at h0
    · rw [hn] at h0
      simp at h0
      subst h0
      have e := hset hn
      unfold TcpLayerTopDataGeneralGo.UrgentSet
      exact ⟨(congrArg conn.Reports.pending e).trans rfl,
        (congrArg conn.Reports.close e).trans rfl, (congrArg conn.Reports.icmp e).trans rfl,
        (congrArg conn.Reports.r1 e).trans rfl, (congrArg conn.Reports.abandoned e).trans rfl,
        (congrArg conn.Reports.urgent e).trans rfl, rfl⟩

#print axioms arrive_text_reports
#print axioms urgentReport_reports

/-- **The host fields of the processed row of a peer `<FIN>` past the ACK check**
on an open data row (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT): the ACK
stage (`arrive_ack_with` answered `Go`, so the ACK was in range) keeps them and
leaves an open state or FIN-WAIT-2; `arrive_text` keeps them; the state after it
is synchronized, so neither CLOSED nor LISTEN. -/
theorem peerFin_go_host {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hopen : IsOpenDataState c.state)
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (arrive.Reply.None, c'))
    (bounded : c'.recv.next.val < seq.LIMIT.val) :
    TextHostFrame c c' ∧ c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧
      (c.recv_buffer.len.val ≤ Usize.max / 2 → c.recv.fin = false →
        (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
        (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
        (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
          TcpLayerTopDataGeneralGo.UrgentSet c c' n) ∧
        (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
          c'.reports.urgent_remaining.val =
            max c.recv.urgent.val
              (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
              (c.recv.next.val - c.recv_buffer.len.val))) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨ack, step, post, ackRun, lifted, outside, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackRun)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have bad := (outside (by omega)).1
    cases bad
  obtain ⟨_, ackDeferred, _, _, _, _, _, _, _, _, _, _, _, _, ackRecv, ackNow, ackEnds,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ackGeneration,
    _, _, _, ackCold, _, _, _, _, _, _, ackAdvice,
    _, _, _, _, _, _, _, _, _, after⟩ := inside hrange
  have notClosing : c.state ≠ .Closing := by
    intro hc; rw [hc] at hopen; exact hopen
  have notLastAck : c.state ≠ .LastAck := by
    intro hc; rw [hc] at hopen; exact hopen
  have state2 : c2.state = c.state ∨ c2.state = .FinWait2 := by
    dsimp only at after
    cases fin : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
    · exact Or.inl (after.1 fin).2.1
    · obtain ⟨wait, -, -, other⟩ := after.2 fin
      by_cases fw1 : c.state = .FinWait1
      · exact Or.inr (wait fw1).2.1
      · exact Or.inl (other fw1 notClosing notLastAck).2.1
  -- The ACK stage keeps the reports (RFC 9293 section 3.10.7.4: the fifth check queues none).
  have rep2 : c2.reports = c.reports := by
    dsimp only at after
    cases fin : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
    · exact (after.1 fin).2.2.2.2.1
    · obtain ⟨wait, -, -, other⟩ := after.2 fin
      by_cases fw1 : c.state = .FinWait1
      · exact (wait fw1).2.2.2.2.2.1
      · exact (other fw1 notClosing notLastAck).2.2.2.2.1
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack sackLen go
  have good2 : Synced c2.state = true := by
    rcases state2 with e | e
    · rw [e]; exact synced_of_open hopen
    · rw [e]; try rfl
  have ackDef : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [ackDeferred]
    have hncl : c2.state ≠ .Closed := (synced_ne good2).1
    cases h2s : c2.state with
    | Closed => exact absurd h2s hncl
    | _ => rfl
  have ackHost : TextHostFrame c c2 := ⟨ackGeneration, ackEnds, ackNow, ackAdvice, ackDef⟩
  have notSyn : c.state ≠ .SynReceived := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).2.2.2.1
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl notSyn)
  obtain ⟨step', post', ackRun', -, tail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text iR iM eR eM c sg bytes sack sackLen ce
      .None c' c run noRst hunsent stamp checks ⟨noSyn, rfl⟩ hasAck
  rw [go] at ackRun'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackRun')
  obtain ⟨-, -, input, output, textRun, -, -, -, entered, finalState, -, finalRecv, -, -,
    finalFields, finalHost, -, -, -⟩ := tail rfl
  obtain ⟨-, -, -, inRecv, inputState, inBuf, -, inFields, inputHost, -, -⟩ :=
    entered (by rw [ackRecv]; exact env.next_lim)
  have outBound : output.recv.next.val < seq.LIMIT.val := by rw [← finalRecv]; exact bounded
  have goodIn : Synced input.state = true := by rw [inputState]; exact good2
  obtain ⟨textHost, goodOut, -, -⟩ := arrive_text_host iR iM eR eM textRun goodIn outBound
  have goodFinal : Synced c'.state = true := by rw [finalState]; exact goodOut
  obtain ⟨ncl, nls, -⟩ := synced_ne goodFinal
  -- The reports (RFC 9293 section 3.10.7.4, sixth check): the text stage's input keeps the
  -- row's receiving side, receive buffer, urgent signal and reports, the final row keeps the
  -- text stage's reports (`arrive_text_reports`).
  have reports : c.recv_buffer.len.val ≤ Usize.max / 2 → c.recv.fin = false →
      (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
      (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
      (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
        TcpLayerTopDataGeneralGo.UrgentSet c c' n) ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
        c'.reports.urgent_remaining.val =
          max c.recv.urgent.val
            (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
            (c.recv.next.val - c.recv_buffer.len.val)) := by
    intro hcap hfin hst
    have inRecvC : input.recv = c.recv := inRecv.trans ackRecv
    have inBufC : input.recv_buffer = c.recv_buffer := inBuf.trans storage.1
    have inRep : input.reports = c.reports := (congrArg Prod.snd inFields).trans rep2
    have inSig : input.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled :=
      (congrArg (fun z => z.1.2.1) inFields).trans (congrArg conn.RecvCold.urgent_signaled ackCold)
    have outRep : c'.reports = output.reports := congrArg Prod.snd finalFields
    have inOpen : input.state = .Established ∨ input.state = .FinWait1 ∨
        input.state = .FinWait2 := by
      rw [inputState]
      rcases state2 with e | e
      · rw [e]; exact hst
      · exact Or.inr (Or.inr e)
    have notifyEq : TcpLayerTopDataGeneralGoTextUrg.urgentNotify input sg =
        TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
      simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, inRecvC, inBufC, inSig]
    have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    obtain ⟨textSet, textKeep⟩ := arrive_text_reports iR iM eR eM textRun outBound
      (by rw [inRecvC]; exact hfin) inOpen (by rw [inBufC]; exact hcap)
      (by rw [inRecvC]; have h := env.next_lim; rw [limit] at h; exact h)
    rw [notifyEq, inRecvC, inBufC, inRep, ← outRep] at textSet
    rw [notifyEq, inRep, ← outRep] at textKeep
    obtain ⟨hnone, hsome⟩ := urgentReport_reports (fun ht => (textSet ht).1) textKeep
    exact ⟨hnone, hsome, fun ht => (textSet ht).2⟩
  exact ⟨((ackHost.trans inputHost).trans textHost).trans finalHost, ncl, nls, reports⟩

#print axioms peerFin_go_host

/-- **The host conjuncts of `PeerFinGoInputs`** for the processed row `c'`, as the
binder states them: generation, ends, not CLOSED, not LISTEN, clock, the
deferred cold-mask bit, and the negative-advice flag. -/
theorem peerFin_go_row_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hopen : IsOpenDataState c.state)
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (arrive.Reply.None, c'))
    (bounded : c'.recv.next.val < seq.LIMIT.val) :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  obtain ⟨host, ncl, nls, -⟩ := peerFin_go_host lwB lwE env hopen noRst stamp checks noSyn hasAck
    go run bounded
  exact ⟨host.generation, host.ends, ncl, nls, host.clock, host.deferred, host.advice⟩

#print axioms peerFin_go_row_fields

end TcpLayerTopCloseArrivePeerFinGoRow
