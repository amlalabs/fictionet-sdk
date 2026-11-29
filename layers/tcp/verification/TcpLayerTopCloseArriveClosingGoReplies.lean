import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopDataArriveQuietInputs

/-! # Replies, keep-alives and probes of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoReplies`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment"; LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Seventh check: "Ignore the segment text."

Fields of `RowMatchesInc` (`TcpLayerTopCloseArriveClosingGoRest.CloseGoOpenFields`)
of the processed CLOSING or LAST-ACK row `c'` against the record's new last
log `procInc inc (.received x m :: es)`:

* `close_go_stage`: what the ACK stage (`arrive_ack_with`) and the receive
  tail keep of the ACK owed, the keep-alive count, the idle state and the
  clock, and the zero-window probe answer (RFC 9293 section 3.8.6.1:
  `zwp_acked` marks a seen probe answered).
* `close_tail_heard`: with the idle state on, `heard` clears the keep-alive
  count and sets the heard and keep-alive clocks to now, with it off it keeps
  the count, and the rest of the tail keeps them (an acceptable segment or one
  outside the window with the zero-window allowance).
* `close_go_no_pending_obl`: `no_pending_obl`, from the host's reading of the
  arrival and its reactions (`go_slice_reads_open`), on `close_go_procOut`'s
  premises.
* `close_go_owed_sync`: `owed_sync`: an acceptable processed segment in a
  synchronized state owes no new reply, one outside the window owes the ACK
  at RCV.NXT, which the run leaves owed; the ACK owed and RCV.NXT stay; for a
  row that owes no <SYN,ACK> (`hnoSynAck`).
* `close_go_syn_probe_unanswered`: `syn_probe_unanswered`, for a row that has
  seen no zero-window probe while SND.UNA = ISS (`hunseen`).
* `close_go_alive_sync`: `alive_sync` (`alive_sync_proc`), the probe answer
  read against the log with the receive appended (`zwp_of_probeSync`) once
  our SYN is acknowledged, and both sides false while SND.UNA = ISS.
* `noSynAck_of_synAcked`: `hnoSynAck` once ISS < SND.UNA <= SND.NXT.
* `ackedStreamOffset_eq_of_finSent`: the acknowledged stream offset of a log
  whose FIN is sent and not acknowledged, SND.UNA - ISS - 1 (the sibling of
  `TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`).
* `close_go_urgent_sync`: `urgent_sync`, our FIN queued or in flight.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc CwndOnly)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGo (tailEcn tailOwes IdleView aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoReplies

/-! ## The ACK stage and the receive tail -/

section Stage

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **What the ACK stage of a CLOSING or LAST-ACK arrival keeps** of the ACK
owed, the keep-alive count, the idle state and the clock, and the zero-window
probe answer of the processed row `c'` (RFC 9293 section 3.8.6.1: the stage
keeps `probe_answered` or marks a seen probe answered, `zwp_acked`, and with
the send window zero after it marks a seen probe answered); `c'`'s send side
is the ACK stage's. -/
theorem close_go_stage (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧
            (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c2.ack_owed = c.ack_owed ∧ c2.probes_unanswered = c.probes_unanswered ∧
    c2.idle = c.idle ∧ c2.now = c.now ∧
    (c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = .Yes ∧ c.retrans.probe_seen = true)) ∧
    (c'.send.iss.val < c'.send.una.val →
      c'.send.window = 0#u64 → c.retrans.probe_seen = true → c'.probe_answered = .Yes) ∧
    c'.send = c2.send := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨hsend, -⟩ := TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨hans, hzero⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hgo
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_now, -, -, -, -, -, a_idle, -, -, -, -,
    -, -, a_pu, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, a_fa⟩ := hin2 hrange
  have a_owed : c2.ack_owed = c.ack_owed := by
    obtain ⟨hF, hT⟩ := a_fa
    cases hfa : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · exact (hF hfa).2.2.2.1
    · rcases hst with h | h | h
      · exact ((hT hfa).2.2.2 (by rw [h]; intro h0; cases h0) (by rw [h]; intro h0; cases h0)
          (by rw [h]; intro h0; cases h0)).2.2.2.1
      · exact ((hT hfa).2.1 h).2.2.2.2.1
      · obtain ⟨hdrop, -⟩ := (hT hfa).2.2.1 h
        cases hdrop
  have hpa : c'.probe_answered = c2.probe_answered := by rw [hshape]
  refine ⟨a_owed, a_pu, a_idle, a_now, by rw [hpa]; exact hans, fun acked hw hps => ?_, hsend⟩
  rw [hpa]
  exact hzero rfl (by rw [← hsend]; exact acked) (by rw [← hsend]; exact hw) hps

#print axioms close_go_stage

/-- **`heard` on a CLOSING or LAST-ACK arrival** (RFC 1122 section 4.2.3.6 keep-alives), for a
segment the receive test accepts or one outside the window with the zero-window allowance:
with the idle state on `heard` clears the keep-alive count and sets the heard and keep-alive
clocks to the row's clock; with it off `heard` keeps the row. The Timestamps step, the ECN
steps, the text stage (which takes no text, and re-enters TIME-WAIT on a FIN there) and the
final `owes` keep them. -/
theorem close_tail_heard (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    (c2.idle = .On →
      c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c2.now ∧ c'.keep_alive_from = c2.now) ∧
    (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) := by
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨-, -, hm', hpass⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_checks_any lwB lwE env hseg hrst hsyn hverd
  obtain ⟨_, _, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len
      ce reply c' c2 hrun hr' hm' hpass hsyn' hack' hgo
  obtain ⟨-, hst2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  -- `heard`: with the idle state on it clears the count and sets the clocks, off it keeps the row.
  have h3on : c2.idle = .On → c3.probes_unanswered = 0#u8 ∧ c3.last_heard = c2.now ∧
      c3.keep_alive_from = c2.now := by
    intro hon
    let heardRow : conn.Conn B E :=
      { c2 with incarnation := {
          c2.incarnation with
          keep_alive_owed := .No
          probes_unanswered := 0#u8
          last_heard := c2.now
          keep_alive_from := c2.now } }
    have hheard : alive.Conn.heard iR iM eR eM c2 c2.now =
        alive.Conn.arm_idle iR iM eR eM heardRow := by
      unfold alive.Conn.heard
      rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok]
      simp only [hon, ↓reduceIte, heardRow]
    have h := hc3
    rw [hheard] at h
    obtain ⟨_, _, harm, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM heardRow
    rw [harm] at h
    obtain rfl := (TcpLayerArrive.ok_inj h).symm
    exact ⟨rfl, rfl, rfl⟩
  have h3off : c2.idle = .Off → c3 = c2 := by
    intro hoff
    have h := hc3
    unfold alive.Conn.heard at h
    rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
    simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h
    exact (TcpLayerArrive.ok_inj h).symm
  -- The Timestamps step (an acceptable segment only) and the ECN steps keep them.
  have v34 : IdleView c3 c4 := by
    by_cases hA : isAcc = true
    · cases hs : c3.agreed.stamps
      · rw [hc4b (fun _ => hs)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hnext : c3.recv.next.val < seq.LIMIT.val := by
          obtain ⟨c3', hc3', hc3eq, -⟩ :=
            TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
          rw [hc3] at hc3'
          obtain rfl := TcpLayerArrive.ok_inj hc3'
          rw [hc3eq]; show c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim
        obtain ⟨c4', hc4', hform⟩ :=
          TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
            (eM := eM) c3 sg hnext
        rw [hc4a hA hs] at hc4'
        obtain rfl := TcpLayerArrive.ok_inj hc4'
        revert hform
        cases sg.stamps with
        | none =>
          intro hform; rw [hform]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some q0 =>
          rcases q0 with ⟨_, _⟩
          rintro ⟨_, -, hform⟩
          rw [hform]
          split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hc4b (fun h => absurd h hA)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
  have v45 : IdleView c4 c5 := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hm5, _, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- The text stage takes no text (a FIN in TIME-WAIT re-enters it), and the final row only
  -- raises `owes` and the ACK owed.
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM) (eR := eR)
      (eM := eM) (c2 := c2) (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have k5 : c5.state = c2.state ∧ c5.recv = c2.recv := by
    rw [hc5s]; exact ⟨rfl, rfl⟩
  obtain ⟨final, hrun6, h6⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.arrive_text_closing_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) c5 sg bytes (by rw [k5.1]; exact hst2)
      (by rw [k5.2, hrecv2]; exact hrfin) (by rw [k5.2, hrecv2]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := TcpLayerArrive.ok_inj hrun6
  have k65 : c6.probes_unanswered = c5.probes_unanswered ∧ c6.last_heard = c5.last_heard ∧
      c6.keep_alive_from = c5.keep_alive_from := by
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  have hnc6 : c6.state ≠ .Closed := by
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    · show c5.state ≠ _
      rw [k5.1]; rcases hst2 with h' | h' | h' | h' <;> rw [h'] <;> intro h'' <;> cases h''
    · show c5.state ≠ _
      rw [k5.1]; rcases hst2 with h' | h' | h' | h' <;> rw [h'] <;> intro h'' <;> cases h''
    · intro h''; cases h''
  obtain ⟨-, hc', -⟩ := htail hnc6
  have e' : c'.probes_unanswered = c6.probes_unanswered ∧ c'.last_heard = c6.last_heard ∧
      c'.keep_alive_from = c6.keep_alive_from := by
    rw [hc']; exact ⟨rfl, rfl, rfl⟩
  have v : IdleView c3 c5 := v34.trans v45
  have hpu : c'.probes_unanswered = c3.probes_unanswered :=
    e'.1.trans (k65.1.trans v.probes_unanswered)
  refine ⟨fun hon => ?_, fun hoff => ?_⟩
  · obtain ⟨p3, l3, f3⟩ := h3on hon
    exact ⟨hpu.trans p3, e'.2.1.trans (k65.2.1.trans (v.last_heard.trans l3)),
      e'.2.2.trans (k65.2.2.trans (v.keep_alive_from.trans f3))⟩
  · rw [hpu, h3off hoff]

#print axioms close_tail_heard

end Stage

/-! ## `owed_sync` and `syn_probe_unanswered` -/

section Fields

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`owed_sync` of the processed CLOSING or LAST-ACK row.** A processed
segment in a synchronized state that the receive test accepts owes no new reply, and one
outside the window (the zero-window allowance) owes the ACK at RCV.NXT (RFC 9293 section
3.10.7.4, first check: "send an acknowledgment in reply",
`ended_and_owed_snoc_process_open` / `ended_and_owed_snoc_process_outside`), which the run
leaves owed (`close_tail_any`); the reaction entries owe nothing;
the ACK stage and the receive tail keep the ACK owed
(`close_go_stage`, `close_tail_any`) and RCV.NXT (`close_go_keep_any`). The row
owes no <SYN,ACK> (`hnoSynAck`): an ACK of our SYN moves SND.NXT up to
SEG.ACK, past ISS. -/
theorem close_go_owed_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c arv.segment)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hnoSynAck : Reply.synAck ∉ owedReplies inc.agreed inc.proto) :
    Fld.owed_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; unfold rowPhase; rcases hst with h | h | h <;> rw [h]
  obtain ⟨a_owed, -⟩ := close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, t_owed, -, t_out, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hkeep : c.ack_owed = true → c'.ack_owed = true := fun h => t_owed (a_owed.trans h)
  -- what the receive leaves owed
  have hown : ∀ r, r ∈ owedReplies inc.agreed (inc.proto ++ [.received x]) →
      r ∈ owedReplies inc.agreed inc.proto ∨ (r = .ack x.d.rcvNxt ∧ c'.ack_owed = true) := by
    intro r hr
    rcases hverd with h0 | ⟨h0, -, -⟩
    · obtain ⟨-, -, -, howed⟩ :=
        TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
          hact (hacc.trans h0) hphase hm.not_ended
      rw [howed] at hr
      exact Or.inl hr
    · obtain ⟨-, -, -, howed⟩ :=
        TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside inc.agreed inc.proto x
          hact (hacc.trans h0) hphase hm.not_ended
      rw [howed] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl hr
      · have hmiss : rxMissing c arv.segment = false := by
          cases h1 : rxMissing c arv.segment
          · rfl
          · simp [rxVerd, h1] at h0
        have hrej : rxPawsRej c arv.segment = false := by
          cases h1 : rxPawsRej c arv.segment
          · rfl
          · simp [rxVerd, hmiss, h1] at h0
        have hout : rxInWin c arv.segment = false := by
          cases h1 : rxInWin c arv.segment
          · rfl
          · simp [rxVerd, hmiss, hrej, h1] at h0
        exact Or.inr ⟨List.mem_singleton.mp hr, t_out hout⟩
  have hws := cwndOnly_proj hes
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hagrI, proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws] at hr
  rcases hown r hr with hr | ⟨rfl, hz⟩
  · rcases hm.owed_sync hft r hr with ⟨n, rfl, ha, hle32⟩ | ⟨rfl, ha⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨n, rfl, hkeep ha, by rw [k.recv]; exact hle32⟩
    · exact Or.inr (Or.inl ⟨rfl, hkeep ha⟩)
    · exact absurd hr hnoSynAck
  · -- the ACK a segment outside the window demands: owed, at RCV.NXT within the window
    refine Or.inl ⟨x.d.rcvNxt, rfl, hz, ?_⟩
    rw [k.recv, hnxt]
    exact ⟨by unfold le32; simp,
      TcpLayerTopInv.owedWindow_self c.recv.next.val c.recv.edge.val env.wnd_le⟩

#print axioms close_go_owed_sync

/-- **`syn_probe_unanswered` of the processed CLOSING or LAST-ACK row.** With
SND.UNA = ISS after the arrival it was ISS before (the ACK stage keeps ISS
and moves SND.UNA only up), and the old row's probes are unanswered; the ACK
stage marks them answered only after a probe was seen (`zwp_acked`, RFC 9293
section 3.8.6.1), which a row with SND.UNA = ISS has not (`hunseen`). -/
theorem close_go_syn_probe_unanswered (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc inc' : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hunseen : c.send.una = c.send.iss → c.retrans.probe_seen = false) :
    Fld.syn_probe_unanswered.holds lwB lwE l' nm' c' inc' := by
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  obtain ⟨-, -, -, -, hans, -⟩ := close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd
    hgo hrun
  dsimp only [Fld.holds]
  intro _ hui'
  have hui : c.send.una = c.send.iss := by
    have h1 := congrArg UScalar.val hui'
    have h2 := congrArg UScalar.val k.iss
    have := k.una_ge
    have := env.iss_le_una
    exact UScalar.eq_of_val_eq (by omega)
  rcases hans with same | ⟨-, seen⟩
  · rw [same]; exact hm.syn_probe_unanswered hft hui
  · rw [hunseen hui] at seen; cases seen

#print axioms close_go_syn_probe_unanswered

/-- **A row whose SYN is acknowledged owes no <SYN,ACK>**: `owed_sync` ties an
owed <SYN,ACK> to SND.NXT = ISS, and SND.NXT is at least SND.UNA, past ISS.
This discharges `close_go_owed_sync`'s `hnoSynAck`. -/
theorem noSynAck_of_synAcked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hiu : c.send.iss.val < c.send.una.val) (hun_nx : c.send.una.val ≤ c.send.next.val) :
    Reply.synAck ∉ owedReplies inc.agreed inc.proto := by
  intro h
  rcases hm.owed_sync hft _ h with ⟨n, hn, -⟩ | ⟨hn, -⟩ | ⟨-, hnx⟩
  · cases hn
  · cases hn
  · have := congrArg UScalar.val hnx
    omega

#print axioms noSynAck_of_synAcked

end Fields

/-! ## `urgent_sync` with our FIN in flight -/

section Urgent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The acknowledged stream offset of a record whose row has sent its FIN,
not yet acknowledged**: SND.UNA - ISS - 1 once the SYN is acknowledged, the
sibling of `TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`. The FIN sits
just past the text (`hat`, RFC 9293 section 3.10.4: "queue this until all
preceding SENDs have been segmentized, then form a FIN segment") and SND.MAX
just past the FIN (`hmax`); the log's SND.NXT is ISS + 1 + the octets sent
+ 1, so its SND.UNA, read against SND.MAX, is ISS + (SND.UNA - ISS). -/
theorem ackedStreamOffset_eq_of_finSent
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {last : Inc Msg} {net : Network}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      last.agreed (entries last.log) last.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm row last)
    (hft : HasFourTuple row.state) {at' : U64} (hfin : row.send.fin = .Sent at')
    (hsa : row.send.iss.val < row.send.una.val)
    (hunacked : row.send.una.val ≤ at'.val)
    (hat : at'.val = textStart row + row.send_buffer.len.val)
    (hmax : at'.val + 1 = row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826) :
    ackedStreamOffset last.agreed last.proto = row.send.una.val - (row.send.iss.val + 1) := by
  have hofin : ourFinSeq last.proto = some (UInt32.ofNat at'.val) := (hm.fin_sent_iff hft).1 at' hfin
  have hts : textStart row = row.send.una.val := by unfold textStart; omega
  have hwr := hm.written_eq hft
  rw [Nat.max_eq_left (by omega : textStart row ≤ row.send.max.val)] at hwr
  have hsb : (sendStream (entries last.log)).length =
      textStart row - (row.send.iss.val + 1) + row.send_buffer.len.val := by
    have h0 := (hm.send_buf_bytes hft).1
    rw [hfin] at h0
    simpa only [show ¬ at'.val < row.send.una.val by omega, ↓reduceIte, Nat.sub_zero] using h0
  have hwr_eq : written (entries last.log) = (sendStream (entries last.log)).length := rfl
  have hlp : proj (entries last.log) = last.proto := rfl
  have hss := hm.snd_sync hft (by omega)
  dsimp only at hss
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries last.log)
      htr.1 htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 with
    ⟨hiss0, -, -, -⟩ | ⟨s, U, -, hi, hU⟩
  · rw [hlp] at hiss0
    have h1 := hss.1
    rw [hiss0] at h1
    cases h1
  · rw [hlp] at hi hU
    have hnxt_eq : (sndState last.agreed last.proto).nxt =
        s + UInt32.ofNat (1 + sentNew last.agreed (entries last.log) + 1) := by
      have := hi.nxt; rw [hofin] at this; simpa using this
    have huLe : U ≤ 1 + sentNew last.agreed (entries last.log) + 1 := by
      have := hi.uLe; rw [hofin] at this; simpa using this
    have hspan := hi.span
    have hdiff_sub : ((sndState last.agreed last.proto).nxt -
        (sndState last.agreed last.proto).una).toNat =
        1 + sentNew last.agreed (entries last.log) + 1 - U := by
      rw [hnxt_eq, hi.una]
      exact TcpProtoSpec.SendStream.sub_pos_le s huLe (by omega)
    have hdiff_row : ((sndState last.agreed last.proto).nxt -
        (sndState last.agreed last.proto).una).toNat = row.send.max.val - row.send.una.val := by
      rw [hss.2.2.1, hss.2.1, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
      have h1 : row.send.max.val % 4294967296 =
          (row.send.una.val + (row.send.max.val - row.send.una.val)) % 4294967296 := by
        congr 1; omega
      omega
    have hU_val : U = row.send.una.val - row.send.iss.val := by omega
    have hsyn : (sndState last.agreed last.proto).synAcked = true := by
      rw [hss.2.2.2.1]; exact decide_eq_true hsa
    rw [hsyn] at hU
    simp only [↓reduceIte] at hU
    omega

#print axioms ackedStreamOffset_eq_of_finSent

/-- **`urgent_sync` of the processed CLOSING or LAST-ACK row**, our FIN queued
or sent and not acknowledged (RFC 9293 section 3.7.5: the urgent pointer
stays until the ACK reaches it). The old log's acknowledged stream offset is
SND.UNA - ISS - 1 once our SYN is acknowledged
(`TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`,
`ackedStreamOffset_eq_of_finSent`) and 0 while SND.UNA = ISS
(`TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false`). An advancing
ACK clears the urgent flag exactly when it reaches SND.UP (`AdvanceUnaTimers`,
through `TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset`,
the ACK of our SYN included: the log with the receive appended has it
acknowledged, `close_go_snd_sync_syn`); an ACK that acknowledges nothing new
keeps SND.UP, its flag and the acknowledged offset. -/
theorem close_go_urgent_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val) :
    Fld.urgent_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  -- the old log's acknowledged stream offset
  have hold_off : ackedStreamOffset inc.agreed inc.proto = c.send.una.val - (c.send.iss.val + 1) := by
    by_cases hiu : c.send.iss.val < c.send.una.val
    · have hts : textStart c = c.send.una.val := by unfold textStart; omega
      cases hf : c.send.fin with
      | Sent at' =>
        obtain ⟨hua, hmx⟩ := hfin_flight at' hf
        exact ackedStreamOffset_eq_of_finSent lwB lwE htr hm hft hf hiu hua ((hfinpos at' hf).1 hua)
          hmx env.flight_le
      | None =>
        have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE htr hm hft (Or.inl hf)
          env.iss_le_una env.una_le_max env.flight_le (by rw [hf] at hsmb; simpa using hsmb)
        rwa [hts] at h
      | Queued =>
        have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE htr hm hft (Or.inr hf)
          env.iss_le_una env.una_le_max env.flight_le (by rw [hf] at hsmb; simpa using hsmb)
        rwa [hts] at h
    · have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
        obtain ⟨-, -, -, hsa', -⟩ := hm.snd_sync hft hiss_max
        rw [hsa']
        exact decide_eq_false hiu
      have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
        htr.1 htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hsa0
      change ackedStreamOffset inc.agreed inc.proto = 0 at h0
      rw [h0]
      omega
  obtain ⟨hsend, -⟩ := TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun
  -- SND.UNA and the SYN latch of the log with the receive appended
  have hes0 : ∀ e ∈ ([] : List (Entry Msg)), ReactEntry e := fun _ h => by cases h
  have hsnd1 : Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc [Entry.received x m]) := by
    by_cases hiu : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (es := []) lwB lwE env hm hst
        hrfin (Or.inl hiu) hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes0
    · have hui : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      by_cases hadv' : c.send.una.val < c'.send.una.val
      · exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn lwB lwE env hm hft
          hui hiss_max hshift hseg hsyn hack hxa hact hgo hsend hes0 hadv'
      · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (es := []) lwB lwE env hm hst
          hrfin (Or.inr ⟨UScalar.eq_of_val_eq (by have := k.una_ge; omega),
            TcpLayerTopRowPeerFinSynAcked.wnd_isSome_of_peerFin lwB lwE
              htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 rfl rfl hm hft hnss hrfin⟩)
          hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes0
  have hsnew := hsnd1 hft' (by
    have := congrArg UScalar.val k.iss
    have := congrArg UScalar.val k.max
    have := k.una_ge
    have := env.una_le_max
    omega)
  have hproto1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have hnew := hsnew.2.1
  have hsaNew := hsnew.2.2.2.1
  rw [hproto1] at hnew hsaNew
  change (sndState inc.agreed (inc.proto ++ [.received x])).una = _ at hnew
  change (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = _ at hsaNew
  -- the ACK stage
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_urg, -, -, -, -, -, -, -, -,
    a_fa⟩ := hin2 hrange
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_non, -, -, -, r_adv, r_fa⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
      sack_len ack hlift hrange env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst c3
  -- the final row's urgent pointer and flag are the ACK stage's
  have hcold' : c'.send_cold = c2.send_cold := by rw [hshape]
  have hcold : c2.send_cold = r.send_cold := by
    obtain ⟨hF, -, hT2⟩ := r_fa
    cases hfa : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · rw [(hF hfa).2]
    · rcases hst with h | h | h
      · exfalso
        cases hcf : c.send.fin with
        | Sent at' =>
          exact TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hm h hrfin at' hcf
        | _ => rw [hcf] at hfa; cases hfa
      · obtain ⟨-, tm, htm, -⟩ := hT2 hfa h
        rw [htm]
      · obtain ⟨hdrop, -⟩ := (a_fa.2 hfa).2.2.1 h
        cases hdrop
  have k_urg : c'.send_cold.urgent = c.send_cold.urgent := by rw [hcold']; exact a_urg
  have hune : c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := by
    rw [hsend]; exact a_una
  by_cases hadv : c.send.una.val < ack.val
  · have hua : c'.send.una = ack := by rw [hune]; simp [hadv]
    rw [hua] at hnew
    have k_uact : c'.send_cold.urgent_active =
        (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
         else c.send_cold.urgent_active) := by
      rw [hcold', hcold]
      exact (r_adv hadv).1.2.2.2.2.2
    have hsa : c.send.iss.val < c.send.una.val ∨
        (c.send.una = c.send.iss ∧
          (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true) := by
      by_cases hiu : c.send.iss.val < c.send.una.val
      · exact Or.inl hiu
      · refine Or.inr ⟨UScalar.eq_of_val_eq (by have := env.iss_le_una; omega), ?_⟩
        rw [hsaNew, k.iss, hua]
        exact decide_eq_true (by have := env.iss_le_una; omega)
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hm hft hold_off
      env.una_le_max env.flight_le hsa hadv hrange.2 hnew hes k.iss k_urg k_uact
  · have hua : c'.send.una = c.send.una := by rw [hune]; simp [hadv]
    have k_uact : c'.send_cold.urgent_active = c.send_cold.urgent_active := by
      rw [hcold', hcold]
      exact (r_non hadv).2.2.1.2
    rw [hua, ← env.snd_una] at hnew
    have hlt : lt32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).una =
        false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      simp [UInt32.sub_self]
    have hrx := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed
      inc.proto x
    simp only [hnew, hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hrx
    have hws := cwndOnly_proj hes
    have hcw : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => ackedStreamOffset inc.agreed p)
        (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced
          inc.agreed p t) _ _ hws
    have hnew_off : ackedStreamOffset (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = ackedStreamOffset inc.agreed inc.proto := by
      rw [proto_procInc]
      change ackedStreamOffset inc.agreed _ = _
      rw [hcw, hrx]
    have hurgE : urgentEndOffset (entries (procInc inc (Entry.received x m :: es)).log) =
        urgentEndOffset (entries inc.log) := by
      rw [procInc_entries]
      rw [show entries inc.log ++ Entry.received x m :: es =
          entries inc.log ++ [Entry.received x m] ++ es by simp]
      rw [TcpLayerTopDataGeneralGoAdvRow.urgentEndOffset_react _ es hes,
        TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
    have hold := hm.urgent_sync hft
    dsimp only [Fld.holds]
    intro _
    rw [hurgE, k_urg, k_uact, hnew_off, k.iss]
    exact hold

#print axioms close_go_urgent_sync

end Urgent

/-! ## `alive_sync` -/

section Alive

open TcpLayerTopDataGeneralGoProcProbe (ProbeSync zwp_of_probeSync)

/-- **`alive_sync` of the processed CLOSING or LAST-ACK row**
(`TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc`). `heard` clears the
keep-alive count with the idle state on (`close_tail_heard`); with it off
the keep-alive interval is off and the count, which the ACK stage and the
tail keep, is zero (`RowReads.ka_off_probes`); the heard and keep-alive
clocks move to now. The probes are answered exactly when the window is zero
and a probe was seen (RFC 9293 section 3.8.6.1): once our SYN is
acknowledged, from the old row's probe record (`RowReads.probe_sync`), the
ACK stage's answer (`close_go_stage`) and the new row's window read against
the log with the receive appended (`snd_sync`); while SND.UNA = ISS no probe
was seen (`hunseen`), so neither side holds. -/
theorem close_go_alive_sync {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hreads : TcpLayerTopRowReads.RowReads c inc)
    (hunseen : c.send.una = c.send.iss → c.retrans.probe_seen = false) :
    Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any (bufLaw laws) (runsLaw laws) env
    hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h <;> simp [h]
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  -- the old row's clocks and its idle settings
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -,
    -, o_lh, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have o_iff := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- the ACK stage and the tail
  obtain ⟨-, a_pu, a_idle, a_now, hans, hzero, hsend⟩ := close_go_stage (bufLaw laws) (runsLaw laws)
    env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨t_on, t_off⟩ := close_tail_heard (bufLaw laws) (runsLaw laws) env hst hrfin hseg hrst
    hsyn hack hverd hgo hrun
  have hprobes : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (t_on (a_idle.trans hid)).1
    | Off =>
      have hfar : c.keep_alive_ms = seq.FAR := (o_iff.mp hid).1
      exact (t_off (a_idle.trans hid)).trans
        (a_pu.trans (hreads.ka_off_probes hft hfar))
  have hheard : c'.idle = .On → c'.last_heard = c.now ∧ c'.keep_alive_from = c.now := by
    intro hon'
    have hon2 : c2.idle = .On := a_idle.trans (k.idle.symm.trans hon')
    obtain ⟨-, hlh, hkaf⟩ := t_on hon2
    exact ⟨hlh.trans a_now, hkaf.trans a_now⟩
  -- the probe answer
  have hps : ProbeSync c inc := hreads.probe_sync
  have hzwp : c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (TcpProtoSpec.adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true) := by
    intro hntw
    by_cases hsa' : c'.send.iss.val < c'.send.una.val
    · have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast
        hmatch0
      have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
        by_cases hsa : c.send.iss.val < c.send.una.val
        · exact TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hst6 hlast hmatch0 hsa
            env.una_le_max
        · exact TcpLayerTopCloseArriveClosingGoRest.close_shift hR hlast hmatch0 hst
            hreads.shift_off
      have hes0 : ∀ e ∈ ([] : List (Entry Msg)), ReactEntry e := fun _ h => by cases h
      have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
          (procInc inc [Entry.received x m]) := by
        by_cases hsa : c.send.iss.val < c.send.una.val
        · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (es := [])
            (bufLaw laws) (runsLaw laws) env hmatch0 hst hrfin (Or.inl hsa) hshift hseg hrst hsyn hack
            hverd hxa hact hgo hrun hes0
        · have hui : c.send.una = c.send.iss :=
            UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
          have hadv : c.send.una.val < c'.send.una.val := by
            have := congrArg UScalar.val k.iss
            have := congrArg UScalar.val hui
            omega
          exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (es := [])
            (bufLaw laws) (runsLaw laws) env hmatch0 hft hui hiss_max hshift hseg hsyn
            hack hxa hact hgo hsend hes0 hadv
      have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw hsa'
        k.una_le
      exact zwp_of_probeSync hps hft hans (hzero hsa') hwnd hntw
    · have hui : c.send.una = c.send.iss := by
        have := congrArg UScalar.val k.iss
        have := k.una_ge
        have := env.iss_le_una
        exact UScalar.eq_of_val_eq (by omega)
      have hseen := hunseen hui
      have hnone : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto = false := by
        cases he : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto
        · rfl
        · have := (hps hft).1.mpr he
          rw [hseen] at this; cases this
      rw [hnone, Bool.and_false]
      constructor
      · rintro ⟨-, hy⟩
        rcases hans with same | ⟨-, seen⟩
        · rw [same, hmatch0.syn_probe_unanswered hft hui] at hy; cases hy
        · rw [hseen] at seen; cases seen
      · intro h; cases h
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true
    rw [hxa]; exact hack
  exact TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc
    (l := l) (l' := l') (nm := slotRecordId at_ c) (nm' := nm')
    hmatch0.alive_sync hft (cwndOnly_proj hes) hact hack_x hxt o_lh o_kaf k.idle hprobes hheard
    hzwp

#print axioms close_go_alive_sync

end Alive

/-! ## `no_pending_obl` -/

section NoPending

open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- **`no_pending_obl` of the processed CLOSING or LAST-ACK row**: the host
reads the record's log with the arrival, its own reactions and the reactions
`rs` after them with no endpoint obligation pending
(`TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open`), on the premises
`TcpLayerTopCloseArriveClosingGoStep.close_go_procOut` takes; `hrecvx` is
`close_go_procOut`'s first conclusion. The field reads only the log, so it
holds for any row and call log, and for any CE decision `ceHon` and
out-of-order queue `q` the decision reports. -/
theorem close_go_no_pending_obl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hsyn : arv.segment.header.flags.syn = false)
    (hingress : Lookup.discardsIngress arv = false)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q samp) m optRtt none optCong
      emitCwndRed)
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
        burstEs c.now.val optRtt none optCong emitCwndRed)
      rs) :
    let x := openRx c c.now.val bts arv .process ceHon q samp
    let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
    ∀ (l' : List (CallsEv Msg)) (nm' : Nat) (row : conn.Conn Bf Rn),
      Fld.no_pending_obl.holds (bufLaw laws) (runsLaw laws) l' nm' row
        (procInc inc (Entry.received x m :: es)) := by
  intro x es l' nm' row
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro _
    have h0 := (hmatch0.state_sync hft).2.2.2
    rcases hst with h1 | h1 | h1 <;> rw [h1] at h0 <;> exact h0
  have hcompat : TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto x := by
    intro hcross hunset _
    exact TcpLayerTopCloseArriveClosingGoStep.crossing_settlement_options hRows hslot hft hnss
      hmatch0 (hmatch0.crossing_offers hft) (hoff hft hnss) hcross hunset
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    obtain ⟨_, _, _, _, _, hpf, _⟩ := hmatch0.rcv_sync hft hnss
    rw [hpf]; exact hrfin
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨-, hN⟩ := TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible
    config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := none) (rs := rs) hR hcs_nm env hmatch0 hcompat hla
    hnet hrecvx rfl hsyn hchallenge (fun _ h0 => by cases h0)
    (fun _ hnone => absurd hpeer (by
      cases hp : peerFinSeq inc.agreed inc.proto with
      | none => simp
      | some v => rw [hp] at hnone; cases hnone))
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  show NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries (procInc inc (Entry.received x m :: es)).log) inc.start.isReopened
  rw [procInc_entries]
  exact hN

#print axioms close_go_no_pending_obl

end NoPending

end TcpLayerTopCloseArriveClosingGoReplies
