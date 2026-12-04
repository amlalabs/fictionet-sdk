import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies
import TcpLayer.Lemmas.RowsInvPlus.TwRecords
/-! # Row reads of a processed open row (`TcpLayerTopOpenGoReads`)

An open row `c` (ESTABLISHED, FIN-WAIT-1/2, CLOSE-WAIT, CLOSING, LAST-ACK) whose
ACK stage (`arrive_ack_with`) answered `Go` with `c2`, and whose receive tail
(`arrive_open_general_with`) left `c'`. `GoKeeps c c'` collects what the whole
step keeps of the fields the row reads read:

* `heard` (RFC 1122 section 4.2.3.6) clears the keep-alive count when the idle
  machinery is on and keeps the row when it is off; the ACK stage keeps the
  count (`ack_keeps`, `open_tail_keeps`, `close_tail_keeps`);
* the challenge-ACK state and the clock are kept (RFC 5961 section 7);
* the agreement, ISS and the probe mark are kept, SND.UNA only rises;
* the zero-window probe answer is kept or set on a row that had seen a probe
  (RFC 9293 section 3.8.6.1);
* an ECN-Echo owed after the step was owed before or ECN is agreed (`<CWR>`
  only clears it, a CE mark sets it only with ECN on; RFC 3168 section 6.1.3).

From these and the old row's reads, the `RowReads` fields that only read them:
`reads_probes_zero`, `reads_ecnOffQuiet`, `reads_challengeSync`,
`reads_probeSync`, `reads_twNoHandoff`, `reads_synUnseen`, `reads_synackHead`;
and `recv_fin_state` from the peer's FIN across the tail (`open_tail_fin`,
`close_tail_recvFinState`, `reads_recvFinState_open`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGo (tailEcn ecnB IdleView)
open TcpLayerTopRowRecovery (RowRecovery TailKeep)
open TcpLayerTopRowReads (RowReads effProbeAny)
open TcpLayerTopCloseArriveTextSpec (TailFrame)
open TcpLayerTopHandshakeSynRecvGoTail (GoVerdict)

set_option autoImplicit false

namespace TcpLayerTopOpenGoReads

/-- **What a processed open row keeps** for its row reads, from the old row `c`
to the final row `c'`. -/
structure GoKeeps {B E : Type} (c c' : conn.Conn B E) : Prop where
  probes_on : c.idle = .On → c'.probes_unanswered = 0#u8
  probes_off : c.idle = .Off → c'.probes_unanswered = c.probes_unanswered
  challenge : c'.challenge = c.challenge
  now : c'.now = c.now
  agreed : c'.agreed = c.agreed
  iss : c'.send.iss = c.send.iss
  una_le : c.send.una.val ≤ c'.send.una.val
  probe_seen : c'.retrans.probe_seen = c.retrans.probe_seen
  answered : c'.probe_answered = c.probe_answered ∨
    (c'.probe_answered = .Yes ∧ c.retrans.probe_seen = true)
  ece : c'.ecn.ece_owed = true → c.ecn.ece_owed = true ∨ c.agreed.ecn = .On

section Steps

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An ECN-Echo owed after the tail's ECN steps was owed before them or ECN is
agreed: `<CWR>` clears it (`tailEcn`), and a CE mark sets it only with ECN on. -/
private theorem ece_of_tail {c2 : conn.Conn B E} {sg : arrive.Seg} {b : Bool} {ece : Bool}
    (h : ece = (if (b && ecnB c2.agreed.ecn) = true then true else (tailEcn c2 sg).ece_owed))
    (hece : ece = true) : c2.ecn.ece_owed = true ∨ c2.agreed.ecn = .On := by
  rw [hece] at h
  by_cases hb : (b && ecnB c2.agreed.ecn) = true
  · right
    have hon : ecnB c2.agreed.ecn = true := by
      simp only [Bool.and_eq_true] at hb
      exact hb.2
    cases he : c2.agreed.ecn with
    | On => rfl
    | Off => rw [he] at hon; exact absurd hon (by decide)
  · left
    simp only [hb] at h
    have ht : (tailEcn c2 sg).ece_owed = true → c2.ecn.ece_owed = true := by
      unfold tailEcn
      split
      · intro h'
        exact absurd h' (by simp)
      · exact id
    exact ht h.symm

/-- **What the ACK stage keeps** (RFC 9293 section 3.10.7.4, fifth check;
`arrive_ack_with_sync_total_spec` for an in-range ACK, which `Go` implies, and
`arrive_ack_with_probe_answer_spec`). -/
theorem ack_keeps (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    c2.probes_unanswered = c.probes_unanswered ∧ c2.idle = c.idle ∧ c2.now = c.now ∧
      c2.challenge = c.challenge ∧ c2.retrans.probe_seen = c.retrans.probe_seen ∧
      c2.ecn.ece_owed = c.ecn.ece_owed ∧ c.send.una.val ≤ c2.send.una.val ∧
      (c2.probe_answered = c.probe_answered ∨
        (c2.probe_answered = .Yes ∧ c.retrans.probe_seen = true)) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨hans, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hgo
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    have hoor : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      omega
    exact absurd (hout hoor).1 (by intro h; cases h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hu, -, -, -, -, hnow, -, -, -, -, -, hidle, -, -, -, -,
    -, -, hpu, -, -, -, -, -, -, -, -, -, -, hch, -, -, -, -, -, -, hps, -, -, -, -, -, -, -,
    hece, -⟩ := hin hrange
  refine ⟨hpu, hidle, hnow, hch, hps, hece, ?_, hans⟩
  rw [hu]
  by_cases h : c.send.una.val < ack.val
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

#print axioms ack_keeps

/-- **The ACK stage keeps SMSS** (`arrive_ack_with_probe_answer_spec`: `open_ack`,
`duplicate`, `enter_sack_recovery`, `handle_ece` write cwnd, ssthresh and the
recovery state, never `mss`). -/
theorem ack_mss (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    c2.congestion.mss = c.congestion.mss := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  exact (TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hgo).2.2

#print axioms ack_mss

/-- `heard` with the idle machinery on clears the keep-alive count (RFC 1122
section 4.2.3.6); with it off `heard` keeps the row. -/
private theorem heard_probes {c2 c3 : conn.Conn B E}
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3) :
    (c2.idle = .On → c3.probes_unanswered = 0#u8) ∧ (c2.idle = .Off → c3 = c2) := by
  refine ⟨fun hon => ?_, fun hoff => ?_⟩
  · let heardRow : conn.Conn B E :=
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
    rfl
  · have h := hc3
    unfold alive.Conn.heard at h
    rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
    simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h
    exact (TcpLayerArrive.ok_inj h).symm

/-- **What the receive tail of an ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2 row
keeps** (`OpenTailOut`): `heard` clears the keep-alive count or keeps the row
(`heard_probes`); the Timestamps and ECN steps keep the idle view
(`IdleView`); the text stage changes only `TailFrame`'s fields and the final
row only the ACK owed and `owes`. The ECN-Echo owed is the ECN steps'
(`pre_text_shape_any`). -/
theorem open_tail_keeps (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (out : TcpLayerTopOpenGoTail.OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    (c2.idle = .On → c'.probes_unanswered = 0#u8) ∧
    (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) ∧
    c'.challenge = c2.challenge ∧ c'.now = c2.now ∧ c'.probe_answered = c2.probe_answered ∧
    (c'.ecn.ece_owed = true → c2.ecn.ece_owed = true ∨ c2.agreed.ecn = .On) := by
  obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  obtain ⟨h5, -, -, -, -, -, -, -, -, -, -, -, ece5⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5
  have f6 := step.frame
  unfold TailFrame at f6
  have k6 : c6.probes_unanswered = c5.probes_unanswered ∧ c6.challenge = c5.challenge ∧
      c6.now = c5.now ∧ c6.probe_answered = c5.probe_answered ∧ c6.ecn = c5.ecn := by
    rw [f6]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have k' : c'.probes_unanswered = c6.probes_unanswered ∧ c'.challenge = c6.challenge ∧
      c'.now = c6.now ∧ c'.probe_answered = c6.probe_answered ∧ c'.ecn = c6.ecn := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have k5 : c5.challenge = c2.challenge ∧ c5.now = c2.now ∧
      c5.probe_answered = c2.probe_answered := by
    rw [h5]; exact ⟨rfl, rfl, rfl⟩
  -- The Timestamps step (an acceptable segment only) and the ECN steps keep the idle view.
  have v34 : IdleView c3 c4 := by
    by_cases hA : rxInWin c s = true
    · cases hs : c3.agreed.stamps
      · rw [a3 (fun _ => hs)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hnext : c3.recv.next.val < seq.LIMIT.val := by
          obtain ⟨c3', hc3', hc3eq, -⟩ :=
            TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
          rw [a1] at hc3'
          obtain rfl := TcpLayerArrive.ok_inj hc3'
          rw [hc3eq]; show c2.recv.next.val < _; exact hlim2
        obtain ⟨c4', hc4', hform⟩ :=
          TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
            (eM := eM) c3 sg hnext
        rw [a2 hA hs] at hc4'
        obtain rfl := TcpLayerArrive.ok_inj hc4'
        revert hform
        cases sg.stamps with
        | none =>
          intro hform; rw [hform]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some q0 =>
          rcases q0 with ⟨_, _⟩
          rintro ⟨_, -, hform⟩
          rw [hform]
          split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [a3 (fun h => absurd h hA)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have v45 : IdleView c4 c5 := by
    by_cases hce : rxInWin c s = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hm5, _, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [a4 hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : rxInWin c s = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [a5 hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpu : c'.probes_unanswered = c3.probes_unanswered :=
    k'.1.trans (k6.1.trans (v34.trans v45).probes_unanswered)
  obtain ⟨h3on, h3off⟩ := heard_probes a1
  refine ⟨fun hon => hpu.trans (h3on hon), fun hoff => by rw [hpu, h3off hoff],
    k'.2.1.trans (k6.2.1.trans k5.1), k'.2.2.1.trans (k6.2.2.1.trans k5.2.1),
    k'.2.2.2.1.trans (k6.2.2.2.1.trans k5.2.2), fun h => ?_⟩
  have h5e : c'.ecn.ece_owed = c5.ecn.ece_owed := by rw [k'.2.2.2.2, k6.2.2.2.2]
  exact ece_of_tail (b := rxInWin c s && ce) (h5e.trans ece5) h

#print axioms open_tail_keeps

/-- **What the receive tail of a CLOSE-WAIT / CLOSING / LAST-ACK row keeps**
(`close_tail_any`: the final row is the ACK stage's but for the timers,
keep-alive, Timestamps, ECN-echo and ACK-owed fields; `close_tail_heard`: the
keep-alive count). -/
theorem close_tail_keeps (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    (c2.idle = .On → c'.probes_unanswered = 0#u8) ∧
    (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) ∧
    c'.challenge = c2.challenge ∧ c'.now = c2.now ∧ c'.probe_answered = c2.probe_answered ∧
    (c'.ecn.ece_owed = true → c2.ecn.ece_owed = true ∨ c2.agreed.ecn = .On) := by
  obtain ⟨-, -, -, hnow, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -, -, hece, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  obtain ⟨t_on, t_off⟩ := TcpLayerTopCloseArriveClosingGoReplies.close_tail_heard lwB lwE env
    hst hrfin hseg hrst hsyn hack hverd hgo hrun
  refine ⟨fun h => (t_on h).1, t_off, by rw [hshape], hnow, by rw [hshape], fun h => ?_⟩
  exact ece_of_tail (b := rxInWin c s && ce) hece h

#print axioms close_tail_keeps

/-- **The peer's FIN across the receive tail of an ESTABLISHED / FIN-WAIT row**
(`OpenTailOut`; RFC 9293 section 3.10.7.4, eighth check): the state and
`recv.fin` (not taken) kept, or the FIN taken by `arrive_fin` with its ACK owed
and the state left for CLOSE-WAIT, CLOSING or TIME-WAIT (`openTail_new_state`). -/
theorem open_tail_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrfin : c.recv.fin = false)
    (out : TcpLayerTopOpenGoTail.OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    (c'.state = c2.state ∧ c'.recv.fin = false) ∨
    (c'.recv.fin = true ∧ c'.ack_owed = true ∧
      (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)) := by
  obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  obtain ⟨h5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5
  have k5 : c5.state = c2.state ∧ c5.recv.fin = c2.recv.fin := by
    rw [h5]; exact ⟨rfl, rfl⟩
  have k' : c'.state = c6.state ∧ c'.recv.fin = c6.recv.fin ∧
      (c6.ack_owed = true → c'.ack_owed = true) := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩
    · rw [e]; exact ⟨rfl, rfl, fun h => h⟩
    · rw [e]; exact ⟨rfl, rfl, fun _ => rfl⟩
  have f2 : c2.recv.fin = false := by rw [h2recv]; exact hrfin
  rcases step.fin with ⟨s6, r6⟩ | ⟨r6, o6, s6⟩
  · exact Or.inl ⟨k'.1.trans (s6.trans k5.1), k'.2.1.trans (r6.trans (k5.2.trans f2))⟩
  · refine Or.inr ⟨k'.2.1.trans r6, k'.2.2 o6, ?_⟩
    rw [k'.1]
    rcases TcpLayerTopHandshakeSynRecvGoTail.openTail_new_state step.state with e | e | e | e
    · exact absurd e s6
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

#print axioms open_tail_fin

/-- **The receive tail of an ESTABLISHED / FIN-WAIT row keeps an owed ACK**
(`OpenTailOut`): the pre-text steps keep `ack_owed` (`pre_text_shape_any`),
the text stage never clears it (`arrive_text`, arrive.rs), and the final row
keeps or sets it. -/
theorem open_tail_ackOwed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (out : TcpLayerTopOpenGoTail.OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    c2.ack_owed = true → c'.ack_owed = true := by
  obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  obtain ⟨h5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5
  have k5 : c5.ack_owed = c2.ack_owed := by rw [h5]
  intro h2
  have h6 := step.owed (k5.trans h2)
  rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩
  · subst e; exact h6
  · subst e; rfl

#print axioms open_tail_ackOwed

/-- **The ACK stage keeps the owed ACK of a FIN-WAIT-1 or CLOSING row**
(`arrive_ack_with_stage_detail_spec`): the stage row `r` keeps `ack_owed`, and
the ACK of our FIN moves FIN-WAIT-1 to FIN-WAIT-2 or CLOSING to TIME-WAIT
without touching it. -/
theorem ack_ackOwed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst : c.state = .FinWait1 ∨ c.state = .Closing) :
    c2.ack_owed = c.ack_owed := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, -, -⟩ :=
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
  obtain ⟨step3, c3, r, hrun3, -, -, -, r_owed, -, -, -, -, -, -, -, -, -, -, -, hfa⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
      sack_len ack hlift hrange env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst c3
  obtain ⟨hF, hW, hC⟩ := hfa
  cases hf : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
  · obtain ⟨-, e⟩ := hF hf
    rw [e]; exact r_owed
  · rcases hst with h | h
    · obtain ⟨-, hoff, hon⟩ := hW hf h
      rcases (show r.idle = .Off ∨ r.idle = .On by cases r.idle <;> simp) with hidle | hidle
      · rw [hoff hidle]; exact r_owed
      · obtain ⟨idl, w, e, -⟩ := hon hidle
        rw [e]; exact r_owed
    · obtain ⟨-, tm, e, -⟩ := hC hf h
      rw [e]; exact r_owed

#print axioms ack_ackOwed

/-- **A SYN-unacknowledged state after the receive tail of an ESTABLISHED /
FIN-WAIT row** (`OpenTailOut`): the tail keeps the state or moves it as
`OpenTailState` says, so FIN-WAIT-1 or CLOSING after it means FIN-WAIT-1 before. -/
theorem open_tail_synUnacked (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (out : TcpLayerTopOpenGoTail.OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    TcpLayerTopRowReads.SynUnackedState c'.state → c2.state = .FinWait1 := by
  intro hsu
  obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  obtain ⟨h5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5
  have s5 : c5.state = c2.state := by rw [h5]
  have s' : c'.state = c6.state := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩ <;> subst e <;> rfl
  rw [s'] at hsu
  rcases step.state with e | ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · rw [e, s5] at hsu
    rcases hsu with g | g | g
    · rcases h2st with f | f | f <;> rw [f] at g <;> cases g
    · exact g
    · rcases h2st with f | f | f <;> rw [f] at g <;> cases g
  · rcases hsu with g | g | g <;> rw [e] at g <;> cases g
  · rw [← s5]; exact e
  · rw [← s5]; exact e
  · rcases hsu with g | g | g <;> rw [e] at g <;> cases g

#print axioms open_tail_synUnacked

/-- **`recv_fin_state` across the receive tail of a CLOSE-WAIT / CLOSING /
LAST-ACK row** (`close_tail_any`): the peer's FIN stays taken (the receive side
is the old row's) and the state stays out of FIN-WAIT-1. -/
theorem close_tail_recvFinState (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    TcpLayerTopRowReads.RecvFinState c' := by
  obtain ⟨-, h2st, hst', -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hrecv : c'.recv = c2.recv := by rw [hshape]
  have hfin : c'.recv.fin = true := by rw [hrecv, h2recv]; exact hrfin
  refine TcpLayerTopRowReads.recvFinState_of_fin hfin ?_
  rw [hst']
  rcases h2st with e | e | e | e <;> rw [e] <;> intro h <;> cases h

#print axioms close_tail_recvFinState

/-- **`GoKeeps` across the ACK stage and a tail** that keeps what `TailKeep`
reads and the facts `open_tail_keeps` / `close_tail_keeps` give. -/
theorem goKeeps_of (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (k : TailKeep c2 c')
    (t : (c2.idle = .On → c'.probes_unanswered = 0#u8) ∧
      (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) ∧
      c'.challenge = c2.challenge ∧ c'.now = c2.now ∧ c'.probe_answered = c2.probe_answered ∧
      (c'.ecn.ece_owed = true → c2.ecn.ece_owed = true ∨ c2.agreed.ecn = .On)) :
    GoKeeps c c' := by
  obtain ⟨t_on, t_off, t_ch, t_now, t_pa, t_ece⟩ := t
  obtain ⟨a_pu, a_idle, a_now, a_ch, a_ps, a_ece, a_una, a_pa⟩ := ack_keeps lwB lwE env hgo
  obtain ⟨-, -, -, a_ag, -, -, a_iss, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  refine ⟨fun hon => t_on (a_idle.trans hon), fun hoff => (t_off (a_idle.trans hoff)).trans a_pu,
    t_ch.trans a_ch, t_now.trans a_now, k.agreed.trans a_ag, by rw [k.send, a_iss],
    by rw [k.send]; exact a_una, by rw [k.retrans, a_ps], ?_, fun h => ?_⟩
  · rw [t_pa]; exact a_pa
  · rcases t_ece h with e | e
    · exact Or.inl (by rw [← a_ece]; exact e)
    · exact Or.inr (by rw [← a_ag]; exact e)

#print axioms goKeeps_of

/-- **`FinAckOwed` after a CLOSE-WAIT, CLOSING or LAST-ACK row's step**: the
row took the peer's FIN before. The ACK stage keeps the ACK owed and, outside
TIME-WAIT, the delayed-ACK timer (`close_ack_stage_owed`); the tail keeps the
timer outside TIME-WAIT and never clears the ACK owed (`close_tail_any`). -/
theorem reads_finAckOwed_close (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
    (old : TcpLayerTopRowReads.FinAckOwed c) : TcpLayerTopRowReads.FinAckOwed c' := by
  intro _ ntw _ tack
  obtain ⟨-, -, hst', -, -, -, -, -, -, -, -, -, -, -, -, htm, -, -, -, -, -, -, -, howed, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  obtain ⟨owed, tmr⟩ :=
    TcpLayerTopCloseArriveClosingGoMatch.close_ack_stage_owed lwB lwE env hm hst hrfin hseg hrst
      hsyn hack hverd hgo hrun
  have hta : c'.timers.ack = c2.timers.ack := by
    rcases htm with ⟨-, h, -⟩ | ⟨htw2, -⟩
    · exact h
    · exact absurd (hst'.trans htw2) ntw
  have hc4 : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hcntw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> nofun
  apply howed
  rw [owed]
  exact old hc4 hcntw hrfin (by rw [← tmr ntw, ← hta]; exact tack)

#print axioms reads_finAckOwed_close

/-- **`FinAckOwed` after an ESTABLISHED / FIN-WAIT row's step** (`open_tail_fin`):
the row has not taken the peer's FIN, or took it in the text stage and owes its
ACK. -/
theorem reads_finAckOwed_open {c' : conn.Conn B E} {st : conn.State}
    (h : (c'.state = st ∧ c'.recv.fin = false) ∨
      (c'.recv.fin = true ∧ c'.ack_owed = true ∧
        (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait))) :
    TcpLayerTopRowReads.FinAckOwed c' := by
  intro _ _ fin _
  rcases h with ⟨-, f⟩ | ⟨-, o, -⟩
  · rw [f] at fin; cases fin
  · exact o

#print axioms reads_finAckOwed_open

/-- **`RtoArmed` after the ACK stage of an open row that stays out of TIME-WAIT**
(RFC 6298 section 5). An ACK of new data short of SND.MAX leaves the timer armed
(`AckRtoArmed`; its held case is outside a timer hold); a full ACK leaves nothing
outstanding. An ACK of nothing new keeps SND.UNA, SND.MAX, the clock and the RTT
state, never clears the timer hold (`same_ack_ecn_walk`, `same_ack_handle_ece`,
`duplicate_ecn`), and keeps the timer or arms it at now + RTO (`handle_ece`):
the old row's disjunct, or `rto_deadline_armed`. -/
theorem ack_rtoArmed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (h2tw : c2.state ≠ .TimeWait) (old : TcpLayerTopRowReads.RtoArmed c) :
    TcpLayerTopRowReads.RtoArmed c2 := by
  intro _ hold lt
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have h2nc : c2.state ≠ .Closed := by
    rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rcases env.state with h | h | h | h | h | h <;> rw [h] <;> nofun
    · nofun
    · nofun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, a_max, -, -, -, a_now, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    a_fa⟩ := hin2 hrange
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data: armed short of SND.MAX, nothing outstanding at it.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      rw [hu2, a_max] at lt
      exact lt
    rcases harmed hadv hackmax h2nc h2tw with h | h | ⟨hh, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [hh] at hold; cases hold
  · -- An ACK of nothing new.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    have hu2 : c2.send.una = c.send.una := by rw [a_una]; simp [hadv]
    have lt0 : c.send.una.val < c.send.max.val := by
      rw [hu2, a_max] at lt
      exact lt
    -- the timer hold is never cleared
    have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, ⟨-, e1iss⟩,
        hecev, hcall, hskip, hframe, -, -, -, -, -, hdup0, hnodup0, hk30, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwE env.sacked hlim env.cong env.state
        hgo hlift hle
    have hk3 : TcpLayerTopDataGeneralGoSameAckFields.EcnKeep s3 c2 ∨
        TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 :=
      (hk30.imp_left (Or.imp_left And.left)).resolve_right fun hcl => h2tw hcl.2
    obtain ⟨fmss, -, -, -, -, -, -⟩ := hframe
    obtain ⟨-, -, -, c24, -, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (iR := iR) (iM := iM)
        (eR := eR) (eM := eM) (sg := sg) e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt e1iss hecev
        hcall hskip
    have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
    have d2 : s3.ecn.timer_hold = s2.ecn.timer_hold := by
      by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
      · exact (TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2
          (hdup0 hB.1 hB.2)).2.1
      · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
        rw [this]
    have khold : c2.ecn.timer_hold = s3.ecn.timer_hold := by
      rcases hk3 with k | k
      · rw [k.1]
      · rw [k.1]
        unfold TcpLayerArrive.sackEntryEcn
        split <;> rfl
    have hold0 : c.ecn.timer_hold = false := by
      cases h : c.ecn.timer_hold
      · rfl
      · have := c24 h
        rw [← d2, ← khold, hold] at this
        cases this
    -- the RTT state kept, the timer kept or armed at now + RTO
    have fin : ∀ (rt : c2.rtt = c.rtt) (e : c2.timers.retransmit = c.timers.retransmit ∨
        c2.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)),
        c2.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ c2.now.val + max 1000 c2.rtt.rto.val := by
      intro rt e
      rcases e with e | e
      · exact TcpLayerTopRowReads.rtoDisj_of_same e (congrArg (·.rto) rt) (by rw [a_now])
          (old four hold0 lt0)
      · rw [e, a_now, rt]
        exact TcpLayerTopDataGeneralGo.rto_deadline_armed c
    obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, hfa⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
        sack_len ack hlift hrange env.state env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun3
    obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    subst c3
    obtain ⟨r_rtt, -, -, ⟨r_rt, -⟩, -⟩ := r_same hadv
    have viaR : c2.rtt = r.rtt → c2.timers.retransmit = r.timers.retransmit →
        c2.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ c2.now.val + max 1000 c2.rtt.rto.val :=
      fun e1 e2 => fin (e1.trans r_rtt) (by rw [e2]; exact r_rt)
    obtain ⟨hF, hW1, hC⟩ := hfa
    cases hf : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, e⟩ := hF hf
      rw [e] at viaR ⊢
      exact viaR rfl rfl
    · by_cases h1 : c.state = .FinWait1
      · obtain ⟨-, off, on⟩ := hW1 hf h1
        cases hid : r.idle
        · rw [off hid] at viaR ⊢
          exact viaR rfl rfl
        · obtain ⟨idl, w, e, -⟩ := on hid
          rw [e] at viaR ⊢
          exact viaR rfl rfl
      by_cases h2 : c.state = .Closing
      · obtain ⟨-, tm, e, -⟩ := hC hf h2
        exact absurd (show c2.state = .TimeWait by rw [e]) h2tw
      by_cases h3 : c.state = .LastAck
      · obtain ⟨hdrop, -⟩ := (a_fa.2 hf).2.2.1 h3
        cases hdrop
      obtain ⟨s_rtt, -, -, ⟨s_rt, -⟩, -⟩ := hsame h1 h2 h3 hrange hadv
      exact fin s_rtt s_rt

#print axioms ack_rtoArmed

/-- **An ACK stage that leaves SND.UNA keeps the send buffer**
(`arrive_ack_with_sync_total_detail_spec`: `advance_una_inner` runs only on an
ACK of new data). -/
theorem ack_buffer_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    c2.send_buffer.len.val ≤ c.send_buffer.len.val ∧
      (c2.send.una = c.send.una → c2.send_buffer = c.send_buffer) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwin, -⟩ :=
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, -⟩ := hin2 hrange
  obtain ⟨_, _, drop, keep⟩ := hwin hrange
  by_cases advances : c.send.una.val < ack.val
  · refine ⟨by rw [(drop advances).1]; exact Nat.sub_le _ _, fun una => ?_⟩
    rw [a_una, ite_eq_left advances] at una
    rw [una] at advances
    omega
  · have same := keep advances
    exact ⟨by rw [same], fun _ => same⟩

theorem ack_buffer_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hu : c2.send.una = c.send.una) : c2.send_buffer = c.send_buffer :=
  (ack_buffer_frame lwB lwE env hgo).2 hu

#print axioms ack_buffer_kept

/-- **The receive tail of a CLOSE-WAIT, CLOSING or LAST-ACK row** keeps the send
buffer and the send sequence (`close_tail_any`), and a CLOSING row after the
step was CLOSING before it (`ack_go_facts`: the ACK stage moves CLOSING only to
TIME-WAIT). -/
theorem close_tail_buffer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    c'.send_buffer = c2.send_buffer ∧ c'.send = c2.send ∧
      (c'.state = .Closing → c.state = .FinWait1 ∨ c.state = .Closing) := by
  obtain ⟨-, -, hst', -, -, -, -, -, k_send, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  refine ⟨by rw [hshape], k_send, fun hcl => ?_⟩
  rw [hst'] at hcl
  rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩
  · rw [← e]; exact Or.inr hcl
  · rw [e] at hcl; cases hcl
  · rw [e] at hcl; cases hcl

#print axioms close_tail_buffer

/-- **The receive tail of an ESTABLISHED / FIN-WAIT row** (`OpenTailOut`) keeps
the send buffer (`pre_text_shape_any`, `TailFrame`), and enters CLOSING only from
FIN-WAIT-1 (`OpenTailState`). -/
theorem open_tail_buffer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (out : TcpLayerTopOpenGoTail.OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    c'.send_buffer = c2.send_buffer ∧ (c'.state = .Closing → c2.state = .FinWait1) := by
  obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  obtain ⟨h5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5
  have b5 : c5.send_buffer = c2.send_buffer := by rw [h5]
  have s5 : c5.state = c2.state := by rw [h5]
  have b6 : c6.send_buffer = c5.send_buffer := by
    have f := step.frame
    unfold TailFrame at f
    rw [f]
  have e' : c'.send_buffer = c6.send_buffer ∧ c'.state = c6.state := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
  refine ⟨e'.1.trans (b6.trans b5), fun hcl => ?_⟩
  rw [e'.2] at hcl
  rcases step.state with e | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
  · rw [e, s5] at hcl
    rcases h2st with h | h | h <;> rw [h] at hcl <;> cases hcl
  · rw [e] at hcl; cases hcl
  · rw [← s5]; exact e
  · rw [e] at hcl; cases hcl
  · rw [e] at hcl; cases hcl

#print axioms open_tail_buffer

/-- **`ClosingNoText` after the step**: a CLOSING row with SND.UNA = ISS after
the step had SND.UNA = ISS before (SND.UNA only rises past ISS, `ack_keeps`),
so the ACK stage kept the send buffer (`ack_buffer_kept`) and the tail did
(`hbuf`); the row was CLOSING (the old row's `ClosingNoText`) or FIN-WAIT-1
(`syn_unacked_no_text`, RFC 9293 section 3.10.4: CLOSE in SYN-RECEIVED sends the
FIN only with no data pending). -/
theorem reads_closingNoText (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hbuf : c'.send_buffer = c2.send_buffer) (hsend : c'.send = c2.send)
    (hcl : c'.state = .Closing → c.state = .FinWait1 ∨ c.state = .Closing)
    (old : TcpLayerTopRowReads.ClosingNoText c) : TcpLayerTopRowReads.ClosingNoText c' := by
  intro cl hu
  obtain ⟨-, -, -, -, -, -, hiss, -, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  obtain ⟨-, -, -, -, -, -, hle, -⟩ := ack_keeps lwB lwE env hgo
  rw [hsend] at hu
  have hv : c2.send.una.val = c.send.una.val := by
    have h1 := congrArg UScalar.val hu
    have h2 := congrArg UScalar.val hiss
    have := env.iss_le_una
    omega
  have hu2 : c2.send.una = c.send.una := UScalar.eq_of_val_eq hv
  have hu0 : c.send.una = c.send.iss := by rw [← hu2, hu, hiss]
  rw [hbuf, ack_buffer_kept lwB lwE env hgo hu2]
  rcases hcl cl with h | h
  · exact hm.syn_unacked_no_text (by rw [h]; trivial) hu0 h
  · exact old h hu0

#print axioms reads_closingNoText

end Steps

/-! ## The row reads that read only what `GoKeeps` keeps -/

section Reads

variable {Bf Rn : Type} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}

/-- **No keep-alive counted unanswered** after the step: `heard` clears the
count with the idle machinery on; with it off, keep-alives are off
(`hfar`) and the old row counted none (`ka_off_probes`). -/
theorem reads_probes_zero (gk : GoKeeps c c') (four : HasFourTuple c.state)
    (old : RowReads c inc) (hfar : c.idle = .Off → c.keep_alive_ms = seq.FAR) :
    c'.probes_unanswered = 0#u8 := by
  cases hid : c.idle with
  | On => exact gk.probes_on hid
  | Off => exact (gk.probes_off hid).trans (old.ka_off_probes four (hfar hid))

/-- **ECN not agreed: no ECN-Echo owed** (`ecn_off_quiet`): the agreement is
kept and an ECN-Echo owed after the step was owed before. -/
theorem reads_ecnOffQuiet (gk : GoKeeps c c') (four : HasFourTuple c.state)
    (old : RowReads c inc) :
    HasFourTuple c'.state → c'.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = false := by
  intro _ off
  rw [gk.agreed] at off
  cases h : c'.ecn.ece_owed with
  | false => rfl
  | true =>
    rcases gk.ece h with e | e
    · have h0 := old.ecn_off_quiet four off
      rw [e] at h0
      cases h0
    · rw [e] at off
      cases off

/-- **The challenge-ACK window and count** (`challenge_sync`, RFC 5961
section 7): the challenge state and the clock are kept and the log only grows
(`challengeCountSince_le_append`). -/
theorem reads_challengeSync (gk : GoKeeps c c') (four : HasFourTuple c.state)
    (old : RowReads c inc) (hag : inc'.agreed = inc.agreed)
    {es : List (Entry Msg)} (hlog : entries inc'.log = entries inc.log ++ es) :
    HasFourTuple c'.state → c'.challenge.window_ms.val ≤ c'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), c'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc'.agreed
          (entries inc'.log) c'.challenge.window_ms.val := by
  intro _
  obtain ⟨hw, hcount⟩ := old.challenge_sync four
  refine ⟨by rw [gk.challenge, gk.now]; exact hw, fun rb key => ?_⟩
  rw [gk.challenge, hag, hlog]
  exact Nat.le_trans (hcount rb key)
    (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _)

/-- **The probe marks against the effective probes sent** (`probe_sync`): the
probe mark is kept, the effective probes of the log are kept (`eff`), and the
probe answer is kept or set on a row that had seen a probe. -/
theorem reads_probeSync (gk : GoKeeps c c') (four : HasFourTuple c.state)
    (old : RowReads c inc)
    (eff : effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto) :
    HasFourTuple c'.state →
      (c'.retrans.probe_seen = true ↔
        ((withPrefix inc'.proto).any fun pe => match pe.2 with
          | .sent x => isEffProbe inc'.agreed pe.1 x.seg | _ => false) = true) ∧
      (c'.probe_answered = conn.Answered.Yes → c'.retrans.probe_seen = true) := by
  intro _
  have h : (c.retrans.probe_seen = true ↔ effProbeAny inc.agreed inc.proto = true) ∧
      (c.probe_answered = conn.Answered.Yes → c.retrans.probe_seen = true) :=
    old.probe_sync four
  show (c'.retrans.probe_seen = true ↔ effProbeAny inc'.agreed inc'.proto = true) ∧
    (c'.probe_answered = conn.Answered.Yes → c'.retrans.probe_seen = true)
  rw [gk.probe_seen, eff]
  refine ⟨h.1, fun ya => ?_⟩
  rcases gk.answered with e | ⟨-, seen⟩
  · rw [e] at ya; exact h.2 ya
  · exact seen

/-- **TIME-WAIT has no hand-off pending** (`tw_no_handoff`), from the recovery
record of the final row (`DeferredOriginRowInv.non_live_no_handoff`). -/
theorem reads_twNoHandoff (hrc : RowRecovery c' inc') :
    c'.state = .TimeWait → c'.retrans.first_handoff = conn.FirstHandoff.None := fun tw =>
  (hrc.deferred_origin (TcpLayerTopRowReads.four_of_timeWait tw)).non_live_no_handoff
    (Or.inr (Or.inr tw))

/-- **SND.UNA = ISS: no probe seen** (`syn_unseen`): the probe mark and ISS are
kept, and SND.UNA only rises from at least ISS, so SND.UNA = ISS after the step
only where it was before. -/
theorem reads_synUnseen (gk : GoKeeps c c') (four : HasFourTuple c.state)
    (ntw : c.state ≠ .TimeWait) (old : RowReads c inc)
    (iss_le : c.send.iss.val ≤ c.send.una.val) :
    c'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen c' := by
  intro _
  refine TcpLayerTopRowSynUnacked.unseen_of_step (old.syn_unseen ntw) (fun _ => four)
    (fun hui => ?_) (fun hp => by rw [← gk.probe_seen]; exact hp)
  apply UScalar.eq_of_val_eq
  have h1 := congrArg UScalar.val hui
  have h2 := congrArg UScalar.val gk.iss
  have h3 := gk.una_le
  omega

/-- **The owed <SYN,ACK> head** (`synack_head`): the agreement is kept and the
log grows past the peer's SYN (`head_append_synced`). -/
theorem reads_synackHead (four : HasFourTuple c.state) (ntw : c.state ≠ .TimeWait)
    (old : RowReads c inc) (hag : inc'.agreed = inc.agreed) {es : List Event}
    (hp : inc'.proto = inc.proto ++ es) (hps : (peerSyn inc.proto).isSome = true) :
    HasFourTuple c'.state → c'.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc' := by
  intro _ _
  unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
  rw [hag, hp]
  exact TcpLayerTopRowSynUnacked.head_append_synced inc.proto es hps (old.synack_head four ntw)

end Reads

/-- **`recv_fin_state` of the final row of an ESTABLISHED / FIN-WAIT row**
(`open_tail_fin`): the state kept out of CLOSE-WAIT with the FIN not taken, or
the FIN taken and the state out of FIN-WAIT-1. -/
theorem reads_recvFinState_open {Bf Rn : Type} {c2 c' : conn.Conn Bf Rn}
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h : (c'.state = c2.state ∧ c'.recv.fin = false) ∨
      (c'.recv.fin = true ∧ c'.ack_owed = true ∧
        (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait))) :
    TcpLayerTopRowReads.RecvFinState c' := by
  rcases h with ⟨st, fin⟩ | ⟨fin, -, st⟩
  · refine TcpLayerTopRowReads.recvFinState_of_not_fin fin ?_
    rw [st]
    rcases h2st with e | e | e <;> rw [e] <;> intro h <;> cases h
  · refine TcpLayerTopRowReads.recvFinState_of_fin fin ?_
    rcases st with e | e | e <;> rw [e] <;> intro h <;> cases h

/-- **The effective probes of the log after a processed arrival** (`eff` of
`reads_probeSync`): the arrival and `cwndReduced` reactions send nothing. -/
theorem eff_received_cwnd {a : Agreed} {p : List Event} {x : Rx} {ws : List Event}
    (hcw : TcpLayerTopDataGeneralGoAckObs.CwndOnly ws) :
    effProbeAny a (p ++ [.received x] ++ ws) = effProbeAny a p := by
  exact (TcpLayerTopRowReads.effProbeAny_append_no_sent a (p ++ [Event.received x]) ws
      (fun e he => by obtain ⟨t, rfl⟩ := hcw e he; trivial)).trans
    (TcpLayerTopRowsInvPlusClose.effProbeAny_snoc_received a p x)

end TcpLayerTopOpenGoReads
