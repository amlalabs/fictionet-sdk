import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields
/-! # SYN-SENT crossing `<SYN>`: the per-slot clauses of the SYN-RECEIVED row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without ACK on a
SYN-SENT connection sets RCV.NXT = SEG.SEQ + 1 and IRS = SEG.SEQ, enters
SYN-RECEIVED, and answers `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>`
(simultaneous open, section 3.5 figure 7). The native row moves SND.NXT back
to ISS and owes the ACK, so the next pull sends the SYN,ACK.

`crossing_procRowOk`: `ProcRowOk` of the row `after` that branch leaves, for
the record after it (`crossingInc inc a' x m`) and the call log with the
arrival, given that row's `RowMatchesInc`. The row owes its SYN,ACK (`owes`,
`ack_owed`), which discharges the `DueInv` clauses; the send side keeps
SND.UNA = ISS with our SYN outstanding; the receive window is RCV.NXT =
RCV.NXT + 0 until the SYN,ACK's ACK; the keep-alive clocks restart
(`heard`, RFC 9293 section 3.8.4) and the user timeout counts from the
outstanding SYN (RFC 9293 section 3.8.3 R2).

* `crossingRow`, `crossing_spec_sound`: the row the native branch returns, as
  an update of the row `agree` returns, and the soundness of its cold mask;
* `crossing_native`: that row against the SYN-SENT row it comes from (the
  parts the clauses read and the idle timers);
* `utd_congr`, `utd_far_of_utm`, `utd_outstanding`, `kad_far`, `kav_far`:
  the user-timeout and keep-alive deadlines of SYN-SENT and SYN-RECEIVED rows.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralProcRow
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopHandshakeSynSentTake (has_spec)
open TcpLayerTopHandshakeConnOps (fromU64U16_val fromU64U32_val)
open TcpLayerTopHandshakeSynSentCrossingRow (CrossingEcnSetup)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)
open TcpLayerTopHandshakeSynSentEstFacts (agreeWs)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingProcRow

/-! ## Deadlines of SYN-SENT and SYN-RECEIVED rows -/

section
variable {B E : Type}

/-- RFC 9293 section 3.8.3 (R2) on a row whose SYN is SND.UNA: the user
timeout reads the same parts in SYN-SENT and SYN-RECEIVED. -/
theorem utd_congr (c d : conn.Conn B E)
    (hc : c.state = .SynSent) (hd : d.state = .SynReceived)
    (hcu : c.send.una = c.send.iss) (hdu : d.send.una = d.send.iss)
    (h1 : d.user_timeout_ms = c.user_timeout_ms) (h2 : d.send.iss = c.send.iss)
    (h3 : d.send.max = c.send.max) (h4 : d.outstanding_since = c.outstanding_since)
    (h5 : d.keep_alive_ms = c.keep_alive_ms) (h6 : d.probes_unanswered = c.probes_unanswered)
    (h7 : d.last_heard = c.last_heard) (h8 : d.keep_alive_from = c.keep_alive_from)
    (h9 : d.rtt = c.rtt) :
    userTimeoutDeadline c = userTimeoutDeadline d := by
  unfold userTimeoutDeadline
  simp [hc, hd, hcu, hdu, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem utd_far_of_utm (d : conn.Conn B E) (h : d.user_timeout_ms = seq.FAR) :
    userTimeoutDeadline d = seq.FAR.val := by
  unfold userTimeoutDeadline
  simp [h]

/-- A SYN-RECEIVED row with our SYN outstanding: the user timeout runs from
the outstanding octet (RFC 9293 section 3.8.3, R2). -/
theorem utd_outstanding (d : conn.Conn B E) (hd : d.state = .SynReceived)
    (hdu : d.send.una = d.send.iss) (hlt : d.send.iss.val < d.send.max.val)
    (hutm : d.user_timeout_ms ≠ seq.FAR) :
    userTimeoutDeadline d = min (d.outstanding_since.val + d.user_timeout_ms.val) seq.FAR.val := by
  unfold userTimeoutDeadline
  simp [hd, hdu, hutm, hlt]

/-- RFC 9293 section 3.8.4: no keep-alive before the connection is
established. -/
theorem kad_far (d : conn.Conn B E) (hd : d.state = .SynReceived) :
    keepAliveDeadline d = seq.FAR.val := by
  unfold keepAliveDeadline
  simp [hd]

theorem kav_far (c : conn.Conn B E) (h1 : c.keep_alive_owed = .No) (h2 : c.state = .SynSent) :
    TcpLayerTopCloseArriveSpec.keepAliveVal c = seq.FAR := by
  unfold TcpLayerTopCloseArriveSpec.keepAliveVal
  simp [h1, h2]

end

/-! ## The native row -/

/-- The row the crossing branch of `arrive_syn_sent` returns, as an update of
the row `agree` returns. -/
def crossingRow {B E : Type} (c2 : conn.Conn B E) (oldRecovery : congestion.Recovery)
    (mask flags : U8) (wnd wl2 : U64) :
    conn.Conn B E :=
  { c2 with
    incarnation :=
      { c2.incarnation with
        state := .SynReceived
        ack_owed := true
        cold_mask := mask
        congestion := { c2.incarnation.congestion with recovery :=
          if oldRecovery = .Timeout then .Timeout else c2.incarnation.congestion.recovery }
        agreed := if CrossingEcnSetup c2 flags then
            { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed
        send := { c2.incarnation.send with
          window := wnd, wl1 := c2.incarnation.recv.irs, max_window := wnd,
          next := c2.incarnation.send.iss, wl2 := wl2 }
        send_cold := { c2.incarnation.send_cold with
          crossing := if c2.incarnation.send.iss < c2.incarnation.send.max then
            .Awaited else .Settled
          first_syn_ack := if c2.incarnation.send.iss < c2.incarnation.send.max then
            .Owed else c2.incarnation.send_cold.first_syn_ack } } }

theorem crossingRow_receive_shift {B E : Type} (c2 : conn.Conn B E) (oldRecovery : congestion.Recovery)
    (mask flags : U8) (wnd wl2 : U64) :
    (crossingRow c2 oldRecovery mask flags wnd wl2).agreed.receive_shift = c2.agreed.receive_shift := by
  show (if CrossingEcnSetup c2 flags then
    ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).receive_shift = _
  split <;> rfl

theorem crossingRow_scaling {B E : Type} (c2 : conn.Conn B E) (oldRecovery : congestion.Recovery)
    (mask flags : U8) (wnd wl2 : U64) :
    (crossingRow c2 oldRecovery mask flags wnd wl2).agreed.scaling = c2.agreed.scaling := by
  show (if CrossingEcnSetup c2 flags then
    ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).scaling = _
  split <;> rfl

/-- `arrive_syn_sent_crossing_spec` with the cold mask the branch refreshes:
the row it returns has a sound cold mask. -/
theorem crossing_spec_sound {B E : Type}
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
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) :
    ∃ (c1 c2 : conn.Conn B E) (irs nxt wnd wl2 : U64) (mask : U8),
      alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok c1 ∧
      arrive.Conn.agree bR bM eR eM
        { c1 with
          incarnation :=
            { c1.incarnation with
              last_ack_sent := nxt
              recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
              recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok c2 ∧
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
        ok (.None, crossingRow c2 c1.incarnation.congestion.recovery mask seg.flags wnd wl2) ∧
      ColdMaskSound (crossingRow c2 c1.incarnation.congestion.recovery mask seg.flags wnd wl2) := by
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  obtain ⟨c1, hheard, -⟩ := TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
    { c with owes := true } c.now
  have hsq := fromU64U32_val seg.seq
  obtain ⟨irs, hirs, hirsv⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  obtain ⟨nxt, hnxt, hnxtv⟩ := ok_of_spec (UScalar.add_spec (x := irs) (y := 1#u64) (by scalar_tac))
  let c1' : conn.Conn B E :=
    { c1 with
      incarnation :=
        { c1.incarnation with
          last_ack_sent := nxt
          recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
          recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
  obtain ⟨c2, hagree, -⟩ := TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM c1' mss ws seg.stamps
    sack_perm shift hshift
  have hwin := fromU64U16_val seg.window
  have hak := fromU64U32_val seg.ack
  obtain ⟨wl2, hwl2, hwl2v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.ack) (by scalar_tac))
  have rcm := fun x : conn.Conn B E =>
    TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM x
  choose mk hmk hmkd using rcm
  let ag : conn.Agreed := if CrossingEcnSetup c2 seg.flags then
    { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed
  let cg := { c2.incarnation.congestion with recovery :=
    if c1.incarnation.congestion.recovery = congestion.Recovery.Timeout then congestion.Recovery.Timeout
    else c2.incarnation.congestion.recovery }
  let x3 : conn.Conn B E :=
    { c2 with incarnation := { c2.incarnation with agreed := ag, congestion := cg } }
  let wnd := core.convert.num.FromU64U16.from seg.window
  let x4 : conn.Conn B E :=
    { c2 with
      incarnation :=
        { c2.incarnation with
          state := .SynReceived
          cold_mask := mk x3
          agreed := ag
          congestion := cg
          send :=
            { c2.incarnation.send with
              window := wnd
              wl1 := c2.incarnation.recv.irs
              max_window := wnd }
          send_cold := { c2.incarnation.send_cold with
            crossing := if c2.incarnation.send.iss < c2.incarnation.send.max then
              .Awaited else .Settled
            first_syn_ack := if c2.incarnation.send.iss < c2.incarnation.send.max then
              .Owed else c2.incarnation.send_cold.first_syn_ack } } }
  have hrun : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, crossingRow c2 c1.incarnation.congestion.recovery (mk x4) seg.flags wnd wl2) := by
    unfold crossingRow
    unfold arrive.Conn.arrive_syn_sent
    simp only [has_spec, bind_ok, noAck, noRst, synSet, room, positive, Bool.false_eq_true,
      ↓reduceIte, hheard, lift, hirs, hnxt]
    have hbind : ∀ {α β : Type} {m : Result α} {f : α → Result β} {v : α},
        m = ok v → (do let x ← m; f x) = f v := fun h => by rw [h, bind_ok]
    refine (hbind
      (v := (c1.incarnation.congestion.recovery,
        decide (c1.incarnation.congestion.recovery = congestion.Recovery.Timeout))) ?_).trans ?_
    · cases c1.incarnation.congestion.recovery <;> rfl
    refine (hbind hagree).trans ?_
    refine (hbind (v := { c2 with incarnation.congestion := cg }) ?_).trans ?_
    · cases recovery : c1.incarnation.congestion.recovery <;> simp [cg, recovery]
    simp only [hmk, bind_ok, hwl2, x4, x3, ag, cg, wnd]
    obtain ⟨⟨en, eo, co, ru, th⟩, hE⟩ : ∃ e, c2.incarnation.ecn = e := ⟨_, rfl⟩
    obtain ⟨⟨sm, rm, ss, rs, st, sc, sk, ae⟩, hA⟩ : ∃ a, c2.incarnation.agreed = a := ⟨_, rfl⟩
    rw [hE, hA]
    cases en <;>
      by_cases hlt : c2.incarnation.send.iss < c2.incarnation.send.max <;>
      by_cases hece : ((seg.flags &&& arrive.ECE) != 0#u8) = true <;>
      by_cases hcwr : ((seg.flags &&& arrive.CWR) != 0#u8) = true <;>
      simp [CrossingEcnSetup, hlt, hece, hcwr, hE, hA, hmk]
  refine ⟨c1, c2, irs, nxt, wnd, wl2, mk x4, hheard, hagree, hrun, ?_⟩
  have h := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM x4 (mk x4) (hmk x4)
  unfold ColdMaskSound coldTx coldRx at h ⊢
  exact h

#print axioms crossing_spec_sound

/-- The SYN-RECEIVED row a crossing `<SYN>` leaves against the SYN-SENT row
it comes from: the parts `ProcRowOk` reads beyond `arrive_syn_sent_crossing_facts`.
`heard` restarts the keep-alive clocks when the idle timers are on (RFC 9293
section 3.8.4); `agree` sets the window shifts from the SYN's Window Scale
option (RFC 7323 section 2.2) and opens the congestion state at ISS (RFC 5681
section 3.1). -/
theorem crossing_native {B E : Type}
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
    (hst : row.incarnation.state = .SynSent)
    (huna : row.incarnation.send.una = row.incarnation.send.iss) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    ColdMaskSound after ∧
    after.sacked = row.sacked ∧ after.send_buffer = row.send_buffer ∧
    after.settings = row.settings ∧ after.challenge = row.challenge ∧
    after.rtt = row.rtt ∧ after.rtt_config = row.rtt_config ∧
    after.retrans = row.retrans ∧ after.outstanding_since = row.outstanding_since ∧
    after.send_cold.ts_offset = row.send_cold.ts_offset ∧
    after.tx_base_sum = row.tx_base_sum ∧ after.tx_max_len = row.tx_max_len ∧
    after.reopen = row.reopen ∧ after.tw_at_far = row.tw_at_far ∧
    after.idle = row.idle ∧ after.incarnation.isn = row.incarnation.isn ∧
    after.agreed.receive_shift = (agreeWs ws shift).2.1 ∧
    after.agreed.scaling = (agreeWs ws shift).2.2 ∧
    after.congestion.mss.val ≤ 1460 ∧ after.congestion.recover = row.send.iss ∧
    (row.idle = .Off →
      after.keep_alive_at = row.keep_alive_at ∧ after.user_timeout_at = row.user_timeout_at ∧
      after.timers.idle = row.timers.idle ∧ after.timers.wake = row.timers.wake ∧
      after.keep_alive_owed = row.keep_alive_owed ∧
      after.keep_alive_from = row.keep_alive_from ∧ after.last_heard = row.last_heard) ∧
    (row.idle = .On →
      after.keep_alive_at = seq.FAR ∧
      after.user_timeout_at.val = userTimeoutDeadline after ∧
      after.timers.idle.val = after.user_timeout_at.val ∧
      after.timers.wake.val = min after.timers.retransmit.val
        (min after.timers.ack.val
          (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) ∧
      after.keep_alive_owed = .No ∧ after.keep_alive_from = clock ∧ after.last_heard = clock) ∧
    after.send_cold.rxt = row.send_cold.rxt ∧ after.incarnation.resend = row.incarnation.resend := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, hheard, hagree, hrun, hsound⟩ :=
    crossing_spec_sound bR bM eR eM { row with now := clock } mss ws sack_perm seg bytes shift v
      noAck noRst synSet room positive hshift
  rw [harr] at hrun
  have hafter := (Prod.mk.inj (TcpLayerArrive.ok_inj hrun)).2
  -- `agree`: the congestion state it opens.
  obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -, -, -, hcm, hcr,
      -, -, -, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  have hc2' := TcpLayerArrive.ok_inj ha
  subst c2'
  -- `heard` keeps the state and the send variables.
  have hframe := TcpLayerArrive.heard_frame bR bM eR eM _ _ _ hheard
  have hc1st : c1.incarnation.state = .SynSent := hframe.2.1.trans hst
  have n_mss : after.congestion.mss.val ≤ 1460 := by
    subst hafter
    show c2.congestion.mss.val ≤ 1460
    rw [hcm]
    exact hsm
  have n_rec : after.congestion.recover = row.send.iss := by
    subst hafter
    exact hcr.trans (congrArg conn.Sending.iss hframe.2.2.1)
  have n_rsh : after.agreed.receive_shift = c2.agreed.receive_shift := by
    subst hafter; exact crossingRow_receive_shift _ _ _ _ _ _
  have n_scal : after.agreed.scaling = c2.agreed.scaling := by
    subst hafter; exact crossingRow_scaling _ _ _ _ _ _
  have n_sound : ColdMaskSound after := by subst hafter; exact hsound
  -- `agree` as one record update.
  obtain ⟨_ours, _smss, _cg, _mask2, -, -, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _ mss ws seg.stamps
      sack_perm shift c2 _ (by exact hc1st) rfl hagree
  subst hc2
  -- `heard`.
  obtain ⟨d, hd, hoffH, honH⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  have hcd := TcpLayerArrive.ok_inj hd
  subst d
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoffH hid
    subst e
    refine ⟨n_sound, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, n_rsh, n_scal, n_mss, n_rec,
      fun _ => ⟨by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
        by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl⟩, fun h => ?_,
      by subst hafter; rfl, by subst hafter; rfl⟩
    have h' : row.incarnation.idle = .On := h
    rw [hid] at h'
    cases h'
  | On =>
    obtain ⟨tm, e, htr, hta, httw, htp, hidv, hwv⟩ := honH hid
    subst e
    let C1 : conn.Conn B E :=
      { ({ ({ row with now := clock } : conn.Conn B E) with owes := true } : conn.Conn B E) with
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := clock,
        incarnation.keep_alive_from := clock }
    have hka : TcpLayerTopCloseArriveSpec.keepAliveVal C1 = seq.FAR := kav_far C1 rfl hst
    have hidv' : tm.idle.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal C1).val
        (TcpLayerTopCloseArriveSpec.userTimeoutVal C1).val := hidv
    have hut : after.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal C1 := by
      subst hafter; rfl
    have hutD : after.user_timeout_at.val = userTimeoutDeadline after := by
      rw [hut, TcpLayerTopCloseArriveSpec.userTimeoutVal_val_eq_userTimeoutDeadline C1
        (Nat.le_of_eq (congrArg UScalar.val huna).symm)]
      exact utd_congr C1 after hst (by subst hafter; rfl) huna (by subst hafter; exact huna)
        (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl)
        (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl)
        (by subst hafter; rfl)
    have hidle : after.timers.idle.val = after.user_timeout_at.val := by
      rw [hut]
      subst hafter
      show tm.idle.val = _
      rw [hidv', hka]
      have := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far
        (TcpLayerTopCloseArriveSpec.userTimeoutVal C1)
      omega
    have hwake : after.timers.wake.val = min after.timers.retransmit.val
        (min after.timers.ack.val
          (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) := by
      subst hafter
      show tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))
      rw [htr, hta, httw, htp]
      exact hwv
    refine ⟨n_sound, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, n_rsh, n_scal, n_mss, n_rec,
      fun h => ?_, fun _ => ⟨by subst hafter; exact hka, hutD, hidle, hwake,
        by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl⟩, by subst hafter; rfl, by subst hafter; rfl⟩
    have h' : row.incarnation.idle = .Off := h
    rw [hid] at h'
    cases h'

#print axioms crossing_native

/-! ## The per-slot clauses -/

/-- `ProcRowOk` of the SYN-RECEIVED row `after` that a crossing `<SYN>` (no
ACK, no RST, a positive send MSS) leaves on the SYN-SENT row `row` of slot
`at_` whose SYN was sent (the run of `arrive_syn_sent` on the row at the
arrival's clock), for the record after it read under any `a'` and the call
log with the arrival, given the new row's match (`hmatch'`). The clauses come
from the relation before the arrival at that slot and the native run. -/
theorem crossing_procRowOk {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {v : U64}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hst : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val)
    (hclock : row.now.val ≤ clock.val) (hclk : s.clock.val ≤ s'.clock.val)
    -- the native crossing branch on the row at the arrival's clock
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64)
    (harr : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      row.agreed.receive_shift = ok (.None, after))
    -- the new row's match
    (hholdRow : row.ecn.timer_hold = false) (hhold : after.ecn.timer_hold = false)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ row) after (crossingInc inc a' x m)) :
    ProcRowOk mem laws config key s'
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      at_ after (crossingInc inc a' x m) := by
  ------------------------------------------------------------------
  -- The SYN-SENT row before the arrival.
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hact : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, (by rw [hst]; intro h; cases h), (by rw [hcs]; simp), hm⟩
  have o_rwf := (hRows.slot_wf at_ row hslot).recv_ring
  have o_swf := (hRows.slot_wf at_ row hslot).send_ring
  have o_rcap := (hRows.slot_wf at_ row hslot).recv_storage
  have o_scap := (hRows.slot_wf at_ row hslot).send_storage
  have o_ecap := (hRows.slot_wf at_ row hslot).early_rows
  have o_kcap := (hRows.slot_wf at_ row hslot).sacked_rows
  have o_sack := (hRows.slot_wf at_ row hslot).sack_board
  have o_ad := (hRows.slot_wf at_ row hslot).ack_delay_le
  have o_ch := (hRows.slot_wf at_ row hslot).challenge_le
  have o_kam := (hRows.slot_wf at_ row hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ row hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ row hslot).idle_off_iff
  have o_four := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨o_cyc, o_iu, o_un, o_nm, o_lim, o_mu, -, -, -, o_rs14, -, -, -, -, -, -, o_valid, o_bnd,
    o_rlo, o_rhi, o_kaf, o_us, o_os, o_lh, o_tx, -, o_fin, -, o_ps, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  obtain ⟨-, -, o_max1, o_rsv, o_elen⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hst
  have huna0 : row.send.una = row.send.iss :=
    (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl hst)
  ------------------------------------------------------------------
  -- The native run.
  obtain ⟨after', harr', f_st, f_gen, f_ends, -, f_now, f_owes, f_ackowed, f_reset, f_reports,
    f_iss, f_una, f_max, f_fin, f_next, f_win, f_mwin, -, -, f_irs, f_rnext, f_edge, -, -,
    f_tr, f_tp, f_ttw, f_ta, f_ss, f_rs, f_rbuf, f_early⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts _ _ _ _
      { row with now := clock } mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
      synSet room positive o_rs14
  rw [harr] at harr'
  have he := (Prod.mk.inj (TcpLayerArrive.ok_inj harr')).2
  subst after'
  obtain ⟨n_sound, n_sacked, n_sbuf, n_settings, n_ch, n_rtt, n_cfg, n_retrans, n_os, n_tso,
    n_txb, n_txm, n_reopen, n_twf, n_idle, n_isn, n_rsh, n_scal, n_mss, n_rec, n_off, n_on, -⟩ :=
    crossing_native _ _ _ _ row clock mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
      synSet room positive o_rs14 hst huna0 after harr
  have hA_st : after.state = .SynReceived := f_st
  have hA_gen : after.generation = row.generation := f_gen
  have hA_ends : after.ends = row.ends := f_ends
  have hA_now : after.now = clock := f_now
  have hA_owes : after.owes = true := f_owes
  have hA_ack : after.ack_owed = true := f_ackowed
  have hA_reset : after.reset = row.reset := f_reset
  have hA_rep : after.reports = row.reports := f_reports
  have hA_iss : after.send.iss = row.send.iss := f_iss
  have hA_una : after.send.una = row.send.una := f_una
  have hA_max : after.send.max = row.send.max := f_max
  have hA_fin : after.send.fin = row.send.fin := f_fin
  have hA_next : after.send.next = row.send.iss := f_next
  have hA_win : after.send.window.val = seg.window.val := f_win
  have hA_mwin : after.send.max_window.val = seg.window.val := f_mwin
  have hA_irs : after.recv.irs.val = seq.CYCLE.val + seg.seq.val := f_irs
  have hA_rnext : after.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 := f_rnext
  have hA_edge : after.recv.edge = after.recv.next := f_edge
  have hA_tr : after.timers.retransmit = row.timers.retransmit := f_tr
  have hA_tp : after.timers.persist = row.timers.persist := f_tp
  have hA_ttw : after.timers.time_wait = row.timers.time_wait := f_ttw
  have hA_ta : after.timers.ack = row.timers.ack := f_ta
  have hA_ss : after.agreed.send_shift.val ≤ 14 := f_ss
  have hA_rs : after.agreed.receive_shift.val ≤ 14 := f_rs
  have hA_rbuf : after.recv_buffer = row.recv_buffer := f_rbuf
  have hA_early : after.early = row.early := f_early
  have hA_kam : after.keep_alive_ms = row.keep_alive_ms := by
    show after.settings.keep_alive_ms = _; rw [n_settings]
  have hA_utm : after.user_timeout_ms = row.user_timeout_ms := by
    show after.settings.user_timeout_ms = _; rw [n_settings]
  have hid : slotRecordId at_ after = slotRecordId at_ row := by
    unfold slotRecordId; rw [hA_gen]
  have hmatchA : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ after) after (crossingInc inc a' x m) := by
    rw [hid]; exact hmatch'
  ------------------------------------------------------------------
  -- Numbers.
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have hwin16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
  have hv_iss : after.send.iss.val = row.send.iss.val := by rw [hA_iss]
  have hv_una : after.send.una.val = row.send.una.val := by rw [hA_una]
  have hv_max : after.send.max.val = row.send.max.val := by rw [hA_max]
  have hv_next : after.send.next.val = row.send.iss.val := by rw [hA_next]
  have hv_edge : after.recv.edge.val = after.recv.next.val := by rw [hA_edge]
  have hv_ui : row.send.una.val = row.send.iss.val := by rw [huna0]
  have hv_now : after.now.val = clock.val := by rw [hA_now]
  have huna_A : after.send.una = after.send.iss := by rw [hA_una, hA_iss, huna0]
  have hlt : after.send.una.val < after.send.max.val := by omega
  have hlt' : after.send.iss.val < after.send.max.val := by omega
  ------------------------------------------------------------------
  -- The send flight, the congestion state and the buffers.
  have htx : TxChecksumAndMtuOk after := by
    unfold TxChecksumAndMtuOk
    rw [hA_ends, n_txb, n_txm]
    exact o_tx
  have hcwf : CongestionWf after.congestion after.cc.cubic := by
    unfold CongestionWf
    rw [n_rec]
    exact ⟨by omega, o_cyc, by omega⟩
  have hfinA : ∀ at' : U64, after.send.fin = conn.Fin.Sent at' →
      (after.send.una.val ≤ at'.val → at'.val = textStart after + after.send_buffer.len.val) ∧
      (at'.val < after.send.una.val → after.send_buffer.len.val = 0) := by
    intro at' h
    rw [hA_fin] at h
    have ht : textStart after = textStart row := by
      unfold textStart; rw [hA_una, hA_iss]
    rw [ht, hA_una, n_sbuf]
    exact o_fin at' h
  have hps : after.retrans.probe_since = seq.FAR ∨
      after.retrans.probe_since.val ≤ after.now.val := by
    rw [n_retrans]
    rcases o_ps with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hsackA : TcpLayerSackInv.SackBoardInv (runsLaw laws) after := by
    unfold TcpLayerSackInv.SackBoardInv
    rw [n_sacked, show after.incarnation.send.una = row.incarnation.send.una from hA_una,
      show after.incarnation.send.max = row.incarnation.send.max from hA_max]
    exact o_sack
  have hrunsA : TcpLayerSackInv.RunsInv (runsLaw laws) after.early after.recv.next.val
      (min after.recv.edge.val
        (after.recv.next.val +
          (((bufLaw laws).view after.recv_buffer.storage).length - after.recv_buffer.len.val))) := by
    have h0 : after.early.len = 0#usize := by rw [hA_early]; exact o_elen
    refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, ?_⟩
    · rw [h0]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
    · intro y hy; rw [h0] at hy; simp [TcpLayerSackInv.boardOf] at hy
  ------------------------------------------------------------------
  -- The idle timers (`heard`).
  obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
  have hidle : (after.keep_alive_from.val ≤ after.now.val ∧ after.last_heard.val ≤ after.now.val) ∧
      (after.user_timeout_at ≠ seq.FAR →
        after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
        (after.send.una.val < after.send.max.val ∨
          (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
      (after.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive after ∧
        ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
      (after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
        (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.Off →
          after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
          after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.On →
          after.keep_alive_at.val = keepAliveDeadline after ∧
          after.user_timeout_at.val = userTimeoutDeadline after) ∧
        KaOwedDue after) ∧
      after.timers.wake.val = min after.timers.retransmit.val
        (min after.timers.ack.val
          (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) := by
    cases hidr : row.idle with
    | Off =>
      obtain ⟨e_ka, e_ut, e_idle, e_wake, e_kao, e_kaf, e_lh⟩ := n_off hidr
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hidr
      have ka' : after.keep_alive_at = seq.FAR := e_ka.trans f_ka
      have ut' : after.user_timeout_at = seq.FAR := e_ut.trans f_ut
      have kao' : after.keep_alive_owed = conn.KeepAlive.No := e_kao.trans f_kao
      have idle' : after.timers.idle = seq.FAR := UScalar.eq_of_val_eq
        ((congrArg UScalar.val e_idle).trans (d_min.trans (by rw [f_ka, f_ut, Nat.min_self])))
      have hkaf := congrArg UScalar.val e_kaf
      have hlh := congrArg UScalar.val e_lh
      refine ⟨⟨by omega, by omega⟩, fun h => absurd ut' h, fun h => absurd idle' h,
        ⟨by rw [idle', ka', ut', Nat.min_self], fun _ => kao', fun _ => ⟨ka', ut', kao'⟩,
          fun h => ?_, KaOwedDue.of_no kao'⟩, ?_⟩
      · rw [n_idle, hidr] at h
        cases h
      · rw [e_wake, hA_tr, hA_ta, hA_ttw, hA_tp, e_idle]
        exact hNB.timers_wake_eq at_ row hslot
    | On =>
      obtain ⟨e_ka, e_ut, e_idle, e_wake, e_kao, e_kaf, e_lh⟩ := n_on hidr
      have hkaf := congrArg UScalar.val e_kaf
      have hlh := congrArg UScalar.val e_lh
      have hutm_ne : after.user_timeout_at ≠ seq.FAR → after.user_timeout_ms ≠ seq.FAR := by
        intro hne hutm
        apply hne
        apply UScalar.eq_of_val_eq
        rw [e_ut]
        exact utd_far_of_utm after hutm
      have hut_le := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far after.user_timeout_at
      refine ⟨⟨by omega, by omega⟩, fun hne => ⟨hutm_ne hne, by rw [hA_st]; trivial, Or.inl hlt⟩,
        fun hne => ?_, ⟨by rw [e_idle, e_ka]; omega, fun _ => e_kao,
          fun h => (by rw [n_idle, hidr] at h; cases h),
          fun _ => ⟨by rw [e_ka, kad_far after hA_st], e_ut⟩, KaOwedDue.of_no e_kao⟩, e_wake⟩
      have hut_ne : after.user_timeout_at ≠ seq.FAR := fun h =>
        hne (UScalar.eq_of_val_eq (by rw [e_idle, h]))
      have hutm := hutm_ne hut_ne
      have hdl := utd_outstanding after hA_st huna_A hlt' hutm
      have hne' : after.user_timeout_at.val ≠ seq.FAR.val := fun h =>
        hut_ne (UScalar.eq_of_val_eq h)
      have hutv : after.user_timeout_at.val =
          after.outstanding_since.val + after.user_timeout_ms.val := by
        rw [e_ut, hdl] at hne' ⊢
        omega
      have hutm1 : 1 ≤ after.user_timeout_ms.val := by
        rcases o_utm with h | h
        · exact absurd (hA_utm.trans h) hutm
        · rw [hA_utm]; exact h.1
      have hos : after.outstanding_since.val ≤ after.now.val := by
        rw [n_os]; omega
      refine ⟨⟨n_idle.trans hidr, Or.inr ⟨hut_ne, hutm, by rw [hA_st]; trivial,
        fun h => h.2.2 huna_A, Or.inl hlt⟩⟩, after.outstanding_since.val, hos, ?_⟩
      rw [e_idle]
      omega
  ------------------------------------------------------------------
  exact {
    gen_mono := TcpLayerTopCloseArriveClosingGoFields.gen_mono_proc (rest := []) (es := [])
      (fun g hg => hRows.gen_mono at_ row g hslot hg) hA_gen (by simp [toHostLog])
    cold_mask_sound := n_sound
    live_no_reset := fun _ => hA_reset.trans
      (hRows.live_no_reset at_ row hslot (by rw [hst]; intro h; cases h))
    live_no_close_report := fun _ => by
      rw [hA_rep]
      exact hRows.live_no_close_report at_ row hslot (by rw [hst]; intro h; cases h)
    est_fin_none := fun h => by rw [hA_st] at h; cases h
    est_recv_fin := fun h => by rw [hA_st] at h; cases h
    rx_shift_eq := by rw [hA_rbuf]; exact hRows.rx_shift_eq at_ row hslot
    retrans_limits_wf := by rw [n_retrans]; exact hRows.retrans_limits_wf at_ row hslot
    syn_una_iss_sync := fun _ => ⟨fun _ => huna_A, fun _ => Or.inr (Or.inl hA_st)⟩
    ts_offset_sync := fun _ => by
      rw [n_tso, hA_ends]
      exact hRows.ts_offset_sync at_ row hslot hft
    receive_shift_sync := fun _ => by
      rw [hA_st, n_scal, n_rsh]
      cases ws with
      | none => rfl
      | some w => exact o_rsv
    pre_sync_clean := by
      rw [hA_st]
      exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    send_max_le_buf := fun _ => by
      unfold textStart
      rw [hA_max, hA_una, hA_iss]
      omega
    slot_wf := by
      refine ⟨by rw [hA_rbuf]; exact o_rwf, by rw [n_sbuf]; exact o_swf,
        by rw [hA_rbuf]; exact o_rcap, by rw [n_sbuf]; exact o_scap,
        by rw [hA_early]; exact o_ecap, by rw [n_sacked]; exact o_kcap, hsackA, hrunsA,
        by show after.settings.ack_delay_ms.val ≤ 200; rw [n_settings]; exact o_ad,
        by rw [n_ch, n_settings]; exact o_ch,
        by rw [hA_kam]; exact o_kam, by rw [hA_utm]; exact o_utm,
        by rw [n_idle, hA_kam, hA_utm]; exact o_iff,
        fun h => (by rw [hA_st] at h; cases h), fun h => (by rw [hA_st] at h; cases h),
        fun _ => ?_⟩
      have hus : after.retrans.una_since.val = row.retrans.una_since.val := by rw [n_retrans]
      have hosv : after.outstanding_since.val = row.outstanding_since.val := by rw [n_os]
      have hfrA : finRoom after.send.fin = finRoom row.send.fin := by rw [hA_fin]
      have hceil : sendEnd after + 3 + isnRoom after ≤ seq.LIMIT.val := by
        have h6 := o_mu.2
        rw [isnRoom_congr n_isn]
        unfold sendEnd textStart at h6 ⊢
        rw [hA_una, hA_iss, hA_fin, n_sbuf]
        exact h6
      exact ⟨by omega, by omega, by omega, by omega, by omega, ⟨by have := o_mu.1; omega, hceil⟩,
        by omega, by omega, hA_ss, hA_rs, by omega, by omega, by omega, by omega,
        by rw [hv_edge, Nat.sub_self]; exact Nat.zero_le _,
        by omega, by rw [n_cfg]; exact o_valid, by rw [n_rtt]; exact o_bnd,
        by rw [n_rtt]; exact o_rlo, by rw [n_rtt]; exact o_rhi, hidle.1.1,
        by omega, by omega, hidle.1.2, htx, hcwf, hfinA,
        by rw [hv_edge, Nat.sub_self]; exact Nat.zero_le _,
        hps, hmatchA, by rw [hA_gen]; exact o_gen⟩
    rto_floor := fun hne => by
      rw [hA_tr] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.rto_floor at_ row inc hact hne
      exact ⟨t, by omega, by rw [n_rtt]; exact h2⟩
    persist_floor := fun hne => by
      rw [hA_tp] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.persist_floor at_ row inc hact hne
      exact ⟨t, by omega, h2⟩
    persist_at_una := fun _ => Or.inl (by rw [hA_next, hA_una, huna0])
    time_wait_exact := fun h => by rw [hA_st] at h; cases h
    time_wait_only := fun _ => by
      obtain ⟨t1, t2⟩ := hNB.time_wait_only at_ row hslot (by rw [hst]; intro h; cases h)
      exact ⟨hA_ttw.trans t1, n_twf.trans t2⟩
    user_timeout_valid := hidle.2.1
    idle_positive_and_eligible := hidle.2.2.1
    idle_deadlines_exact := hidle.2.2.2.1
    rtt_min_floor := by rw [n_cfg]; exact hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := hidle.2.2.2.2
    owed_conn_replies := fun _ => Or.inl hA_owes
    active_open_syn_due := fun h => by rw [hA_st] at h; cases h
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨(by rw [hA_st]; intro h; cases h), (by rw [hA_st]; intro h; cases h),
        (by rw [hA_st]; intro h; cases h), Or.inl ⟨hA_ack, hA_owes⟩⟩
    unacked_rto_armed := fun _ _ => ⟨hlt, Or.inl (Or.inl hA_owes)⟩
    unacked_retransmit_armed := fun _ => by
      rcases hDue.unacked_retransmit_armed at_ row inc hact (by omega) with h1 | h2 | h3
      · exact Or.inl (by rw [hA_tr]; exact h1)
      · exact Or.inr (Or.inl (h2.of_frame (Nat.le_of_eq (by rw [n_rtt]))
          (fun h => by rw [hholdRow] at h; cases h) hclk))
      · rw [hst] at h3; cases h3
    zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl (Or.inl hA_owes), fun _ => Or.inl (Or.inl hA_owes)⟩
    fin_queued_progress := fun _ => Or.inl (Or.inl hA_owes)
    fin_queued_ready := fun _ _ _ _ => Or.inl hA_owes
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl hA_owes)
    pending_reset_tracked := fun _ => hA_owes
    pending_report_pullable := fun h => absurd hmatchA.no_pending_obl h
    from_tw_clear := by
      rw [n_reopen]
      cases h : row.reopen.from_tw
      · rfl
      · exfalso
        have h1 := (hRows.reopen_saved_sync at_ row inc hact h).1
        rw [hst] at h1
        cases h1
    ecn_hold_clock := fun _ _ h _ => by rw [hhold] at h; cases h
    fresh_isn := FreshIsnClock.of_sent fun h => by
      have hv := congrArg UScalar.val h
      rw [f_max, f_iss] at hv
      change row.send.max.val = row.send.iss.val at hv
      omega }

#print axioms crossing_procRowOk

end TcpLayerTopHandshakeSynSentCrossingProcRow
