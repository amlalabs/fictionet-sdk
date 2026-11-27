import TcpLayerTopHandshakeSynRecvOpen
import TcpLayerTopHandshakeSynRecvEndNextListen
import TcpLayerTopCloseArriveSyncSpec

/-! # The callees of a SYN-RECEIVED arrival (`TcpLayerTopHandshakeSynRecvClassifyAck`)

Per-function `*_spec` lemmas for what `arrive_open_general_with` calls on a
`SYN-RECEIVED` row (`arrive.rs`), each unfolding only its own function:

* `listen_again_row_spec`: `listen_again` makes `listenRow` (the row back in
  LISTEN, its reopen state cleared).
* `arrive_open_syn_syn_recv_spec`: the SYN check (RFC 9293 section 3.10.7.4,
  fourth check): a row reopened from TIME-WAIT goes back to it
  (`restore_time_wait`), a passive one back to LISTEN (`listen_again`), when
  the SYN is at or past RCV.NXT; one below RCV.NXT is not handled; an active
  row answers with a rate-limited challenge ACK (RFC 5961 sections 4.2, 7).
* `arrive_ack_with_syn_recv_spec`: the ACK check (fifth check, RFC 5961
  section 5.2): an ACK outside `[SND.UNA - MAX.SND.WND, SND.MAX]` is dropped
  with an ACK owed; one at or below SND.UNA is answered with a reset
  `<SEQ=SEG.ACK><CTL=RST>`; one past SND.UNA moves the row to ESTABLISHED
  (FIN-WAIT-1 when a CLOSE queued a FIN), and the run goes on exactly as on
  that row (`synAckedRow`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassifyEnv

/-- The row `reset` makes of an actively opened `SYN-RECEIVED` row
(`reset_syn_recv_spec`): CLOSED, buffers flushed, a "connection refused" report. -/
def refusedRow {B E : Type} (c : conn.Conn B E) (m : U8) (rs : conn.ReopenState) : conn.Conn B E :=
  { c with
    incarnation.state := .Closed
    owes := match c.reset with | .None => false | .Owed .. => true
    incarnation.ack_owed := false
    changed := true
    incarnation.keep_alive_owed := .No
    incarnation.cold_mask := m
    incarnation.timers := conn.Timers.NONE
    incarnation.send := { c.incarnation.send with fin := .None }
    incarnation.retrans.first_handoff := .None
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize }
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize }
    early := { c.early with len := 0#usize, dropped := 0#u64 }
    incarnation.keep_alive_at := seq.FAR
    incarnation.user_timeout_at := seq.FAR
    incarnation.tw_at_far := false
    reports := { c.reports with close := .Refused, pending := true }
    reopen := rs
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } }

end TcpLayerTopHandshakeSynRecvClassifyEnv

namespace TcpLayerTopHandshakeSynRecvClassifyAck

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec sub0_spec)

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `listen_again` -/

/-- `listen_again` puts the row back in LISTEN: `listenRow`, with the reopen
state cleared. -/
theorem listen_again_row_spec (c : conn.Conn B E) :
    ∃ rs : conn.ReopenState,
      arrive.Conn.listen_again iR iM eR eM c = ok (listenRow c rs) ∧
      rs.from_tw = false ∧ rs.saved = none := by
  obtain ⟨rs, row, empty, run, shape, _, _, fromTw, saved⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM c
  subst rs
  rw [shape] at run
  exact ⟨conn.ReopenState.NONE, run, fromTw, saved⟩

/-! ## The SYN check -/

private theorem state_self (c : conn.Conn B E) (hst : c.state = .SynReceived) :
    ({ c with incarnation.state := conn.State.SynReceived } : conn.Conn B E) = c := by
  rw [← hst]

private theorem opened_self (c : conn.Conn B E) (hst : c.state = .SynReceived) (o : conn.Opened)
    (ho : c.opened = o) :
    ({ c with incarnation.state := conn.State.SynReceived, incarnation.opened := o } : conn.Conn B E) = c := by
  rw [← hst, ← ho]

/-- The challenge-path crossing mark on a SYN-RECEIVED row: the row
unchanged, or marked `Arrived` when the segment carries an ACK, the challenge
ACK is due, the crossing is awaited, SEG.SEQ is the peer's ISN and SEG.ACK
covers our SYN (`crossing_syn_ack_challenged`). -/
theorem crossing_challenged_run (c : conn.Conn B E) (sg : arrive.Seg)
    (hI : c.incarnation.send.iss.val < 2 ^ 62) :
    ∃ c0, arrive.Conn.crossing_syn_ack_challenged iR iM eR eM c sg = ok c0 ∧
      (c0 = c ∨ ((TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true ∧
        conn.Conn.challenge_ack_due iR iM eR eM c = ok true ∧
        c.incarnation.state = .SynReceived ∧ c.incarnation.send_cold.crossing = .Awaited ∧
        seq.wire c.incarnation.recv.irs = ok sg.seq ∧
        ∃ ack, seq.lift_seq c.incarnation.send.iss sg.ack = ok ack ∧
          c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max ∧
          c0 = { c with incarnation.send_cold := { c.incarnation.send_cold with crossing := .Arrived } })) := by
  obtain ⟨due, hdue, eq⟩ := TcpLayerArrive.crossing_challenged_eq iR iM eR eM c sg
  rw [eq]
  cases hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack <;> cases due
  all_goals simp only [Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨c, rfl, Or.inl rfl⟩
  · exact ⟨c, rfl, Or.inl rfl⟩
  · exact ⟨c, rfl, Or.inl rfl⟩
  · obtain ⟨out, run, cases⟩ := TcpLayerArrive.crossing_arrived_run iR iM eR eM c sg hI
    refine ⟨out, run, ?_⟩
    rcases cases with same | ⟨st, aw, peer, ack, lifted, lo, hi, shape⟩
    · exact Or.inl same
    · exact Or.inr ⟨trivial, hdue, st, aw, peer, ack, lifted, lo, hi, shape⟩

/-- `arrive_open_syn` on a `SYN-RECEIVED` row (RFC 9293 section 3.10.7.4,
fourth check): a row reopened from TIME-WAIT goes back to it, a passive one
back to LISTEN; an active row takes the challenge-path crossing mark, then the
rate-limited challenge ACK (RFC 5961 sections 4.2, 7). -/
theorem arrive_open_syn_syn_recv_spec (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived) :
    (c.reopen.from_tw = true → c.reopen.saved.isSome = true →
      ∃ c', arrive.Conn.restore_time_wait iR iM eR eM c = ok c' ∧
        arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c') ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.opened = .Passive →
      ∃ rs : conn.ReopenState,
        arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok (listenRow c rs) ∧
        rs.from_tw = false ∧ rs.saved = none) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.opened = .Active →
      ∀ c0, arrive.Conn.crossing_syn_ack_challenged iR iM eR eM c sg = ok c0 →
      ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c0 = ok c1 ∧
        arrive.Conn.arrive_open_syn iR iM eR eM c sg =
          ok (if c1.ack_owed then { c1 with owes := true } else c1)) := by
  refine ⟨fun hft hact => ?_, fun hn hop => ?_, fun hn hop c0 hc0 => ?_⟩
  · obtain ⟨saved, present⟩ := Option.isSome_iff_exists.mp hact
    obtain ⟨_, hrtw, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c saved present
    refine ⟨_, hrtw, ?_⟩
    unfold arrive.Conn.arrive_open_syn
    simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, state_self c hst,
      TcpLayerTier1.reopen_has_saved_eq, hft, hact, Bool.and_self, hrtw]
  · obtain ⟨rs, hla, hft, hsa⟩ := listen_again_row_spec iR iM eR eM c
    refine ⟨rs, ?_, hft, hsa⟩
    have hb : (c.reopen.from_tw && c.reopen.saved.isSome) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    unfold arrive.Conn.arrive_open_syn
    simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, state_self c hst,
      TcpLayerTier1.reopen_has_saved_eq, hb, Bool.false_eq_true, hop, opened_self c hst _ hop, hla]
  · have hb : (c.reopen.from_tw && c.reopen.saved.isSome) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c0
    refine ⟨c1, hc1, ?_⟩
    unfold arrive.Conn.arrive_open_syn
    simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, state_self c hst,
      TcpLayerTier1.reopen_has_saved_eq, hb, Bool.false_eq_true, hop, opened_self c hst _ hop,
      hc0, hc1]
    show _ = ok (if c1.incarnation.ack_owed = true then _ else c1)
    cases c1.incarnation.ack_owed <;> rfl

/-- The successful native reset selects the saved connection, LISTEN, or
the flushed active row, with the mask from that actual branch. -/
theorem reset_syn_recv_spec (c next : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM c = ok next) :
    TcpLayerTopInv.ColdMaskSound next ∧
    (c.reopen.from_tw = true → c.reopen.saved.isSome = true →
      arrive.Conn.restore_time_wait iR iM eR eM c = ok next) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.incarnation.opened = .Passive →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = { listenRow c rs with incarnation.cold_mask := m, changed := true } ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.saved = none) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.incarnation.opened = .Active →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow c m rs ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.saved = none) := by
  unfold arrive.Conn.reset at h
  simp only [state, bind_ok, uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, Bool.true_and] at h
  by_cases restore : (c.reopen.from_tw && c.reopen.saved.isSome) = true
  · have selected := (Bool.and_eq_true _ _).mp restore
    have restored : arrive.Conn.restore_time_wait iR iM eR eM c = ok next := by
      simpa only [restore, ↓reduceIte, state_self c state] using h
    obtain ⟨saved, present⟩ := Option.isSome_iff_exists.mp selected.2
    obtain ⟨mask, run, _, refresh⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec iR iM eR eM c saved present
    rw [restored] at run
    obtain rfl := ok_inj run
    exact ⟨(TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ refresh).2,
      fun _ _ => restored, fun impossible _ => absurd selected impossible, fun impossible _ => absurd selected impossible⟩
  · have selected : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) :=
      fun p => restore ((Bool.and_eq_true _ _).mpr p)
    simp only [restore, ↓reduceIte, bind_ok] at h
    cases opened : c.incarnation.opened with
    | Passive =>
      simp only [opened, bind_ok, uncurry_apply_pair, ↓reduceIte, opened_self c state .Passive opened] at h
      obtain ⟨rs, initial, _, listen, shape, deferred, _, fromTw, saved⟩ :=
        TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM c
      obtain ⟨mask, refresh, md, hs⟩ :=
        TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM initial
      rw [listen, bind_ok, refresh, bind_ok] at h
      rw [← ok_inj h]
      exact ⟨hs, fun h₁ h₂ => absurd ⟨h₁,h₂⟩ selected,
        fun _ _ => ⟨mask, rs, by rw [shape]; rfl, md.trans deferred, fromTw, saved⟩,
        fun _ impossible => nomatch impossible⟩
    | Active =>
      simp only [opened, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      let reported := { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } }
      have same :
          ({ c with
            incarnation := { c.incarnation with state := .SynReceived, opened := .Active }
            reports := { c.reports with close := conn.CloseReport.Refused, pending := true } } : conn.Conn B E) =
            reported := by rw [← state, ← opened]
      obtain ⟨rs, initial, _, close, shape, deferred, saved, fromTw, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM reported
      rw [same, close, bind_ok] at h
      simp only [ring.Ring.clear, assemble.Runs.clear, lift, bind_ok] at h
      let drained := { initial with
        send_buffer := { initial.send_buffer with start := 0#usize, len := 0#usize }
        recv_buffer := { initial.recv_buffer with start := 0#usize, len := 0#usize }
        early := { initial.early with len := 0#usize, dropped := 0#u64 }
        sacked := { initial.sacked with len := 0#usize, dropped := 0#u64 } }
      obtain ⟨mask, refresh, md, hs⟩ :=
        TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM drained
      change Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM drained)
        (fun row => ok { row with changed := true }) = ok next at h
      rw [refresh, bind_ok] at h
      rw [← ok_inj h]
      refine ⟨hs, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ selected, ?_, ?_⟩
      · intro _ impossible
        cases impossible
      · intro _ _
        refine ⟨mask, rs, ?_, md.trans deferred, fromTw, saved⟩
        dsimp only [drained]
        rw [shape]
        rfl

/-- Reads the ACK stage on SYN-RECEIVED, through the direct
`accept_ack` call on an advancing ACK. -/
abbrev arrive_ack_with_syn_recv_spec :=
  @TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage

#print axioms crossing_challenged_run
#print axioms arrive_open_syn_syn_recv_spec
#print axioms reset_syn_recv_spec

end TcpLayerTopHandshakeSynRecvClassifyAck
