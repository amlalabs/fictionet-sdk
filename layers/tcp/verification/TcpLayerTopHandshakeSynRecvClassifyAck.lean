import TcpLayerTopHandshakeSynRecvSpecs
import TcpLayerTopHandshakeSynRecvEndNextListen
import TcpLayerTopDataTake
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
      rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false := by
  unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear
  obtain ⟨rs, hrs, hft, htw, hact⟩ := TcpLayerTopHandshakeConnSpecs.reopenState_none_full_spec
  simp only [hrs, lift, bind_ok]
  exact ⟨rs, rfl, hft, htw, hact⟩

/-! ## The SYN check -/

private theorem state_self (c : conn.Conn B E) (hst : c.state = .SynReceived) :
    ({ c with state := conn.State.SynReceived } : conn.Conn B E) = c := by
  cases c; cases hst; rfl

private theorem opened_self (c : conn.Conn B E) (hst : c.state = .SynReceived) (o : conn.Opened)
    (ho : c.opened = o) :
    ({ c with state := conn.State.SynReceived, opened := o } : conn.Conn B E) = c := by
  cases c; cases hst; cases ho; rfl

/-- `arrive_open_syn` on a `SYN-RECEIVED` row. `pos` is SEG.SEQ lifted near
RCV.NXT. -/
theorem arrive_open_syn_syn_recv_spec (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived) (hR2 : c.recv.next.val < 2 ^ 62) :
    ∃ pos : U64, seq.lift_seq c.recv.next sg.seq = ok pos ∧
      (c.reopen.from_tw = true → c.reopen.saved.active = true →
        (c.recv.next.val ≤ pos.val →
          ∃ c', arrive.Conn.restore_time_wait iR iM eR eM c = ok c' ∧
            arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok (true, c')) ∧
        (pos.val < c.recv.next.val →
          arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok (false, c))) ∧
      (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) → c.opened = .Passive →
        (c.recv.next.val ≤ pos.val →
          ∃ rs : conn.ReopenState,
            arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok (true, listenRow c rs) ∧
            rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false) ∧
        (pos.val < c.recv.next.val →
          arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok (false, c))) ∧
      (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) → c.opened = .Active →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          arrive.Conn.arrive_open_syn iR iM eR eM c sg =
            ok (true, if c1.ack_owed then { c1 with owes := true } else c1)) := by
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next sg.seq hR2)
  have hrun : arrive.Conn.arrive_open_syn iR iM eR eM c sg =
      (if c.reopen.from_tw && c.reopen.saved.active then
        if pos ≥ c.recv.next then do
          let self1 ← arrive.Conn.restore_time_wait iR iM eR eM c
          ok (true, self1)
        else ok (false, c)
      else do
        let (o, b1) ← match c.opened with
          | conn.Opened.Active => ok (conn.Opened.Active, false)
          | conn.Opened.Passive => ok (conn.Opened.Passive, true)
        if b1 then
          if pos ≥ c.recv.next then do
            let self1 ← arrive.Conn.listen_again iR iM eR eM
              { c with state := conn.State.SynReceived, opened := o }
            ok (true, self1)
          else ok (false, { c with state := conn.State.SynReceived, opened := o })
        else do
          let self1 ← conn.Conn.owe_challenge_ack iR iM eR eM
            { c with state := conn.State.SynReceived, opened := o }
          if self1.ack_owed then ok (true, { self1 with owes := true })
          else ok (true, self1)) := by
    unfold arrive.Conn.arrive_open_syn
    rw [hpos, bind_ok]
    simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, state_self c hst]
    rfl
  refine ⟨pos, hpos, fun hft hact => ⟨fun hle => ?_, fun hlt => ?_⟩,
    fun hn hop => ⟨fun hle => ?_, fun hlt => ?_⟩, fun hn hop => ?_⟩
  · obtain ⟨m, tws, -, hrtw, -⟩ := TcpLayerTopHandshakeSynSentSpecs.restore_time_wait_spec iR iM eR eM c
    refine ⟨_, hrtw, ?_⟩
    rw [hrun]
    have hge : pos ≥ c.recv.next := hle
    simp only [hft, hact, Bool.and_self, ↓reduceIte, hge, hrtw, bind_ok]
  · rw [hrun]
    have hge : ¬ (pos ≥ c.recv.next) := fun h => by have : c.recv.next.val ≤ pos.val := h; omega
    simp only [hft, hact, Bool.and_self, ↓reduceIte, hge]
  · obtain ⟨rs, hla, hft, htw, hsa⟩ := listen_again_row_spec iR iM eR eM c
    refine ⟨rs, ?_, hft, htw, hsa⟩
    have hb : (c.reopen.from_tw && c.reopen.saved.active) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    have hge : pos ≥ c.recv.next := hle
    rw [hrun]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hop, bind_ok, uncurry_apply_pair, hge,
      opened_self c hst _ hop, hla]
  · have hb : (c.reopen.from_tw && c.reopen.saved.active) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    have hge : ¬ (pos ≥ c.recv.next) := fun h => by have : c.recv.next.val ≤ pos.val := h; omega
    rw [hrun]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hop, bind_ok, uncurry_apply_pair, hge,
      opened_self c hst _ hop]
  · have hb : (c.reopen.from_tw && c.reopen.saved.active) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
    refine ⟨c1, hc1, ?_⟩
    rw [hrun]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hop, bind_ok, uncurry_apply_pair,
      opened_self c hst _ hop, hc1]
    cases c1.ack_owed <;> rfl

/-! ## The ACK check -/

/-- Whether no FIN was queued or sent. -/
def finNone : conn.Fin → Bool
  | .None => true
  | _ => false

/-- The row `arrive_ack_with` makes of a `SYN-RECEIVED` row whose ACK passes
SND.UNA (RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE):
ESTABLISHED, or FIN-WAIT-1 when a CLOSE queued a FIN (section 3.10.4); the
send window `w`, MAX.SND.WND `mw`, SND.WL1 `wl1` and SND.WL2 `wl2` taken, and the cold
mask `cm` refreshed. -/
def synAckedRow (c : conn.Conn B E) (w mw wl1 wl2 : U64) (cm : U8) : conn.Conn B E :=
  { c with
    state := if finNone c.send.fin then .Established else .FinWait1,
    changed := true,
    cold_mask := cm,
    send := { c.send with window := w, wl1 := wl1, wl2 := wl2, max_window := mw } }

theorem synAckedRow_state (c : conn.Conn B E) (w mw wl1 wl2 : U64) (cm : U8) :
    (synAckedRow c w mw wl1 wl2 cm).state = .Established ∨
      (synAckedRow c w mw wl1 wl2 cm).state = .FinWait1 := by
  unfold synAckedRow
  cases finNone c.send.fin
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The advancing handshake ACK opens ESTABLISHED only without a queued or sent FIN. -/
theorem synAckedRow_established_fin_none (c : conn.Conn B E) (w mw wl1 wl2 : U64) (cm : U8)
    (established : (synAckedRow c w mw wl1 wl2 cm).state = .Established) :
    (synAckedRow c w mw wl1 wl2 cm).send.fin = .None := by
  cases fin : c.send.fin <;> simp [synAckedRow, finNone, fin] at established ⊢

#print axioms synAckedRow_established_fin_none

/-- `arrive_ack_with` on a `SYN-RECEIVED` row. `ack` is SEG.ACK lifted near
SND.UNA. -/
theorem arrive_ack_with_syn_recv_spec (c : conn.Conn B E) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hst : c.state = .SynReceived) (hU2 : c.send.una.val < 2 ^ 62)
    (hR2 : c.recv.next.val < 2 ^ 62) (hsh : c.agreed.send_shift.val ≤ 14) :
    ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
          ok (.Drop, { c with ack_owed := true })) ∧
      (c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
        ack.val ≤ c.send.una.val →
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
          ok (.Reset (.Reset sg.ack), c)) ∧
      (c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
        c.send.una.val < ack.val →
        ∃ (w mw wl1 : U64) (cm : U8),
          w.val = sg.window.val * 2 ^ c.agreed.send_shift.val ∧
          mw.val = max c.send.max_window.val w.val ∧
          seq.lift_seq c.recv.next sg.seq = ok wl1 ∧
          (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          TcpLayerTopInv.ColdMaskSound (synAckedRow c w mw wl1 ack cm) ∧
          arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
            arrive.Conn.arrive_ack_with iR iM eR eM (synAckedRow c w mw wl1 ack cm) sg sack sack_len) := by
  obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec c.send.una sg.ack hU2)
  obtain ⟨low, hlow, hlowv⟩ := ok_of_spec (sub0_spec c.send.una c.send.max_window)
  refine ⟨ack, hack, fun hout => ?_, fun hin1 hin2 hle => ?_, fun hin1 hin2 hlt => ?_⟩
  · have hc : ((decide (ack < low)) || (decide (ack > c.send.max))) = true := by
      rcases hout with h | h
      · have h' : ack < low := by show ack.val < low.val; omega
        simp [h']
      · have h' : ack > c.send.max := by show c.send.max.val < ack.val; exact h
        simp [h']
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hc, ↓reduceIte]
  · have hc : ((decide (ack < low)) || (decide (ack > c.send.max))) = false := by
      have h1 : ¬ (ack < low) := fun h => by have : ack.val < low.val := h; omega
      have h2 : ¬ (ack > c.send.max) := fun h => by have : c.send.max.val < ack.val := h; omega
      simp [h1, h2]
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    have hle' : ack ≤ c.send.una := hle
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hst, bind_ok, uncurry_apply_pair, hle',
      decide_true, Bool.and_self, state_self c hst]
  · obtain ⟨w, hw, hw_eq⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec sg.window c.agreed.send_shift hsh
    obtain ⟨wl1, hwl1, -⟩ := ok_of_spec (lift_seq_spec c.recv.next sg.seq hR2)
    obtain ⟨cm, hdef, hsound, heq⟩ :=
      TcpLayerTopHandshakeSynRecvSpecs.arrive_ack_with_syn_recv_advancing_reduce iR iM eR eM c sg
        sack sack_len ack wl1 w hst hack hwl1 hw hlt hin2
    have hrow : synAckedRow c w (if w > c.send.max_window then w else c.send.max_window) wl1 ack cm =
        { c with
          state := match c.send.fin with | .None => .Established | _ => .FinWait1
          changed := true
          cold_mask := cm
          send := { c.send with
            window := w, max_window := if w > c.send.max_window then w else c.send.max_window,
            wl1 := wl1, wl2 := ack } } := by
      unfold synAckedRow finNone
      cases hf : c.send.fin <;> rfl
    refine ⟨w, if w > c.send.max_window then w else c.send.max_window, wl1, cm, hw_eq,
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val w c.send.max_window, hwl1, hdef, ?_, ?_⟩
    · rw [hrow]; exact hsound
    · rw [hrow]; exact heq

/-- A row that has sent none of its SYN flight can only drop an ACK or
reply with a reset. Neither outcome changes its connection state. -/
theorem arrive_ack_with_before_synAck_spec (c : conn.Conn B E) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hst : c.state = .SynReceived) (hU2 : c.send.una.val < 2 ^ 62)
    (hR2 : c.recv.next.val < 2 ^ 62) (hsh : c.agreed.send_shift.val ≤ 14)
    (hempty : c.send.max.val ≤ c.send.una.val) :
    arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
        ok (.Drop, { c with ack_owed := true }) ∨
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
        ok (.Reset (.Reset sg.ack), c) := by
  obtain ⟨ack, _, drop, reset, _⟩ :=
    arrive_ack_with_syn_recv_spec iR iM eR eM c sg sack sack_len hst hU2 hR2 hsh
  by_cases outside : ack.val < c.send.una.val - c.send.max_window.val ∨
      c.send.max.val < ack.val
  · exact Or.inl (drop outside)
  · exact Or.inr (reset (by omega) (by omega) (by omega))

end TcpLayerTopHandshakeSynRecvClassifyAck
