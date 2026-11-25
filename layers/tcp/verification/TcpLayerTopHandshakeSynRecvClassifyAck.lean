import TcpLayerTopHandshakeSynRecvSpecs
import TcpLayerTopHandshakeSynRecvEndNextListen
import TcpLayerTopDataTake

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
* `arrive_ack_with_tail_spec`, `after_ack_drop_spec`: on an ESTABLISHED or
  FIN-WAIT-1 row an in-range ACK ends in `after_ack`, whose `Drop` closes the
  row.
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
    have hb : (c.reopen.from_tw && c.reopen.saved.active) = false := by
      cases h1 : c.reopen.from_tw <;> cases h2 : c.reopen.saved.active <;> simp_all
    have hge : pos ≥ c.recv.next := hle
    rw [hrun]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hop, bind_ok, uncurry_apply_pair, hge,
      opened_self c hst _ hop, hla]
  · have hb : (c.reopen.from_tw && c.reopen.saved.active) = false := by
      cases h1 : c.reopen.from_tw <;> cases h2 : c.reopen.saved.active <;> simp_all
    have hge : ¬ (pos ≥ c.recv.next) := fun h => by have : c.recv.next.val ≤ pos.val := h; omega
    rw [hrun]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hop, bind_ok, uncurry_apply_pair, hge,
      opened_self c hst _ hop]
  · have hb : (c.reopen.from_tw && c.reopen.saved.active) = false := by
      cases h1 : c.reopen.from_tw <;> cases h2 : c.reopen.saved.active <;> simp_all
    obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
    refine ⟨c1, hc1, ?_⟩
    rw [hrun]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hop, bind_ok, uncurry_apply_pair,
      opened_self c hst _ hop, hc1]
    split <;> rfl

/-! ## The ACK check -/

/-- Whether no FIN was queued or sent. -/
def finNone : conn.Fin → Bool
  | .None => true
  | _ => false

/-- The row `arrive_ack_with` makes of a `SYN-RECEIVED` row whose ACK passes
SND.UNA (RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE):
ESTABLISHED, or FIN-WAIT-1 when a CLOSE queued a FIN (section 3.10.4); the
send window `w`, MAX.SND.WND `mw`, SND.WL1 `wl1` and SND.WL2 `wl2` taken. -/
def synAckedRow (c : conn.Conn B E) (w mw wl1 wl2 : U64) : conn.Conn B E :=
  { c with
    state := if finNone c.send.fin then .Established else .FinWait1,
    changed := true,
    send := { c.send with window := w, wl1 := wl1, wl2 := wl2, max_window := mw } }

theorem synAckedRow_state (c : conn.Conn B E) (w mw wl1 wl2 : U64) :
    (synAckedRow c w mw wl1 wl2).state = .Established ∨
      (synAckedRow c w mw wl1 wl2).state = .FinWait1 := by
  unfold synAckedRow
  cases finNone c.send.fin
  · exact Or.inr rfl
  · exact Or.inl rfl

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
        ∃ w mw wl1 : U64,
          w.val = sg.window.val * 2 ^ c.agreed.send_shift.val ∧
          mw.val = max c.send.max_window.val w.val ∧
          seq.lift_seq c.recv.next sg.seq = ok wl1 ∧
          arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
            arrive.Conn.arrive_ack_with iR iM eR eM (synAckedRow c w mw wl1 ack) sg sack sack_len) := by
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
    have hnl : ¬ (c.send.una < ack) := fun h => by have : c.send.una.val < ack.val := h; omega
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hst, bind_ok, uncurry_apply_pair, hnl,
      state_self c hst]
  · have hw_lt : sg.window.val < 65536 := by
      have hb := sg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
    have hcast_w : (core.convert.num.FromU64U16.from sg.window).val = sg.window.val := by
      change (UScalar.cast .U64 sg.window).val = sg.window.val
      rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
    obtain ⟨w, hw, hwv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec (x := core.convert.num.FromU64U16.from sg.window)
        (y := c.agreed.send_shift) (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
    have hw_eq : w.val = sg.window.val * 2 ^ c.agreed.send_shift.val := by
      rw [hwv, hcast_w, Nat.shiftLeft_eq]
      have hpow : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
      exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; simp [UScalarTy.numBits]; nlinarith)
    set mw : U64 := if w > c.send.max_window then w else c.send.max_window with hmw_def
    have hmw_ok : (if w > c.send.max_window then ok w else ok c.send.max_window : Result U64) =
        ok mw := by
      rw [hmw_def]; split <;> rfl
    have hmw_val : mw.val = max c.send.max_window.val w.val := by
      rw [hmw_def]; split
      · rename_i h; have : c.send.max_window.val < w.val := h; omega
      · rename_i h; have : ¬ (c.send.max_window.val < w.val) := h; omega
    have hnot : ¬ (w > mw) := fun h => by have : mw.val < w.val := h; omega
    have hmw_ok2 : (if w > mw then ok w else ok mw : Result U64) = ok mw := by
      rw [if_neg hnot]
    obtain ⟨wl1, hwl1, -⟩ := ok_of_spec (lift_seq_spec c.recv.next sg.seq hR2)
    obtain ⟨low', hlow', hlowv'⟩ := ok_of_spec (sub0_spec c.send.una mw)
    refine ⟨w, mw, wl1, hw_eq, hmw_val, hwl1, ?_⟩
    have hc : ((decide (ack < low)) || (decide (ack > c.send.max))) = false := by
      have h1 : ¬ (ack < low) := fun h => by have : ack.val < low.val := h; omega
      have h2 : ¬ (ack > c.send.max) := fun h => by have : c.send.max.val < ack.val := h; omega
      simp [h1, h2]
    have hc' : ((decide (ack < low')) || (decide (ack > c.send.max))) = false := by
      have h1 : ¬ (ack < low') := fun h => by have : ack.val < low'.val := h; omega
      have h2 : ¬ (ack > c.send.max) := fun h => by have : c.send.max.val < ack.val := h; omega
      simp [h1, h2]
    have hul : c.send.una < ack := hlt
    unfold arrive.Conn.arrive_ack_with
    simp only [synAckedRow]
    rw [hack, bind_ok, hlow, bind_ok, hlow', bind_ok]
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte, hst, bind_ok, uncurry_apply_pair, hul,
      lift, hw, hmw_ok, hwl1, hmw_ok2]
    cases hf : c.send.fin <;> cases hsk : c.agreed.sack <;>
      simp only [finNone, hf, hsk, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true,
        hmw_ok2] <;> rfl

/-- On an ESTABLISHED or FIN-WAIT-1 row, an in-range ACK ends in `after_ack`. -/
theorem arrive_ack_with_tail_spec (c c2 : conn.Conn B E) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (step : arrive.Step)
    (hst : c.state = .Established ∨ c.state = .FinWait1) (hU2 : c.send.una.val < 2 ^ 62)
    (ack : U64) (hack : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin1 : c.send.una.val - c.send.max_window.val ≤ ack.val) (hin2 : ack.val ≤ c.send.max.val)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, c2)) :
    ∃ x, arrive.Conn.after_ack iR iM eR eM x = ok (step, c2) := by
  obtain ⟨low, hlow, hlowv⟩ := ok_of_spec (sub0_spec c.send.una c.send.max_window)
  have hc : ((decide (ack < low)) || (decide (ack > c.send.max))) = false := by
    have h1 : ¬ (ack < low) := fun h => by have : ack.val < low.val := h; omega
    have h2 : ¬ (ack > c.send.max) := fun h => by have : c.send.max.val < ack.val := h; omega
    simp [h1, h2]
  unfold arrive.Conn.arrive_ack_with at h
  rw [hack, bind_ok, hlow, bind_ok] at h
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  rcases hst with hs | hs <;> simp only [hs, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
    ↓reduceIte, lift] at h <;>
  · obtain ⟨offered, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨s1, b2⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨self1, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨e, b3⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨b4, -, h⟩ := bind_ok_inv h
    obtain ⟨self2, -, h⟩ := bind_ok_inv h
    obtain ⟨self3, -, h⟩ := bind_ok_inv h
    obtain ⟨self4, -, h⟩ := bind_ok_inv h
    obtain ⟨self5, -, h⟩ := bind_ok_inv h
    obtain ⟨b5, -, h⟩ := bind_ok_inv h
    obtain ⟨self6, -, h⟩ := bind_ok_inv h
    exact ⟨self6, h⟩

/-- `after_ack` drops only from LAST-ACK, closing the row. -/
theorem after_ack_drop_spec (x y : conn.Conn B E)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Drop, y)) : y.state = .Closed := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨b, -, h⟩ := bind_ok_inv h
         split at h
         · obtain ⟨s1, -, h⟩ := bind_ok_inv h
           simp at h
         · simp at h)
      | (obtain ⟨s1, hcr, h⟩ := bind_ok_inv h
         have e := Prod.mk.inj (ok_inj h)
         first
           | cases e.1
           | (rw [← e.2]
              obtain ⟨m, rs, hcr', -⟩ := TcpLayerTopHandshakeSynSentSpecs.close_row_spec iR iM eR eM
                { x with send := { x.send with fin := f },
                         reports := { x.reports with close := conn.CloseReport.Normal, pending := true } }
              rw [hcr'] at hcr
              rw [← ok_inj hcr]))
  · simp at h

end TcpLayerTopHandshakeSynRecvClassifyAck
