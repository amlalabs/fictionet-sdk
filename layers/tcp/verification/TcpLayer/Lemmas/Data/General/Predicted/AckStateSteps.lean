import FictionetLayerTcp
import TcpLayer.Lemmas.Data.General.Predicted.AckState

/-! # The steps of the general path on a predicted pure ACK outside ESTABLISHED

`arrive_open_general_ack_state_steps`: when `arrive_open_general` answers on
a row in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK for the
pure ACK `Tcp::take_predicted_state_ack` predicts, its run took the predicted
steps: the ACK of our SYN when due (`ArriveAckWithOpened`), the scaled
window, `advance_una` after the window fields and MAX.SND.WND, `take_window`
at RCV.NXT with the old SND.UNA, and `after_ack`. These are the hypotheses
of `arrive_open_general_ack_state`, which then names the answer.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedAckState

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerTopDataGeneralPredicted (lift_at ne_zero_of_gt)
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedRxw

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the checks past `<RST>` read is determined by the row and the segment. -/
theorem open_checks_det {c : conn.Conn B E} {seg : arrive.Seg} {r r' : TcpEffect.OpenReads}
    (h : TcpEffect.OpenChecks iR iM eR eM c seg r) (h' : TcpEffect.OpenChecks iR iM eR eM c seg r') :
    r = r' := by
  rcases r with ⟨u1, l1, p1, w1, a1, li1, s1, k1, g1⟩
  rcases r' with ⟨u2, l2, p2, w2, a2, li2, s2, k2, g2⟩
  obtain ⟨-, hu1, hl1, hp1, hw1, ha1, hli1, hs1, hk1, hg1⟩ := h
  obtain ⟨-, hu2, hl2, hp2, hw2, ha2, hli2, hs2, hk2, hg2⟩ := h'
  obtain rfl := ok_inj (hu1.symm.trans hu2)
  obtain rfl := ok_inj (hl1.symm.trans hl2)
  obtain rfl := ok_inj (hp1.symm.trans hp2)
  obtain rfl := ok_inj (hw1.symm.trans hw2)
  obtain rfl := ok_inj (hli1.symm.trans hli2)
  obtain rfl := ok_inj (hs1.symm.trans hs2)
  obtain rfl := ok_inj (hk1.symm.trans hk2)
  obtain rfl := ok_inj (hg1.symm.trans hg2)
  obtain rfl := ok_inj (ha1.symm.trans ha2)
  rfl

/-- A run of `arrive_open_general` on the predicted pure ACK took the
predicted steps. -/
theorem arrive_open_general_ack_state_steps (c X : conn.Conn B E) (seg : arrive.Seg)
    (bytes : Slice U8) (ack : U64) (rep : arrive.Reply)
    (hnext_lo : 4294967296 ≤ c.incarnation.recv.next.val)
    (hnext_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hwnd : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hshift : c.incarnation.agreed.send_shift.val ≤ 14)
    (hst : c.incarnation.state = .SynReceived ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .CloseWait ∨ c.incarnation.state = .Closing ∨
      c.incarnation.state = .LastAck)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hseq : seq.wire c.incarnation.recv.next = ok seg.seq)
    (hid : c.incarnation.idle = .Off)
    (hsw : c.incarnation.send.window > 0#u64) (hwin : seg.window > 0#u16)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (htz : ¬ seg.text > 0#usize)
    (hlu : seq.lift_seq c.incarnation.send.una seg.ack = ok ack)
    (hlt : c.incarnation.send.una < ack) (hle : ack ≤ c.incarnation.send.max)
    (hgen : arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (rep, X)) :
    ∃ c1 off z y st w,
      TcpEffect.ArriveAckWithOpened iR iM eR eM c seg ack c1 ∧
      core.convert.num.FromU64U16.from seg.window <<< c1.incarnation.agreed.send_shift = ok off ∧
      arrive.Conn.advance_una iR iM eR eM
        { c1 with
          incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
          incarnation.send := { c1.incarnation.send with
            max_window := if off > c1.incarnation.send.max_window then off
              else c1.incarnation.send.max_window } }
        ack seg.stamps = ok z ∧
      arrive.Conn.take_window iR iM eR eM z z.incarnation.recv.next c1.incarnation.send.una ack off =
        ok y ∧
      arrive.Conn.after_ack iR iM eR eM y = ok (st, w) := by
  have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨hsyn, hrst, hfin, hurg, hece, hcwr, hackb⟩ := pred_has seg.flags hflg
  have hpos : seq.lift_seq c.incarnation.recv.next seg.seq = ok c.incarnation.recv.next :=
    lift_at _ _ hnext_lo (by omega) hseq
  have hltv : c.incarnation.send.una.val < ack.val := (uscalar_lt_iff _ _).mp hlt
  have hlev : ack.val ≤ c.incarnation.send.max.val := (uscalar_le_iff _ _).mp hle
  obtain ⟨L, wn, checks⟩ := ack_state_checks iR iM eR eM c seg ack hnext_lo hnext_lim hwnd hiss_una
    hflg hseq hpaws htz hlt hle
  -- the run reached the ACK check
  rw [TcpEffect.arrive_open_general_eq, TcpEffect.arrive_open_general_with_effect] at hgen
  obtain ⟨st, w, hack⟩ : ∃ st w, arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (st, w) := by
    cases hgen with
    | reset readRst _ => cases ok_inj (hrst.symm.trans readRst)
    | passiveRetry _ retry =>
      cases ok_inj (hsyn.symm.trans (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).readSyn)
    | unacceptable checks' rejected _ _ _ _ =>
      rw [← open_checks_det iR iM eR eM checks checks'] at rejected; cases rejected
    | syn checks' _ syn _ _ =>
      rw [← open_checks_det iR iM eR eM checks checks', TcpEffect.OpenReads.synEnds_of_no_syn c rfl] at syn
      cases syn
    | noAck checks' _ _ _ noAck =>
      rw [← open_checks_det iR iM eR eM checks checks'] at noAck; cases noAck
    | beforeSynAck checks' _ _ _ unsent _ =>
      rw [← open_checks_det iR iM eR eM checks checks'] at unsent; cases unsent
    | stopped _ _ _ _ _ ackWith _ => exact ⟨_, _, ackWith⟩
    | go _ _ _ _ _ ackWith _ => exact ⟨_, _, ackWith⟩
  have hece0 : (seg.flags &&& arrive.ECE) = 0#u8 := by
    rw [TcpLayerHas.has_eq] at hece
    by_contra hne
    have htrue : ((seg.flags &&& arrive.ECE) != 0#u8) = true := bne_iff_ne.mpr hne
    rw [htrue] at hece
    cases ok_inj hece
  -- the ACK check accepted the ACK
  cases TcpEffect.arrive_ack_with_to_run iR iM eR eM hack with
  | drop lift outside =>
    obtain rfl := ok_inj (hlu.symm.trans lift)
    exact absurd (TcpEffect.AckInside.of_una_le (Nat.le_of_lt hltv) hlev) outside
  | reset lift _ _ old =>
    obtain rfl := ok_inj (hlu.symm.trans lift)
    omega
  | @accept ack' c1 r lift inside fresh opening accept =>
    obtain rfl := ok_inj (hlu.symm.trans lift)
    obtain ⟨wnd, hwnd0, hwndv⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.incarnation.agreed.send_shift hshift
    have noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false :=
      ok_inj ((TcpLayerHas.has_eq _ _).symm.trans hsyn)
    obtain ⟨h1recv, h1idle, h1ka, h1ag, h1una, h1max, h1iss, h1fin, h1win, h1st⟩ :=
      opened_keeps iR iM eR eM c c1 seg ack wnd hpos
        ((TcpEffect.offeredBy_of_no_syn c seg noSyn).trans hwnd0) opening
    have h1tw : c1.incarnation.state ≠ .TimeWait := by
      rcases h1st with e | ⟨-, e | e⟩
      · rw [e]
        rcases hst with e' | e' | e' | e' | e' <;> rw [e'] <;> exact nofun
      · rw [e]; exact nofun
      · rw [e]; exact nofun
    cases TcpEffect.accept_ack_to_run iR iM eR eM accept with
    | time_wait _ is_tw => exact absurd is_tw h1tw
    | @active off newSack eceBlock self1 self2 self3 self4 self5 self6 self7 out offered_ok _ sack_step
        ece_step ack_step recovery_step window_step zwp_step idle_step after_ok =>
      have shift_ok := (TcpEffect.offeredBy_of_no_syn _ seg noSyn).symm.trans offered_ok
      have hoffw : off = wnd := by
        rw [h1ag] at shift_ok; exact ok_inj (shift_ok.symm.trans hwnd0)
      subst hoffw
      have hoff0 : off ≠ 0#u64 := by
        intro h0
        have hv : off.val = 0 := by rw [h0]; rfl
        have hf' : 0 < seg.window.val := by scalar_tac
        have : 0 < seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val :=
          Nat.mul_pos hf' (Nat.two_pow_pos _)
        omega
      have h1w0 : c1.incarnation.send.window ≠ 0#u64 := by
        rcases h1win with e | e
        · rw [e]; exact hoff0
        · rw [e]; exact ne_zero_of_gt _ hsw
      have hs1 : self1 = TcpEffect.acceptAckStart c1 off ∧ newSack = false := by
        cases sack_step with
        | ingest has_len _ _ => exact absurd has_len (by decide)
        | skip _ => exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hs1
      have hs2 : self2 = TcpEffect.acceptAckStart c1 off ∧ eceBlock = false := by
        cases ece_step with
        | ece _ has_ece _ => exact absurd hece0 has_ece
        | plain _ => exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hs2
      have advance_ok : arrive.Conn.advance_una_inner iR iM eR eM (TcpEffect.acceptAckStart c1 off) ack
          seg.stamps false = ok self3 := by
        cases ack_step with
        | advance _ _ advance_ok => exact advance_ok
        | duplicate at_una _ _ _ _ _ =>
          have : ack.val = c1.incarnation.send.una.val := congrArg UScalar.val at_una
          rw [h1una] at this; omega
        | keep not_adv _ =>
          exfalso
          rcases not_adv with h | h
          · have := (uscalar_le_iff _ _).mp h
            change ack.val ≤ c1.incarnation.send.una.val at this
            rw [h1una] at this; omega
          · have := (uscalar_lt_iff _ _).mp h
            change c1.incarnation.send.max.val < ack.val at this
            rw [h1max] at this; omega
      obtain ⟨hzw, hzfin, hzid, hzst, hzrecv, hzag, hzmax⟩ :=
        advance_una_inner_keeps iR iM eR eM _ self3 ack seg.stamps false advance_ok
      have hs4 : self4 = self3 := by
        cases recovery_step with
        | enter has_len _ _ _ _ => exact absurd has_len (by decide)
        | keep _ => rfl
      subst hs4
      obtain ⟨position, lift_ok, take_ok⟩ : ∃ position,
          seq.lift_seq self4.incarnation.recv.next seg.seq = ok position ∧
          arrive.Conn.take_window iR iM eR eM (TcpEffect.acceptAckRxWindow self4 seg.window) position
            c1.incarnation.send.una ack off = ok self5 := by
        cases window_step with
        | take _ _ lift_ok take_ok => exact ⟨_, lift_ok, take_ok⟩
        | keep out_of_range =>
          exfalso
          rcases out_of_range with h | h
          · have := (uscalar_lt_iff _ _).mp h
            change ack.val < c1.incarnation.send.una.val at this
            rw [h1una] at this; omega
          · have := (uscalar_lt_iff _ _).mp h
            have e : self4.incarnation.send.max = c.incarnation.send.max := hzmax.trans h1max
            rw [e] at this; omega
      have hzr : self4.incarnation.recv = c.incarnation.recv := hzrecv.trans h1recv
      rw [hzr, hpos] at lift_ok
      obtain rfl := ok_inj lift_ok
      have hz3w : self4.incarnation.send.window ≠ 0#u64 := by
        have e : self4.incarnation.send.window = c1.incarnation.send.window := hzw
        rw [e]; exact h1w0
      have answered := advance_una_inner_answered iR iM eR eM advance_ok
      rw [TcpLayerTopDataGeneralPredictedWindow.take_window_resend iR iM eR eM take_ok answered] at zwp_step
      have hself6 : self6 = self5 := by
        cases zwp_step with
        | keep _ => rfl
        | acked zero zwp_ok =>
          rcases zero with h | h
          · exact absurd h hz3w
          · have hz := TcpLayerTopDataGeneralPredictedWindow.take_window_zero iR iM eR eM _ _ _ _ _ _
              take_ok hoff0 hz3w h
            exact ok_inj (zwp_ok.symm.trans hz)
      subst hself6
      have hidle5 : self6.incarnation.idle = .Off := by
        obtain ⟨-, hi, -⟩ := TcpLayerTopDataGeneralPredictedWindow.take_window_frame iR iM eR eM _ _ _ _ _ _
          take_ok
        exact hi.trans (hzid.trans (h1idle.trans hid))
      have hself7 : self7 = self6 := by
        cases idle_step with
        | off _ => rfl
        | on idle_ok _ =>
          rw [TcpLayerIdleOn.idle_on_of_off iR iM eR eM hidle5] at idle_ok
          cases ok_inj idle_ok
      subst hself7
      have hz0 : arrive.Conn.advance_una iR iM eR eM
          { c1 with incarnation.send := { c1.incarnation.send with
            max_window := if off > c1.incarnation.send.max_window then off
              else c1.incarnation.send.max_window } }
          ack seg.stamps = ok self4 := by
        rw [advance_una_eq]; exact advance_ok
      have hz := advance_una_rxw iR iM eR eM _ _ ack seg.stamps true seg.window hz0
      refine ⟨c1, off, rxw true seg.window self4, self7, st, w, opening, shift_ok, hz, ?_, after_ok⟩
      show arrive.Conn.take_window iR iM eR eM (rxw true seg.window self4)
        self4.incarnation.recv.next c1.incarnation.send.una ack off = ok self7
      rw [hzr]
      exact take_ok

end TcpLayerTopDataGeneralPredictedAckState

#print axioms TcpLayerTopDataGeneralPredictedAckState.arrive_open_general_ack_state_steps
