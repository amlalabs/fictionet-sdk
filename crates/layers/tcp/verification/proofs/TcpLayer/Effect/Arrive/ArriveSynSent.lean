import TcpLayer.Effect.Arrive.ArriveSynSent.Helpers

/-! # `Conn::arrive_syn_sent`, the one place proofs read it

`arrive.Conn.arrive_syn_sent self mss window_scale sack_permitted seg bytes shift`
handles an incoming segment in `SYN-SENT` (RFC 9293 section 3.10.7.3):

1. If `ACK` is set, `seg.ack` is lifted from `SND.UNA`:
   - If `ack ≤ SND.ISS` or `ack > SND.MAX`, `arrive.reset_for seg` answers and
     `owes` is set to `true`.
   - Else if `echoes_unsent` is true, `arrive.reset_for seg` answers while
     keeping `owes := true`.
   - Otherwise `ack ∈ (SND.ISS, SND.MAX]`, `echoesUnsent self seg.stamps = false`,
     and `ack` is acceptable when `SND.UNA < ack`.
2. If `RST` is set:
   - With an acceptable `ACK`, `arrive.Conn.reset` resets `{ self with owes := true }`
     and answers `Reply.None`.
   - Otherwise, `Reply.None` and `{ self with owes := true }` are returned.
3. If `SYN` is clear, `Reply.None` and `{ self with owes := true }` are returned.
4. If `SYN` is set:
   - `send_mss_for` selects the send MSS; if `0`, `{ self with owes := true }` is
     reset when `ACK` was acceptable, and `arrive.reset_for seg` answers.
   - Otherwise, the shared handshake step (`SynSentHandshake`) marks the row heard,
     sets `RCV.IRS`/`RCV.NXT`, negotiates options via `agree`, preserves `Timeout`
     recovery when a resent SYN arrives without an acceptable ACK, negotiates ECN,
     and refreshes the cold mask.
   - With an acceptable `ACK`, the row moves to `ESTABLISHED` via `syn_acked` and
     `offer_syn_window`, running `arrive_text` when `URG`, text, or `FIN` is present.
   - Otherwise, the row moves to `SYN-RECEIVED`. A SYN already sent offers its
     unscaled receive window from the peer’s sequence number. The row sets
     `ack_owed`, `SND.NXT := SND.ISS`, and `SND.WL2 := CYCLE + u64::from(seg.ack)`.

`arrive_syn_sent_effect` states a run as `ArriveSynSentRun`. This is the only
file that unfolds `arrive.Conn.arrive_syn_sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open ArriveSynSentInternal

/-- Monadic equality for `arrive.Conn.arrive_syn_sent` when `send_mss_for` returns `0`. -/
theorem arrive_syn_sent_zero_mss_eq {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack_acceptable : Bool}
    (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps ack_acceptable)
    (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
    (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
      seg.stamps.isSome = ok 0#u64) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg bytes shift =
      (do
        let self1 ←
          if ack_acceptable then arrive.Conn.reset iR iM eR eM { self with owes := true }
          else ok { self with owes := true }
        let r ← arrive.reset_for seg
        ok (r, self1)) := by
  unfold arrive.Conn.arrive_syn_sent
  have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by simp [no_rst]
  have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr is_syn
  rcases synSentAckStatus_cases ack_status with ⟨hna, rfl⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, rfl⟩
  · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := by simp [hna]
    simp only [TcpLayerHas.has_eq, bind_ok, hack, hrst, hsyn, Bool.false_eq_true, ↓reduceIte]
    simp only [Library.option_is_some, mss_ok, bind_ok, ↓reduceIte]
  · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
      exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
    have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
    simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok,
      hack, hlift, hout, hecho, hrst, hsyn, hle', Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Library.option_is_some, mss_ok, bind_ok, ↓reduceIte]

/-- Monadic equality for `arrive.Conn.arrive_syn_sent` on a `SYN,ACK` that
completes the handshake through `offer_syn_window`, before the `arrive_text` branch. -/
theorem arrive_syn_sent_synAck_eq {self self4 self5 self6 : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {mss_val ack1 : U64}
    (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps true)
    (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
    (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
      seg.stamps.isSome = ok mss_val)
    (mss_ne : mss_val ≠ 0#u64)
    (hs : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift true self4)
    (ack1_ok : seq.lift_seq self4.incarnation.send.una seg.ack = ok ack1)
    (syn_acked_ok : arrive.Conn.syn_acked iR iM eR eM (synSentSynAckedInput self4 seg ack1)
      seg = ok self5)
    (offer_syn_window_ok : arrive.Conn.offer_syn_window iR iM eR eM
      { self5 with incarnation := { self5.incarnation with ack_owed := true }, changed := true } =
      ok self6) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg bytes shift =
      (if (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8) then
        (do
          let self7 ← arrive.Conn.arrive_text iR iM eR eM self6 seg bytes
          ok (arrive.Reply.None, self7))
      else ok (arrive.Reply.None, self6)) := by
  unfold arrive.Conn.arrive_syn_sent
  have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by simp [no_rst]
  have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr is_syn
  rcases synSentAckStatus_cases ack_status with ⟨_, hf⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, hacc⟩
  · cases hf
  · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
      exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
    have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
    simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok,
      hack, hlift, hout, hecho, hrst, hsyn, hle', Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    match hs with
    | .intro (self1 := self1) (self2 := self2) (heard_ok := hheard) (irs_ok := hirs)
        (next_ok := hnext) (agree_ok := hagree) (refresh_ok := hrefresh) =>
      rw [Library.option_is_some, mss_ok, bind_ok]
      simp only [mss_ne, ↓reduceIte]
      rw [hheard, bind_ok]
      simp only [lift, bind_ok]
      rw [hirs, bind_ok, hnext, bind_ok]
      refine (congrArg (fun x => Std.bind x _) (match_recovery_eq _)).trans ?_
      rw [bind_ok]
      simp only [uncurry_apply_pair, agreeInput_eta]
      rw [hagree, bind_ok]
      rw [if_ok_eq, bind_ok, afterAgree_eq]
      refine (congrArg (fun x => Std.bind x _) (match_ecn_eq _)).trans ?_
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      rw [if_ok_eq, bind_ok, ecnInput_eq]
      rw [← hacc]
      rw [hrefresh, bind_ok]
      simp only [synSentSynAckedInput] at syn_acked_ok
      simp only [↓reduceIte, if_ok_eq, bind_ok, ack1_ok, syn_acked_ok,
        offer_syn_window_ok]

private theorem synSentCrossedResult (self4 : conn.Conn B E) (seg : arrive.Seg) :
    (do
      let marked ← arrive.Conn.mark_crossed_syn iR iM eR eM
        { self4 with
          incarnation.send.window := core.convert.num.FromU64U16.from seg.window
          incarnation.send.wl1 := self4.incarnation.recv.irs
          incarnation.send.max_window := core.convert.num.FromU64U16.from seg.window
          incarnation.send.taken := core.convert.num.FromU64U16.from seg.window }
      let refreshed ← conn.Conn.refresh_cold_mask iR iM eR eM { marked with incarnation.state := .SynReceived }
      let wl2 ← seq.CYCLE + core.convert.num.FromU64U32.from seg.ack
      ok (arrive.Reply.None, synSentSynReceivedOutput refreshed wl2)) =
    (do
      let edge ← synSentCrossingEdge iR iM eR eM self4
      let refreshed ← conn.Conn.refresh_cold_mask iR iM eR eM (synSentSynReceivedInput self4 seg.window edge)
      let wl2 ← seq.CYCLE + core.convert.num.FromU64U32.from seg.ack
      ok (arrive.Reply.None, synSentSynReceivedOutput refreshed wl2)) :=
  synSentSynReceivedInput_step iR iM eR eM self4 seg.window (fun refreshed => do
    let wl2 ← seq.CYCLE + core.convert.num.FromU64U32.from seg.ack
    ok (arrive.Reply.None, synSentSynReceivedOutput refreshed wl2))

theorem arrive_syn_sent_to_run {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {out : arrive.Reply × conn.Conn B E}
    (h : arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg
      bytes shift = ok out) :
    ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out := by
  unfold arrive.Conn.arrive_syn_sent at h
  rw [TcpLayerHas.has_eq, bind_ok] at h
  by_cases hack : (seg.flags &&& arrive.ACK) = 0#u8
  · simp only [hack, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    rw [TcpLayerHas.has_eq, bind_ok] at h
    by_cases hrst : (seg.flags &&& arrive.RST) = 0#u8
    · simp only [hrst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [TcpLayerHas.has_eq, bind_ok] at h
      by_cases hsyn : (seg.flags &&& arrive.SYN) = 0#u8
      · simp only [hsyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        rw [← Library.ok_inj h]
        exact .no_syn (.no_ack hack) hrst hsyn
      · have hsyn' : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
        simp only [hsyn', ↓reduceIte] at h
        have hack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps false := .no_ack hack
        obtain ⟨mss_val, hmms, h⟩ := Library.bind_ok_inv h
        rw [Library.option_is_some] at hmms
        by_cases hzero : mss_val = 0#u64
        · simp only [hzero, ↓reduceIte] at h
          rw [hzero] at hmms
          obtain ⟨reply, hreply, h⟩ := Library.bind_ok_inv h
          rw [← Library.ok_inj h]
          exact .zero_mss_keep hack_status hrst hsyn hmms hreply
        · simp only [hzero, ↓reduceIte] at h
          obtain ⟨self1, hheard, h⟩ := Library.bind_ok_inv h
          simp only [lift, bind_ok] at h
          obtain ⟨irs, hirs, h⟩ := Library.bind_ok_inv h
          obtain ⟨rcv_next, hnext, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨recMode, synResent⟩, hrec, h⟩ := Library.bind_ok_inv h
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((match_recovery_eq self1).symm.trans hrec)
          simp only [uncurry_apply_pair, agreeInput_eta] at h
          obtain ⟨self2, hagree, h⟩ := Library.bind_ok_inv h
          have hafter := afterAgree_eq self1 self2 false
          simp only [Bool.false_eq_true] at hafter
          rw [if_ok_eq, bind_ok, hafter] at h
          obtain ⟨⟨ecnMode, ecnOn⟩, hecn, h⟩ := Library.bind_ok_inv h
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
            ((match_ecn_eq (synSentAfterAgree self1 self2 (false))).symm.trans hecn)
          simp only [uncurry_apply_pair] at h
          have hecnin := ecnInput_eq (synSentAfterAgree self1 self2 false) seg.flags false
          simp only [Bool.false_eq_true] at hecnin
          rw [TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok, if_ok_eq, bind_ok,
            hecnin] at h
          obtain ⟨self4, hrefresh, h⟩ := Library.bind_ok_inv h
          have hs : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
              (false) self4 :=
            .intro hheard hirs hnext hagree hrefresh
          replace h := (synSentCrossedResult iR iM eR eM self4 seg).symm.trans h
          obtain ⟨edge, hedge, h⟩ := Library.bind_ok_inv h
          obtain ⟨self5, hrefresh2, h⟩ := Library.bind_ok_inv h
          obtain ⟨wl2', hwl2, h⟩ := Library.bind_ok_inv h
          rw [← Library.ok_inj h]
          exact .syn_received hack_status hrst hsyn hmms hzero hs hedge hrefresh2 hwl2
    · have hrst' : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr hrst
      simp only [hrst', ↓reduceIte] at h
      rw [← Library.ok_inj h]
      exact .rst_ignored (.no_ack hack) hrst
  · have hack' : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
    simp only [hack', ↓reduceIte] at h
    obtain ⟨ack, hlift, h⟩ := Library.bind_ok_inv h
    by_cases hout : ack ≤ self.incarnation.send.iss ∨ self.incarnation.send.max < ack
    · have hcond : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact hout
      simp only [hcond, ↓reduceIte] at h
      obtain ⟨reply, hreply, h⟩ := Library.bind_ok_inv h
      rw [← Library.ok_inj h]
      exact .unacceptable_ack hack hlift hout hreply
    · have hcond : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨fun hle => hout (Or.inl hle), fun hgt => hout (Or.inr hgt)⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      have hgt_iss : self.incarnation.send.iss < ack :=
        Nat.lt_of_not_le (fun hle => hout (Or.inl hle))
      have hle_max : ack ≤ self.incarnation.send.max :=
        Nat.le_of_not_lt (fun hgt => hout (Or.inr hgt))
      rw [echoes_unsent_eq, echoesUnsent_with_owes, bind_ok] at h
      cases hecho : echoesUnsent self seg.stamps with
      | true =>
        simp only [hecho, ↓reduceIte] at h
        obtain ⟨reply, reset, result⟩ := Library.bind_ok_inv h
        rw [← Library.ok_inj result]
        exact .unsent_echo hack hlift hgt_iss hle_max hecho reset
      | false =>
        simp only [hecho, Bool.false_eq_true, ↓reduceIte] at h
        have hack_status := SynSentAckStatus.ack hack hlift hgt_iss hle_max hecho
        have hack_eq : ((self.incarnation.send.una < ack) && (ack <= self.incarnation.send.max)) =
            decide (self.incarnation.send.una < ack) := by
          have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle_max
          simp only [hle', Bool.and_true]
        rw [TcpLayerHas.has_eq, bind_ok] at h
        by_cases hrst : (seg.flags &&& arrive.RST) = 0#u8
        · simp only [hrst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          rw [TcpLayerHas.has_eq, bind_ok] at h
          by_cases hsyn : (seg.flags &&& arrive.SYN) = 0#u8
          · simp only [hsyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            rw [← Library.ok_inj h]
            exact .no_syn hack_status hrst hsyn
          · have hsyn' : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
            simp only [hsyn', ↓reduceIte, hack_eq] at h
            obtain ⟨mss_val, hmms, h⟩ := Library.bind_ok_inv h
            rw [Library.option_is_some] at hmms
            by_cases hzero : mss_val = 0#u64
            · simp only [hzero, ↓reduceIte] at h
              rw [hzero] at hmms
              by_cases hacc : decide (self.incarnation.send.una < ack) = true
              · rw [hacc] at h hack_status
                simp only [↓reduceIte] at h
                obtain ⟨self1, hreset, h⟩ := Library.bind_ok_inv h
                obtain ⟨reply, hreply, h⟩ := Library.bind_ok_inv h
                rw [← Library.ok_inj h]
                exact .zero_mss_reset hack_status hrst hsyn hmms hreset hreply
              · have hfalse : decide (self.incarnation.send.una < ack) = false := Bool.eq_false_iff.mpr hacc
                rw [hfalse] at h hack_status
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
                obtain ⟨reply, hreply, h⟩ := Library.bind_ok_inv h
                rw [← Library.ok_inj h]
                exact .zero_mss_keep hack_status hrst hsyn hmms hreply
            · simp only [hzero, ↓reduceIte] at h
              obtain ⟨self1, hheard, h⟩ := Library.bind_ok_inv h
              simp only [lift, bind_ok] at h
              obtain ⟨irs, hirs, h⟩ := Library.bind_ok_inv h
              obtain ⟨rcv_next, hnext, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨recMode, synResent⟩, hrec, h⟩ := Library.bind_ok_inv h
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((match_recovery_eq self1).symm.trans hrec)
              simp only [uncurry_apply_pair, agreeInput_eta] at h
              obtain ⟨self2, hagree, h⟩ := Library.bind_ok_inv h
              rw [if_ok_eq, bind_ok, afterAgree_eq] at h
              obtain ⟨⟨ecnMode, ecnOn⟩, hecn, h⟩ := Library.bind_ok_inv h
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
                ((match_ecn_eq (synSentAfterAgree self1 self2 (decide (self.incarnation.send.una < ack)))).symm.trans hecn)
              simp only [uncurry_apply_pair] at h
              rw [TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok, if_ok_eq, bind_ok,
                ecnInput_eq] at h
              obtain ⟨self4, hrefresh, h⟩ := Library.bind_ok_inv h
              have hs : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
                  (decide (self.incarnation.send.una < ack)) self4 :=
                .intro hheard hirs hnext hagree hrefresh
              by_cases hacc : decide (self.incarnation.send.una < ack) = true
              · rw [hacc] at h hack_status hs
                simp only [↓reduceIte] at h
                obtain ⟨ack1, hack1, h⟩ := Library.bind_ok_inv h
                rw [if_ok_eq, bind_ok] at h
                obtain ⟨self5, hsynAcked, h⟩ := Library.bind_ok_inv h
                obtain ⟨self6, hoffer, h⟩ := Library.bind_ok_inv h
                rw [TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok] at h
                split at h
                · rename_i hctrl
                  obtain ⟨self7, harrive, h⟩ := Library.bind_ok_inv h
                  rw [← Library.ok_inj h]
                  have hctrl' : (seg.flags &&& arrive.URG) ≠ 0#u8 ∨ 0#usize < seg.text ∨
                      (seg.flags &&& arrive.FIN) ≠ 0#u8 := by
                    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt] at hctrl
                    rcases hctrl with (hu | ht) | hf
                    · exact Or.inl hu
                    · exact Or.inr (Or.inl ht)
                    · exact Or.inr (Or.inr hf)
                  exact .established_text hack_status hrst hsyn hmms hzero hs hack1 hsynAcked
                    hoffer hctrl' harrive
                · rename_i hnoctrl
                  rw [← Library.ok_inj h]
                  have hfalse' := Bool.eq_false_iff.mpr hnoctrl
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
                    gt_iff_lt] at hfalse'
                  obtain ⟨⟨hurg, hlen⟩, hfin⟩ := hfalse'
                  have hzero_len : seg.text = 0#usize := by scalar_tac
                  exact .established hack_status hrst hsyn hmms hzero hs hack1 hsynAcked
                    hoffer hurg hzero_len hfin
              · have hfalse : decide (self.incarnation.send.una < ack) = false := Bool.eq_false_iff.mpr hacc
                rw [hfalse] at h hack_status hs
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                replace h := (synSentCrossedResult iR iM eR eM self4 seg).symm.trans h
                obtain ⟨edge, hedge, h⟩ := Library.bind_ok_inv h
                obtain ⟨self5, hrefresh2, h⟩ := Library.bind_ok_inv h
                obtain ⟨wl2', hwl2, h⟩ := Library.bind_ok_inv h
                rw [← Library.ok_inj h]
                exact .syn_received hack_status hrst hsyn hmms hzero hs hedge hrefresh2 hwl2
        · have hrst' : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr hrst
          simp only [hrst', ↓reduceIte, hack_eq] at h
          by_cases huna : self.incarnation.send.una < ack
          · have huna' : decide (self.incarnation.send.una < ack) = true := decide_eq_true huna
            simp only [huna', ↓reduceIte] at h
            rw [huna'] at hack_status
            obtain ⟨self1, hreset, h⟩ := Library.bind_ok_inv h
            rw [← Library.ok_inj h]
            exact .rst_reset hack_status hrst hreset
          · have huna' : decide (self.incarnation.send.una < ack) = false := decide_eq_false huna
            simp only [huna', Bool.false_eq_true, ↓reduceIte] at h
            rw [huna'] at hack_status
            rw [← Library.ok_inj h]
            exact .rst_ignored hack_status hrst

theorem arrive_syn_sent_of_run {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {out : arrive.Reply × conn.Conn B E}
    (run : ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg
      bytes shift = ok out := by
  match run with
  | .unacceptable_ack (ack := ack) (is_ack := is_ack) (lift_ok := lift_ok)
      (out_of_range := out_of_range) (reset_for_ok := reset_for_ok) =>
    unfold arrive.Conn.arrive_syn_sent
    have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr is_ack
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
      exact out_of_range
    simp only [TcpLayerHas.has_eq, bind_ok, hack, lift_ok, hout, ↓reduceIte, reset_for_ok]
  | .unsent_echo (ack := ack) (is_ack := is_ack) (lift_ok := lift_ok) (gt_iss := gt_iss)
      (le_max := le_max) (unsent := unsent) (reset_for_ok := reset_for_ok) =>
    unfold arrive.Conn.arrive_syn_sent
    have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr is_ack
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
      exact ⟨Nat.not_le.mpr gt_iss, Nat.not_lt.mpr le_max⟩
    simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
      lift_ok, hout, unsent, Bool.false_eq_true, ↓reduceIte, reset_for_ok]
  | .rst_reset (ack_status := ack_status) (is_rst := is_rst) (reset_ok := reset_ok) =>
    unfold arrive.Conn.arrive_syn_sent
    have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr is_rst
    rcases synSentAckStatus_cases ack_status with ⟨_, hf⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, heq⟩
    · cases hf
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
      have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
      have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
      have huna : decide (self.incarnation.send.una < ack) = true := heq.symm
      simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
        hlift, hout, hecho, Bool.false_eq_true, ↓reduceIte, hrst, hle', huna, Bool.and_true,
        reset_ok]
  | .rst_ignored (ack_status := ack_status) (is_rst := is_rst) =>
    unfold arrive.Conn.arrive_syn_sent
    have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr is_rst
    rcases synSentAckStatus_cases ack_status with ⟨hna, _⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, heq⟩
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := by simp [hna]
      simp only [TcpLayerHas.has_eq, bind_ok, hack, hrst, Bool.false_eq_true, ↓reduceIte]
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
      have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
      have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
      have huna : decide (self.incarnation.send.una < ack) = false := heq.symm
      simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
        hlift, hout, hecho, Bool.false_eq_true, ↓reduceIte, hrst, hle', huna, Bool.and_true]
  | .no_syn (ack_status := ack_status) (no_rst := no_rst) (no_syn := no_syn) =>
    unfold arrive.Conn.arrive_syn_sent
    have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by simp [no_rst]
    have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false := by simp [no_syn]
    rcases synSentAckStatus_cases ack_status with ⟨hna, _⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, _⟩
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := by simp [hna]
      simp only [TcpLayerHas.has_eq, bind_ok, hack, hrst, hsyn, Bool.false_eq_true, ↓reduceIte]
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
      have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
      simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
        hlift, hout, hecho, hrst, hsyn, Bool.false_eq_true, ↓reduceIte]
  | .zero_mss_reset (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (reset_ok := reset_ok) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_zero_mss_eq iR iM eR eM ack_status no_rst is_syn mss_ok]
    simp only [↓reduceIte, reset_ok, bind_ok, reset_for_ok]
  | .zero_mss_keep (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_zero_mss_eq iR iM eR eM ack_status no_rst is_syn mss_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, reset_for_ok]
  | .established (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake) (ack1_ok := ack1_ok)
      (syn_acked_ok := syn_acked_ok) (offer_syn_window_ok := offer_syn_window_ok)
      (no_urg := no_urg) (no_text := no_text) (no_fin := no_fin) =>
    rw [arrive_syn_sent_synAck_eq iR iM eR eM ack_status no_rst is_syn mss_ok mss_ne handshake
      ack1_ok syn_acked_ok offer_syn_window_ok]
    have hurg : ((seg.flags &&& arrive.URG) != 0#u8) = false := by simp [no_urg]
    have hfin : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by simp [no_fin]
    have hlen : ¬ (seg.text > 0#usize) := by rw [no_text]; exact Nat.lt_irrefl _
    simp only [hurg, hfin, Bool.false_or, decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte]
  | .established_text (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake) (ack1_ok := ack1_ok)
      (syn_acked_ok := syn_acked_ok) (offer_syn_window_ok := offer_syn_window_ok)
      (has_text_or_ctrl := has_text_or_ctrl) (arrive_text_ok := arrive_text_ok) =>
    rw [arrive_syn_sent_synAck_eq iR iM eR eM ack_status no_rst is_syn mss_ok mss_ne handshake
      ack1_ok syn_acked_ok offer_syn_window_ok]
    have hctrl : ((((seg.flags &&& arrive.URG) != 0#u8) || decide (seg.text > 0#usize)) ||
        ((seg.flags &&& arrive.FIN) != 0#u8)) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt]
      rcases has_text_or_ctrl with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hctrl, ↓reduceIte, arrive_text_ok, bind_ok]
  | .syn_received (self4 := self4) (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake)
      (edge_ok := edge_ok) (refresh2_ok := refresh2_ok) (wl2_ok := wl2_ok) =>
    unfold arrive.Conn.arrive_syn_sent
    have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by simp [no_rst]
    have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr is_syn
    rcases synSentAckStatus_cases ack_status with ⟨hna, _⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, hacc⟩
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := by simp [hna]
      simp only [TcpLayerHas.has_eq, bind_ok, hack, hrst, hsyn, Bool.false_eq_true, ↓reduceIte]
      match handshake with
      | .intro (self1 := self1) (self2 := self2) (heard_ok := hheard) (irs_ok := hirs)
          (next_ok := hnext) (agree_ok := hagree) (refresh_ok := hrefresh) =>
        rw [Library.option_is_some, mss_ok, bind_ok]
        simp only [mss_ne, ↓reduceIte]
        rw [hheard, bind_ok]
        simp only [lift, bind_ok]
        rw [hirs, bind_ok, hnext, bind_ok]
        refine (congrArg (fun x => Std.bind x _) (match_recovery_eq _)).trans ?_
        rw [bind_ok]
        simp only [uncurry_apply_pair, agreeInput_eta]
        rw [hagree, bind_ok]
        have hafter := afterAgree_eq self1 self2 false
        simp only [Bool.false_eq_true] at hafter
        rw [if_ok_eq, bind_ok, hafter]
        refine (congrArg (fun x => Std.bind x _) (match_ecn_eq _)).trans ?_
        rw [bind_ok]
        simp only [uncurry_apply_pair]
        have hecnin := ecnInput_eq (synSentAfterAgree self1 self2 false) seg.flags false
        simp only [Bool.false_eq_true] at hecnin
        rw [if_ok_eq, bind_ok, hecnin]
        rw [hrefresh, bind_ok]
        refine (synSentCrossedResult iR iM eR eM self4 seg).trans ?_
        rw [edge_ok, bind_ok, refresh2_ok, bind_ok, wl2_ok, bind_ok]
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
      have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
      have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
      simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok,
        hack, hlift, hout, hecho, hrst, hsyn, hle', Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      match handshake with
      | .intro (self1 := self1) (self2 := self2) (heard_ok := hheard) (irs_ok := hirs)
          (next_ok := hnext) (agree_ok := hagree) (refresh_ok := hrefresh) =>
        rw [Library.option_is_some, mss_ok, bind_ok]
        simp only [mss_ne, ↓reduceIte]
        rw [hheard, bind_ok]
        simp only [lift, bind_ok]
        rw [hirs, bind_ok, hnext, bind_ok]
        refine (congrArg (fun x => Std.bind x _) (match_recovery_eq _)).trans ?_
        rw [bind_ok]
        simp only [uncurry_apply_pair, agreeInput_eta]
        rw [hagree, bind_ok]
        rw [if_ok_eq, bind_ok, afterAgree_eq]
        refine (congrArg (fun x => Std.bind x _) (match_ecn_eq _)).trans ?_
        rw [bind_ok]
        simp only [uncurry_apply_pair]
        rw [if_ok_eq, bind_ok, ecnInput_eq]
        rw [← hacc]
        rw [hrefresh, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine (synSentCrossedResult iR iM eR eM self4 seg).trans ?_
        rw [edge_ok, bind_ok, refresh2_ok, bind_ok, wl2_ok, bind_ok]

/-- The effect lemma of `Conn::arrive_syn_sent`. -/
theorem arrive_syn_sent_effect (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8)
    (out : arrive.Reply × conn.Conn B E) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg
      bytes shift = ok out ↔
      ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out :=
  ⟨arrive_syn_sent_to_run iR iM eR eM, arrive_syn_sent_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.arrive_syn_sent` produces the same reply and connection. -/
theorem ArriveSynSentRun.det {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {out1 out2 : arrive.Reply × conn.Conn B E}
    (h1 : ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out1)
    (h2 : ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out2) :
    out1 = out2 :=
  Library.ok_inj
    ((arrive_syn_sent_of_run iR iM eR eM h1).symm.trans
      (arrive_syn_sent_of_run iR iM eR eM h2))

end TcpEffect
