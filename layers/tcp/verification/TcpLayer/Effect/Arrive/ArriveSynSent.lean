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
     `offer_window`, running `arrive_text` when `URG`, text, or `FIN` is present.
   - Otherwise, the row moves to `SYN-RECEIVED` and sets `ack_owed`, `SND.NXT := SND.ISS`,
     and `SND.WL2 := CYCLE + u64::from(seg.ack)`.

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

theorem arrive_syn_sent_to_run {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {out : arrive.Reply × conn.Conn B E}
    (h : arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg
      bytes shift = ok out) :
    ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out := by
  rw [arrive_syn_sent_body] at h
  unfold body at h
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
        exact synTail_to_run iR iM eR eM (.no_ack hack) hrst hsyn h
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
            exact synTail_to_run iR iM eR eM hack_status hrst hsyn h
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
    rw [arrive_syn_sent_body]
    unfold body
    have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr is_ack
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
      exact out_of_range
    simp only [TcpLayerHas.has_eq, bind_ok, hack, lift_ok, hout, ↓reduceIte, reset_for_ok]
  | .unsent_echo (ack := ack) (is_ack := is_ack) (lift_ok := lift_ok) (gt_iss := gt_iss)
      (le_max := le_max) (unsent := unsent) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_body]
    unfold body
    have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr is_ack
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
      exact ⟨Nat.not_le.mpr gt_iss, Nat.not_lt.mpr le_max⟩
    simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
      lift_ok, hout, unsent, Bool.false_eq_true, ↓reduceIte, reset_for_ok]
  | .rst_reset (ack_status := ack_status) (is_rst := is_rst) (reset_ok := reset_ok) =>
    rw [arrive_syn_sent_body]
    unfold body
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
    rw [arrive_syn_sent_body]
    unfold body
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
    rw [arrive_syn_sent_body]
    unfold body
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
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    unfold synTail
    simp only [Library.option_is_some, mss_ok, bind_ok, ↓reduceIte, reset_ok, reset_for_ok]
  | .zero_mss_keep (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    unfold synTail
    simp only [Library.option_is_some, mss_ok, bind_ok, Bool.false_eq_true, ↓reduceIte,
      reset_for_ok]
  | .established (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake) (ack1_ok := ack1_ok)
      (syn_acked_ok := syn_acked_ok) (offer_window_ok := offer_window_ok)
      (no_urg := no_urg) (no_text := no_text) (no_fin := no_fin) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne handshake]
    have hurg : ((seg.flags &&& arrive.URG) != 0#u8) = false := by simp [no_urg]
    have hfin : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by simp [no_fin]
    have hlen : ¬ (seg.text > 0#usize) := by rw [no_text]; exact Nat.lt_irrefl _
    simp only [bind_ok, ↓reduceIte, ack1_ok, syn_acked_ok, offer_window_ok,
      TcpLayerHas.has_eq, hurg, hfin, Bool.false_or, decide_eq_false hlen, Bool.false_eq_true]
  | .established_text (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake) (ack1_ok := ack1_ok)
      (syn_acked_ok := syn_acked_ok) (offer_window_ok := offer_window_ok)
      (has_text_or_ctrl := has_text_or_ctrl) (arrive_text_ok := arrive_text_ok) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne handshake]
    have hctrl : ((((seg.flags &&& arrive.URG) != 0#u8) || decide (seg.text > 0#usize)) ||
        ((seg.flags &&& arrive.FIN) != 0#u8)) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt]
      rcases has_text_or_ctrl with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [bind_ok, ↓reduceIte, ack1_ok, syn_acked_ok, offer_window_ok,
      TcpLayerHas.has_eq, hctrl, arrive_text_ok]
  | .syn_received (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake)
      (refresh2_ok := refresh2_ok) (wl2_ok := wl2_ok) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne handshake]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, refresh2_ok, wl2_ok]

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
  rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
  unfold synTail
  simp only [Library.option_is_some, mss_ok, bind_ok, ↓reduceIte]

/-- Monadic equality for `arrive.Conn.arrive_syn_sent` on a `SYN,ACK` that
completes the handshake through `offer_window`, before the `arrive_text` branch. -/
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
    (offer_window_ok : arrive.Conn.offer_window iR iM eR eM
      { self5 with incarnation := { self5.incarnation with ack_owed := true }, changed := true } =
      ok self6) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg bytes shift =
      (if (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8) then
        (do
          let self7 ← arrive.Conn.arrive_text iR iM eR eM self6 seg bytes
          ok (arrive.Reply.None, self7))
      else ok (arrive.Reply.None, self6)) := by
  rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
  rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne hs]
  simp only [↓reduceIte, ack1_ok, syn_acked_ok, offer_window_ok, bind_ok, TcpLayerHas.has_eq]

end TcpEffect
