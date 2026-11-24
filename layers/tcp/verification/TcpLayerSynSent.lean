import TcpLayerDispatch

/-! # SYN-SENT segment arrival against `rfc/tcp` (RFC 9293 §3.10.7.3, RFC 7323 §2.2)

`arrive.Conn.arrive_syn_sent` is the RFC 9293 §3.10.7.3 handler for segments
arriving in `SYN-SENT`. We prove `arrive_syn_sent_rfc` directly against
`TcpProtoSpec.ActionOk` (for `Phase.synSent`) and `TcpProtoSpec.demandedReply`:

* Unacceptable ACK (`SEG.ACK <= ISS` or `SEG.ACK > SND.NXT` in serial space):
  with RST, silently dropped (`RxAction.dropSilent`, `Reply.None`); without RST,
  answered with `<SEQ=SEG.ACK><CTL=RST>` (`RxAction.replyRst`, `Reply.Reset`).
* Acceptable ACK with RST: closes the connection (`RxAction.reset`, `State.Closed`).
* Acceptable ACK with SYN (no RST): enters `ESTABLISHED`, owes an ACK, and sets
  `send.window` to the unscaled `SEG.WND` per RFC 7323 §2.2 (`RxAction.process`).
* Unacknowledged SYN without RST (simultaneous open): enters `SYN-RECEIVED`,
  rewinds `send.next` to `send.iss`, owes `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>`,
  and sets `send.window` to the unscaled `SEG.WND` (`RxAction.process`,
  `demandedReply = some .synAck`).
* All other segments (no SYN, or RST without ACK): silently dropped
  (`RxAction.dropSilent`, `Reply.None`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSynSent

open TcpLayerArrive (bind_ok_inv ok_inj has_rst has_syn has_ack)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec lifted dist)

private theorem lt32_iff (a b : UInt32) :
    TcpProtoSpec.lt32 a b = true ↔
      0 < (b.toNat + 4294967296 - a.toNat) % 4294967296 ∧
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hsub : (b - a).toNat = (b.toNat + 4294967296 - a.toNat) % 4294967296 := by
    rw [UInt32.toNat_sub]; omega
  rw [hsub]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem le32_iff (a b : UInt32) :
    TcpProtoSpec.le32 a b = true ↔
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  unfold TcpProtoSpec.le32
  rw [Bool.or_eq_true, lt32_iff]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have heq : (a == b) = true ↔ a.toNat = b.toNat := by
    simp only [beq_iff_eq, UInt32.toNat_inj]
  rw [heq]
  omega

/-- In SYN-SENT (`SND.UNA = ISS`, `SND.NXT = ISS + 1`), the layer's lifted check
`ack ≤ ISS ∨ ack > ISS + 1` matches `rfc/tcp`'s serial check
`le32 SEG.ACK ISS ∨ lt32 (ISS + 1) SEG.ACK` across all 2^32 wire values. -/
private theorem bad_ack_iff (iss ak : Nat) (hge : 4294967296 ≤ iss) (hak : ak < 4294967296) :
    (lifted iss ak ≤ iss ∨ iss + 1 < lifted iss ak) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat ak) (UInt32.ofNat iss) = true ∨
       TcpProtoSpec.lt32 (UInt32.ofNat (iss + 1)) (UInt32.ofNat ak) = true) := by
  rw [le32_iff, lt32_iff]
  have h1 : (UInt32.ofNat ak).toNat = ak := UInt32.toNat_ofNat_of_lt' (by simpa using hak)
  have h2 : (UInt32.ofNat iss).toNat = iss % 4294967296 := by simp
  have h3 : (UInt32.ofNat (iss + 1)).toNat = (iss + 1) % 4294967296 := by simp
  rw [h1, h2, h3]
  unfold lifted dist
  split <;> omega

private theorem reset_closes {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (hst : c.state = .SynSent)
    (h : arrive.Conn.reset iR iM eR eM c = ok c') : c'.state = .Closed := by
  have hs := TcpLayerArrive.reset_state iR iM eR eM c c' h
  rw [hst] at hs
  exact hs

private theorem agree_preserves_send {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (mss : Option U16) (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted shift = ok c') :
    c'.send = c.send := by
  unfold arrive.Conn.agree at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact (TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ h).2.2

private theorem sample_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM c echo = ok c') :
    c'.send = c.send ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed := by
  unfold arrive.Conn.sample at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

private theorem sample_from_ack_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM c stamps ack = ok c') :
    c'.send = c.send ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    cases hsg : stamps with
    | none => rw [hsg] at h; dsimp only at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨_, echo⟩
      rw [hsg] at h; dsimp only at h
      simpa using sample_preserves iR iM eR eM _ c' echo h

private theorem set_retransmit_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c t = ok c') :
    c'.send = c.send ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl⟩

private theorem arm_idle_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    c'.send = c.send ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed := by
  unfold alive.Conn.arm_idle at h
  cases hst : c.state <;> rw [hst] at h <;> dsimp only at h <;>
  · obtain ⟨w, hw, h⟩ := bind_ok_inv h
    rw [← ok_inj hw] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, rfl, rfl⟩

private theorem syn_acked_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.syn_acked iR iM eR eM c sg = ok c') :
    c'.send = c.send ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨s1b, hs1b, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  have p1 := sample_from_ack_preserves iR iM eR eM _ s1 sg.stamps c.send.una hs1
  have p1b : s1b.send = s1.send ∧ s1b.state = s1.state ∧ s1b.ack_owed = s1.ack_owed := by
    unfold conn.Conn.refresh_cold_mask at hs1b
    obtain ⟨⟨_, _⟩, _, hs1b⟩ := bind_ok_inv hs1b
    obtain ⟨⟨_, _⟩, _, hs1b⟩ := bind_ok_inv hs1b
    obtain ⟨⟨_, _⟩, _, hs1b⟩ := bind_ok_inv hs1b
    obtain ⟨⟨_, _⟩, _, hs1b⟩ := bind_ok_inv hs1b
    obtain ⟨⟨st, _⟩, hst, hs1b⟩ := bind_ok_inv hs1b
    have hst_eq : st = s1.state := by
      cases hx : s1.state <;> rw [hx] at hst <;> exact (Prod.mk.inj (ok_inj hst)).1.symm
    subst hst_eq
    obtain ⟨⟨_, _⟩, _, hs1b⟩ := bind_ok_inv hs1b
    obtain ⟨_, _, hs1b⟩ := bind_ok_inv hs1b
    obtain ⟨_, _, hs1b⟩ := bind_ok_inv hs1b
    simp only [lift, bind_ok] at hs1b
    obtain ⟨_, _, hs1b⟩ := bind_ok_inv hs1b
    rw [← ok_inj hs1b]; exact ⟨rfl, rfl, rfl⟩
  have p2 : s2.send = s1b.send ∧ s2.state = s1b.state ∧ s2.ack_owed = s1b.ack_owed := by
    split at hs2
    · simpa using set_retransmit_preserves iR iM eR eM _ s2 _ hs2
    · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      simpa using set_retransmit_preserves iR iM eR eM _ s2 _ hs2
  have p3 : c'.send = s2.send ∧ c'.state = s2.state ∧ c'.ack_owed = s2.ack_owed := by
    split at h
    · exact arm_idle_preserves iR iM eR eM s2 c' h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  exact ⟨p3.1.trans (p2.1.trans (p1b.1.trans p1.1)),
    p3.2.1.trans (p2.2.1.trans (p1b.2.1.trans p1.2.1)),
    p3.2.2.trans (p2.2.2.trans (p1b.2.2.trans p1.2.2))⟩

private theorem note_urgent_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM c sg base = ok c') :
    c'.send = c.send ∧ c'.state = c.state := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨-, r2, r3⟩ := TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ h
      exact ⟨r3, r2⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem offer_window_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    c'.send = c.send ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl⟩

/-- RFC 9293 §3.10.7.3 (`ActionOk` in `SYN-SENT`, `demandedReply`) and RFC 7323 §2.2
(unscaled window on SYN / SYN,ACK): `arrive.Conn.arrive_syn_sent` executes the
exact action `TcpProtoSpec.ActionOk` requires in `Phase.synSent`, answers with the
required reset on unacceptable ACKs, closes on acceptable RST, and enters
`ESTABLISHED` or `SYN-RECEIVED` with unscaled `send.window` on SYN. -/
theorem arrive_syn_sent_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (shift : U8)
    (rep : arrive.Reply)
    (cfg : TcpProtoSpec.LocalConfig) (a : TcpProtoSpec.Agreed)
    (p : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx)
    (hphase : TcpProtoSpec.phase a p = .synSent)
    (hecho : TcpProtoSpec.rstEchoAccepted cfg a p x = true)
    (hst : c.state = .SynSent)
    (hiss_ge : 4294967296 ≤ c.send.iss.val)
    (hiss_lt : c.send.iss.val < 2 ^ 62)
    (huna : c.send.una = c.send.iss)
    (hmax : c.send.max.val = c.send.iss.val + 1)
    (hiss_w : (TcpProtoSpec.sndState a p).iss = some (UInt32.ofNat c.send.iss.val))
    (hnxt_w : (TcpProtoSpec.sndState a p).nxt = UInt32.ofNat c.send.max.val)
    (hseq : x.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hack : x.seg.header.ack = UInt32.ofNat sg.ack.val)
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (htext : sg.text.val = x.seg.data.length)
    (hlt : sg.text.val < 4294967296)
    (h : arrive.Conn.arrive_syn_sent iR iM eR eM c d.options.mss d.options.window_scale
      d.options.sack_permitted sg shift = ok (rep, c')) :
    let cAck := if x.seg.header.flags.ack
      then { c with has_rx_ack_window := true, last_rx_ack_window := sg.window } else c
    ∃ act : TcpProtoSpec.RxAction,
      TcpProtoSpec.ActionOk cfg a p { x with d := { x.d with action := act } } ∧
      (act = .dropSilent → rep = .None ∧ c' = { cAck with owes := true }) ∧
      (act = .replyRst → rep = .Reset sg.ack ∧ c' = { cAck with owes := true }) ∧
      (act = .reset → rep = .None ∧ c'.state = .Closed) ∧
      (act = .process →
        rep = .None ∧
        c'.ack_owed = true ∧
        c'.send.window.val = sg.window.val ∧
        (x.seg.header.flags.ack = true → c'.state = .Established) ∧
        (x.seg.header.flags.ack = false →
          c'.state = .SynReceived ∧
          c'.send.next = c.send.iss ∧
          TcpProtoSpec.demandedReply a p { x with d := { x.d with action := act } } =
            some .synAck)) := by
  intro cAck
  have hecho_eq : ∀ act, TcpProtoSpec.rstEchoAccepted cfg a p
      { x with d := { x.d with action := act } } = TcpProtoSpec.rstEchoAccepted cfg a p x := by
    intro act
    unfold TcpProtoSpec.rstEchoAccepted
    rfl
  unfold arrive.Conn.arrive_syn_sent at h
  rw [has_ack, bind_ok, ← hf] at h
  cases hackf : x.seg.header.flags.ack with
  | true =>
    have hcAck : cAck = { c with has_rx_ack_window := true, last_rx_ack_window := sg.window } := by
      simp [cAck, hackf]
    rw [hcAck]
    rw [hackf] at h
    simp only [↓reduceIte, bind_ok, uncurry_apply_pair] at h
    obtain ⟨ack, hack_lift, hlift_v⟩ := ok_of_spec (lift_seq_spec c.send.una sg.ack (by rw [huna]; exact hiss_lt))
    rw [hack_lift, bind_ok] at h
    rw [huna] at hlift_v
    have hbad := bad_ack_iff c.send.iss.val sg.ack.val hiss_ge (by have := sg.ack.hBounds; simpa using this)
    by_cases hbad_b : (ack <= c.send.iss) || (ack > c.send.max)
    · rw [hbad_b] at h
      simp only [↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      have hbad_p : lifted c.send.iss.val sg.ack.val ≤ c.send.iss.val ∨
          c.send.iss.val + 1 < lifted c.send.iss.val sg.ack.val := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_b
        rcases hbad_b with h1 | h2
        · left; rw [← hlift_v]; exact h1
        · right; rw [← hlift_v, ← hmax]; exact h2
      have hspec_bad := hbad.mp hbad_p
      obtain ⟨r', hr', hrf_rst, hrf_ack, -⟩ := TcpLayerDispatch.reset_for_spec sg x.seg hseq hf htext hlt
      rw [hr] at hr'
      obtain rfl := ok_inj hr'
      cases hrst : x.seg.header.flags.rst with
      | true =>
        refine ⟨.dropSilent, ?_, fun _ => ⟨hrf_rst hrst, rfl⟩, by simp, by simp, by simp⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, true_and]
        rw [ite_eq_left hspec_bad]
        trivial
      | false =>
        refine ⟨.replyRst, ?_, by simp, fun _ => ⟨hrf_ack hrst hackf, rfl⟩, by simp, by simp⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, true_and]
        rw [ite_eq_left hspec_bad]
        trivial
    · have hbad_f : ((ack <= c.send.iss) || (ack > c.send.max)) = false := by
        cases hc : ((ack <= c.send.iss) || (ack > c.send.max)) with
        | false => rfl
        | true => exact absurd hc hbad_b
      rw [hbad_f] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hgood_p : ¬ (lifted c.send.iss.val sg.ack.val ≤ c.send.iss.val ∨
          c.send.iss.val + 1 < lifted c.send.iss.val sg.ack.val) := by
        intro hc
        apply hbad_b
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases hc with h1 | h2
        · left; show ack.val ≤ c.send.iss.val; omega
        · right; show c.send.max.val < ack.val; omega
      have hspec_good : ¬ (TcpProtoSpec.le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat c.send.iss.val) = true ∨
          TcpProtoSpec.lt32 (UInt32.ofNat (c.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) :=
        fun hs => hgood_p (hbad.mpr hs)
      have hrange : ((c.send.una < ack) && (ack <= c.send.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [huna]
        have h1 : ¬ (ack.val ≤ c.send.iss.val) := fun h1 => hgood_p (Or.inl (by omega))
        have h2 : ¬ (c.send.max.val < ack.val) := fun h2 => hgood_p (Or.inr (by omega))
        exact ⟨by show c.send.iss.val < ack.val; omega, by show ack.val ≤ c.send.max.val; omega⟩
      rw [has_rst, bind_ok, ← hf] at h
      cases hrst : x.seg.header.flags.rst with
      | true =>
        rw [hrst] at h
        simp only [↓reduceIte, hrange] at h
        obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
        subst e1 e2
        have hcl := reset_closes iR iM eR eM
          { c with owes := true, has_rx_ack_window := true, last_rx_ack_window := sg.window } s1 hst hs1
        refine ⟨.reset, ?_, by simp, by simp, fun _ => ⟨rfl, hcl⟩, by simp⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, true_and]
        rw [ite_eq_right hspec_good]
        simp
      | false =>
        rw [hrst] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [has_syn, bind_ok, ← hf] at h
        cases hsyn : x.seg.header.flags.syn with
        | true =>
          rw [hsyn] at h
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain ⟨i1, _, h⟩ := bind_ok_inv h
          obtain ⟨i2, _, h⟩ := bind_ok_inv h
          obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨s2, hs2m, h⟩ := bind_ok_inv h
          rw [hrange] at h
          simp only [↓reduceIte] at h
          obtain ⟨ack1, _, h⟩ := bind_ok_inv h
          obtain ⟨i5, _, h⟩ := bind_ok_inv h
          obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
          obtain ⟨s5, hs5, h⟩ := bind_ok_inv h
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
          subst e1 e2
          have p3 := syn_acked_preserves iR iM eR eM _ s3 sg hs3
          have p4 : s4.send = s3.send ∧ s4.state = .Established := by
            split at hs4
            · have pn := note_urgent_preserves iR iM eR eM _ s4 sg _ hs4
              exact ⟨pn.1, pn.2.trans p3.2.1⟩
            · rw [← ok_inj hs4]; exact ⟨rfl, p3.2.1⟩
          have p5 := offer_window_preserves iR iM eR eM _ s5 hs5
          have hwv : s5.send.window.val = sg.window.val := by
            rw [p5.1, p4.1, p3.1]
            simp only [core.convert.num.FromU64U16.from, UScalar.val, BitVec.toNat_setWidth,
              UScalarTy.numBits]
            exact Nat.mod_eq_of_lt (by have := sg.window.hBounds; simp at this; omega)
          refine ⟨.process, ?_, by simp, by simp, by simp, fun _ =>
            ⟨rfl, p5.2.2, hwv, fun _ => by rw [p5.2.1, p4.2], fun hf' => absurd hf' (by simp [hackf])⟩⟩
          unfold TcpProtoSpec.ActionOk
          rw [hecho_eq, hecho]
          simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, hsyn,
            true_and]
          rw [ite_eq_right hspec_good]
          simp
        | false =>
          rw [hsyn] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
          subst e1 e2
          refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
          unfold TcpProtoSpec.ActionOk
          rw [hecho_eq, hecho]
          simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, hsyn,
            true_and]
          rw [ite_eq_right hspec_good]
          simp
  | false =>
    have hcAck : cAck = c := by simp [cAck, hackf]
    rw [hcAck]
    rw [hackf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    rw [has_rst, bind_ok, ← hf] at h
    cases hrst : x.seg.header.flags.rst with
    | true =>
      rw [hrst] at h
      simp only [↓reduceIte] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho]
      simp [TcpProtoSpec.Rx.seg, hphase, hackf, hrst]
    | false =>
      rw [hrst] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [has_syn, bind_ok, ← hf] at h
      cases hsyn : x.seg.header.flags.syn with
      | true =>
        rw [hsyn] at h
        simp only [↓reduceIte, lift, bind_ok] at h
        obtain ⟨i1, _, h⟩ := bind_ok_inv h
        obtain ⟨i2, _, h⟩ := bind_ok_inv h
        obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
        obtain ⟨i4, _, h⟩ := bind_ok_inv h
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
        subst e1 e2
        have hsend1 := agree_preserves_send iR iM eR eM _ s1 d.options.mss d.options.window_scale
          sg.stamps d.options.sack_permitted shift hs1
        have hsend2 := (TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ s2 hs2).2.2
        have hwv : (core.convert.num.FromU64U16.from sg.window).val = sg.window.val := by
          simp only [core.convert.num.FromU64U16.from, UScalar.val, BitVec.toNat_setWidth,
            UScalarTy.numBits]
          exact Nat.mod_eq_of_lt (by have := sg.window.hBounds; simp at this; omega)
        refine ⟨.process, ?_, by simp, by simp, by simp, fun _ =>
          ⟨rfl, rfl, hwv, fun hf' => absurd hf' (by simp [hackf]), fun _ =>
            ⟨rfl, by show s2.send.iss = c.send.iss; rw [hsend2, hsend1],
             by simp [TcpProtoSpec.demandedReply, TcpProtoSpec.Rx.seg, hphase, hackf]⟩⟩⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp [TcpProtoSpec.Rx.seg, hphase, hackf, hrst, hsyn]
      | false =>
        rw [hsyn] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
        subst e1 e2
        refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp [TcpProtoSpec.Rx.seg, hphase, hackf, hrst, hsyn]

#print axioms arrive_syn_sent_rfc

end TcpLayerSynSent
