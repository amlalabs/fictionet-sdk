import Mptcp.Facts.Core
import Mptcp.Spec.Encode

section

namespace MptcpSpec
theorem flagsV1_flagsByte (f : FlagsV1) (h : f.crypto = 1) :
    flagsV1 (flagsByteV1 f) = f ∧ bit (flagsByteV1 f) 6 = false := by
  rcases f with ⟨a, c, crypto⟩
  simp only at h
  subst crypto
  cases a <;> cases c <;> decide

theorem flagsV0_flagsByte (f : FlagsV0) (h : f.crypto = 1) :
    flagsV0 (flagsByteV0 f) = f ∧ bit (flagsByteV0 f) 6 = false := by
  rcases f with ⟨a, crypto⟩
  simp only at h
  subst crypto
  cases a <;> decide

theorem decode_prio (ctx : SegFlags) (b : Bool) :
    decode ctx (optionBytes (.prio b)) = .ok (.prio b) := by
  cases b <;> rfl

theorem decode_fail (ctx : SegFlags) (v : UInt64) :
    decode ctx (optionBytes (.fail v)) = .ok (.fail v) := by
  simp [optionBytes, optionBody, decode, mptcpKind, stCapable, stJoin, stDss,
    stAddAddr, stRemoveAddr, stPrio, stFail]

theorem decode_fastClose (ctx : SegFlags) (v : UInt64) :
    decode ctx (optionBytes (.fastClose v)) = .ok (.fastClose v) := by
  simp [optionBytes, optionBody, decode, mptcpKind, stCapable, stJoin, stDss,
    stAddAddr, stRemoveAddr, stPrio, stFail, stFastClose]

theorem reason_roundtrip (r : TcpRstReason)
    (h : match r with | .other c => 6 < c.toNat | _ => True) :
    TcpRstReason.ofCode r.code = r := by
  cases r <;> simp [TcpRstReason.code, TcpRstReason.ofCode]
  split <;> simp_all

theorem decode_tcpRst (ctx : SegFlags) (t : Bool) (r : TcpRstReason)
    (h : SenderForm ctx (.tcpRst t r)) :
    decode ctx (optionBytes (.tcpRst t r)) = .ok (.tcpRst t r) := by
  have hr : TcpRstReason.ofCode r.code = r := reason_roundtrip r (by cases r <;> exact h)
  cases t <;> simp [optionBytes, optionBody, decode, mptcpKind, stCapable, stJoin, stDss,
    stAddAddr, stRemoveAddr, stPrio, stFail, stFastClose, stTcpRst, hr]

theorem decode_removeAddr (ctx : SegFlags) (ids : Bytes)
    (h : SenderForm ctx (.removeAddr ids)) :
    decode ctx (optionBytes (.removeAddr ids)) = .ok (.removeAddr ids) := by
  have hs : ¬ 40 < ids.length + 3 := by rcases h with ⟨_, h⟩; omega
  have hn : 1 ≤ ids.length := h.1
  simp [optionBytes, optionBody, decode, mptcpKind, stCapable, stJoin, stDss,
    stAddAddr, stRemoveAddr, hs, hn, Nat.add_comm, Nat.add_left_comm]
  omega

theorem decode_joinAck (ctx : SegFlags) (mac : Bytes)
    (h : SenderForm ctx (.joinAck mac)) :
    decode ctx (optionBytes (.joinAck mac)) = .ok (.joinAck mac) := by
  rcases h with ⟨hs, ha, hl⟩
  simp [optionBytes, optionBody, decode, decodeJoin, hl, hs, ha,
    mptcpKind, stCapable, stJoin]

theorem decode_joinSyn (ctx : SegFlags) (b : Bool) (id : UInt8) (tok nonce : UInt32)
    (h : SenderForm ctx (.joinSyn b id tok nonce)) :
    decode ctx (optionBytes (.joinSyn b id tok nonce)) = .ok (.joinSyn b id tok nonce) := by
  rcases h with ⟨hs, ha⟩
  cases b <;> simp [optionBytes, optionBody, decode, decodeJoin, hs, ha,
    mptcpKind, stCapable, stJoin]

theorem decode_joinSynAck (ctx : SegFlags) (b : Bool) (id : UInt8) (mac : UInt64) (nonce : UInt32)
    (h : SenderForm ctx (.joinSynAck b id mac nonce)) :
    decode ctx (optionBytes (.joinSynAck b id mac nonce)) = .ok (.joinSynAck b id mac nonce) := by
  rcases h with ⟨hs, ha⟩
  cases b <;> simp [optionBytes, optionBody, decode, decodeJoin, hs, ha,
    mptcpKind, stCapable, stJoin]

theorem decode_capable (ctx : SegFlags) (c : Capable)
    (hf : SenderForm ctx (.capable c)) (hv : capableSenderOk c) :
    decode ctx (optionBytes (.capable c)) = .ok (.capable c) := by
  cases c with
  | synV1 v f =>
    obtain ⟨rfl, hc⟩ := hv
    obtain ⟨hs, ha⟩ := hf
    have hb := flagsV1_flagsByte f hc
    simp [optionBytes, optionBody, decode, decodeCapable, hs, ha,
      hb.1, hb.2, hc, mptcpKind, stCapable]
  | synAckV1 f k =>
    change f.crypto = 1 at hv
    obtain ⟨hs, ha⟩ := hf
    have hb := flagsV1_flagsByte f hv
    simp [optionBytes, optionBody, decode, decodeCapable, hs, ha,
      hb.1, hb.2, hv, mptcpKind, stCapable]
  | ackV1 f k r =>
    change f.crypto = 1 at hv
    obtain ⟨hs, ha⟩ := hf
    have hb := flagsV1_flagsByte f hv
    simp [optionBytes, optionBody, decode, decodeCapable, hs, ha,
      hb.1, hb.2, hv, mptcpKind, stCapable]
  | ackDataV1 f k r n cs =>
    change f.crypto = 1 at hv
    obtain ⟨hs, ha⟩ := hf
    have hb := flagsV1_flagsByte f hv
    cases cs <;> simp [optionBytes, optionBody, decode, decodeCapable, hs, ha,
      hb.1, hb.2, hv, mptcpKind, stCapable, checksumBytes,
      List.drop_append, List.append_assoc]
  | synV0 f k =>
    change f.crypto = 1 at hv
    obtain ⟨hs, ha⟩ := hf
    have hb := flagsV0_flagsByte f hv
    simp [optionBytes, optionBody, decode, decodeCapable, hs, ha,
      hb.1, hb.2, hv, mptcpKind, stCapable]
  | synAckV0 f k =>
    change f.crypto = 1 at hv
    obtain ⟨hs, ha⟩ := hf
    have hb := flagsV0_flagsByte f hv
    simp [optionBytes, optionBody, decode, decodeCapable, hs, ha,
      hb.1, hb.2, hv, mptcpKind, stCapable]
  | ackV0 f k r =>
    change f.crypto = 1 at hv
    obtain ⟨hs, ha⟩ := hf
    have hb := flagsV0_flagsByte f hv
    simp [optionBytes, optionBody, decode, decodeCapable, hs, ha,
      hb.1, hb.2, hv, mptcpKind, stCapable]

theorem decode_dss (ctx : SegFlags) (d : Dss) :
    decode ctx (optionBytes (.dss d)) = .ok (.dss d) := by
  rcases d with ⟨ack, mapping, fin⟩
  cases ack with
  | none =>
    cases mapping with
    | none => cases fin <;> rfl
    | some m =>
      rcases m with ⟨dsn, ssn, n, cs⟩
      cases dsn <;> cases cs <;> cases fin <;>
        simp [optionBytes, optionBody, decode, decodeDss, bit, seqField,
          SeqField.bytes, checksumBytes, mptcpKind, stCapable, stJoin, stDss,
          List.drop_append, List.append_assoc]
  | some ack =>
    cases mapping with
    | none =>
      cases ack <;> cases fin <;>
        simp [optionBytes, optionBody, decode, decodeDss, bit, seqField,
          SeqField.bytes, mptcpKind, stCapable, stJoin, stDss]
    | some m =>
      rcases m with ⟨dsn, ssn, n, cs⟩
      cases ack <;> cases dsn <;> cases cs <;> cases fin <;>
        simp [optionBytes, optionBody, decode, decodeDss, bit, seqField,
          SeqField.bytes, checksumBytes, mptcpKind, stCapable, stJoin, stDss,
          List.drop_append, List.append_assoc]

theorem decode_addAddr (ctx : SegFlags) (a : AddAddr)
    (h : SenderForm ctx (.addAddr a)) :
    decode ctx (optionBytes (.addAddr a)) = .ok (.addAddr a) := by
  rcases a with ⟨echo, id, addr, port, mac⟩
  rcases h with ⟨ha, hm⟩
  cases addr <;> cases echo <;> cases port <;> cases mac <;>
    simp_all [IpAddr.Valid, optionBytes, optionBody, decode, decodeAddAddr,
      IpAddr.bytes, checksumBytes, mptcpKind, stCapable, stJoin, stDss, stAddAddr,
      List.take_append, List.drop_append, List.append_assoc]

theorem decode_experimental (ctx : SegFlags) (lo : Nat) (p : Bytes)
    (h : SenderForm ctx (.experimental lo p)) :
    decode ctx (optionBytes (.experimental lo p)) = .ok (.experimental lo p) := by
  rcases h with ⟨hl, hp⟩
  have hb : (lo + 240) % 256 = lo + 240 := by omega
  have hn : (p.length + 3) % 256 = p.length + 3 := by omega
  have hs : ¬ 40 < p.length + 3 := by omega
  have hd : (lo + 240) / 16 = 15 := by omega
  have hm : (lo + 240) % 16 = lo := by omega
  simp [optionBytes, optionBody, decode, hb, hn, hs, hd, hm,
    mptcpKind, stCapable, stJoin, stDss, stAddAddr, stRemoveAddr, stPrio, stFail,
    stFastClose, stTcpRst, stExperimental, Nat.add_comm, Nat.add_left_comm]

/-- Every well-formed sender value round-trips through the RFC decoder. -/
theorem decode_optionBytes (ctx : SegFlags) (m : MptcpOption)
    (hf : SenderForm ctx m) (hv : senderValueOk m) :
    decode ctx (optionBytes m) = .ok m := by
  cases m with
  | capable c => exact decode_capable ctx c hf hv
  | joinSyn b id tok n => exact decode_joinSyn ctx b id tok n hf
  | joinSynAck b id mac n => exact decode_joinSynAck ctx b id mac n hf
  | joinAck h => exact decode_joinAck ctx h hf
  | dss d => exact decode_dss ctx d
  | addAddr a => exact decode_addAddr ctx a hf
  | removeAddr ids => exact decode_removeAddr ctx ids hf
  | prio b => exact decode_prio ctx b
  | fail n => exact decode_fail ctx n
  | fastClose k => exact decode_fastClose ctx k
  | tcpRst t r => exact decode_tcpRst ctx t r hf
  | experimental lo p => exact decode_experimental ctx lo p hf

theorem optionBytes_reserved (ctx : SegFlags) (m : MptcpOption)
    (hf : SenderForm ctx m) (hv : senderValueOk m) :
    senderReservedZero ctx (optionBytes m) := by
  cases m with
  | capable c =>
    cases c <;> simp_all [senderValueOk, capableSenderOk, optionBytes, optionBody,
      senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | joinSyn b id tok n =>
    cases b <;> simp_all [SenderForm, optionBytes, optionBody,
      senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | joinSynAck b id mac n =>
    cases b <;> simp_all [SenderForm, optionBytes, optionBody,
      senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | joinAck mac =>
    simp_all [SenderForm, optionBytes, optionBody,
      senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | dss d =>
    rcases d with ⟨ack, mapping, fin⟩
    cases ack with
    | none =>
      cases mapping with
      | none => cases fin <;>
          simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
      | some m =>
        rcases m with ⟨dsn, ssn, n, cs⟩
        cases dsn <;> cases fin <;>
          simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
    | some ack =>
      cases ack <;> cases mapping with
      | none => cases fin <;>
          simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
      | some m =>
        rcases m with ⟨dsn, ssn, n, cs⟩
        cases dsn <;> cases fin <;>
          simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | addAddr a =>
    rcases a with ⟨echo, id, addr, port, mac⟩
    cases echo <;> simp [optionBytes, optionBody, senderReservedZero,
      stJoin, stDss, stAddAddr, stTcpRst]
  | removeAddr ids =>
    simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | prio b =>
    cases b <;> simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | fail n =>
    simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | fastClose k =>
    simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | tcpRst t r =>
    cases t <;> simp [optionBytes, optionBody, senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  | experimental lo p =>
    have hl : lo < 16 := hf.1
    have hb : (240 + lo) % 256 = 240 + lo := by omega
    have hd : (240 + lo) / 16 = 15 := by omega
    simp [optionBytes, optionBody, senderReservedZero, hb, hd, stJoin, stDss, stAddAddr, stTcpRst]

/-- The canonical encoder meets all four parts of the wire sender contract. -/
theorem encodes_optionBytes (ctx : SegFlags) (m : MptcpOption)
    (hf : SenderForm ctx m) (hv : senderValueOk m) (hs : senderSegmentOk ctx m) :
    Encodes ctx m (optionBytes m) :=
  ⟨decode_optionBytes ctx m hf hv, optionBytes_reserved ctx m hf hv, hv, hs⟩

/-- A successful decode checks the complete TCP option length, including framing. -/
theorem decode_length_le40 (ctx : SegFlags) (bs : Bytes) (m : MptcpOption)
    (h : decode ctx bs = .ok m) : bs.length ≤ 40 := by
  cases bs with
  | nil => cases h
  | cons k bs =>
    cases bs with
    | nil => cases h
    | cons len bs =>
      cases bs with
      | nil => cases h
      | cons tag body =>
        by_contra hn
        have hlong : (k :: len :: tag :: body).length > 40 := by omega
        by_cases hk : k.toNat ≠ mptcpKind
        · simp only [decode, ite_eq_left hk] at h
          cases h
        · by_cases hl : len.toNat ≠ (k :: len :: tag :: body).length
          · simp only [decode, ite_eq_right hk, ite_eq_left hl] at h
            cases h
          · simp only [decode, ite_eq_right hk, ite_eq_right hl, ite_eq_left hlong] at h
            cases h

theorem optionBytes_fits (ctx : SegFlags) (m : MptcpOption)
    (hf : SenderForm ctx m) (hv : senderValueOk m) : (optionBytes m).length ≤ 40 :=
  decode_length_le40 ctx _ m (decode_optionBytes ctx m hf hv)

theorem encode_sound (ctx : SegFlags) (m : MptcpOption) (bs : Bytes)
    (h : encode ctx m = some bs) : Encodes ctx m bs := by
  unfold encode at h
  split at h
  · next hf =>
    cases h
    exact encodes_optionBytes ctx m hf.1 hf.2.1 hf.2.2
  · cases h

theorem encode_of_sender (ctx : SegFlags) (m : MptcpOption)
    (hf : SenderForm ctx m) (hv : senderValueOk m) (hs : senderSegmentOk ctx m) :
    encode ctx m = some (optionBytes m) := by
  simp [encode, hf, hv, hs]

private theorem decodeCapable_form (ctx : SegFlags) (v : Nat) (bs : Bytes)
    (m : MptcpOption) (h : decodeCapable ctx v bs = .ok m) : SenderForm ctx m := by
  cases bs with
  | nil => cases h
  | cons fl body =>
    simp only [decodeCapable] at h
    split_ifs at h <;> cases h <;> simp_all [SenderForm]

private theorem decodeJoin_form (ctx : SegFlags) (lo : Nat) (bs : Bytes)
    (m : MptcpOption) (h : decodeJoin ctx lo bs = .ok m) : SenderForm ctx m := by
  cases hs : ctx.syn <;> cases ha : ctx.ack <;> cases bs with
  | nil => simp [decodeJoin, hs, ha] at h
  | cons first body =>
    simp only [decodeJoin, hs, ha, Bool.false_eq_true, Bool.true_eq_false,
      and_true, and_false, ↓reduceIte] at h
    first | cases h | (split at h <;> cases h); simp_all [SenderForm]

private theorem decodeDss_form (bs : Bytes) (m : MptcpOption)
    (h : decodeDss bs = .ok m) (ctx : SegFlags) : SenderForm ctx m := by
  cases bs with
  | nil => cases h
  | cons fl body =>
    simp only [decodeDss] at h
    split_ifs at h <;> cases h <;> trivial

private theorem decodeAddAddr_form (ctx : SegFlags) (lo : Nat) (bs : Bytes)
    (m : MptcpOption) (h : decodeAddAddr lo bs = .ok m) : SenderForm ctx m := by
  cases bs with
  | nil => cases h
  | cons id body =>
    simp only [decodeAddAddr] at h
    split_ifs at h <;> cases h <;>
      simp_all [SenderForm, IpAddr.Valid, List.length_take] <;> omega

private theorem reason_ofCode_form (ctx : SegFlags) (t : Bool) (r : UInt8) :
    SenderForm ctx (.tcpRst t (TcpRstReason.ofCode r)) := by
  unfold TcpRstReason.ofCode
  split <;> simp_all [SenderForm]
  omega

/-- Decoding supplies every structural restriction required by the canonical
encoder, including lengths and the handshake leg. -/
theorem decode_senderForm (ctx : SegFlags) (bs : Bytes) (m : MptcpOption)
    (h : decode ctx bs = .ok m) : SenderForm ctx m := by
  cases bs with
  | nil => cases h
  | cons k bs =>
    cases bs with
    | nil => cases h
    | cons len bs =>
      cases bs with
      | nil => cases h
      | cons tag body =>
        have hlength := decode_length_le40 ctx _ m h
        have hk : ¬ k.toNat ≠ mptcpKind := by
          intro hk
          simp only [decode, ite_eq_left hk] at h
          cases h
        have hl : ¬ len.toNat ≠ (k :: len :: tag :: body).length := by
          intro hl
          simp only [decode, ite_eq_right hk, ite_eq_left hl] at h
          cases h
        have hspace : ¬ (k :: len :: tag :: body).length > 40 := by omega
        simp only [decode, ite_eq_right hk, ite_eq_right hl, ite_eq_right hspace] at h
        split at h
        · exact decodeCapable_form ctx _ _ m h
        · split at h
          · exact decodeJoin_form ctx _ _ m h
          · split at h
            · exact decodeDss_form _ m h ctx
            · split at h
              · exact decodeAddAddr_form ctx _ _ m h
              · split at h
                · split at h
                  · cases h; simp only [SenderForm]; simp only [List.length_cons] at hlength; omega
                  · cases h
                · split at h
                  · split at h
                    · cases h; trivial
                    · cases h
                  · split at h
                    · cases body with
                      | nil => cases h
                      | cons _ rest =>
                        simp only at h
                        split at h <;> cases h
                        trivial
                    · split at h
                      · cases body with
                        | nil => cases h
                        | cons _ rest =>
                          simp only at h
                          split at h <;> cases h
                          trivial
                      · split at h
                        · cases body with
                          | nil => cases h
                          | cons reason rest =>
                            cases rest with
                            | nil => cases h; exact reason_ofCode_form ctx _ reason
                            | cons _ _ => cases h
                        · split at h
                          · cases h
                            simp only [SenderForm, List.length_cons] at *
                            have := tag.toNat_lt
                            omega
                          · cases h

/-- Every value allowed by the wire relation is accepted by the constructive
encoder. Its output is canonical even when the input had ignorable bits set. -/
theorem encode_complete (ctx : SegFlags) (m : MptcpOption)
    (h : ∃ bs, Encodes ctx m bs) : (encode ctx m).isSome := by
  obtain ⟨bs, hd, _, hv, hs⟩ := h
  rw [encode_of_sender ctx m (decode_senderForm ctx bs m hd) hv hs]
  rfl

private theorem zip_optionBytes (values : List MptcpOption) :
    values.zip (values.map optionBytes) = values.map (fun m => (m, optionBytes m)) := by
  induction values with
  | nil => rfl
  | cons m rest ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/- RFC 8684 §3, verbatim:

   The remaining options, however, are signals that do not need to be on
   a specific packet, such as those for signaling additional addresses.
   While an implementation may desire to send MPTCP options as soon as
   possible, it may not be possible to combine all desired options (both
   those for MPTCP and for regular TCP, such as SACK (selective
   acknowledgment) [RFC2018]) on a single packet.  Therefore, an
   implementation may choose to send duplicate ACKs containing the
   additional signaling information.  This changes the semantics of a
   duplicate ACK; these are usually only sent as a signal of a lost
   segment [RFC5681] in regular TCP.  Therefore, an MPTCP implementation
   receiving a duplicate ACK that contains an MPTCP option MUST NOT
   treat it as a signal of congestion.  Additionally, an MPTCP
   implementation SHOULD NOT send more than two duplicate ACKs in a row
   for the purposes of sending MPTCP options alone, in order to ensure
   that no middleboxes misinterpret this as a sign of congestion.
-/
/- RFC 9293 §3.1, verbatim:

   Options:  [TCP Option]; size(Options) == (DOffset-5)*32; present only
     when DOffset > 5.  Note that this size expression also includes any
     padding trailing the actual options present.
-/
/-- RFC 8684 section 3 and RFC 9293 section 3.1: canonical options share the
40 octets with TCP options and the padding of the whole option area. -/
theorem encodesOptions_optionBytes (ctx : SegFlags) (values : List MptcpOption)
    (other : Bytes)
    (hf : ∀ m ∈ values, SenderForm ctx m)
    (hv : ∀ m ∈ values, senderValueOk m)
    (hs : ∀ m ∈ values, senderSegmentOk ctx m)
    (room : ((values.map optionBytes).map List.length).sum + other.length ≤ 40) :
    EncodesOptions ctx values (values.map optionBytes)
      (other ++ optionPadding (((values.map optionBytes).map List.length).sum + other.length)) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro pair hp
    have hp' : ∃ m ∈ values, pair = (m, optionBytes m) := by
      rw [zip_optionBytes] at hp
      simpa only [List.mem_map, eq_comm] using hp
    obtain ⟨m, hm, rfl⟩ := hp'
    exact encodes_optionBytes ctx m (hf m hm) (hv m hm) (hs m hm)
  · simp only [List.length_append, optionPadding, List.length_replicate]
    omega
  · simp only [List.length_append, optionPadding, List.length_replicate]
    omega

end MptcpSpec

end
