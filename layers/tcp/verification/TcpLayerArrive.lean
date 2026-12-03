import TcpLayerAcceptable
import TcpSegment
import TcpLayerTier1

/-! # An arriving segment in the synchronized states and SYN-RECEIVED, against rfc/tcp

`Tcp::take` decodes a segment's octets with the proved codec
(`fictionet_proto_tcp::segment::decode`), takes its fields (`seg_of`) and,
for a row in SYN-RECEIVED or a synchronized state, runs `Conn::arrive_open`:
RFC 9293 section 3.10.7.4's checks. `arrive_rfc` states what that path does
for octets `rfc/tcp` decodes to a segment, each part against `rfc/tcp`'s own
definitions: RFC 7323 section 5.3's PAWS (`paws`, `PawsTsInput`), Table 6
(`acceptable`), RFC 5961 section 3.2's reset rules (`rstInCurrentWindow`),
section 4's challenge ACK for a SYN, the ACK check with RFC 5961 section
5.2's mitigation (`ackAction`), and the in-order text moving RCV.NXT. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

deriving instance DecidableEq for congestion.Recovery

/-- The SYN arrival reads whether the row was in timeout recovery and keeps
the original recovery value for negotiation. -/
theorem syn_recovery_readback (r : congestion.Recovery) :
    (match r with
    | .None => ok (.None, false)
    | .Fast => ok (.Fast, false)
    | .Timeout => ok (.Timeout, true)) =
      ok (r, decide (r = .Timeout)) := by
  cases r <;> rfl

/-- A crossing SYN retains timeout recovery and otherwise keeps the recovery
chosen during negotiation. -/
theorem crossing_recovery_readback {B E : Type} (r : congestion.Recovery)
    (c : conn.Conn B E) :
    (if decide (r = .Timeout) && (¬ false) then
        ok { c with incarnation.congestion.recovery := .Timeout } else ok c) =
      ok { c with incarnation.congestion.recovery :=
        if r = .Timeout then .Timeout else c.incarnation.congestion.recovery } := by
  cases r <;> rfl

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-! ## Completed steps -/

theorem ok_ne_vis {α : Type} (y : α) (e) (k) : (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_ne_div {α : Type} (y : α) : (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_inj {α : Type} {x y : α} (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

/-- A `do` block that completes ran its first step to completion. -/
theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = Result.ok y) : ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok y := h
    rw [bind_vis] at h'; exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok y := h
    rw [bind_div] at h'; exact absurd h'.symm (ok_ne_div _)

theorem mul_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x * y = Result.ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [← hm, h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem add_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x + y = Result.ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem sub_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x - y = Result.ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

/-! ## Control bits -/

theorem has_spec (f b : U8) : arrive.has f b ⦃ r => r = decide (f.val &&& b.val ≠ 0) ⦄ := by
  unfold arrive.has
  simp only [lift, bind_ok, WP.spec_ok]
  by_cases h : f &&& b = 0#u8
  · have : (f &&& b).val = 0 := by rw [h]; rfl
    rw [UScalar.val_and] at this; simp [h, this]
  · have : (f &&& b).val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    rw [UScalar.val_and] at this; simp [h, this]

theorem has_bit (f m : U8) (k : Nat) (hm : m.val = 2 ^ k) : arrive.has f m = ok (f.val.testBit k) := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (has_spec f m)
  rw [hr, hp, hm, Nat.and_two_pow]
  cases f.val.testBit k <;> simp

theorem has_rst (f : U8) : arrive.has f arrive.RST = ok (TcpProtoSpec.Flags.ofNat f.val).rst :=
  has_bit f _ 2 (by simp [arrive.RST])
theorem has_syn (f : U8) : arrive.has f arrive.SYN = ok (TcpProtoSpec.Flags.ofNat f.val).syn :=
  has_bit f _ 1 (by simp [arrive.SYN])
theorem has_fin (f : U8) : arrive.has f arrive.FIN = ok (TcpProtoSpec.Flags.ofNat f.val).fin :=
  has_bit f _ 0 (by simp [arrive.FIN])
theorem has_ack (f : U8) : arrive.has f arrive.ACK = ok (TcpProtoSpec.Flags.ofNat f.val).ack :=
  has_bit f _ 4 (by simp [arrive.ACK])
theorem has_cwr (f : U8) : arrive.has f arrive.CWR = ok (TcpProtoSpec.Flags.ofNat f.val).cwr :=
  has_bit f _ 7 (by simp [arrive.CWR])

theorem has_urg (f : U8) : arrive.has f arrive.URG = ok (TcpProtoSpec.Flags.ofNat f.val).urg :=
  has_bit f _ 5 (by simp [arrive.URG])

/-! ## The decoded segment -/

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

theorem decode_ok_len (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) (seg : TcpProtoSpec.Segment)
    (h : TcpProtoSpec.decode net bs = .ok seg) :
    4 * seg.header.dataOffset ≤ bs.length ∧ bs.length ≤ 65535 := by
  have hmax : TcpProtoSpec.maxSegmentLen net ≤ 65535 := by
    cases net <;> simp [TcpProtoSpec.maxSegmentLen]
  unfold TcpProtoSpec.decode at h
  by_cases a1 : bs.length < TcpProtoSpec.fixedHeaderLen
  · simp [a1] at h
  by_cases a2 : TcpProtoSpec.maxSegmentLen net < bs.length
  · simp [a1, a2] at h
  by_cases a3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
  · simp [a1, a2, a3] at h
  by_cases a4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
  · simp [a1, a2, a3, a4] at h
  by_cases a5 : TcpProtoSpec.checksumOk net bs = true
  · cases ho : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
    | error e => simp [a1, a2, a3, a4, a5, ho] at h
    | ok os =>
      simp [a1, a2, a3, a4, a5, ho] at h
      subst h
      exact ⟨by simp only []; omega, by omega⟩
  · simp [a1, a2, a3, a4, a5] at h

/-- What `rfc/tcp`'s decoding of the octets and the translation's say of
each other. -/
theorem decode_facts (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d)) :
    s.header.seq = UInt32.ofNat d.fields.sequence.val ∧
      s.header.ack = UInt32.ofNat d.fields.acknowledgment.val ∧
      s.header.flags = TcpProtoSpec.Flags.ofNat d.fields.flags.val ∧
      s.data.length = bytes.length - 4 * d.fields.data_offset.val ∧
      4 * d.fields.data_offset.val ≤ bytes.length ∧ bytes.length ≤ 65535 ∧
      d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
        s.tsValues.head? := by
  have hl := decode_ok_len _ _ s hdec
  have hbl : (⟪bytes.val⟫).length = bytes.length := by simp
  obtain ⟨res, hres, hm⟩ := TcpSegmentRfc.decode_rfc net bytes
  rw [hd] at hres
  have hr := ok_inj hres
  subst hr
  revert hm
  cases net <;> dsimp only at hdec ⊢ <;> rw [hdec] <;> intro hm
  all_goals
    obtain ⟨hh, hdata, -, -, -, -, hts, -⟩ := hm
    have hoffv : s.header.dataOffset = d.fields.data_offset.val := by rw [hh]
    refine ⟨by rw [hh], by rw [hh], by rw [hh], by rw [hdata]; simp, ?_, by omega, hts⟩
    rw [← hoffv]; omega

/-- What `seg_of` keeps of the decoded segment. -/
theorem seg_of_facts (d : fictionet_proto_tcp.segment.Decoded) (len : Usize) (sg : arrive.Seg)
    (h : arrive.seg_of d len = ok sg) :
    sg.seq = d.fields.sequence ∧ sg.ack = d.fields.acknowledgment ∧ sg.flags = d.fields.flags ∧
      sg.window = d.fields.window ∧ sg.at.val = 4 * d.fields.data_offset.val ∧
      sg.text.val = len.val - 4 * d.fields.data_offset.val ∧ 4 * d.fields.data_offset.val ≤ len.val ∧
      sg.stamps = d.options.timestamps.map (fun t => (t.value, t.echo)) := by
  unfold arrive.seg_of at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have e := ok_inj h
  subst e
  have hdo := d.fields.data_offset.hBounds
  have hiv : i.val = d.fields.data_offset.val := by
    rw [← ok_inj hi, UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    have : d.fields.data_offset.val < 256 := by simpa using hdo
    have hpw : 256 ≤ 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    omega
  have hav : a.val = 4 * d.fields.data_offset.val := by
    rw [mul_ok _ _ _ ha, hiv]; rfl
  have htv := sub_ok _ _ _ ht
  refine ⟨rfl, rfl, rfl, rfl, hav, ?_, ?_, ?_⟩
  · show t.val = _; omega
  · omega
  show st = _
  cases hts : d.options.timestamps with
  | none => rw [hts] at hst; rw [← ok_inj hst]; rfl
  | some t => rw [hts] at hst; rw [← ok_inj hst]; rfl

/-! ## The rules' small steps -/

theorem segment_length_spec (sg : arrive.Seg) (h : sg.text.val < 4294967296) :
    arrive.segment_length sg ⦃ L =>
      L.val = sg.text.val + (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then 1 else 0) +
        (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin then 1 else 0) ⦄ := by
  unfold arrive.segment_length
  rw [has_syn, bind_ok, has_fin]
  simp only [lift, bind_ok]
  have hc : (UScalar.cast UScalarTy.U64 sg.text).val = sg.text.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt; omega
  split <;> split <;> step* <;> simp_all

theorem lt32_spec (s t : U32) :
    seq.lt32 s t ⦃ b => b = TcpProtoSpec.lt32 (UInt32.ofNat s.val) (UInt32.ofNat t.val) ⦄ := by
  unfold seq.lt32
  step*
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  have hs := s.hBounds
  have ht := t.hBounds
  have hsv : (UInt32.ofNat s.val).toNat = s.val := UInt32.toNat_ofNat_of_lt' (by simpa using hs)
  have htv : (UInt32.ofNat t.val).toNat = t.val := UInt32.toNat_ofNat_of_lt' (by simpa using ht)
  have hd := UInt32.toNat_sub (UInt32.ofNat t.val) (UInt32.ofNat s.val)
  rw [hsv, htv] at hd
  have hdv : d.val = (2 ^ 32 - s.val + t.val) % 2 ^ 32 := by
    rw [d_post]
    change (t.bv - s.bv).toNat = _
    rw [BitVec.toNat_sub]
    rfl
  simp only [TcpProtoSpec.Before.lt32, hd, ← hdv]
  have h1 : (0#u32 < d) ↔ 0 < d.val := by constructor <;> intro h <;> scalar_tac
  have h2 : (d < 2147483648#u32) ↔ d.val < 2 ^ 31 := by constructor <;> intro h <;> scalar_tac
  rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2]

/-! ## Serial order on words -/

theorem lt32_nat (s t : UInt32) : TcpProtoSpec.lt32 s t =
    decide (0 < (t.toNat + 4294967296 - s.toNat) % 4294967296 ∧
      (t.toNat + 4294967296 - s.toNat) % 4294967296 < 2147483648) := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  have hs := s.toNat_lt
  have ht := t.toNat_lt
  have hd := UInt32.toNat_sub t s
  simp only [TcpProtoSpec.Before.lt32, hd]
  have e : (2 ^ 32 - s.toNat + t.toNat) % 2 ^ 32 = (t.toNat + 4294967296 - s.toNat) % 4294967296 := by
    congr 1; omega
  rw [e]
  simp

theorem le32_nat (s t : UInt32) : TcpProtoSpec.le32 s t =
    decide ((t.toNat + 4294967296 - s.toNat) % 4294967296 < 2147483648) := by
  unfold TcpProtoSpec.le32
  rw [lt32_nat]
  have hs := s.toNat_lt
  have ht := t.toNat_lt
  by_cases h : s = t
  · subst h; simp
  · have hne : s.toNat ≠ t.toNat := fun e => h (UInt32.toNat_inj.mp e)
    have : (s == t) = false := by simp [h]
    rw [this, Bool.false_or, decide_eq_decide]
    constructor
    · intro h; exact h.2
    · intro h'; exact ⟨by omega, h'⟩

/-! ## PAWS -/

theorem ts_idle_limit_ms_eq : arrive.TS_IDLE_LIMIT_MS = ok 2073600000#u64 := by
  have h : arrive.TS_IDLE_LIMIT_MS ⦃ fun x => x = 2073600000#u64 ⦄ := by
    unfold arrive.TS_IDLE_LIMIT_MS
    step*
  obtain ⟨x, hx, rfl⟩ := ok_of_spec h
  exact hx

/-- `paws_rejects_fields` on the row `x` and segment flags/timestamps. -/
theorem paws_rejects_fields_eq {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (x : conn.Conn B E)
    (flags : U8) (stamps : Option (U32 × U32)) :
    arrive.Conn.paws_rejects_fields iR iM eR eM x flags stamps =
      ok (if (TcpProtoSpec.Flags.ofNat flags.val).rst then false
        else match x.incarnation.agreed.stamps with
          | .Off => false
          | .On => match stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat x.incarnation.ts_recent.val) &&
              decide (x.now.val - x.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)) := by
  unfold arrive.Conn.paws_rejects_fields
  rw [has_rst, bind_ok]
  split
  · rfl
  · cases x.incarnation.agreed.stamps
    · simp
    · simp only [bind_ok, ↓reduceIte]
      cases stamps with
      | none => rfl
      | some p =>
        obtain ⟨v, e⟩ := p
        simp only [uncurry_apply_pair]
        obtain ⟨b, hb, hv⟩ := ok_of_spec (lt32_spec v x.incarnation.ts_recent)
        rw [hb, bind_ok, hv]
        cases hlt : TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat x.incarnation.ts_recent.val)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        · simp only [↓reduceIte, Bool.true_and]
          obtain ⟨d, hd, hdv⟩ := ok_of_spec (sub0_spec x.now x.incarnation.recv_cold.ts_recent_at)
          rw [hd, bind_ok, ts_idle_limit_ms_eq, bind_ok]
          congr 1
          have hle : (d ≤ 2073600000#u64) ↔ d.val ≤ (2073600000#u64).val := by
            constructor <;> intro h <;> scalar_tac
          have h207 : (2073600000#u64).val = TcpProtoSpec.tsIdleLimitMs := rfl
          rw [decide_eq_decide, hle, hdv, h207]

/-- `paws_rejects` on the row `x` and the segment fields `sg`. -/
theorem paws_rejects_eq {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (x : conn.Conn B E) (sg : arrive.Seg) :
    arrive.Conn.paws_rejects iR iM eR eM x sg =
      ok (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else match x.incarnation.agreed.stamps with
          | .Off => false
          | .On => match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat x.incarnation.ts_recent.val) &&
              decide (x.now.val - x.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)) :=
  paws_rejects_fields_eq iR iM eR eM x sg.flags sg.stamps

/-- RFC 7323 section 5.3 as `rfc/tcp` states it, for any `tsRecentValid`:
the verdict accepts exactly a segment in the window that R1 does not
reject. -/
theorem paws_accept_gen (st : TcpProtoSpec.TsState)
    (s : TcpProtoSpec.Segment) (tsVal : Option UInt32) (inW : Bool) :
    (TcpProtoSpec.paws st s tsVal inW).1 = .accept ↔
      (inW = true ∧ ¬ (s.header.flags.rst = false ∧ st.tsRecentValid = true ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v st.tsRecent = true)) := by
  unfold TcpProtoSpec.paws
  cases hr : s.header.flags.rst
  · cases tsVal with
    | none => cases inW <;> simp
    | some v =>
      cases hv : st.tsRecentValid
      · cases inW <;> simp
        split <;> simp
      · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hl : TcpProtoSpec.lt32 v st.tsRecent
        · cases inW
          · simp
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
            split <;> simp [hl]
        · simp [hl]
  · cases inW <;> simp

private theorem paws_outside (st : TcpProtoSpec.TsState)
    (s : TcpProtoSpec.Segment) (tsVal : Option UInt32) (inW : Bool) :
    (TcpProtoSpec.paws st s tsVal inW).1 = .outsideWindow ↔
      (inW = false ∧ ¬ (s.header.flags.rst = false ∧ st.tsRecentValid = true ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v st.tsRecent = true)) := by
  unfold TcpProtoSpec.paws
  cases hr : s.header.flags.rst
  · cases tsVal with
    | none => cases inW <;> simp
    | some v =>
      cases hv : st.tsRecentValid <;> cases hl : TcpProtoSpec.lt32 v st.tsRecent <;>
        cases inW <;> simp [hv, hl] <;> split <;> simp
  · cases inW <;> simp

/-- RFC 7323 section 5.3 as `rfc/tcp` states it, with TS.Recent valid:
the verdict accepts exactly a segment in the window that R1 does not
reject. -/
theorem paws_accept (st : TcpProtoSpec.TsState) (hv : st.tsRecentValid = true)
    (s : TcpProtoSpec.Segment) (tsVal : Option UInt32) (inW : Bool) :
    (TcpProtoSpec.paws st s tsVal inW).1 = .accept ↔
      (inW = true ∧ ¬ (s.header.flags.rst = false ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v st.tsRecent = true)) := by
  unfold TcpProtoSpec.paws
  cases hr : s.header.flags.rst
  · cases tsVal with
    | none => cases inW <;> simp
    | some v =>
      simp only [hv, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases hl : TcpProtoSpec.lt32 v st.tsRecent
      · cases inW
        · simp
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
          split <;> simp [hl]
      · simp [hl]
  · cases inW <;> simp

theorem receive_window_eq {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (x : conn.Conn B E) :
    ∃ W, conn.Conn.receive_window iR iM eR eM x = ok W ∧ W.val = x.incarnation.recv.edge.val - x.incarnation.recv.next.val := by
  unfold conn.Conn.receive_window
  exact ok_of_spec (sub0_spec _ _)

/-! ## What the ACK check's steps leave of the receiving side -/

section frames

private abbrev ackReceiveStorage {B E : Type} (full : Bool) (row : conn.Conn B E) :=
  (row.incarnation.recv_cold.early_fin, row.recv_buffer, row.early,
    (row.incarnation.retrans.first_handoff, row.incarnation.retrans.probe_at),
    row.incarnation.send_cold.timer_resent_end,
    row.incarnation.send.fin, row.incarnation.send.max,
    bif full then 0#u64 else row.incarnation.send_cold.largest_flight_segment)
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem set_retransmit_frame (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

/-- An RTT observation changes only the estimator and the minimum sample. -/
theorem observe_rtt_result (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample)
    (h : arrive.Conn.observe_rtt iR iM eR eM x ob = ok d) :
    ∃ t m, d = { x with incarnation.rtt := t, incarnation.min_rtt_sample := m } := by
  unfold arrive.Conn.observe_rtt at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨m, -, h⟩ := bind_ok_inv h
  obtain ⟨t, -, h⟩ := bind_ok_inv h
  exact ⟨t, some m, (ok_inj h).symm⟩

theorem sample_frame (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.sample at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

theorem refresh_cold_mask_frame (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact ⟨rfl, rfl, rfl⟩

theorem sample_karn_frame (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

/-- `sample_from_ack` runs Karn's sample, keeps the row, or samples an
echoed timestamp (on the row with its Timestamps agreement read back). -/
theorem sample_from_ack_cases (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    arrive.Conn.sample_karn iR iM eR eM x = ok d ∨ ∃ s : conn.Stamps,
      d = { x with incarnation.agreed.stamps := s } ∨
      ∃ echo, arrive.Conn.sample iR iM eR eM { x with incarnation.agreed.stamps := s } echo = ok d := by
  unfold arrive.Conn.sample_from_ack at h
  split at h
  · exact Or.inl h
  · right
    obtain ⟨⟨s, b⟩, -, h⟩ := bind_ok_inv h
    refine ⟨s, ?_⟩
    simp only [uncurry_apply_pair] at h
    split at h
    · cases stamps with
      | none => exact Or.inl (ok_inj h).symm
      | some p =>
        obtain ⟨v, echo⟩ := p
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · exact Or.inr ⟨_, h⟩
          · exact Or.inl (ok_inj h).symm
        · exact Or.inl (ok_inj h).symm
    · exact Or.inl (ok_inj h).symm

theorem sample_from_ack_frame (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  rcases sample_from_ack_cases iR iM eR eM x d stamps ack h with h | ⟨_, rfl | ⟨echo, h⟩⟩
  · exact sample_karn_frame iR iM eR eM _ _ h
  · exact ⟨rfl, rfl, rfl⟩
  · exact (sample_frame iR iM eR eM _ _ _ h :)

theorem advance_una_cubic_frame (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

/-- `Conn::sack_recovery` changes `resend`, cwnd (`congestion.sack_window`),
`send_cold.room`, and clears `send_cold.sack_resent`. -/
theorem sack_recovery_changes (x d : conn.Conn B E)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    ∃ (r : conn.Resend) (cwnd room : U64),
      d = { x with
              incarnation.resend := r,
              incarnation.congestion := { x.incarnation.congestion with cwnd := cwnd },
              incarnation.send_cold := { x.incarnation.send_cold with room := room, sack_resent := 0#u64 } } ∧
      cwnd.val ≤ x.incarnation.congestion.cwnd.val := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  unfold congestion.sack_window at hc
  obtain ⟨_, _, hc⟩ := bind_ok_inv hc
  obtain ⟨_, _, hc⟩ := bind_ok_inv hc
  obtain ⟨w, minimum, hc⟩ := bind_ok_inv hc
  have bound : w.val ≤ x.incarnation.congestion.cwnd.val := by
    unfold seq.min64 at minimum
    split at minimum
    · rw [← ok_inj minimum]
    · rename_i notSmaller
      rw [← ok_inj minimum]
      exact Nat.le_of_not_gt notSmaller
  have ec := ok_inj hc
  subst ec
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]; exact ⟨r, w, x.incarnation.send_cold.room, rfl, bound⟩
  · split at h
    · rw [← ok_inj h]; exact ⟨.No, w, x.incarnation.send_cold.room, rfl, bound⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨.No, w, x.incarnation.send_cold.room, rfl, bound⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]; exact ⟨.No, w, x.incarnation.send_cold.room, rfl, bound⟩
        · obtain ⟨room, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]; exact ⟨.Lost, w, room, rfl, bound⟩

theorem sack_recovery_frame (x d : conn.Conn B E)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨_, _, _, e, -⟩ := sack_recovery_changes iR iM eR eM x d h
  rw [e]; exact ⟨rfl, rfl, rfl⟩

/-- `Conn::recovery_acked`, case by case. Outside fast recovery it changes
only `resend`, to `No`. In fast recovery without SACK (`Repair::Partial`,
RFC 6582) it records the partial ACK and sets `resend` to `First` when
SND.UNA has reached `rxt` (one retransmission per partial ACK, RFC 6582
§3.2 step 3) or to `No` otherwise; `karn` is kept (RFC 6298 §3).
In fast recovery with SACK (`Repair::Sack`, RFC 6675) it is
`Conn::sack_recovery`. -/
theorem recovery_acked_cases (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    (x.incarnation.congestion.recovery ≠ .Fast → d = { x with incarnation.resend := .No }) ∧
    (x.incarnation.congestion.recovery = .Fast → x.incarnation.congestion.repair = .Partial →
      d = { x with
        incarnation.resend := if x.incarnation.send.una >= x.incarnation.send_cold.rxt then .First else .No,
        incarnation.send_cold := { x.incarnation.send_cold with ep_partial := .Seen } }) ∧
    (x.incarnation.congestion.recovery = .Fast → x.incarnation.congestion.repair = .Sack →
      arrive.Conn.sack_recovery iR iM eR eM x = ok d) := by
  unfold arrive.Conn.recovery_acked at h
  cases hr : x.incarnation.congestion.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    refine ⟨fun hn => absurd rfl hn, fun _ hp => ?_, fun _ hp => ?_⟩
    · simp only [hp, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      have hx : ({ x.incarnation.congestion with
          recovery := congestion.Recovery.Fast,
          repair := congestion.Repair.Partial } : congestion.Congestion) = x.incarnation.congestion := by
        rw [← hr, ← hp]
      rw [hx] at h
      split at h <;> rename_i hbud
      · simp only [hbud, ↓reduceIte]; exact (ok_inj h).symm
      · simp only [hbud, ↓reduceIte]; exact (ok_inj h).symm
    · simp only [hp, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      have hx : ({ x.incarnation.congestion with
          recovery := congestion.Recovery.Fast,
          repair := congestion.Repair.Sack } : congestion.Congestion) = x.incarnation.congestion := by
        rw [← hr, ← hp]
      rw [hx] at h
      exact h
  | None | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨fun _ => ?_, (fun hf => nomatch hf), (fun hf => nomatch hf)⟩
    have hx : ∀ r', x.incarnation.congestion.recovery = r' →
        ({ x.incarnation.congestion with recovery := r' } : congestion.Congestion) = x.incarnation.congestion := by
      intro r' hr'; rw [← hr']
    rw [hx _ hr] at h
    rw [← ok_inj h]

theorem recovery_acked_frame (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨h1, h2, h3⟩ := recovery_acked_cases iR iM eR eM x d h
  cases hr : x.incarnation.congestion.recovery with
  | Fast =>
    cases hp : x.incarnation.congestion.repair with
    | Partial => rw [h2 hr hp]; exact ⟨rfl, rfl, rfl⟩
    | Sack => exact sack_recovery_frame iR iM eR eM x d (h3 hr hp)
  | None | Timeout =>
    rw [h1 (by rw [hr]; exact fun hf => nomatch hf)]; exact ⟨rfl, rfl, rfl⟩

private theorem refresh_cold_mask_only_mask (c d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok d) :
    ∃ mask : U8, d = { c with incarnation.cold_mask := mask } := by
  exact TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c d h

/-- Reading feedback for the recovery round only changes its send count. -/
theorem ep_round_check_result (x d : conn.Conn B E) (covered : Bool)
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) :
    ∃ count, d = { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := count } } := by
  unfold arrive.Conn.ep_round_check at h
  cases hrp : x.incarnation.congestion.repair <;> simp only [hrp, bind_ok, uncurry_apply_pair] at h <;>
    split at h <;> rw [← ok_inj h] <;> rw [← hrp]
  · exact ⟨0#u64, rfl⟩
  · exact ⟨x.incarnation.send_cold.ep_seg_sent, rfl⟩
  · exact ⟨0#u64, rfl⟩
  · exact ⟨x.incarnation.send_cold.ep_seg_sent, rfl⟩

theorem ep_round_ack_result (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) :
    ∃ count, d = { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := count } } := by
  unfold arrive.Conn.ep_round_ack at h
  exact ep_round_check_result iR iM eR eM x d _ h

theorem finish_fast_recovery_result (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d) :
    ∃ endEst,
      d = { x with
        incarnation.congestion.round_end := x.incarnation.send.max,
        incarnation.send_cold.prev_loss_start := ack,
        incarnation.send_cold.prev_loss_end := endEst,
        incarnation.send_cold.sack_resent := 0#u64,
        incarnation.send_cold.ep_seg_budget := 0#u64,
        incarnation.send_cold.ep_seg_sent := 0#u64 } ∧
      (x.incarnation.send.max.val ≤ ack.val → endEst = 0#u64) := by
  unfold arrive.Conn.finish_fast_recovery at h
  split at h
  · rename_i flight
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨endEst, _, h⟩ := bind_ok_inv h
    exact ⟨endEst, (ok_inj h).symm, fun drained => False.elim (Nat.not_le_of_lt flight drained)⟩
  · exact ⟨0#u64, (ok_inj h).symm, fun _ => rfl⟩

/-- Recovery first accounts for feedback to its round, repairs outstanding
data, and records the previous loss window upon exit. -/
theorem recovery_ack_steps (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    ∃ epSent c d1,
      arrive.Conn.ep_round_ack iR iM eR eM x ack =
        ok { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } ∧
      congestion.recovery_ack x.incarnation.congestion acked ack = ok c ∧
      arrive.Conn.recovery_acked iR iM eR eM
        { x with incarnation.congestion := c, incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } = ok d1 ∧
      (¬ x.incarnation.congestion.recover.val < ack.val → d = d1) ∧
      (x.incarnation.congestion.recover.val < ack.val →
        ∃ mask endEst,
          d = { d1 with
            incarnation.cold_mask := mask,
            incarnation.congestion := { d1.incarnation.congestion with round_end := d1.incarnation.send.max },
            incarnation.send_cold :=
              { d1.incarnation.send_cold with
                prev_loss_start := ack, prev_loss_end := endEst,
                sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 } }) := by
  unfold arrive.Conn.recovery_ack at h
  obtain ⟨ep, hep, h⟩ := bind_ok_inv h
  obtain ⟨epSent, rfl⟩ := ep_round_ack_result iR iM eR eM x ep ack hep
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  refine ⟨epSent, c, d1, hep, hc, hd1, ?_, ?_⟩
  · intro hle
    have hgt : ¬ (ack > x.incarnation.congestion.recover) := by intro hg; exact hle hg
    simp only [hgt, ↓reduceIte] at h
    exact (ok_inj h).symm
  · intro hlt
    have hgt : ack > x.incarnation.congestion.recover := hlt
    simp only [hgt, ↓reduceIte] at h
    obtain ⟨finished, hfinish, h⟩ := bind_ok_inv h
    obtain ⟨endEst, rfl, _⟩ := finish_fast_recovery_result iR iM eR eM d1 finished ack hfinish
    obtain ⟨m, hm⟩ := refresh_cold_mask_only_mask iR iM eR eM _ d h
    exact ⟨m, endEst, hm⟩

theorem recovery_ack_frame (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨_, _, d1, _, _, hd1, hnp, hp⟩ := recovery_ack_steps iR iM eR eM x d acked ack h
  obtain ⟨p1, p2, p3⟩ := recovery_acked_frame iR iM eR eM _ d1 hd1
  by_cases hlt : x.incarnation.congestion.recover.val < ack.val
  · obtain ⟨_, _, hd⟩ := hp hlt
    rw [hd]; exact ⟨p1, p2, p3⟩
  · rw [hnp hlt]; exact ⟨p1, p2, p3⟩

private theorem clear_limited_receive_frame (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send ∧
      ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold conn.Conn.clear_limited_transmit at h
  simp only [lift, bind_ok] at h
  split at h <;> rw [← ok_inj h] <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem advance_una_cold_frame (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece_block = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame := clear_limited_receive_frame iR iM eR eM true x cleared clearRun
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨sampleRecv, sampleState, sampleSend⟩ := sample_from_ack_frame iR iM eR eM _ _ _ _ hx1
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  dsimp only at h
  obtain ⟨ep, epRun, h⟩ := bind_ok_inv h
  have epFrame : ep.incarnation.recv = x1.incarnation.recv ∧ ep.incarnation.state = x1.incarnation.state ∧ ep.incarnation.send = x1.incarnation.send := by
    split at epRun
    · obtain ⟨_, rfl⟩ := ep_round_ack_result iR iM eR eM _ ep ack epRun
      exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj epRun]
      exact ⟨rfl, rfl, rfl⟩
  have a1 := epFrame.1.trans (sampleRecv.trans clearFrame.1)
  have a2 := epFrame.2.1.trans (sampleState.trans clearFrame.2.1)
  have a3 := epFrame.2.2.trans (sampleSend.trans clearFrame.2.2.1)
  obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
  have h2 : x2.incarnation.recv = x.incarnation.recv ∧ x2.incarnation.state = x.incarnation.state ∧ x2.incarnation.send = x.incarnation.send := by
    split at hx2
    · split at hx2
      · split at hx2
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          rw [← ok_inj hx2]; exact ⟨a1, a2, a3⟩
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨p1, p2, p3⟩ := recovery_acked_frame iR iM eR eM _ _ hx2
          exact ⟨p1.trans a1, p2.trans a2, p3.trans a3⟩
      · rw [← ok_inj hx2]; exact ⟨a1, a2, a3⟩
    · obtain ⟨x3, hx3, hx2⟩ := bind_ok_inv hx2
      have h3 : x3.incarnation.recv = x.incarnation.recv ∧ x3.incarnation.state = x.incarnation.state ∧ x3.incarnation.send = x.incarnation.send := by
        cases hca : ep.settings.algorithm <;> simp only [hca] at hx3
        · obtain ⟨_, _, hx3⟩ := bind_ok_inv hx3
          rw [← ok_inj hx3]; exact ⟨a1, a2, a3⟩
        · obtain ⟨b1, b2, b3⟩ := advance_una_cubic_frame iR iM eR eM _ _ _ _ _ hx3
          exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
      split at hx2
      · obtain ⟨p1, p2, p3⟩ := recovery_acked_frame iR iM eR eM _ _ hx2
        exact ⟨p1.trans h3.1, p2.trans h3.2.1, p3.trans h3.2.2⟩
      · rw [← ok_inj hx2]; exact h3
  obtain ⟨finished, finishRun, h⟩ := bind_ok_inv h
  have finishFrame : finished.incarnation.recv = x2.incarnation.recv ∧
      finished.incarnation.state = x2.incarnation.state ∧
      finished.incarnation.send = x2.incarnation.send := by
    split at finishRun
    · obtain ⟨_, rfl, _⟩ := finish_fast_recovery_result iR iM eR eM _ _ ack finishRun
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, finishRun⟩ := bind_ok_inv finishRun
      rw [← ok_inj finishRun]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨c1, c2, c3⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
  exact ⟨c1.trans (finishFrame.1.trans h2.1),
    c2.trans (finishFrame.2.1.trans h2.2.1), c3.trans (finishFrame.2.2.trans h2.2.2)⟩

theorem advance_una_inner_frame (x d : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece_block = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = ack := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : y.incarnation.recv = x.incarnation.recv ∧ y.incarnation.state = x.incarnation.state ∧ y.incarnation.send.una = ack := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : x1.incarnation.recv = x.incarnation.recv ∧ x1.incarnation.state = x.incarnation.state ∧ x1.incarnation.send.una = ack := by
    split at hx1
    · obtain ⟨r1, r2, r3⟩ := advance_una_cold_frame iR iM eR eM _ _ _ _ _ _ _ hx1
      exact ⟨r1.trans hy1.1, r2.trans hy1.2.1, by rw [r3]; exact hy1.2.2⟩
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      obtain ⟨r1, r2, r3⟩ := sample_from_ack_frame iR iM eR eM _ _ _ _ hx2
      obtain ⟨⟨_, _⟩, _, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · obtain ⟨q1, q2, q3⟩ := recovery_ack_frame iR iM eR eM _ _ _ _ hx1
        exact ⟨q1.trans (r1.trans hy1.1), q2.trans (r2.trans hy1.2.1),
          by rw [q3]; show x2.incarnation.send.una = ack; rw [r3]; exact hy1.2.2⟩
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]; exact ⟨r1.trans hy1.1, r2.trans hy1.2.1, by rw [r3]; exact hy1.2.2⟩
  split at h
  · split at h
    · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
      rw [← ok_inj h]
      exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
          rw [← ok_inj h]
          exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
        · rw [← ok_inj h]; exact h1
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
        rw [← ok_inj h]
        exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    have h2 : x2.incarnation.recv = x.incarnation.recv ∧ x2.incarnation.state = x.incarnation.state ∧ x2.incarnation.send.una = ack := by
      split at hx2
      · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
        exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
      · split at hx2
        · split at hx2
          · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
            exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
          · split at hx2
            · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
              exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
            · rw [← ok_inj hx2]; exact h1
        · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
          exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (rw [← ok_inj h]; exact h2)

theorem advance_una_frame (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (h : arrive.Conn.advance_una iR iM eR eM x ack stamps = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = ack :=
  advance_una_inner_frame iR iM eR eM { x with recovery_exit := none } d ack stamps false h

theorem handle_ece_frame (x d : conn.Conn B E) (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : x1.incarnation.recv = x.incarnation.recv ∧ x1.incarnation.state = x.incarnation.state ∧ x1.incarnation.send = x.incarnation.send := by
        split at hx1
        · obtain ⟨a1, a2, a3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx1
          exact ⟨a1, a2, a3⟩
        · rw [← ok_inj hx1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨b1, b2, b3⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
      exact ⟨b1.trans h1.1, b2.trans h1.2.1, b3.trans h1.2.2⟩
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨a1, a2, a3⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
      exact ⟨a1, a2, a3⟩

/-- `ack_of_syn` keeps the receiving side; it moves SYN-RECEIVED to
ESTABLISHED or FIN-WAIT-1 and keeps every other state. -/
theorem ack_of_syn_frame (x d : conn.Conn B E) (q : U32) (w : U16) (a : U64)
    (h : arrive.Conn.ack_of_syn iR iM eR eM x q w a = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧
      (x.incarnation.state = .SynReceived → d.incarnation.state = .Established ∨ d.incarnation.state = .FinWait1) ∧
      (x.incarnation.state ≠ .SynReceived → d.incarnation.state = x.incarnation.state) := by
  unfold arrive.Conn.ack_of_syn at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s1, b1, s2⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨a1, a2, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
  refine ⟨a1, fun hsr => ?_, fun hsr => ?_⟩
  · rw [hsr] at hsb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hsb)
    simp only [↓reduceIte] at h1
    obtain ⟨⟨f, b2⟩, -, h1⟩ := bind_ok_inv h1
    try simp only [uncurry_apply_pair] at h1
    obtain ⟨s3, hs3, h1⟩ := bind_ok_inv h1
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h1)
    rw [a2]
    split at hs3
    · exact Or.inl (ok_inj hs3).symm
    · exact Or.inr (ok_inj hs3).symm
  · have hb : s = x.incarnation.state ∧ b = false := by
      cases hx : x.incarnation.state <;> rw [hx] at hsb <;>
        first
        | exact absurd hx hsr
        | exact ⟨(Prod.mk.inj (ok_inj hsb)).1.symm, (Prod.mk.inj (ok_inj hsb)).2.symm⟩
    obtain ⟨rfl, rfl⟩ := hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h1)
    exact a2

/-- Arming FIN-WAIT-2's timer changes only the timers. -/
theorem arm_fin_wait_2_result (x d : conn.Conn B E)
    (h : alive.Conn.arm_fin_wait_2 iR iM eR eM x = ok d) :
    ∃ t, d = { x with incarnation.timers := t } := by
  unfold alive.Conn.arm_fin_wait_2 at h
  split at h
  · iterate 9 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    exact ⟨_, (ok_inj h).symm⟩
  · exact ⟨x.incarnation.timers, (ok_inj h).symm⟩

theorem arm_idle_frame (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.incarnation.state := by
    cases hx : x.incarnation.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem zwp_acked_frame (x d : conn.Conn B E) (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold alive.Conn.zwp_acked at h
  split at h
  · obtain ⟨r1, r2, r3⟩ := refresh_cold_mask_frame iR iM eR eM _ d h
    exact ⟨r1, r2, r3⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r1, r2, r3⟩ := refresh_cold_mask_frame iR iM eR eM _ d h
    exact ⟨r1, r2, r3⟩

theorem init_recovery_budget_frame (x d : conn.Conn B E) (flight una next : U64)
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x flight una next = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

private theorem init_recovery_budget_ack_storage (x d : conn.Conn B E) (flight una next : U64)
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x flight una next = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

private theorem cap_successive_loss_receive_frame (x d : conn.Conn B E) (una cwnd thresh : U64)
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cwnd thresh = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send ∧
      ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem duplicate_receive_frame (x d : conn.Conn B E) (window : U16)
    (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una ∧
      ackReceiveStorage full d = ackReceiveStorage full x := by
  let frame := fun y : conn.Conn B E =>
    y.incarnation.recv = x.incarnation.recv ∧ y.incarnation.state = x.incarnation.state ∧ y.incarnation.send.una = x.incarnation.send.una ∧
      ackReceiveStorage full y = ackReceiveStorage full x
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨first, firstRun, h⟩ := bind_ok_inv h
  have firstFrame : frame first := by
    split at firstRun
    · obtain ⟨_, rfl⟩ := ep_round_check_result iR iM eR eM _ first false firstRun
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj firstRun]
      exact ⟨rfl, rfl, rfl, rfl⟩
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := sack_recovery_changes iR iM eR eM _ d h
      rw [hd]
      exact firstFrame
    · rw [← ok_inj h]
      exact firstFrame
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨sc, _⟩, scRun, h⟩ := bind_ok_inv h
    have hsc : sc = first.incarnation.send_cold := by
      split at scRun
      · obtain ⟨_, _, scRun⟩ := bind_ok_inv scRun
        exact (Prod.mk.inj (ok_inj scRun)).1.symm
      · exact (Prod.mk.inj (ok_inj scRun)).1.symm
    subst hsc
    obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨credited, creditRun, h⟩ := bind_ok_inv h
    have creditFrame : frame credited := by
      split at creditRun
      · unfold conn.Conn.end_limited_credit at creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
      · obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨_, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨third, thirdRun, h⟩ := bind_ok_inv h
    have thirdFrame : frame third := by
      split at thirdRun
      · obtain ⟨cleared, clearedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have clearedFrame : frame cleared := by
          obtain ⟨hr, hs, hu, hf⟩ :=
            clear_limited_receive_frame iR iM eR eM full _ cleared clearedRun
          exact ⟨hr.trans creditFrame.1, hs.trans creditFrame.2.1,
            by rw [hu]; exact creditFrame.2.2.1, hf.trans creditFrame.2.2.2⟩
        obtain ⟨prepared, preparedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have preparedFrame : frame prepared := by
          split at preparedRun
          · rw [← ok_inj preparedRun]
            exact clearedFrame
          · obtain ⟨hr, hs, hu⟩ := init_recovery_budget_frame iR iM eR eM _ prepared _ _ _ preparedRun
            have hf := init_recovery_budget_ack_storage iR iM eR eM full _ prepared _ _ _ preparedRun
            exact ⟨hr.trans clearedFrame.1, hs.trans clearedFrame.2.1,
              hu.trans clearedFrame.2.2.1, hf.trans clearedFrame.2.2.2⟩
        obtain ⟨capped, cappedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have cappedFrame : frame capped := by
          split at cappedRun
          · rw [← ok_inj cappedRun]
            exact preparedFrame
          · obtain ⟨hr, hs, hu, hf⟩ :=
              cap_successive_loss_receive_frame iR iM eR eM full _ capped _ _ _ cappedRun
            exact ⟨hr.trans preparedFrame.1, hs.trans preparedFrame.2.1,
              by rw [hu]; exact preparedFrame.2.2.1, hf.trans preparedFrame.2.2.2⟩
        obtain ⟨eced, ecedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have ecedFrame : frame eced := by
          split at ecedRun
          · iterate 3 (obtain ⟨_, _, ecedRun⟩ := bind_ok_inv ecedRun)
            rw [← ok_inj ecedRun]
            exact cappedFrame
          · rw [← ok_inj ecedRun]
            exact cappedFrame
        obtain ⟨⟨_, _⟩, _, thirdRun⟩ := bind_ok_inv thirdRun
        obtain ⟨⟨send, _⟩, sendRun, thirdRun⟩ := bind_ok_inv thirdRun
        have sameSend : send = eced.send := by
          split at sendRun <;> exact (Prod.mk.inj (ok_inj sendRun)).1.symm
        subst send
        obtain ⟨mask, final⟩ := refresh_cold_mask_only_mask iR iM eR eM _ third thirdRun
        rw [final]
        exact ecedFrame
      · rw [← ok_inj thirdRun]
        exact creditFrame
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := sack_recovery_changes iR iM eR eM _ d h
      rw [hd]
      exact thirdFrame
    · rw [← ok_inj h]
      exact thirdFrame

theorem duplicate_frame (x d : conn.Conn B E) (window : U16) (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  obtain ⟨hr, hs, hu, _⟩ := duplicate_receive_frame iR iM eR eM true x d window ece_block new_sack h
  exact ⟨hr, hs, hu⟩

theorem note_urgent_frame (x d : conn.Conn B E) (sg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM x sg base = ok d) :
    d.incarnation.recv.next = x.incarnation.recv.next ∧ d.incarnation.recv.edge = x.incarnation.recv.edge ∧ d.recv_buffer = x.recv_buffer ∧
      d.early = x.early ∧ d.incarnation.recv.fin = x.incarnation.recv.fin ∧ d.incarnation.state = x.incarnation.state := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, frame⟩ := refresh_cold_mask_only_mask iR iM eR eM _ _ h
      rw [frame]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem note_urgent_early_fin (x d : conn.Conn B E) (sg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM x sg base = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ d h
      rfl
    · rw [← ok_inj h]
  · rw [← ok_inj h]

theorem update_window_scaled_frame (x d : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una ∧
      d.recv_buffer = x.recv_buffer := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Taking an ACK's window (the update of section 3.10.7.4, or the shrink
that keeps the right edge) leaves the receiving side, the state and SND.UNA. -/
theorem take_window_frame (x d : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  obtain ⟨a1, a2, a3, _⟩ := update_window_scaled_frame iR iM eR eM _ _ _ _ _ hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b1, b2, b3⟩ := zwp_acked_frame iR iM eR eM _ _ h
      exact ⟨b1.trans a1, b2.trans a2, by rw [b3]; exact a3⟩
    · rw [← ok_inj h]; exact ⟨a1, a2, a3⟩
  · rw [← ok_inj h]; exact ⟨a1, a2, a3⟩

theorem update_window_frame (x d : conn.Conn B E) (p a : U64) (w : U16)
    (h : arrive.Conn.update_window iR iM eR eM x p a w = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una ∧
      d.recv_buffer = x.recv_buffer := by
  unfold arrive.Conn.update_window at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact update_window_scaled_frame iR iM eR eM _ _ _ _ _ h

theorem note_timestamp_frame (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem note_timestamp_full_frame (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.opened = x.incarnation.opened ∧ d.incarnation.send = x.incarnation.send ∧
    d.incarnation.ack_owed = x.incarnation.ack_owed ∧ d.owes = x.owes ∧ d.incarnation.agreed = x.incarnation.agreed ∧ d.incarnation.ecn = x.incarnation.ecn ∧
    d.recv_buffer = x.recv_buffer ∧ d.early = x.early := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem note_timestamp_reopen (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.reopen = x.reopen := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> rw [← ok_inj h]
    · rw [← ok_inj h]

/-! The ACK check leaves receive storage and the held FIN in place. -/

private theorem set_retransmit_ack_storage (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

private theorem sample_ack_storage (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.sample at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    rfl

private theorem refresh_cold_mask_ack_storage (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  rfl

private theorem sample_karn_ack_storage (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    rfl

private theorem sample_from_ack_ack_storage (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  rcases sample_from_ack_cases iR iM eR eM x d stamps ack h with h | ⟨_, rfl | ⟨echo, h⟩⟩
  · exact (sample_karn_ack_storage iR iM eR eM full _ _ h :)
  · rfl
  · exact (sample_ack_storage iR iM eR eM full _ _ _ h :)

private theorem advance_una_cubic_ack_storage (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

private theorem recovery_acked_ack_storage (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  obtain ⟨h1, h2, h3⟩ := recovery_acked_cases iR iM eR eM x d h
  cases hr : x.incarnation.congestion.recovery with
  | Fast =>
    cases hp : x.incarnation.congestion.repair with
    | Partial => rw [h2 hr hp]
    | Sack =>
      obtain ⟨_, _, _, e, -⟩ := sack_recovery_changes iR iM eR eM x d (h3 hr hp)
      rw [e]
  | None | Timeout =>
    rw [h1 (by rw [hr]; exact fun hf => nomatch hf)]

private theorem recovery_ack_ack_storage (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  obtain ⟨_, _, d1, _, _, hd1, hnp, hp⟩ := recovery_ack_steps iR iM eR eM x d acked ack h
  have p1 := recovery_acked_ack_storage iR iM eR eM full _ d1 hd1
  by_cases hlt : x.incarnation.congestion.recover.val < ack.val
  · obtain ⟨_, _, hd⟩ := hp hlt
    rw [hd]; exact p1
  · rw [hnp hlt]; exact p1

private theorem advance_una_cold_ack_storage (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece_block = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFin := (clear_limited_receive_frame iR iM eR eM full x cleared clearRun).2.2.2
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have sampleFin := sample_from_ack_ack_storage iR iM eR eM full _ _ _ _ hx1
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  dsimp only at h
  obtain ⟨ep, epRun, h⟩ := bind_ok_inv h
  have epFin : ackReceiveStorage full ep = ackReceiveStorage full x1 := by
    split at epRun
    · obtain ⟨_, rfl⟩ := ep_round_ack_result iR iM eR eM _ ep ack epRun
      rfl
    · rw [← ok_inj epRun]
  have a1 := epFin.trans (sampleFin.trans clearFin)
  obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
  have h2 : ackReceiveStorage full x2 = ackReceiveStorage full x := by
    split at hx2
    · split at hx2
      · split at hx2
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          rw [← ok_inj hx2]; exact a1
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          exact (recovery_acked_ack_storage iR iM eR eM full _ _ hx2).trans a1
      · rw [← ok_inj hx2]; exact a1
    · obtain ⟨x3, hx3, hx2⟩ := bind_ok_inv hx2
      have h3 : ackReceiveStorage full x3 = ackReceiveStorage full x := by
        cases hca : ep.settings.algorithm <;> simp only [hca] at hx3
        · obtain ⟨_, _, hx3⟩ := bind_ok_inv hx3
          rw [← ok_inj hx3]; exact a1
        · exact (advance_una_cubic_ack_storage iR iM eR eM full _ _ _ _ _ hx3).trans a1
      split at hx2
      · exact (recovery_acked_ack_storage iR iM eR eM full _ _ hx2).trans h3
      · rw [← ok_inj hx2]; exact h3
  obtain ⟨finished, finishRun, h⟩ := bind_ok_inv h
  have finishStorage : ackReceiveStorage full finished = ackReceiveStorage full x2 := by
    split at finishRun
    · obtain ⟨_, rfl, _⟩ := finish_fast_recovery_result iR iM eR eM _ _ ack finishRun
      rfl
    · obtain ⟨_, _, finishRun⟩ := bind_ok_inv finishRun
      rw [← ok_inj finishRun]
  exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h).trans (finishStorage.trans h2)

private theorem advance_una_inner_ack_storage (x d : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece_block = ok d)
    (hfull : full = false → ack.val < x.incarnation.send.max.val) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : ackReceiveStorage full y = ackReceiveStorage full x := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]
    · rw [← ok_inj hy]
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ackReceiveStorage full x1 = ackReceiveStorage full x := by
    split at hx1
    · exact (advance_una_cold_ack_storage iR iM eR eM full _ _ _ _ _ _ _ hx1).trans hy1
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have r1 := sample_from_ack_ack_storage iR iM eR eM full _ _ _ _ hx2
      obtain ⟨⟨_, _⟩, _, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · exact (recovery_ack_ack_storage iR iM eR eM full _ _ _ _ hx1).trans (r1.trans hy1)
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]; exact r1.trans hy1
  split at h
  · rename_i hge
    have hmax : x1.incarnation.send.max = x.incarnation.send.max :=
      congrArg (fun t => t.2.2.2.2.2.2.1) h1
    cases full
    · exfalso
      have hlt := hfull rfl
      rw [← hmax] at hlt
      scalar_tac
    split at h
    · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have r1 := set_retransmit_ack_storage iR iM eR eM true _ _ _ hx2
      rw [← ok_inj h]; exact r1.trans h1
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          have r1 := set_retransmit_ack_storage iR iM eR eM true _ _ _ hx2
          rw [← ok_inj h]; exact r1.trans h1
        · rw [← ok_inj h]; exact h1
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        have r1 := set_retransmit_ack_storage iR iM eR eM true _ _ _ hx2
        rw [← ok_inj h]; exact r1.trans h1
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    have h2 : ackReceiveStorage full x2 = ackReceiveStorage full x := by
      split at hx2
      · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
      · split at hx2
        · split at hx2
          · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
          · split at hx2
            · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
            · rw [← ok_inj hx2]; exact h1
        · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (rw [← ok_inj h]; exact h2)

private theorem handle_ece_ack_storage (x d : conn.Conn B E) (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : ackReceiveStorage full x1 = ackReceiveStorage full x := by
        split at hx1
        · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx1 :)
        · rw [← ok_inj hx1]
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h).trans h1
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h :)

private theorem ack_of_syn_ack_storage (x d : conn.Conn B E) (q : U32) (w : U16) (a : U64)
    (h : arrive.Conn.ack_of_syn iR iM eR eM x q w a = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.ack_of_syn at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s1, b1, s2⟩, h1, h⟩ := bind_ok_inv h
  have hb1 : b1 = x.incarnation.send := by
    split at h1
    · obtain ⟨⟨f, b2⟩, hf, h1⟩ := bind_ok_inv h1
      try simp only [uncurry_apply_pair] at h1
      obtain ⟨s3, -, h1⟩ := bind_ok_inv h1
      have hf' : f = x.incarnation.send.fin := by
        cases hk : x.incarnation.send.fin <;> rw [hk] at hf <;>
          exact (Prod.mk.inj (ok_inj hf)).1.symm
      rw [← (Prod.mk.inj (Prod.mk.inj (ok_inj h1)).2).1, hf']
    · exact (Prod.mk.inj (Prod.mk.inj (ok_inj h1)).2).1.symm
  subst hb1
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h :)

private theorem arm_idle_ack_storage (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.incarnation.state := by
    cases hx : x.incarnation.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

private theorem zwp_acked_ack_storage (x d : conn.Conn B E) (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold alive.Conn.zwp_acked at h
  split at h
  · have h1 := refresh_cold_mask_ack_storage iR iM eR eM full _ d h
    exact h1
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact (refresh_cold_mask_ack_storage iR iM eR eM full _ d h :)

private theorem duplicate_ack_storage (x d : conn.Conn B E) (window : U16) (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x :=
  (duplicate_receive_frame iR iM eR eM full x d window ece_block new_sack h).2.2.2

private theorem update_window_scaled_ack_storage (x d : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> rw [← ok_inj h]
    · rw [← ok_inj h]
  · rw [← ok_inj h]

private theorem take_window_ack_storage (x d : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_ack_storage iR iM eR eM full _ _ _ _ _ hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact (zwp_acked_ack_storage iR iM eR eM full _ _ h).trans a1
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

theorem arm_idle_ef (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin :=
  (Prod.mk.inj (arm_idle_ack_storage iR iM eR eM true x d h)).1

theorem note_timestamp_ef (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> rw [← ok_inj h]
    · rw [← ok_inj h]

end frames

/-! ## The ACK check in sequence space -/

theorem ofNat32 (n : Nat) : (UInt32.ofNat n).toNat = n % 4294967296 := by simp

theorem ack_mitigation (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hM : M < 1073741824) (hw : w < 4294967296) :
    (U - M ≤ lifted U w ∧ lifted U w ≤ N) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [le32_nat, le32_nat, UInt32.toNat_sub]
  simp only [ofNat32, decide_eq_true_eq, Nat.reducePow]
  have hMv : M % 4294967296 = M := Nat.mod_eq_of_lt (by omega)
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hMv, hwv]
  unfold lifted dist
  split <;> omega

theorem ack_acceptable (U N w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hw : w < 4294967296) :
    (U < lifted U w ∧ lifted U w ≤ N) ↔
      (TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [lt32_nat, le32_nat]
  simp only [ofNat32, decide_eq_true_eq]
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hwv]
  unfold lifted dist
  split <;> omega

/-- RFC 9293 section 3.10.7.4's fifth check with RFC 5961 section 5.2's
mitigation, in a synchronized state (`rfc/tcp`'s `ackAction`). -/
theorem ackAction_sync (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hM : M < 1073741824) (hw : w < 4294967296) :
    TcpProtoSpec.ackAction true false (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ lifted U w ∧ lifted U w ≤ N then .process else .replyAck := by
  have e := ack_mitigation U N M w hU hN hN2 hM hw
  unfold TcpProtoSpec.ackAction
  by_cases hr : U - M ≤ lifted U w ∧ lifted U w ≤ N
  · have hr' := e.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte, Bool.false_eq_true]
    have : TcpProtoSpec.lt32 (UInt32.ofNat N) (UInt32.ofNat w) = false := by
      have h2 := hr'.2
      rw [le32_nat] at h2
      rw [lt32_nat]
      simp only [ofNat32, decide_eq_true_eq] at h2
      simp only [ofNat32, decide_eq_false_iff_not, not_and, not_lt]
      have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
      rw [hwv] at h2 ⊢
      intro h0; omega
    simp [this]
  · have hr' : ¬ (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (e.mpr x)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hr'⟩), ite_eq_right_of_eq_false _ _ (eq_false hr)]

/-- The same in SYN-RECEIVED. -/
theorem ackAction_synReceived (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hM : M < 1073741824) (hw : w < 4294967296) :
    TcpProtoSpec.ackAction true true (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ lifted U w ∧ lifted U w ≤ N then
        (if U < lifted U w ∧ lifted U w ≤ N then .process else .replyRst)
      else .replyAck := by
  have e := ack_mitigation U N M w hU hN hN2 hM hw
  have e2 := ack_acceptable U N w hU hN hN2 hw
  unfold TcpProtoSpec.ackAction
  by_cases hr : U - M ≤ lifted U w ∧ lifted U w ≤ N
  · have hr' := e.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte]
    by_cases ha : U < lifted U w ∧ lifted U w ≤ N
    · simp [ha, e2.mp ha]
    · have ha' : ¬ (TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
          TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => ha (e2.mpr x)
      have n1 : ¬ U < lifted U w := fun x => ha ⟨x, hr.2⟩
      have n2 : ¬ TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true := fun x => ha' ⟨x, hr'.2⟩
      simp [n1, n2]
  · have hr' : ¬ (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (e.mpr x)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hr'⟩), ite_eq_right_of_eq_false _ _ (eq_false hr)]

/-! ## The ACK check of the translation -/

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

/-- The low edge of the ACK check: `SND.UNA - MAX.SND.WND` (RFC 5961 section
5.2), and once this end's SYN is acknowledged never below the first octet
after it (Linux's `tcp_ack`, `min(max_window, bytes_acked)`). -/
def ackLow (x : conn.Conn B E) : Nat :=
  if x.incarnation.send.iss.val < x.incarnation.send.una.val then
    max (x.incarnation.send.una.val - x.incarnation.send.max_window.val) (x.incarnation.send.iss.val + 1)
  else x.incarnation.send.una.val - x.incarnation.send.max_window.val

theorem ack_low_spec (x : conn.Conn B E) (hU2 : x.incarnation.send.una.val < 2 ^ 62) :
    ∃ lo : U64, (if x.incarnation.send.una > x.incarnation.send.iss then do
        let i ← seq.sub0 x.incarnation.send.una x.incarnation.send.max_window
        let i1 ← x.incarnation.send.iss + 1#u64
        seq.max64 i i1
      else seq.sub0 x.incarnation.send.una x.incarnation.send.max_window) = ok lo ∧
      lo.val = ackLow x := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  unfold ackLow
  by_cases hgt : x.incarnation.send.una > x.incarnation.send.iss
  · have hgt' : x.incarnation.send.iss.val < x.incarnation.send.una.val := by scalar_tac
    obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.add_spec (x := x.incarnation.send.iss) (y := 1#u64) (by scalar_tac))
    have hi1v := add_ok _ _ _ hi1
    have h1 : (1#u64).val = 1 := rfl
    rw [ite_eq_left hgt', ite_eq_left hgt, hi, bind_ok, hi1, bind_ok]
    unfold seq.max64
    by_cases hlt : i < i1
    · have : i.val < i1.val := by scalar_tac
      refine ⟨i1, by rw [ite_eq_left hlt], ?_⟩
      rw [Nat.max_def]; split <;> omega
    · have : i1.val ≤ i.val := by scalar_tac
      refine ⟨i, by rw [ite_eq_right hlt], ?_⟩
      rw [Nat.max_def]; split <;> omega
  · have hgt' : ¬ x.incarnation.send.iss.val < x.incarnation.send.una.val := fun e => hgt (by scalar_tac)
    rw [ite_eq_right hgt', ite_eq_right hgt]
    exact ⟨i, hi, hiv⟩

theorem ack_low_val (x : conn.Conn B E) (lo : U64) (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (h : (if x.incarnation.send.una > x.incarnation.send.iss then do
        let i ← seq.sub0 x.incarnation.send.una x.incarnation.send.max_window
        let i1 ← x.incarnation.send.iss + 1#u64
        seq.max64 i i1
      else seq.sub0 x.incarnation.send.una x.incarnation.send.max_window) = ok lo) :
    lo.val = ackLow x := by
  obtain ⟨lo', h', hv⟩ := ack_low_spec x hU2
  rw [h'] at h
  rw [← ok_inj h, hv]

/-- RFC 5961 section 7's pacing of the ACKs owed for unacceptable segments,
as Linux's `tcp_oow_rate_limited`: one of zero sequence length is answered
at most once per `INVALID_RATELIMIT_MS`. -/
def invalidAckPaced (x : conn.Conn B E) (L : Nat) : Bool × conn.Conn B E :=
  if 0 < L then (false, x)
  else if x.incarnation.recv_cold.invalid_ack_at.val ≤ x.now.val ∧
      x.now.val - x.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val then (true, x)
  else (false, { x with incarnation.recv_cold.invalid_ack_at := x.now })

theorem invalid_ack_paced_eq (x : conn.Conn B E) (L : U64) :
    arrive.Conn.invalid_ack_paced iR iM eR eM x L = ok (invalidAckPaced x L.val) := by
  unfold arrive.Conn.invalid_ack_paced invalidAckPaced
  by_cases hL : L > 0#u64
  · have hL' : 0 < L.val := by scalar_tac
    simp only [hL, ↓reduceIte, hL']
  · have hL' : ¬ 0 < L.val := fun e => hL (by scalar_tac)
    simp only [hL, ↓reduceIte, hL']
    by_cases ha : x.incarnation.recv_cold.invalid_ack_at ≤ x.now
    · have ha' : x.incarnation.recv_cold.invalid_ack_at.val ≤ x.now.val := by scalar_tac
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := x.now)
        (y := x.incarnation.recv_cold.invalid_ack_at) ha')
      have hiv' : i.val = x.now.val - x.incarnation.recv_cold.invalid_ack_at.val := by
        have := sub_ok _ _ _ hi; omega
      simp only [ha, ↓reduceIte, hi, bind_ok, ha', true_and]
      by_cases hr : i < conn.INVALID_RATELIMIT_MS
      · have hr' : x.now.val - x.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val := by
          rw [← hiv']; scalar_tac
        simp only [hr, ↓reduceIte, hr']
      · have hr' : ¬ x.now.val - x.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val := by
          rw [← hiv']; intro e; exact hr (by scalar_tac)
        simp only [hr, ↓reduceIte, hr']
    · have ha' : ¬ x.incarnation.recv_cold.invalid_ack_at.val ≤ x.now.val := fun e => ha (by scalar_tac)
      simp only [ha, ↓reduceIte, ha', false_and]

/-- An ACK outside `[ackLow, SND.NXT]` is dropped (RFC 9293 §3.10.7.4 fifth
check, RFC 5961 §5.2) and answered with an ACK unless RFC 5961 §7's pacing
holds it back (`invalidAckPaced`). -/
theorem arrive_ack_drop (x : conn.Conn B E) (sg : arrive.Seg)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62) (htext : sg.text.val < 4294967296)
    (hout : ¬ (ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)) :
    ∃ L, arrive.segment_length sg = ok L ∧
      arrive.Conn.arrive_ack iR iM eR eM x sg =
        ok (.Drop, if (invalidAckPaced x L.val).1 then (invalidAckPaced x L.val).2
          else { (invalidAckPaced x L.val).2 with incarnation.ack_owed := true }) := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok]
  obtain ⟨lo, hlo, hlov⟩ := ack_low_spec x hU2
  rw [hlo, bind_ok]
  have hcn : lo.val ≤ p.val → ¬ p.val ≤ x.incarnation.send.max.val := by
    rw [← hpv, ← hlov] at hout
    intro h1 h2; exact hout ⟨h1, h2⟩
  have hc : (decide (p < lo) || decide (p > x.incarnation.send.max)) = true := by
    by_cases h1 : lo.val ≤ p.val
    · have h2 := hcn h1
      simp only [Bool.or_eq_true, decide_eq_true_eq]; right; scalar_tac
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; left; scalar_tac
  obtain ⟨L, hL, -⟩ := ok_of_spec (segment_length_spec sg htext)
  refine ⟨L, hL, ?_⟩
  simp only [hc, ↓reduceIte, hL, bind_ok, invalid_ack_paced_eq]
  generalize invalidAckPaced x L.val = q
  obtain ⟨b, y⟩ := q
  cases b <;> rfl

/-- In SYN-RECEIVED an ACK inside `[ackLow, SND.UNA]` (i.e.
passing RFC 5961 §5.2 but not advancing past SND.UNA) is answered with
`<SEQ=SEG.ACK><CTL=RST>`. -/
theorem arrive_ack_reset (x : conn.Conn B E) (sg : arrive.Seg)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62) (hst : x.incarnation.state = .SynReceived)
    (hin : ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hout : ¬ (x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)) :
    arrive.Conn.arrive_ack iR iM eR eM x sg =
      ok (.Reset (.Reset sg.ack), x) := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok]
  obtain ⟨lo, hlo, hlov⟩ := ack_low_spec x hU2
  rw [hlo, bind_ok]
  have hc : (decide (p < lo) || decide (p > x.incarnation.send.max)) = false := by
    rw [← hpv, ← hlov] at hin
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
  have hn : ¬ (x.incarnation.send.una < p) := by
    rw [← hpv] at hin hout
    intro hlt; exact hout ⟨hlt, hin.2⟩
  have hle : p ≤ x.incarnation.send.una := by scalar_tac
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hst, bind_ok, uncurry_apply_pair, hle,
    decide_true, Bool.true_and]
  have frame : { x with incarnation.state := .SynReceived } = x := by
    rw [← hst]
  rw [frame]

theorem after_ack_go (x d : conn.Conn B E) (st : arrive.Step)
    (hst : x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨ x.incarnation.state = .FinWait2)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) :
    st = .Go ∧ d.incarnation.recv = x.incarnation.recv ∧
      (d.incarnation.state = .Established ∨ d.incarnation.state = .FinWait1 ∨ d.incarnation.state = .FinWait2) := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, hf, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rcases hst with hs | hs | hs <;> simp only [hs] at h
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      simp [hs]
    · obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
      obtain ⟨t0, rfl⟩ := arm_fin_wait_2_result iR iM eR eM _ s0 hs0
      obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨r1, r2, -⟩ := arm_idle_frame iR iM eR eM _ s1 hs1
        have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, r1, Or.inr (Or.inr r2)⟩
      · have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      simp [hs]
  · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
    simp only [true_and]
    exact hst

/-- The first step after a passed ACK check: SND.UNA moves, or a
duplicate is counted, or nothing. -/
theorem una_step_frame (x0 : conn.Conn B E) (sg : arrive.Seg) (p : U64) (c1 : Bool) (c2 : Bool → Bool) (bece new_sack : Bool)
    (y : conn.Conn B E)
    (h : (if c1 = true then
        arrive.Conn.advance_una_inner iR iM eR eM x0 p sg.stamps bece
      else do
        let b5 ← arrive.has sg.flags arrive.FIN
        if c2 b5 = true then arrive.Conn.duplicate iR iM eR eM x0 sg.window bece new_sack else ok x0) = ok y) :
    y.incarnation.recv = x0.incarnation.recv ∧ y.incarnation.state = x0.incarnation.state := by
  split at h
  · obtain ⟨a, b, -⟩ := advance_una_inner_frame iR iM eR eM _ _ _ _ _ h; exact ⟨a, b⟩
  · obtain ⟨b5, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨a, b, -⟩ := duplicate_frame iR iM eR eM _ _ _ _ _ h; exact ⟨a, b⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

/-- The tail every passed ACK check shares: the send window is updated,
the keep-alive's idle timer rearmed when it runs, then the state's own
steps. -/
theorem ack_tail_go (x0 : conn.Conn B E) (sg : arrive.Seg) (p u w : U64) (st : arrive.Step)
    (x1 : conn.Conn B E) (S1 : Result (conn.Conn B E))
    (hS1 : ∀ y, S1 = ok y → y.incarnation.recv = x0.incarnation.recv ∧
      (y.incarnation.state = .Established ∨ y.incarnation.state = .FinWait1 ∨ y.incarnation.state = .FinWait2))
    (c : conn.Conn B E → Bool)
    (h : (do
      let self1 ← S1
      let self2 ←
        if c self1 = true then do
          let i3 ← seq.lift_seq self1.incarnation.recv.next sg.seq
          arrive.Conn.take_window iR iM eR eM
            { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window } i3 u p w
        else ok { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window }
      let self3 ←
        if (self1.incarnation.send.window = 0#u64) || (self2.incarnation.send.window = 0#u64) then
          alive.Conn.zwp_acked iR iM eR eM self2
        else ok self2
      let b3 ← alive.Conn.idle_on iR iM eR eM self3
      let self4 ← if b3 = true then alive.Conn.arm_idle iR iM eR eM self3 else ok self3
      arrive.Conn.after_ack iR iM eR eM self4) = ok (st, x1)) :
    st = .Go ∧ x1.incarnation.recv = x0.incarnation.recv ∧
      (x1.incarnation.state = .Established ∨ x1.incarnation.state = .FinWait1 ∨ x1.incarnation.state = .FinWait2) := by
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 := hS1 y1 hy1
  obtain ⟨y2, hy2, h⟩ := bind_ok_inv h
  have f2 : y2.incarnation.recv = x0.incarnation.recv ∧
      (y2.incarnation.state = .Established ∨ y2.incarnation.state = .FinWait1 ∨ y2.incarnation.state = .FinWait2) := by
    split at hy2
    · obtain ⟨i3, -, hy2⟩ := bind_ok_inv hy2
      obtain ⟨a, b, -⟩ := take_window_frame iR iM eR eM _ _ _ _ _ _ hy2
      exact ⟨a.trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy2]; exact f1
  obtain ⟨y3, hy3, h⟩ := bind_ok_inv h
  have f3 : y3.incarnation.recv = x0.incarnation.recv ∧
      (y3.incarnation.state = .Established ∨ y3.incarnation.state = .FinWait1 ∨ y3.incarnation.state = .FinWait2) := by
    split at hy3
    · obtain ⟨a, b, -⟩ := zwp_acked_frame iR iM eR eM _ _ hy3
      exact ⟨a.trans f2.1, by rw [b]; exact f2.2⟩
    · rw [← ok_inj hy3]; exact f2
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨y4, hy4, h⟩ := bind_ok_inv h
  have f4 : y4.incarnation.recv = x0.incarnation.recv ∧
      (y4.incarnation.state = .Established ∨ y4.incarnation.state = .FinWait1 ∨ y4.incarnation.state = .FinWait2) := by
    split at hy4
    · obtain ⟨a, b, -⟩ := arm_idle_frame iR iM eR eM _ _ hy4
      exact ⟨a.trans f3.1, by rw [b]; exact f3.2⟩
    · rw [← ok_inj hy4]; exact f3
  obtain ⟨g1, g2, g3⟩ := after_ack_go iR iM eR eM _ _ _ f4.2 h
  exact ⟨g1, g2.trans f4.1, g3⟩

/-- A step that answers `false` for every state but TIME-WAIT. -/
theorem not_time_wait (s : conn.State) (b : Bool)
    (h : (match s with
      | conn.State.Closed => ok false
      | conn.State.Listen => ok false
      | conn.State.SynSent => ok false
      | conn.State.SynReceived => ok false
      | conn.State.Established => ok false
      | conn.State.FinWait1 => ok false
      | conn.State.FinWait2 => ok false
      | conn.State.CloseWait => ok false
      | conn.State.Closing => ok false
      | conn.State.LastAck => ok false
      | conn.State.TimeWait => ok true : Result Bool) = ok b)
    (hs : s = .Established ∨ s = .FinWait1 ∨ s = .FinWait2) : b = false := by
  rcases hs with e | e | e <;> subst e <;> exact (ok_inj h).symm

/-- An ACK the check passes, in SYN-RECEIVED or a state that takes text:
the segment goes on, the receiving side as it was, in a state that takes
text. -/
private theorem arrive_ack_go_receive (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    st = .Go ∧ x1.incarnation.recv = x.incarnation.recv ∧
      (x1.incarnation.state = .Established ∨ x1.incarnation.state = .FinWait1 ∨ x1.incarnation.state = .FinWait2) := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with at h
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok] at h
  obtain ⟨lo, hlo, hlov⟩ := ack_low_spec x hU2
  rw [hlo, bind_ok] at h
  have hin : lo.val ≤ p.val ∧ p.val ≤ x.incarnation.send.max.val := by
    rw [hpv, hlov]
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, a2⟩ := hsr hs
      refine ⟨?_, a2⟩
      unfold ackLow; split
      · rw [Nat.max_def]; split <;> omega
      · omega
    · exact hsy hs
  have hc2 : (decide (p < lo) || decide (p > x.incarnation.send.max)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨s, sr⟩, hssr, h⟩ := bind_ok_inv h
  have hsv : s = x.incarnation.state ∧ (x.incarnation.state = .SynReceived → sr = true) ∧
      (x.incarnation.state ≠ .SynReceived → sr = false) := by
    cases hx : x.incarnation.state <;> rw [hx] at hssr <;>
      refine ⟨(Prod.mk.inj (ok_inj hssr)).1.symm, fun e => ?_, fun e => ?_⟩ <;>
      first
      | exact (Prod.mk.inj (ok_inj hssr)).2.symm
      | cases e
      | exact absurd rfl e
  obtain ⟨rfl, hsrt, hsrf⟩ := hsv
  try simp only [uncurry_apply_pair] at h
  have hnreset : ¬ ((sr && decide (p ≤ x.incarnation.send.una)) = true) := by
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, -⟩ := hsr hs
      rw [← hpv] at a1
      have : x.incarnation.send.una.val < p.val := a1
      have : p.val ≤ x.incarnation.send.una.val := hc.2
      omega
    · rw [hsrf hs] at hc; exact Bool.false_ne_true hc.1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnreset)] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 : y1.incarnation.recv = x.incarnation.recv ∧
      (y1.incarnation.state = .Established ∨ y1.incarnation.state = .FinWait1 ∨ y1.incarnation.state = .FinWait2) := by
    split at hy1
    · obtain ⟨a, b, c⟩ := ack_of_syn_frame iR iM eR eM _ _ _ _ _ hy1
      refine ⟨a, ?_⟩
      by_cases hs : x.incarnation.state = .SynReceived
      · rcases b hs with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · rw [c hs]
        rcases hst with e | e | e | e
        · exact absurd e hs
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
    · rename_i hnot
      rw [← ok_inj hy1]
      refine ⟨rfl, ?_⟩
      rcases hst with e | e | e | e
      · exfalso
        apply hnot
        obtain ⟨a1, -⟩ := hsr e
        rw [← hpv] at a1
        have hlt : x.incarnation.send.una < p := a1
        simp only [hsrt e, Bool.true_or, Bool.true_and, decide_eq_true_eq]
        exact hlt
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  obtain ⟨off, -, h⟩ := bind_ok_inv h
  obtain ⟨i1, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1, b2⟩, hb2, h⟩ := bind_ok_inv h
  have hs1b : s1 = y1.incarnation.state ∧ b2 = false := by
    rcases f1.2 with e | e | e <;> rw [e] at hb2 ⊢ <;>
      exact ⟨(Prod.mk.inj (ok_inj hb2)).1.symm, (Prod.mk.inj (ok_inj hb2)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hs1b
  have h0gt : ¬ (0#u8 > 0#u8) := by decide
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨s2, b3⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, decide_eq_false h0gt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨e0, b4⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨y0, hy0, h⟩ := bind_ok_inv h
  have hy0f : y0.incarnation.recv = x.incarnation.recv ∧ (y0.incarnation.state = .Established ∨ y0.incarnation.state = .FinWait1 ∨ y0.incarnation.state = .FinWait2) := by
    split at hy0
    · obtain ⟨a, b, -⟩ := handle_ece_frame iR iM eR eM _ _ hy0
      exact ⟨a.trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy0]; exact f1
  refine ack_tail_go iR iM eR eM x sg p _ _ st x1 _ ?_ _ h
  intro y hy
  obtain ⟨a, b⟩ := una_step_frame iR iM eR eM y0 sg p _ _ (b4 && b5) false y hy
  exact ⟨a.trans hy0f.1, by rw [b]; exact hy0f.2⟩

private theorem after_ack_ack_storage (x d : conn.Conn B E) (st : arrive.Step)
    (hst : x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨ x.incarnation.state = .FinWait2)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  simp only [uncurry_apply_pair] at h
  split at h
  · rcases hst with hs | hs | hs <;> simp only [hs] at h
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      rfl
    · obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
      obtain ⟨t0, rfl⟩ := arm_fin_wait_2_result iR iM eR eM _ s0 hs0
      obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        have r1 := arm_idle_ack_storage iR iM eR eM full _ s1 hs1
        have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        exact r1
      · have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        rfl
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      rfl
  · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
    rfl

private theorem una_step_ack_storage (x0 : conn.Conn B E) (sg : arrive.Seg) (p : U64) (c1 : Bool) (c2 : Bool → Bool) (bece new_sack : Bool)
    (y : conn.Conn B E)
    (h : (if c1 = true then
        arrive.Conn.advance_una_inner iR iM eR eM x0 p sg.stamps bece
      else do
        let b5 ← arrive.has sg.flags arrive.FIN
        if c2 b5 = true then arrive.Conn.duplicate iR iM eR eM x0 sg.window bece new_sack else ok x0) = ok y)
    (hfull : full = false → c1 = true → p.val < x0.incarnation.send.max.val) :
    ackReceiveStorage full y = ackReceiveStorage full x0 := by
  split at h
  · rename_i hc1
    exact advance_una_inner_ack_storage iR iM eR eM full _ _ _ _ _ h (fun hf => hfull hf hc1)
  · obtain ⟨b5, -, h⟩ := bind_ok_inv h
    split at h
    · exact duplicate_ack_storage iR iM eR eM full _ _ _ _ _ h
    · rw [← ok_inj h]

/-- ACK advancement and duplicate handling leave receive storage in place. -/
theorem una_step_receive_storage (x : conn.Conn B E) (sg : arrive.Seg) (p : U64)
    (advancing : Bool) (duplicate : Bool → Bool) (ece newSack : Bool) (y : conn.Conn B E)
    (run : (if advancing then
        arrive.Conn.advance_una_inner iR iM eR eM x p sg.stamps ece
      else do
        let fin ← arrive.has sg.flags arrive.FIN
        if duplicate fin then arrive.Conn.duplicate iR iM eR eM x sg.window ece newSack else ok x) = ok y) :
    y.recv_buffer = x.recv_buffer ∧ y.early = x.early :=
  have e := Prod.mk.inj (Prod.mk.inj (una_step_ack_storage iR iM eR eM true x sg p advancing duplicate ece newSack y run
    (fun h => Bool.noConfusion h))).2
  ⟨e.1, (Prod.mk.inj e.2).1⟩

private theorem ack_tail_ack_storage (x0 : conn.Conn B E) (sg : arrive.Seg) (p u w : U64) (st : arrive.Step)
    (x1 : conn.Conn B E) (S1 : Result (conn.Conn B E))
    (hS1 : ∀ y, S1 = ok y → ackReceiveStorage full y = ackReceiveStorage full x0 ∧
      (y.incarnation.state = .Established ∨ y.incarnation.state = .FinWait1 ∨ y.incarnation.state = .FinWait2))
    (c : conn.Conn B E → Bool)
    (h : (do
      let self1 ← S1
      let self2 ←
        if c self1 = true then do
          let i3 ← seq.lift_seq self1.incarnation.recv.next sg.seq
          arrive.Conn.take_window iR iM eR eM
            { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window } i3 u p w
        else ok { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window }
      let self3 ←
        if (self1.incarnation.send.window = 0#u64) || (self2.incarnation.send.window = 0#u64) then
          alive.Conn.zwp_acked iR iM eR eM self2
        else ok self2
      let b3 ← alive.Conn.idle_on iR iM eR eM self3
      let self4 ← if b3 = true then alive.Conn.arm_idle iR iM eR eM self3 else ok self3
      arrive.Conn.after_ack iR iM eR eM self4) = ok (st, x1)) :
    ackReceiveStorage full x1 = ackReceiveStorage full x0 := by
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 := hS1 y1 hy1
  obtain ⟨y2, hy2, h⟩ := bind_ok_inv h
  have f2 : ackReceiveStorage full y2 = ackReceiveStorage full x0 ∧
      (y2.incarnation.state = .Established ∨ y2.incarnation.state = .FinWait1 ∨ y2.incarnation.state = .FinWait2) := by
    split at hy2
    · obtain ⟨i3, -, hy2⟩ := bind_ok_inv hy2
      obtain ⟨-, b, -⟩ := take_window_frame iR iM eR eM _ _ _ _ _ _ hy2
      exact ⟨(take_window_ack_storage iR iM eR eM full _ _ _ _ _ _ hy2).trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy2]; exact f1
  obtain ⟨y3, hy3, h⟩ := bind_ok_inv h
  have f3 : ackReceiveStorage full y3 = ackReceiveStorage full x0 ∧
      (y3.incarnation.state = .Established ∨ y3.incarnation.state = .FinWait1 ∨ y3.incarnation.state = .FinWait2) := by
    split at hy3
    · obtain ⟨-, b, -⟩ := zwp_acked_frame iR iM eR eM _ _ hy3
      exact ⟨(zwp_acked_ack_storage iR iM eR eM full _ _ hy3).trans f2.1, by rw [b]; exact f2.2⟩
    · rw [← ok_inj hy3]; exact f2
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨y4, hy4, h⟩ := bind_ok_inv h
  have f4 : ackReceiveStorage full y4 = ackReceiveStorage full x0 ∧
      (y4.incarnation.state = .Established ∨ y4.incarnation.state = .FinWait1 ∨ y4.incarnation.state = .FinWait2) := by
    split at hy4
    · obtain ⟨-, b, -⟩ := arm_idle_frame iR iM eR eM _ _ hy4
      exact ⟨(arm_idle_ack_storage iR iM eR eM full _ _ hy4).trans f3.1, by rw [b]; exact f3.2⟩
    · rw [← ok_inj hy4]; exact f3
  exact (after_ack_ack_storage iR iM eR eM full _ _ _ f4.2 h).trans f4.1

private theorem arrive_ack_go_ack_storage (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    ackReceiveStorage true x1 = ackReceiveStorage true x := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with at h
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok] at h
  obtain ⟨lo, hlo, hlov⟩ := ack_low_spec x hU2
  rw [hlo, bind_ok] at h
  have hin : lo.val ≤ p.val ∧ p.val ≤ x.incarnation.send.max.val := by
    rw [hpv, hlov]
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, a2⟩ := hsr hs
      refine ⟨?_, a2⟩
      unfold ackLow; split
      · rw [Nat.max_def]; split <;> omega
      · omega
    · exact hsy hs
  have hc2 : (decide (p < lo) || decide (p > x.incarnation.send.max)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨s, sr⟩, hssr, h⟩ := bind_ok_inv h
  have hsv : s = x.incarnation.state ∧ (x.incarnation.state = .SynReceived → sr = true) ∧
      (x.incarnation.state ≠ .SynReceived → sr = false) := by
    cases hx : x.incarnation.state <;> rw [hx] at hssr <;>
      refine ⟨(Prod.mk.inj (ok_inj hssr)).1.symm, fun e => ?_, fun e => ?_⟩ <;>
      first
      | exact (Prod.mk.inj (ok_inj hssr)).2.symm
      | cases e
      | exact absurd rfl e
  obtain ⟨rfl, hsrt, hsrf⟩ := hsv
  try simp only [uncurry_apply_pair] at h
  have hnreset : ¬ ((sr && decide (p ≤ x.incarnation.send.una)) = true) := by
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, -⟩ := hsr hs
      rw [← hpv] at a1
      have : x.incarnation.send.una.val < p.val := a1
      have : p.val ≤ x.incarnation.send.una.val := hc.2
      omega
    · rw [hsrf hs] at hc; exact Bool.false_ne_true hc.1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnreset)] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 : y1.incarnation.recv = x.incarnation.recv ∧
      (y1.incarnation.state = .Established ∨ y1.incarnation.state = .FinWait1 ∨ y1.incarnation.state = .FinWait2) := by
    split at hy1
    · obtain ⟨a, b, c⟩ := ack_of_syn_frame iR iM eR eM _ _ _ _ _ hy1
      refine ⟨a, ?_⟩
      by_cases hs : x.incarnation.state = .SynReceived
      · rcases b hs with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · rw [c hs]
        rcases hst with e | e | e | e
        · exact absurd e hs
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
    · rename_i hnot
      rw [← ok_inj hy1]
      refine ⟨rfl, ?_⟩
      rcases hst with e | e | e | e
      · exfalso
        apply hnot
        obtain ⟨a1, -⟩ := hsr e
        rw [← hpv] at a1
        have hlt : x.incarnation.send.una < p := a1
        simp only [hsrt e, Bool.true_or, Bool.true_and, decide_eq_true_eq]
        exact hlt
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
  have f1e : ackReceiveStorage true y1 = ackReceiveStorage true x := by
    split at hy1
    · exact ack_of_syn_ack_storage iR iM eR eM true _ _ _ _ _ hy1
    · rw [← ok_inj hy1]
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  obtain ⟨off, -, h⟩ := bind_ok_inv h
  obtain ⟨i1, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1, b2⟩, hb2, h⟩ := bind_ok_inv h
  have hs1b : s1 = y1.incarnation.state ∧ b2 = false := by
    rcases f1.2 with e | e | e <;> rw [e] at hb2 ⊢ <;>
      exact ⟨(Prod.mk.inj (ok_inj hb2)).1.symm, (Prod.mk.inj (ok_inj hb2)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hs1b
  have h0gt : ¬ (0#u8 > 0#u8) := by decide
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨s2, b3⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, decide_eq_false h0gt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨e0, b4⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨y0, hy0, h⟩ := bind_ok_inv h
  have hy0f : y0.incarnation.recv = x.incarnation.recv ∧ (y0.incarnation.state = .Established ∨ y0.incarnation.state = .FinWait1 ∨ y0.incarnation.state = .FinWait2) := by
    split at hy0
    · obtain ⟨a, b, -⟩ := handle_ece_frame iR iM eR eM _ _ hy0
      exact ⟨a.trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy0]; exact f1
  have hy0e : ackReceiveStorage true y0 = ackReceiveStorage true x := by
    split at hy0
    · exact (handle_ece_ack_storage iR iM eR eM true _ _ hy0).trans f1e
    · rw [← ok_inj hy0]; exact f1e
  refine ack_tail_ack_storage iR iM eR eM true x sg p _ _ st x1 _ ?_ _ h
  intro y hy
  obtain ⟨-, b⟩ := una_step_frame iR iM eR eM y0 sg p _ _ (b4 && b5) false y hy
  exact ⟨(una_step_ack_storage iR iM eR eM true y0 sg p _ _ (b4 && b5) false y hy
    (fun h => Bool.noConfusion h)).trans hy0e, by rw [b]; exact hy0f.2⟩

theorem arrive_ack_go (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    st = .Go ∧ x1.incarnation.recv = x.incarnation.recv ∧
      (x1.incarnation.state = .Established ∨ x1.incarnation.state = .FinWait1 ∨ x1.incarnation.state = .FinWait2) ∧
      x1.recv_buffer = x.recv_buffer ∧ x1.early = x.early := by
  obtain ⟨go, recv, state⟩ := arrive_ack_go_receive iR iM eR eM x sg st x1 hU2 hst hsr hsy h
  have stores := arrive_ack_go_ack_storage iR iM eR eM x sg st x1 hU2 hst hsr hsy h
  have buffers := (Prod.mk.inj stores).2
  exact ⟨go, recv, state, (Prod.mk.inj buffers).1, (Prod.mk.inj (Prod.mk.inj buffers).2).1⟩

theorem arrive_ack_go_ef (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    x1.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin :=
  (Prod.mk.inj (arrive_ack_go_ack_storage iR iM eR eM x sg st x1 hU2 hst hsr hsy h)).1


private theorem enter_time_wait_ack_storage (x d : conn.Conn B E) (now : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM x now = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold conn.Conn.enter_time_wait at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

private theorem after_ack_go_storage (x d : conn.Conn B E)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  simp only [uncurry_apply_pair] at h
  split at h
  · cases hs : x.incarnation.state <;> simp only [hs] at h
    all_goals try
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      rfl
    · obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
      obtain ⟨t0, rfl⟩ := arm_fin_wait_2_result iR iM eR eM _ s0 hs0
      obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨d1, run, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have storage := arm_idle_ack_storage iR iM eR eM full _ _ run
        exact storage
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        rfl
    · obtain ⟨d1, run, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      have storage := enter_time_wait_ack_storage iR iM eR eM full _ _ _ run
      exact storage
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact arrive.Step.noConfusion (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    rfl

/-- The SACK blocks' loop hands back the sender's record it was given. -/
private theorem ingest_sack_loop_send
    (s s' : conn.Sending) (r r' : assemble.Runs E)
    (a : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspectNew : Bool)
    (limit : Usize) (last : U64) (covered learned covered' learned' : Bool) (i : Usize)
    (fuel : Nat) (hfuel : limit.val - i.val ≤ fuel)
    (h : arrive.Conn.ingest_sack_blocks_loop eR eM s r a inspectNew limit last
      covered i learned = ok (s', r', covered', learned')) :
    s' = s := by
  induction fuel generalizing r covered learned i with
  | zero =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    have hge : ¬ (i < limit) := fun hlt => by
      have : i.val < limit.val := hlt
      omega
    simp only [hge, ↓reduceIte] at h
    exact (Prod.mk.inj (ok_inj h)).1.symm
  | succ fuel ih =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    split at h
    · rename_i hlt
      have hltv : i.val < limit.val := hlt
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      exact ih _ _ _ _ (by omega) h
    · exact (Prod.mk.inj (ok_inj h)).1.symm

private theorem ingest_sack_ack_storage (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (inspect b : Bool)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack len inspect = ok (b, d)) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s', _, _, _⟩, loop, h⟩ := bind_ok_inv h
  obtain rfl := ingest_sack_loop_send _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ limit.val (Nat.sub_le _ _) loop
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨mid, run, h⟩ := bind_ok_inv h
  have midStorage : ackReceiveStorage full mid = ackReceiveStorage full x := by
    split at run
    · obtain ⟨_, rfl⟩ := ep_round_check_result iR iM eR eM _ _ _ run
      rfl
    · rw [← ok_inj run]
  obtain ⟨_, refresh, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
  exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ refresh).trans midStorage

/-- The ECN update on entry into SACK recovery. -/
def sackEntryEcn (negotiated : conn.Ecn) (ecn : conn.EcnState) (next : U64) : conn.EcnState :=
  match negotiated with
  | .Off => ecn
  | .On => { ecn with cwr_owed := true, reduced_until := next }

/-- Normalize the translated enum read before refreshing the entry's cold mask. -/
theorem sack_entry_refresh (row : conn.Conn B E) (next una : U64) :
    (do
      let (e, on) ← match row.incarnation.agreed.ecn with
        | conn.Ecn.Off => ok (conn.Ecn.Off, false)
        | conn.Ecn.On => ok (conn.Ecn.On, true)
      let es ← if on then ok { row.incarnation.ecn with cwr_owed := true, reduced_until := next }
        else ok row.incarnation.ecn
      conn.Conn.refresh_cold_mask iR iM eR eM
        { row with
          incarnation.resend := conn.Resend.First,
          incarnation.agreed := { row.incarnation.agreed with ecn := e },
          incarnation.ecn := es,
          incarnation.send_cold := { row.incarnation.send_cold with rxt := una } }) =
    conn.Conn.refresh_cold_mask iR iM eR eM
      { row with
        incarnation.resend := conn.Resend.First,
        incarnation.ecn := sackEntryEcn row.incarnation.agreed.ecn row.incarnation.ecn next,
        incarnation.send_cold := { row.incarnation.send_cold with rxt := una } } := by
  have agree (e : conn.Ecn) (mode : row.incarnation.agreed.ecn = e) :
      { row.incarnation.agreed with ecn := e } = row.incarnation.agreed := by rw [← mode]
  cases mode : row.incarnation.agreed.ecn <;>
    simp only [mode, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      agree _ mode, sackEntryEcn]

private theorem enter_sack_ack_storage (x d : conn.Conn B E) (ece ended : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]
    · split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨capped, capRun, h⟩ := bind_ok_inv h
          have capStorage : ackReceiveStorage full capped = ackReceiveStorage full x := by
            unfold arrive.Conn.cap_successive_loss at capRun
            split at capRun
            · rw [← ok_inj capRun]
            · iterate 3 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
              obtain ⟨⟨_, _⟩, _, capRun⟩ := bind_ok_inv capRun
              simp only [uncurry_apply_pair] at capRun
              iterate 2 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
              rw [← ok_inj capRun]
          obtain ⟨limited, limitRun, h⟩ := bind_ok_inv h
          have limitStorage : ackReceiveStorage full limited = ackReceiveStorage full x := by
            split at limitRun
            · obtain ⟨_, _, limitRun⟩ := bind_ok_inv limitRun
              rw [← ok_inj limitRun]; exact capStorage
            · rw [← ok_inj limitRun]; exact capStorage
          obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
          have clearStorage : ackReceiveStorage full cleared = ackReceiveStorage full x := by
            unfold conn.Conn.clear_limited_transmit at clearRun
            simp only [lift, bind_ok] at clearRun
            split at clearRun <;> rw [← ok_inj clearRun] <;> exact limitStorage
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨budget, budgetRun, h⟩ := bind_ok_inv h
          replace h := (sack_entry_refresh iR iM eR eM budget x.incarnation.send.max x.incarnation.send.una).symm.trans h
          exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h).trans
            ((init_recovery_budget_ack_storage iR iM eR eM full _ _ _ _ _ budgetRun).trans clearStorage)
  · rw [← ok_inj h]


private theorem accept_ack_go_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (ack : U64)
    (h : arrive.Conn.accept_ack iR iM eR eM x seg sack len ack = ok (.Go, d))
    (hfull : full = false → ack.val < x.incarnation.send.max.val) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    rfl
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨recorded, learned⟩, recordedRun, h⟩ := bind_ok_inv h
    have recordedStorage : ackReceiveStorage full recorded = ackReceiveStorage full x := by
      split at recordedRun
      · obtain ⟨⟨_, _⟩, ingestRun, recordedRun⟩ := bind_ok_inv recordedRun
        simp only [uncurry_apply_pair] at recordedRun
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        have storage := ingest_sack_ack_storage iR iM eR eM full _ _ _ _ _ _ ingestRun
        exact storage
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        rfl
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨eceRow, eceRun, h⟩ := bind_ok_inv h
    have eceStorage : ackReceiveStorage full eceRow = ackReceiveStorage full x := by
      split at eceRun
      · exact (handle_ece_ack_storage iR iM eR eM full _ _ eceRun).trans recordedStorage
      · rw [← ok_inj eceRun]; exact recordedStorage
    obtain ⟨advanced, advanceRun, h⟩ := bind_ok_inv h
    have advanceStorage : ackReceiveStorage full advanced = ackReceiveStorage full x :=
      (una_step_ack_storage iR iM eR eM full eceRow seg ack _ _ _ learned advanced advanceRun
        (fun hf _ => by
          have hm : eceRow.incarnation.send.max = x.incarnation.send.max :=
            congrArg (fun t => t.2.2.2.2.2.2.1) eceStorage
          rw [hm]
          exact hfull hf)).trans eceStorage
    obtain ⟨entered, enterRun, h⟩ := bind_ok_inv h
    have enterStorage : ackReceiveStorage full entered = ackReceiveStorage full x := by
      split at enterRun
      · split at enterRun
        · split at enterRun
          · exact (enter_sack_ack_storage iR iM eR eM full _ _ _ _ enterRun).trans advanceStorage
          · rw [← ok_inj enterRun]; exact advanceStorage
        · rw [← ok_inj enterRun]; exact advanceStorage
      · rw [← ok_inj enterRun]; exact advanceStorage
    obtain ⟨window, windowRun, h⟩ := bind_ok_inv h
    have windowStorage : ackReceiveStorage full window = ackReceiveStorage full x := by
      split at windowRun
      · obtain ⟨_, _, windowRun⟩ := bind_ok_inv windowRun
        exact (take_window_ack_storage iR iM eR eM full _ _ _ _ _ _ windowRun).trans enterStorage
      · rw [← ok_inj windowRun]; exact enterStorage
    obtain ⟨probe, probeRun, h⟩ := bind_ok_inv h
    have probeStorage : ackReceiveStorage full probe = ackReceiveStorage full x := by
      split at probeRun
      · exact (zwp_acked_ack_storage iR iM eR eM full _ _ probeRun).trans windowStorage
      · rw [← ok_inj probeRun]; exact windowStorage
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨idle, idleRun, h⟩ := bind_ok_inv h
    have idleStorage : ackReceiveStorage full idle = ackReceiveStorage full x := by
      split at idleRun
      · exact (arm_idle_ack_storage iR iM eR eM full _ _ idleRun).trans probeStorage
      · rw [← ok_inj idleRun]; exact probeStorage
    exact (after_ack_go_storage iR iM eR eM full _ _ h).trans idleStorage

private theorem arrive_ack_with_go_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d))
    (hfull : full = false → ∀ ack, seq.lift_seq x.incarnation.send.una seg.ack = ok ack →
      ack.val < x.incarnation.send.max.val) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.arrive_ack_with at h
  obtain ⟨ack, hackRun, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h <;> exact arrive.Step.noConfusion (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · exact arrive.Step.noConfusion (Prod.mk.inj (ok_inj h)).1
    · obtain ⟨opened, openedRun, h⟩ := bind_ok_inv h
      have openedStorage : ackReceiveStorage full opened = ackReceiveStorage full x := by
        split at openedRun
        · have storage := ack_of_syn_ack_storage iR iM eR eM full _ _ _ _ _ openedRun
          exact storage
        · rw [← ok_inj openedRun]
      exact (accept_ack_go_storage iR iM eR eM full _ _ seg sack len ack h (fun hf => by
        have hm : opened.incarnation.send.max = x.incarnation.send.max :=
          congrArg (fun t => t.2.2.2.2.2.2.1) openedStorage
        rw [hm]
        exact hfull hf ack hackRun)).trans openedStorage

/-- The accepted ACK path preserves the backing receive ring and early runs,
including when the ACK completes the local close and enters TIME-WAIT. -/
theorem arrive_ack_with_go_receive_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.recv_buffer = x.recv_buffer ∧ d.early = x.early :=
  have e := Prod.mk.inj (Prod.mk.inj (arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h))).2
  ⟨e.1, (Prod.mk.inj e.2).1⟩

/-- An accepted ACK also leaves the position of a kept receive FIN unchanged. -/
theorem arrive_ack_with_go_early_fin (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin :=
  (Prod.mk.inj (arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h))).1

/-- **What the accepted ACK keeps of the sender's records** (a `Go` step: LAST-ACK's close,
which clears the hand-off, returns `Drop`). Nothing on the ACK path writes the first-segment
hand-off, the timer-resent end (only `output.rs` writes them), our FIN or SND.MAX; the largest flight
segment is cleared only by an ACK of everything sent (`advance_una_inner`, `ack >= SND.MAX`),
so an ACK below SND.MAX keeps it. -/
theorem arrive_ack_with_go_sender_kept (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.incarnation.retrans.first_handoff = x.incarnation.retrans.first_handoff ∧
      d.incarnation.send_cold.timer_resent_end = x.incarnation.send_cold.timer_resent_end ∧
      d.incarnation.send.fin = x.incarnation.send.fin ∧
      d.incarnation.send.max = x.incarnation.send.max ∧
      (∀ ack, seq.lift_seq x.incarnation.send.una seg.ack = ok ack →
        ack.val < x.incarnation.send.max.val →
        d.incarnation.send_cold.largest_flight_segment =
          x.incarnation.send_cold.largest_flight_segment) := by
  have kept := arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h)
  refine ⟨congrArg (fun t => t.2.2.2.1.1) kept, congrArg (fun t => t.2.2.2.2.1) kept,
    congrArg (fun t => t.2.2.2.2.2.1) kept, congrArg (fun t => t.2.2.2.2.2.2.1) kept,
    fun ack lifted below => ?_⟩
  have largest := arrive_ack_with_go_storage iR iM eR eM false x d seg sack len h
    (fun _ ack' lifted' => by
      rw [lifted] at lifted'
      rw [← ok_inj lifted']
      exact below)
  exact congrArg (fun t => t.2.2.2.2.2.2.2) largest

/-- **An accepted ACK keeps the recorded persist probe** (`retrans.probe_at`, a `Go` step).
Only `sent_zwp` (`output.rs`) writes it; every step of the ACK path (`ack_of_syn`, `accept_ack`
with its SACK, ECE, `advance_una_inner`, duplicate, window, zero-window and idle steps,
`after_ack`) leaves it as it was, also when SND.UNA moves past it. -/
theorem arrive_ack_with_go_probe_at (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at :=
  congrArg (fun t => t.2.2.2.1.2) (arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h))

#print axioms arrive_ack_with_go_sender_kept

#print axioms arrive_ack_with_go_early_fin

#print axioms arrive_ack_with_go_receive_storage

end ackcheck

/-! ## In-order text -/

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `Ring::write` takes as much as the room holds. -/
theorem ring_write_count (r r' : ring.Ring B) (data : Slice U8) (taken : Usize)
    (h : ring.Ring.write iR iM r data = ok (taken, r')) :
    ∃ st, iR.as_ref r.storage = ok st ∧
      taken.val = (if st.length = 0 then 0 else min data.length (st.length - r.len.val)) := by
  unfold ring.Ring.write at h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  refine ⟨st, hst, ?_⟩
  dsimp only at h
  split at h
  · rename_i h0
    have e := ok_inj h
    simp only [Prod.mk.injEq] at e
    rw [← e.1]
    have : st.length = 0 := by
      have := congrArg (fun x : Usize => x.val) h0; simpa using this
    simp [this]
  · rename_i h0
    have hne : st.length ≠ 0 := by
      intro e; apply h0; apply UScalar.eq_of_val_eq; simpa using e
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    obtain ⟨hle, hrv⟩ := sub_ok _ _ _ hroom
    obtain ⟨count, hcount, h⟩ := bind_ok_inv h
    have hcv : count.val = min data.length (st.length - r.len.val) := by
      split at hcount
      · rename_i hlt; rw [← ok_inj hcount]
        have : data.len.val < room.val := by scalar_tac
        simp only [Slice.len_val] at this hrv
        rw [Slice.len_val]; omega
      · rename_i hlt; rw [← ok_inj hcount]
        have : ¬ data.len.val < room.val := by scalar_tac
        simp only [Slice.len_val] at this hrv
        omega
    iterate 11 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    have e := ok_inj h
    simp only [Prod.mk.injEq] at e
    rw [← e.1, hcv]
    simp [hne]

theorem usize_lt (i : Usize) : i.val < 2 ^ 64 := by
  have h := i.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    apply Nat.pow_le_pow_right (by norm_num)
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e
    · rw [e]; norm_num
    · rw [e]
  exact lt_of_lt_of_le h this

theorem min64_val (a b v : U64) (h : seq.min64 a b = ok v) : v.val = min a.val b.val := by
  unfold seq.min64 at h
  split at h <;> (rw [← ok_inj h]; rename_i hh; scalar_tac)

theorem room_val (x : conn.Conn B E) (v : U64) (h : conn.Conn.room iR iM eR eM x = ok v) :
    ∃ st, iR.as_ref x.recv_buffer.storage = ok st ∧
      v.val = st.length - x.recv_buffer.len.val ∧ x.recv_buffer.len.val ≤ st.length := by
  unfold conn.Conn.room ring.Ring.room at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, hi⟩ := bind_ok_inv hi
  obtain ⟨hle, hv⟩ := sub_ok _ _ _ hi
  refine ⟨st, hst, ?_, by simpa using hle⟩
  rw [← ok_inj h, UScalar.cast_val_eq, hv]
  simp only [Slice.len_val, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have hb : i.val < 2 ^ 64 := usize_lt i
  simp only [Slice.len_val] at hv
  omega

theorem index_range_len (bytes s : Slice U8) (a b : Usize)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      { start := a, «end» := b } = ok s) :
    s.length = b.val - a.val ∧ a.val ≤ b.val ∧ b.val ≤ bytes.length := by
  have h' := h
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
  split at h'
  · rename_i hc
    obtain ⟨hab, hb⟩ := hc
    have hab' : a.val ≤ b.val := by scalar_tac
    have hb' : b.val ≤ bytes.length := by scalar_tac
    obtain ⟨s1, hs1, _, hl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } bytes
        hab hb)
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice] at h
    rw [h] at hs1
    rw [ok_inj hs1, hl]
    exact ⟨rfl, hab', hb'⟩
  · simp at h'

theorem text_taken_frame (y d : conn.Conn B E) (h : arrive.Conn.text_taken iR iM eR eM y = ok d) :
    d.incarnation.recv.next = y.incarnation.recv.next ∧ d.incarnation.recv.fin = y.incarnation.recv.fin ∧ d.incarnation.recv.edge = y.incarnation.recv.edge ∧ d.incarnation.state = y.incarnation.state := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem bind_ok_inv_pair {α β γ : Type} {m : Result (α × β)} {f : α → β → Result γ} {z : γ}
    (h : (do let (a, b) ← m; f a b) = ok z) :
    ∃ a b, m = ok (a, b) ∧ f a b = ok z := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_ok_inv h
  exact ⟨a, b, hm, hf⟩

theorem write_uncovered_frame (y d : conn.Conn B E) (start_pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM y start_pos data = ok d) :
    d.incarnation.recv.next = y.incarnation.recv.next ∧ d.early = y.early ∧
    d.incarnation.recv.fin = y.incarnation.recv.fin ∧ d.incarnation.recv.edge = y.incarnation.recv.edge ∧ d.incarnation.state = y.incarnation.state := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, _, h⟩ := bind_ok_inv_pair h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem write_uncovered_recv_cold (y d : conn.Conn B E) (start_pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM y start_pos data = ok d) :
    d.incarnation.recv_cold = y.incarnation.recv_cold := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, _, h⟩ := bind_ok_inv_pair h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
  · rw [← ok_inj h]

theorem enter_time_wait_recv (y d : conn.Conn B E) (now : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM y now = ok d) : d.incarnation.recv = y.incarnation.recv ∧ d.incarnation.state = .TimeWait := by
  unfold conn.Conn.enter_time_wait at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem arrive_fin_next (y d : conn.Conn B E) (h : arrive.Conn.arrive_fin iR iM eR eM y = ok d) :
    d.incarnation.recv.next.val = y.incarnation.recv.next.val + (if y.incarnation.recv.fin then 0 else 1) ∧
      (y.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived) := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · rename_i hf
    obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
    have hs_eq : s = y.incarnation.state := by
      cases hst : y.incarnation.state <;> simp only [hst] at hsb <;> exact (Prod.mk.inj (ok_inj hsb)).1.symm
    subst hs_eq
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
      obtain ⟨r1, r2⟩ := enter_time_wait_recv iR iM eR eM _ _ _ hd1
      rw [← ok_inj h]; simp only [hf, ↓reduceIte, Nat.add_zero]
      exact ⟨by rw [r1], fun _ => by rw [r2]; simp⟩
    · rw [← ok_inj h]; simp [hf]
  · rename_i hf
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := add_ok _ _ _ hi
    obtain ⟨r_clr, -, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨rf_recv, rf_state, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hself1
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [rf_state] at h
    cases hst : y.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact ⟨by simp only [rf_recv]; rw [hiv]; rfl, fun hn => by simp [rf_state, hst] at hn ⊢⟩)
      | (obtain ⟨r1, r2⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
         exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩)
      | (obtain ⟨b, _, h⟩ := bind_ok_inv h
         split at h
         · obtain ⟨r1, r2, -⟩ := arm_idle_frame iR iM eR eM _ d h
           exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩
         · rw [← ok_inj h]; exact ⟨by simp only [rf_recv]; rw [hiv]; rfl, fun _ => by simp⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · obtain ⟨r1, r2⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
           exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩
         · obtain ⟨b, _, h⟩ := bind_ok_inv h
           split at h
           · obtain ⟨r1, r2, -⟩ := arm_idle_frame iR iM eR eM _ d h
             exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩
           · rw [← ok_inj h]; exact ⟨by simp only [rf_recv]; rw [hiv]; rfl, fun _ => by simp⟩)

/-- `arrive_fin` leaves the FIN taken and the right window edge in place. -/
theorem arrive_fin_fin_edge (y d : conn.Conn B E)
    (h : arrive.Conn.arrive_fin iR iM eR eM y = ok d) :
    d.incarnation.recv.fin = true ∧ d.incarnation.recv.edge = y.incarnation.recv.edge := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · rename_i hf
    obtain ⟨⟨s, b⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
      obtain ⟨r1, -⟩ := enter_time_wait_recv iR iM eR eM _ _ _ hd1
      rw [← ok_inj h]; exact ⟨by simp [r1, hf], by simp [r1]⟩
    · rw [← ok_inj h]; exact ⟨hf, rfl⟩
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨r_clr, -, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨rf_recv, rf_state, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hself1
    rw [rf_state] at h
    cases hst : y.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)
      | (obtain ⟨r1, -⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
         rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)
      | (obtain ⟨b, _, h⟩ := bind_ok_inv h
         split at h
         · obtain ⟨r1, -, -⟩ := arm_idle_frame iR iM eR eM _ d h
           rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩
         · rw [← ok_inj h]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · obtain ⟨r1, -⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
           rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩
         · obtain ⟨b, _, h⟩ := bind_ok_inv h
           split at h
           · obtain ⟨r1, -, -⟩ := arm_idle_frame iR iM eR eM _ d h
             rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩
           · rw [← ok_inj h]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)

/-- What `join_early_held` does to RCV.NXT, the FIN and the state: RCV.NXT
moves over the early text it reaches (`Runs::reached`), and when it then
ends at a FIN kept ahead of it inside the window, the FIN is taken (RFC 9293
section 3.10.7.4, SHLD-31). -/
theorem join_early_held_val (y d : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM y = ok d) :
    ∃ en : U64, (∃ r, assemble.Runs.reached eR eM y.early y.incarnation.recv.next = ok (en, r)) ∧
      d.incarnation.recv.edge = y.incarnation.recv.edge ∧
      (y.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived) ∧
      (¬ (en = y.incarnation.recv_cold.early_fin ∧ en.val < y.incarnation.recv.edge.val) →
        d.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val ∧ d.incarnation.recv.fin = y.incarnation.recv.fin ∧ d.incarnation.state = y.incarnation.state) ∧
      (en = y.incarnation.recv_cold.early_fin ∧ en.val < y.incarnation.recv.edge.val →
        d.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val + (if y.incarnation.recv.fin then 0 else 1) ∧
          d.incarnation.recv.fin = true) := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨en, e⟩, he, h⟩ := bind_ok_inv h
  refine ⟨en, ⟨e, he⟩, ?_⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1f : s1.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val ∧ s1.incarnation.recv.fin = y.incarnation.recv.fin ∧
      s1.incarnation.recv.edge = y.incarnation.recv.edge ∧ s1.incarnation.state = y.incarnation.state ∧ s1.incarnation.recv_cold = y.incarnation.recv_cold := by
    split at hs1
    · rename_i hgt
      have hlt : y.incarnation.recv.next.val < en.val := by scalar_tac
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨m, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ s1 hs1
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      change en.val = max en.val y.incarnation.recv.next.val
      omega
    · rename_i hgt
      have hle : ¬ y.incarnation.recv.next.val < en.val := by scalar_tac
      obtain rfl := ok_inj hs1
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      change y.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val
      omega
  obtain ⟨n1, f1, e1, st1, rc1⟩ := hs1f
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [rc1, e1] at hc
    have hn := arrive_fin_next iR iM eR eM _ _ h
    have hf := arrive_fin_fin_edge iR iM eR eM _ _ h
    refine ⟨hf.2.trans e1, fun hs => hn.2 (by rw [st1]; exact hs),
      fun hno => absurd ⟨hc.1, hc.2⟩ hno, fun _ => ⟨?_, hf.1⟩⟩
    rw [hn.1, n1, f1]
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
    rw [rc1, e1] at hc
    obtain rfl := ok_inj h
    refine ⟨e1, fun hs => by rw [st1]; exact hs, fun _ => ⟨n1, f1, st1⟩, fun hk => ?_⟩
    exact absurd hk.2 (hc hk.1)

private theorem enter_time_wait_ack_owed (y d : conn.Conn B E) (now : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM y now = ok d) : d.incarnation.ack_owed = y.incarnation.ack_owed := by
  unfold conn.Conn.enter_time_wait at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

private theorem arm_idle_ack_owed (x d : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM x = ok d) : d.incarnation.ack_owed = x.incarnation.ack_owed := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

/-- `arrive_fin` owes an ACK of the FIN. -/
theorem arrive_fin_ack_owed (y d : conn.Conn B E)
    (h : arrive.Conn.arrive_fin iR iM eR eM y = ok d) : d.incarnation.ack_owed = true := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨d1, -, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
    · rw [← ok_inj h]
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨r_clr, -, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨rf_recv, rf_state, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hself1
    rw [rf_state] at h
    cases hst : y.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h])
      | (rw [enter_time_wait_ack_owed iR iM eR eM _ _ _ h])
      | (obtain ⟨b, _, h⟩ := bind_ok_inv h
         split at h
         · rw [arm_idle_ack_owed iR iM eR eM _ d h]
         · rw [← ok_inj h])
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · rw [enter_time_wait_ack_owed iR iM eR eM _ _ _ h]
         · obtain ⟨b, _, h⟩ := bind_ok_inv h
           split at h
           · rw [arm_idle_ack_owed iR iM eR eM _ d h]
           · rw [← ok_inj h])

/-- RFC 5681 section 4.2: "A TCP receiver SHOULD send an immediate ACK when
the incoming segment fills in all or part of a gap in the sequence space."
`join_early_held` runs when text is taken at RCV.NXT while early text is
held past it (a gap is open), and it owes an ACK at once (`ack_owed`),
whether or not the text reaches the first early run. -/
theorem join_early_held_ack_owed (y d : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM y = ok d) : d.incarnation.ack_owed = true := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨en, e⟩, he, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1a : s1.ack_owed = true := by
    split at hs1
    · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ s1 hs1
      rfl
    · rw [← ok_inj hs1]
  split at h
  · exact arrive_fin_ack_owed iR iM eR eM _ d h
  · rw [← ok_inj h]; exact hs1a

theorem cast_u64_usize (x : U64) (h : x.val < 4294967296) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  omega

theorem cast_usize_u64 (x : Usize) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (usize_lt x)

/-- The octets `take_text` takes from RCV.NXT out of `offered` past it: as
many as RCV.WND and the buffer's `room` hold and, while early text is held,
no further than a FIN kept ahead of RCV.NXT (RFC 9293 section 3.10.7.4:
text after the FIN cannot extend the stream). -/
def takenCount (x : conn.Conn B E) (offered room : Nat) : Nat :=
  min (min (min offered (x.incarnation.recv.edge.val - x.incarnation.recv.next.val)) room)
    (if x.early.len ≠ 0#usize ∧ x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
     then x.incarnation.recv_cold.early_fin.val - x.incarnation.recv.next.val else offered)

theorem fin_room_val (x : conn.Conn B E) (v : U64)
    (h : arrive.Conn.fin_room iR iM eR eM x = ok v) :
    v.val = if x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
      then x.incarnation.recv_cold.early_fin.val - x.incarnation.recv.next.val else 18446744073709551615 := by
  unfold arrive.Conn.fin_room at h
  split at h
  · rename_i hge
    have hle : x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hge
    rw [ite_eq_left hle]
    exact (sub_ok _ _ _ h).2
  · rename_i hlt
    have hnle : ¬ x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hlt
    rw [ite_eq_right hnle, ← ok_inj h]
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]

theorem takenCount_congr (x y : conn.Conn B E) (a b : Nat)
    (h1 : x.incarnation.recv.edge = y.incarnation.recv.edge) (h2 : x.incarnation.recv.next = y.incarnation.recv.next)
    (h3 : x.early.len = y.early.len) (h4 : x.incarnation.recv_cold.early_fin = y.incarnation.recv_cold.early_fin) :
    takenCount x a b = takenCount y a b := by
  unfold takenCount; rw [h1, h2, h3, h4]

/-- The text of a segment at or before RCV.NXT, with octets past it: as
many as the window, the buffer's room and a FIN kept ahead of RCV.NXT allow
are taken (`takenCount`), RCV.NXT moves on by them and over the early text
they reach, and by one more when it then ends at the kept FIN inside the
window, which is taken (RFC 9293 section 3.10.7.4, SHLD-31); the text was
all taken exactly when as many were taken as were offered. -/
theorem take_text_inorder (x d : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (position : U64) (whole : Bool)
    (hpos : position.val ≤ x.incarnation.recv.next.val)
    (hsk : x.incarnation.recv.next.val - position.val < sg.text.val) (htext : sg.text.val < 65536)
    (h : arrive.Conn.take_text iR iM eR eM x sg bytes position = ok (whole, d)) :
    ∃ st, iR.as_ref x.recv_buffer.storage = ok st ∧
      ∀ y : U64, y.val = x.incarnation.recv.next.val + takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) →
      let finHere := (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
        takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val) ∧
        y.val < x.incarnation.recv.edge.val
      ∃ en : U64, (x.early.len = 0#usize ∨ finHere → en = y) ∧
        (x.early.len ≠ 0#usize → ¬ finHere →
          ∃ r, assemble.Runs.reached eR eM x.early y = ok (en, r)) ∧
        d.incarnation.recv.next.val = max en.val y.val +
          (if (x.early.len ≠ 0#usize ∧ ¬ finHere ∧
              en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val) ∧ x.incarnation.recv.fin = false
            then 1 else 0) ∧
        (¬ (x.early.len ≠ 0#usize ∧ ¬ finHere ∧
            en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val) →
          d.incarnation.recv.fin = x.incarnation.recv.fin ∧ d.incarnation.state = x.incarnation.state) ∧
        ((x.early.len ≠ 0#usize ∧ ¬ finHere ∧
            en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val) → d.incarnation.recv.fin = true) ∧
        d.incarnation.recv.edge = x.incarnation.recv.edge ∧ (x.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived) ∧
        whole = decide (takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val)) := by
  unfold arrive.Conn.take_text at h
  have hp : ¬ position > x.incarnation.recv.next := by scalar_tac
  simp only [hp, ↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨-, hiv⟩ := sub_ok _ _ _ hi
  obtain ⟨skip, hskip, h⟩ := bind_ok_inv h
  have hskv : skip.val = x.incarnation.recv.next.val - position.val := by
    rw [← ok_inj hskip, cast_u64_usize _ (by omega), hiv]
  have hs2 : ¬ skip ≥ sg.text := by scalar_tac
  simp only [hs2, ↓reduceIte] at h
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  obtain ⟨w', hw', hwv⟩ := receive_window_eq iR iM eR eM x
  rw [hw] at hw'
  have e1 := ok_inj hw'
  subst e1
  obtain ⟨off, hoff, h⟩ := bind_ok_inv h
  obtain ⟨-, hoffv⟩ := sub_ok _ _ _ hoff
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v : i1.val = off.val := by rw [← ok_inj hi1, cast_usize_u64]
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2v := min64_val _ _ _ hi2
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, hi3v, hlen⟩ := room_val iR iM eR eM _ _ hi3
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  have hi4v := min64_val _ _ _ hi4
  obtain ⟨count, hcount, h⟩ := bind_ok_inv h
  have hcv : count.val = i4.val := by
    rw [← ok_inj hcount, cast_u64_usize _ (by omega)]
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  obtain ⟨self1, taken, hbr, h⟩ := bind_ok_inv_pair h
  obtain ⟨y2, hy2, h_end⟩ := bind_ok_inv h
  obtain ⟨t1, t2, t3, t4⟩ := text_taken_frame iR iM eR eM _ _ hy2
  have hW : count.val = min (min (sg.text.val - (x.incarnation.recv.next.val - position.val))
      (x.incarnation.recv.edge.val - x.incarnation.recv.next.val)) (st.length - x.recv_buffer.len.val) := by
    rw [hcv, hi4v, hi2v, hi1v, hoffv, hskv, hwv, hi3v]
  split at hbr
  · rename_i he0
    have hn : count.val = takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) := by
      rw [hW]; unfold takenCount
      rw [ite_eq_right (fun hc => hc.1 he0)]
      omega
    obtain ⟨i5, hi5, hbr⟩ := bind_ok_inv hbr
    obtain ⟨sl, hsl, hbr⟩ := bind_ok_inv hbr
    obtain ⟨hsll, -, -⟩ := index_range_len _ _ _ _ hsl
    rw [add_ok _ _ _ hi5] at hsll
    obtain ⟨⟨n, r⟩, hwr, hbr⟩ := bind_ok_inv hbr
    obtain ⟨st', hst', htk⟩ := ring_write_count iR iM _ _ _ _ hwr
    rw [hst] at hst'
    have e2 := ok_inj hst'
    subst e2
    have htkv : n.val = count.val := by
      rw [htk]
      split
      · rename_i h0; rw [hcv, hi4v, hi3v, h0]; simp
      · rw [hsll]; omega
    obtain ⟨i6, hi6, hbr⟩ := bind_ok_inv hbr
    obtain ⟨i7, hi7, hbr⟩ := bind_ok_inv hbr
    have hi7v : i7.val = x.incarnation.recv.next.val + count.val := by
      rw [add_ok _ _ _ hi7, ← ok_inj hi6, cast_usize_u64, htkv]
    obtain ⟨hs1, htk_eq⟩ := Prod.mk.inj (ok_inj hbr)
    subst hs1; subst htk_eq
    refine ⟨st, hst, fun y hy => ⟨y, fun _ => rfl, fun hne _ => absurd he0 hne, ?_, fun _ => ⟨?_, ?_⟩,
      fun hj => absurd he0 hj.1, ?_, fun hs => ?_, ?_⟩⟩
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t1]
      simp only [he0, ne_eq, eq_self_iff_true, not_true_eq_false, false_and,
        ↓reduceIte, Nat.add_zero, max_self]
      rw [hi7v, hn, ← hy]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t2]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t3]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4]; exact hs
    · rw [← (Prod.mk.inj (ok_inj h_end)).1, ← hn]
      simp only [decide_eq_decide]
      constructor
      · intro he; have := congrArg (fun z : Usize => z.val) he; omega
      · intro he; apply UScalar.eq_of_val_eq; omega
  · rename_i hne0
    obtain ⟨c64, hc64, hbr⟩ := bind_ok_inv hbr
    have hc64v : c64.val = count.val := by rw [← ok_inj hc64, cast_usize_u64]
    obtain ⟨frm, hfrm, hbr⟩ := bind_ok_inv hbr
    have hfrmv := fin_room_val iR iM eR eM x frm hfrm
    obtain ⟨cm, hcm, hbr⟩ := bind_ok_inv hbr
    have hcmv := min64_val _ _ _ hcm
    obtain ⟨count1, hcount1, hbr⟩ := bind_ok_inv hbr
    have hc1v : count1.val = cm.val := by
      rw [← ok_inj hcount1, cast_u64_usize _ (by omega)]
    have hn : count1.val = takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) := by
      rw [hc1v, hcmv, hc64v, hW]
      unfold takenCount
      by_cases hle : x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
      · rw [hfrmv, ite_eq_left hle, ite_eq_left ⟨hne0, hle⟩]
      · rw [hfrmv, ite_eq_right hle, ite_eq_right (fun hc => hle hc.2)]
        omega
    obtain ⟨i5, hi5, hbr⟩ := bind_ok_inv hbr
    obtain ⟨sl, hsl, hbr⟩ := bind_ok_inv hbr
    obtain ⟨s2, hs2w, hbr⟩ := bind_ok_inv hbr
    obtain ⟨w1, w2, w3, w4, w5⟩ := write_uncovered_frame iR iM eR eM _ _ _ _ hs2w
    obtain ⟨r, hr, hbr⟩ := bind_ok_inv hbr
    obtain ⟨i6, hi6, hbr⟩ := bind_ok_inv hbr
    obtain ⟨i7, hi7, hbr⟩ := bind_ok_inv hbr
    have hi7v : i7.val = x.incarnation.recv.next.val + count1.val := by
      rw [add_ok _ _ _ hi7, w1, ← ok_inj hi6, cast_usize_u64]
    obtain ⟨bf, hbf, hbr⟩ := bind_ok_inv hbr
    have hbf_eq : bf = (TcpProtoSpec.Flags.ofNat sg.flags.val).fin := by
      rw [has_fin] at hbf; exact (ok_inj hbf).symm
    obtain ⟨s3, hs3, hbr⟩ := bind_ok_inv hbr
    obtain ⟨hs1, htk_eq⟩ := Prod.mk.inj (ok_inj hbr)
    subst hs1; subst htk_eq
    have hwhole_eq : decide (count1 = off) =
        decide (takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val)) := by
      rw [← hn]
      simp only [decide_eq_decide]
      constructor
      · intro he; have := congrArg (fun z : Usize => z.val) he; omega
      · intro he; apply UScalar.eq_of_val_eq; omega
    split at hs3
    · rename_i hfh_b
      have hs3_eq := ok_inj hs3
      subst hs3_eq
      have hhere : ∀ y : U64, y.val = x.incarnation.recv.next.val + takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) →
          (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val) ∧
          y.val < x.incarnation.recv.edge.val := by
        intro y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq, hbf_eq] at hfh_b
        have hce : count1.val = sg.text.val - (x.incarnation.recv.next.val - position.val) := by
          have := congrArg (fun z : Usize => z.val) hfh_b.1.2
          omega
        have hlt : y.val < x.incarnation.recv.edge.val := by
          have h1 : i7.val < s2.recv.edge.val := hfh_b.2
          rw [w4, hi7v, hn] at h1
          omega
        exact ⟨hfh_b.1.1, by rw [← hn]; exact hce, hlt⟩
      refine ⟨st, hst, fun y hy => ⟨y, fun _ => rfl, fun _ hnf => absurd (hhere y hy) hnf, ?_,
        fun _ => ⟨?_, ?_⟩, fun hj => absurd (hhere y hy) hj.2.1, ?_, fun hs => ?_, ?_⟩⟩
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t1]
        obtain ⟨hh1, hh2, hh3⟩ := hhere y hy
        simp only [hh1, hh2, hh3, and_self, not_true_eq_false, false_and, and_false,
          ↓reduceIte, Nat.add_zero, max_self]
        rw [hi7v, hn, ← hy]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t2, w3]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4, w5]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t3, w4]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4, w5]; exact hs
      · rw [← (Prod.mk.inj (ok_inj h_end)).1]; exact hwhole_eq
    · rename_i hfh_b
      obtain ⟨en, hre, j3, jsr, jno, jyes⟩ := join_early_held_val iR iM eR eM _ _ hs3
      have wrc := write_uncovered_recv_cold iR iM eR eM _ _ _ _ hs2w
      simp only at hre j3 jsr jno jyes
      rw [w2] at hre; rw [w4] at j3 jno jyes; rw [w5] at jsr jno; rw [w3] at jno jyes
      rw [wrc] at jno jyes
      have hnot : ∀ y : U64, y.val = x.incarnation.recv.next.val + takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) →
          ¬ ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val) ∧
          y.val < x.incarnation.recv.edge.val) := by
        rintro y hy ⟨hf1, hf2, hf3⟩
        apply hfh_b
        simp only [Bool.and_eq_true, decide_eq_true_eq, hbf_eq]
        refine ⟨⟨hf1, UScalar.eq_of_val_eq (by omega)⟩, ?_⟩
        show i7.val < s2.recv.edge.val
        rw [w4, hi7v, hn]; omega
      refine ⟨st, hst, fun y hy => ?_⟩
      have hy7 : i7.val = y.val := by rw [hy, hi7v, hn]
      refine ⟨en, fun hor => ?_, fun _ _ => ?_, ?_, fun hj => ⟨?_, ?_⟩, fun hj => ?_, ?_, fun hs => ?_, ?_⟩
      · exfalso
        rcases hor with h0 | hf
        · exact hne0 h0
        · exact hnot y hy hf
      · have : y = i7 := UScalar.eq_of_val_eq (by rw [hy7])
        subst this
        exact hre
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t1]
        have hnh := hnot y hy
        by_cases hk : en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val
        · obtain ⟨n1, -⟩ := jyes hk
          rw [n1, hy7]
          split_ifs with h1 h2 h2
          all_goals first
            | rfl
            | exact absurd (h1.symm.trans h2.2) (by decide)
            | exact absurd ⟨⟨hne0, hnh, hk⟩, by simpa using h1⟩ h2
        · obtain ⟨n1, -, -⟩ := jno hk
          rw [n1]
          simp [hk, hy7]
      · obtain ⟨-, n2, n3⟩ := jno (fun hk' => hj ⟨hne0, hnot y hy, hk'⟩)
        rw [← (Prod.mk.inj (ok_inj h_end)).2, t2, n2]
      · obtain ⟨-, n2, n3⟩ := jno (fun hk' => hj ⟨hne0, hnot y hy, hk'⟩)
        rw [← (Prod.mk.inj (ok_inj h_end)).2, t4, n3]
      · obtain ⟨-, f1⟩ := jyes hj.2.2
        rw [← (Prod.mk.inj (ok_inj h_end)).2, t2, f1]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t3, j3]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4]; exact jsr hs
      · rw [← (Prod.mk.inj (ok_inj h_end)).1]; exact hwhole_eq

/-- `close_row` keeps the receiving side and closes the row. -/
theorem close_row_keeps (c c' : conn.Conn B E) (h : arrive.Conn.close_row iR iM eR eM c = ok c') :
    c'.incarnation.recv = c.incarnation.recv ∧ c'.incarnation.state = .Closed := by
  unfold arrive.Conn.close_row at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl⟩

theorem reset_next (y d : conn.Conn B E) (hns : y.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM y = ok d) :
    d.incarnation.recv.next = y.incarnation.recv.next := by
  unfold arrive.Conn.reset at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  have hsb' : s = y.incarnation.state ∧ b = false := by
    cases hst : y.incarnation.state <;> simp only [hst] at hsb hns
    all_goals first | contradiction | (have e := Prod.mk.inj (ok_inj hsb); exact ⟨e.1.symm, e.2.symm⟩)
  obtain ⟨rfl, rfl⟩ := hsb'
  obtain ⟨⟨o, b1⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  obtain ⟨d2, hd2, h⟩ := bind_ok_inv h
  obtain ⟨r1, -, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hd2
  rw [← ok_inj h]
  simp only
  rw [r1]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hd1
  iterate 2 (obtain ⟨_, _, hd1⟩ := bind_ok_inv hd1)
  obtain ⟨d0, hd0, hd1⟩ := bind_ok_inv hd1
  iterate 4 (obtain ⟨_, _, hd1⟩ := bind_ok_inv hd1)
  rw [← ok_inj hd1]
  exact congrArg conn.Receiving.next (close_row_keeps iR iM eR eM _ _ hd0).1

/-- RCV.NXT after the FIN check of `arrive_text`, from what `take_text` left
(`take_text_inorder`): one more for a FIN taken with the whole text, or for a
FIN kept ahead of RCV.NXT that RCV.NXT reached. -/
private theorem inorder_next_after_take (x y1' y2 : conn.Conn B E) (fin wh : Bool) (en y : U64)
    (FH J : Prop) [Decidable FH] [Decidable J]
    (hFH : FH ↔ (fin && wh) = true ∧ y.val < x.incarnation.recv.edge.val)
    (he0 : FH → en = y)
    (k1 : y1'.incarnation.recv.next.val = max en.val y.val + (if J ∧ x.incarnation.recv.fin = false then 1 else 0))
    (k2 : ¬ J → y1'.incarnation.recv.fin = x.incarnation.recv.fin)
    (k2f : J → y1'.incarnation.recv.fin = true)
    (k2e : y1'.incarnation.recv.edge = x.incarnation.recv.edge)
    (hy2f : (((fin && wh) = false) ∧ (y2 = y1' ∨ ∃ mask rc tbl len, y2 = { y1' with incarnation.cold_mask := mask, incarnation.recv_cold := rc, early.rows := tbl, early.len := len })) ∨
        ((fin && wh) = true ∧
          ((arrive.Conn.arrive_fin iR iM eR eM y1' = ok y2 ∧
            (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = true) ∨
           (y2 = { y1' with incarnation.ack_owed := true } ∧
            (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = false)))) :
    y2.incarnation.recv.next.val = max en.val y.val + (if (FH ∨ J) ∧ x.incarnation.recv.fin = false then 1 else 0) := by
  by_cases hj : J
  · -- The kept FIN was taken in `join_early_held`; a FIN here finds it taken.
    have hnext : y2.incarnation.recv.next = y1'.incarnation.recv.next := by
      rcases hy2f with ⟨-, rfl | ⟨_, _, _, _, rfl⟩⟩ | ⟨-, ⟨hf2, -⟩ | ⟨rfl, -⟩⟩
      · rfl
      · rfl
      · have hn := (arrive_fin_next iR iM eR eM _ _ hf2).1
        rw [k2f hj] at hn
        exact UScalar.eq_of_val_eq (by simpa using hn)
      · rfl
    rw [hnext, k1]
    simp [hj]
  rcases hy2f with ⟨hc, hy⟩ | ⟨hc, ⟨hf2, hfw⟩ | ⟨rfl, hfw⟩⟩
  · have hnext : y2.incarnation.recv.next = y1'.incarnation.recv.next := by rcases hy with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl
    have hnf : ¬ FH := fun hf => by rw [(hFH.mp hf).1] at hc; exact absurd hc (by decide)
    rw [hnext, k1]
    simp [hj, hnf]
  · have k1' : y1'.incarnation.recv.next.val = max en.val y.val := by rw [k1]; simp [hj]
    rw [(arrive_fin_next iR iM eR eM _ _ hf2).1, k1', k2 hj]
    cases hf : x.incarnation.recv.fin
    · rw [k2 hj, hf] at hfw
      simp only [Bool.false_or, decide_eq_true_eq] at hfw
      have hlt : y1'.incarnation.recv.next.val < y1'.incarnation.recv.edge.val := hfw
      rw [k1', k2e] at hlt
      have hfh : FH := hFH.mpr ⟨hc, by omega⟩
      simp [hfh]
    · simp
  · have k1' : y1'.incarnation.recv.next.val = max en.val y.val := by rw [k1]; simp [hj]
    show y1'.incarnation.recv.next.val = _
    rw [k1']
    cases hf : x.incarnation.recv.fin
    · rw [k2 hj, hf] at hfw
      simp only [Bool.false_or, decide_eq_false_iff_not, not_lt] at hfw
      have hge : y1'.incarnation.recv.edge.val ≤ y1'.incarnation.recv.next.val := hfw
      rw [k1', k2e] at hge
      have hnf : ¬ FH := by
        intro hf'
        have hen := he0 hf'
        rw [hen, max_self] at hge
        exact absurd (hFH.mp hf').2 (by omega)
      simp [hnf, hj]
    · simp

/-- The seventh and eighth checks for a segment whose text reaches past
RCV.NXT, in a state that takes text. RCV.NXT moves by the octets taken
(`takenCount`), over the early text they reach, and by one for a FIN when
the whole text was taken, or when it then ends at a FIN kept ahead of
RCV.NXT (RFC 9293 section 3.10.7.4, SHLD-31). -/
theorem arrive_text_inorder (x d : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (hst : x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨ x.incarnation.state = .FinWait2)
    (hsyn0 : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hB2 : x.incarnation.recv.next.val < 2 ^ 62)
    (hpos : lifted x.incarnation.recv.next.val sg.seq.val ≤ x.incarnation.recv.next.val)
    (hsk : x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val < sg.text.val)
    (htext : sg.text.val < 65536)
    (hWndPos : 0 < x.incarnation.recv.edge.val - x.incarnation.recv.next.val)
    (h : arrive.Conn.arrive_text iR iM eR eM x sg bytes = ok d) :
    ∃ st, iR.as_ref x.recv_buffer.storage = ok st ∧
      ∀ y : U64, y.val = x.incarnation.recv.next.val +
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) →
      let finHere := (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
        takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
          sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
        y.val < x.incarnation.recv.edge.val
      ∃ en : U64, (x.early.len = 0#usize ∨ finHere → en = y) ∧
        (x.early.len ≠ 0#usize → ¬ finHere →
          ∃ r, assemble.Runs.reached eR eM x.early y = ok (en, r)) ∧
        d.incarnation.recv.next.val = max en.val y.val +
          (if (finHere ∨ (x.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val)) ∧ x.incarnation.recv.fin = false
            then 1 else 0) := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.recv.next sg.seq hB2)
  have htt : (true && decide (sg.text > 0#usize)) = true := by
    simp only [Bool.true_and, decide_eq_true_eq]; scalar_tac
  have hfin : arrive.has sg.flags arrive.FIN = ok (TcpProtoSpec.Flags.ofNat sg.flags.val).fin :=
    has_fin sg.flags
  have hsyn : arrive.has sg.flags arrive.SYN = ok false := by rw [has_syn, hsyn0]
  have hfb : core.convert.num.FromU64Bool.from false = 0#u64 := rfl
  have hp0 : p + 0#u64 = ok p := by
    have ⟨r, hr, hrv⟩ := ok_of_spec (UScalar.add_spec (x := p) (y := 0#u64) (by scalar_tac))
    rw [hr]; congr 1
    have h0 : (0#u64).val = 0 := rfl
    exact UScalar.eq_of_val_eq (by omega)
  rcases hst with hs | hs | hs <;>
  · simp only [hs, bind_ok, uncurry_apply_pair, hp, hsyn, lift, hfb, hp0, htt, ↓reduceIte, hfin] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    obtain ⟨u1, hu1, h⟩ := bind_ok_inv h
    have hu1f : u1.incarnation.recv.next = x.incarnation.recv.next ∧ u1.incarnation.recv.edge = x.incarnation.recv.edge ∧
        u1.recv_buffer = x.recv_buffer ∧ u1.early = x.early ∧
        u1.incarnation.recv.fin = x.incarnation.recv.fin ∧ u1.incarnation.state = x.incarnation.state := by
      split at hu1
      · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := note_urgent_frame iR iM eR eM _ _ _ _ hu1
        exact ⟨r1, r2, r3, r4, r5, by rw [r6, hs]⟩
      · rw [← ok_inj hu1]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs.symm⟩
    have hu1ef : u1.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
      split at hu1
      · have hef := note_urgent_early_fin iR iM eR eM _ _ _ _ hu1
        exact hef
      · rw [← ok_inj hu1]
    obtain ⟨⟨y1, wh⟩, hy1, h⟩ := bind_ok_inv h
    obtain ⟨W, hW, hWv⟩ := receive_window_eq iR iM eR eM u1
    rw [hW, bind_ok] at hy1
    have hWpos : W > 0#u64 := by
      show 0 < W.val; rw [hWv, hu1f.1, hu1f.2.1]; exact hWndPos
    simp only [hWpos, ↓reduceIte] at hy1
    obtain ⟨⟨wh', y1'⟩, ht, hy1⟩ := bind_ok_inv hy1
    have e := ok_inj hy1
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst e1 e2
    obtain ⟨st, hst, hk⟩ := take_text_inorder iR iM eR eM _ _ sg bytes p wh'
      (by rw [hu1f.1, hpv]; exact hpos) (by rw [hu1f.1, hpv]; exact hsk) htext ht
    rw [hu1f.2.2.1] at hst
    refine ⟨st, hst, fun y hy => ?_⟩
    have hTC : ∀ a b, takenCount u1 a b = takenCount x a b := fun a b =>
      takenCount_congr u1 x a b hu1f.2.1 hu1f.1 (by rw [hu1f.2.2.2.1]) hu1ef
    simp only [hTC] at hk
    obtain ⟨en, he0, he, k1, k2, k2f, k2e, k3, k4⟩ :=
      hk y (by rw [hu1f.1, hu1f.2.2.1, hpv]; exact hy)
    simp only [hu1f.1, hu1f.2.1, hu1f.2.2.1, hu1f.2.2.2.1, hpv, hu1ef, hu1f.2.2.2.2.1,
      hu1f.2.2.2.2.2] at he0 he k1 k2 k2f k2e k4
    refine ⟨en, he0, he, ?_⟩
    have hy1ns : y1'.incarnation.state ≠ .SynReceived := k3 (by rw [hu1f.2.2.2.2.2, hs]; simp)
    obtain ⟨y2, hy2, h⟩ := bind_ok_inv h
    -- The third branch keeps a FIN that came ahead of RCV.NXT; it records the FIN and shortens the held run table.
    have hy2f : ((((TcpProtoSpec.Flags.ofNat sg.flags.val).fin && wh') = false) ∧
          (y2 = y1' ∨ ∃ mask rc tbl len, y2 = { y1' with incarnation.cold_mask := mask, incarnation.recv_cold := rc, early.rows := tbl, early.len := len })) ∨
        (((TcpProtoSpec.Flags.ofNat sg.flags.val).fin && wh') = true ∧
          ((arrive.Conn.arrive_fin iR iM eR eM y1' = ok y2 ∧
            (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = true) ∨
           (y2 = { y1' with incarnation.ack_owed := true } ∧
            (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = false))) := by
      split at hy2
      · rename_i hc
        split at hy2
        · rename_i hfw
          exact Or.inr ⟨hc, Or.inl ⟨hy2, hfw⟩⟩
        · rename_i hfw
          exact Or.inr ⟨hc, Or.inr ⟨(ok_inj hy2).symm, by simpa using hfw⟩⟩
      · rename_i hc
        have hc' : ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin && wh') = false := by simpa using hc
        split at hy2
        · obtain ⟨_, -, hy2⟩ := bind_ok_inv hy2
          obtain ⟨mask, rc, tbl, len, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hy2
          exact Or.inl ⟨hc', Or.inr ⟨mask, rc, tbl, len, rfl⟩⟩
        · exact Or.inl ⟨hc', Or.inl (ok_inj hy2).symm⟩
    have hy2ns : y2.incarnation.state ≠ .SynReceived := by
      rcases hy2f with ⟨-, rfl | ⟨_, _, _, _, rfl⟩⟩ | ⟨-, ⟨hf2, -⟩ | ⟨rfl, -⟩⟩
      · exact hy1ns
      · exact hy1ns
      · exact (arrive_fin_next iR iM eR eM _ _ hf2).2 hy1ns
      · exact hy1ns
    have hFH : ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
            takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
              sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
            y.val < x.incarnation.recv.edge.val) ↔ ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin && wh') = true ∧
        y.val < x.incarnation.recv.edge.val := by
      rw [k4]; simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    have hy2v := inorder_next_after_take iR iM eR eM x y1' y2 _ wh' en y ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
            takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
              sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
            y.val < x.incarnation.recv.edge.val)
      (x.early.len ≠ 0#usize ∧ ¬ ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
            takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
              sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
            y.val < x.incarnation.recv.edge.val) ∧
        en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val)
      hFH (fun hf => he0 (Or.inr hf)) k1 (fun hj => (k2 hj).1) k2f k2e hy2f
    split at h
    · rw [reset_next iR iM eR eM _ _ hy2ns h]; exact hy2v
    · rw [← ok_inj h]; exact hy2v

end text

section resets
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem listen_again_state (y d : conn.Conn B E) (h : arrive.Conn.listen_again iR iM eR eM y = ok d) :
    d.incarnation.state = .Listen := by
  unfold arrive.Conn.listen_again at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  simp only [lift, bind_ok] at h
  rw [← ok_inj h]

/-- The row state after a reset: a passively opened SYN-RECEIVED row goes
back to LISTEN unless the application has closed it; every other row
closes (RFC 9293 section 3.10.7.4, second check). -/
def resetStateAfter (c : conn.Conn B E) : conn.State :=
  match c.incarnation.state, c.incarnation.opened with
  | .SynReceived, .Passive =>
    if TcpLayerPassiveReturn.userClosed c.incarnation.send.fin then .Closed else .Listen
  | .SynReceived, .Active => .Closed
  | _, _ => .Closed

theorem reset_state (y d : conn.Conn B E) (h : arrive.Conn.reset iR iM eR eM y = ok d) :
    d.incarnation.state = resetStateAfter y := by
  unfold arrive.Conn.reset at h
  obtain ⟨⟨s, b⟩, hs, h⟩ := bind_ok_inv h
  obtain ⟨⟨o, b1⟩, ho, h⟩ := bind_ok_inv h
  have hs' : s = y.incarnation.state ∧ (b = true ↔ y.incarnation.state = .SynReceived) := by
    cases hst : y.incarnation.state <;> rw [hst] at hs <;>
      exact ⟨(Prod.mk.inj (ok_inj hs)).1.symm, by rw [← (Prod.mk.inj (ok_inj hs)).2]; simp⟩
  have ho' : o = y.incarnation.opened ∧ (b1 = true ↔ y.incarnation.opened = .Passive) := by
    cases hop : y.incarnation.opened <;> rw [hop] at ho <;>
      exact ⟨(Prod.mk.inj (ok_inj ho)).1.symm, by rw [← (Prod.mk.inj (ok_inj ho)).2]; simp⟩
  obtain ⟨rfl, hb⟩ := hs'
  obtain ⟨rfl, hb1⟩ := ho'
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  obtain ⟨d2, hd2, h⟩ := bind_ok_inv h
  obtain ⟨-, r2, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hd2
  rw [← ok_inj h]
  show d2.incarnation.state = _
  rw [r2]
  unfold resetStateAfter
  split at hd1
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rw [hb.mp hc.1, hb1.mp hc.2]
    simp only
    by_cases hu : y.incarnation.send.fin = .None
    · obtain ⟨l, hl, rfl⟩ := TcpLayerPassiveReturn.passive_back_to_listen_frame iR iM eR eM _ _ hd1 hu
      rw [TcpLayerPassiveReturn.userClosed_of_open hu]
      exact (listen_again_state iR iM eR eM _ _ hl :)
    · have hf := TcpLayerPassiveReturn.passive_after_user_close iR iM eR eM _ _ hd1 hu
      rw [TcpLayerPassiveReturn.userClosed_of_closed hu]
      exact (TcpLayerPassiveReturn.close_flushed_fields iR iM eR eM _ _ hf).1
  · rename_i hc
    iterate 2 (obtain ⟨_, _, hd1⟩ := bind_ok_inv hd1)
    obtain ⟨d0, hd0, hd1⟩ := bind_ok_inv hd1
    iterate 4 (obtain ⟨_, _, hd1⟩ := bind_ok_inv hd1)
    rw [← ok_inj hd1]
    show d0.incarnation.state = _
    rw [(close_row_keeps iR iM eR eM _ _ hd0).2]
    have hn : ¬ (y.incarnation.state = .SynReceived ∧ y.incarnation.opened = .Passive) := by
      rintro ⟨e1, e2⟩; exact hc (by simp [hb.mpr e1, hb1.mpr e2])
    cases hst : y.incarnation.state <;> cases hop : y.incarnation.opened <;>
      first | rfl | exact absurd ⟨hst, hop⟩ hn

/-- The second check: a reset at RCV.NXT is taken, one elsewhere is
answered with a challenge ACK. -/
theorem arrive_reset_eq (y d : conn.Conn B E) (seq : U32)
    (hB : 4294967296 ≤ y.incarnation.recv.next.val) (hB2 : y.incarnation.recv.next.val < 2 ^ 62)
    (hW : y.incarnation.recv.edge.val - y.incarnation.recv.next.val ≤ 1073741824)
    (h : arrive.Conn.arrive_reset iR iM eR eM y seq = ok d) :
    let rcvNxt := UInt32.ofNat y.incarnation.recv.next.val
    let rcvWnd := y.incarnation.recv.edge.val - y.incarnation.recv.next.val
    (seq.val = y.incarnation.recv.next.val % 4294967296 →
      d.incarnation.state = resetStateAfter y) ∧
    (seq.val ≠ y.incarnation.recv.next.val % 4294967296 →
      TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) →
      ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM y = ok c1 ∧
        d = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
    (seq.val ≠ y.incarnation.recv.next.val % 4294967296 →
      ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) →
      d = y) := by
  intro rcvNxt rcvWnd
  unfold arrive.Conn.arrive_reset at h
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec y.incarnation.recv.next seq hB2)
  rw [hp, bind_ok] at h
  have hsq_lt : seq.val < 4294967296 := by have := seq.hBounds; simpa using this
  have hat := at_next y.incarnation.recv.next.val seq.val hB hsq_lt
  rw [← hpv] at hat
  split at h
  · rename_i he
    have hpe : p.val = y.incarnation.recv.next.val := by rw [he]
    refine ⟨fun _ => reset_state iR iM eR eM _ _ h,
      fun hne _ => absurd (hat.mp hpe) hne,
      fun hne _ => absurd (hat.mp hpe) hne⟩
  · rename_i he
    have hpe : p.val ≠ y.incarnation.recv.next.val := fun e => he (UScalar.eq_of_val_eq e)
    obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM y
    rw [hWe, bind_ok] at h
    unfold fictionet_layer_tcp.seq.in_window at h
    simp only [lift, bind_ok] at h
    have hW_le : W.val ≤ 1073741824 := by rw [hWv]; exact hW
    have hsum : (core.num.U64.wrapping_add y.incarnation.recv.next W).val = y.incarnation.recv.next.val + W.val := by
      rw [core.num.U64.wrapping_add_val_eq]
      have hsz : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size, U64.size, U64.numBits]
      rw [hsz]; exact Nat.mod_eq_of_lt (by omega)
    have hdiff : (UInt32.ofNat seq.val - rcvNxt).toNat = dist y.incarnation.recv.next.val seq.val := by
      simp only [rcvNxt, UInt32.toNat_sub, ofNat32, Nat.mod_eq_of_lt hsq_lt, dist]
      omega
    have hdist_lt : dist y.incarnation.recv.next.val seq.val < 4294967296 := by
      unfold dist; omega
    have hinw_iff :
        (decide (y.incarnation.recv.next ≤ p) && decide (p < core.num.U64.wrapping_add y.incarnation.recv.next W)) = true ↔
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      change (y.incarnation.recv.next.val ≤ p.val ∧ p.val < (core.num.U64.wrapping_add y.incarnation.recv.next W).val) ↔ _
      rw [hsum, hWv, hpv, hdiff]
      simp only [TcpProtoSpec.rstInCurrentWindow, zero_add]
      unfold lifted
      have hd_ne : dist y.incarnation.recv.next.val seq.val ≠ 0 := by
        intro hd0; apply hpe; rw [hpv]; unfold lifted; rw [hd0]; simp
      split <;> omega
    split at h
    · rename_i hin
      have hrw := hinw_iff.mp hin
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      refine ⟨fun e => absurd (hat.mpr e) hpe, fun _ _ => ?_, fun _ hnr => absurd hrw hnr⟩
      split at h
      · rename_i ha; exact ⟨c1, hc1, by rw [← ok_inj h, ha]; rfl⟩
      · rename_i ha; exact ⟨c1, hc1, by rw [← ok_inj h]; simp [ha]⟩
    · rename_i hnin
      have hnrw : ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) :=
        fun hrw => hnin (hinw_iff.mpr hrw)
      refine ⟨fun e => absurd (hat.mpr e) hpe, fun _ hrw => absurd hrw hnrw, fun _ _ => (ok_inj h).symm⟩

/-- RFC 9293 section 3.10.7.4, TIME-WAIT: the peer's FIN again (in
TIME-WAIT, FIN and no SYN, the FIN already taken, the segment's FIN just
before RCV.NXT) restarts the 2 MSL timer; anything else leaves the row as
it is. -/
theorem time_wait_again_eq (y d : conn.Conn B E) (flags : U8) (seq : U32) (text : Usize)
    (hB2 : y.incarnation.recv.next.val < 2 ^ 62)
    (h : arrive.Conn.time_wait_again iR iM eR eM y flags seq text = ok d) :
    ((y.incarnation.state = .TimeWait ∧ (TcpProtoSpec.Flags.ofNat flags.val).fin = true ∧
        (TcpProtoSpec.Flags.ofNat flags.val).syn = false ∧ y.incarnation.recv.fin = true ∧
        lifted y.incarnation.recv.next.val seq.val + text.val + 1 = y.incarnation.recv.next.val) →
      conn.Conn.enter_time_wait iR iM eR eM y y.now = ok d) ∧
    (¬ (y.incarnation.state = .TimeWait ∧ (TcpProtoSpec.Flags.ofNat flags.val).fin = true ∧
        (TcpProtoSpec.Flags.ofNat flags.val).syn = false ∧ y.incarnation.recv.fin = true ∧
        lifted y.incarnation.recv.next.val seq.val + text.val + 1 = y.incarnation.recv.next.val) →
      d = y) := by
  unfold arrive.Conn.time_wait_again at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  rw [has_fin] at hb1
  rw [has_syn] at hb2
  obtain rfl := ok_inj hb1
  obtain rfl := ok_inj hb2
  by_cases hT : y.incarnation.state = .TimeWait
  · rw [hT] at hsb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb)
    split at h
    · rename_i hc
      have hc' : (TcpProtoSpec.Flags.ofNat flags.val).fin = true ∧
          (TcpProtoSpec.Flags.ofNat flags.val).syn = false ∧ y.incarnation.recv.fin = true := by
        simpa using hc
      obtain ⟨c2, c3, c4⟩ := hc'
      obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec y.incarnation.recv.next seq hB2)
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      rw [hp] at hi
      obtain rfl := ok_inj hi
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨fa, hfa, h⟩ := bind_ok_inv h
      obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
      have hi1v : i1.val = text.val := by
        simp only [lift] at hi1
        rw [← ok_inj hi1]; exact cast_usize_u64 _
      have hfav := add_ok _ _ _ hfa
      have hi2v := add_ok _ _ _ hi2
      have one : (1#u64 : U64).val = 1 := rfl
      split at h
      · rename_i he
        have hev : i2.val = y.incarnation.recv.next.val := by rw [he]
        refine ⟨fun _ => ?_, fun hn => absurd ⟨hT, c2, c3, c4, by omega⟩ hn⟩
        rw [← hT] at h
        exact h
      · rename_i he
        have hev : i2.val ≠ y.incarnation.recv.next.val := fun e => he (UScalar.eq_of_val_eq e)
        refine ⟨fun hx => absurd (by have := hx.2.2.2.2; omega) hev, fun _ => ?_⟩
        rw [← hT] at h
        exact (ok_inj h).symm
    · rename_i hc
      refine ⟨fun hx => absurd (by simp [hx.2.1, hx.2.2.1, hx.2.2.2.1]) hc, fun _ => ?_⟩
      rw [← hT] at h
      exact (ok_inj h).symm
  · have hsb' : s = y.incarnation.state ∧ b = false := by
      cases hst : y.incarnation.state <;> simp only [hst] at hsb hT <;>
        first
          | contradiction
          | (obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsb); exact ⟨e1.symm, e2.symm⟩)
    obtain ⟨rfl, rfl⟩ := hsb'
    refine ⟨fun hx => absurd hx.1 hT, fun _ => ?_⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact (ok_inj h).symm

private theorem time_wait_again_of_syn (row : conn.Conn B E) (flags : U8)
    (sequence : U32) (text : Usize) (syn : (TcpProtoSpec.Flags.ofNat flags.val).syn = true) :
    arrive.Conn.time_wait_again iR iM eR eM row flags sequence text = ok row := by
  unfold arrive.Conn.time_wait_again
  cases state : row.incarnation.state <;>
    (simp only [has_fin, has_syn, syn, bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [← state])

end resets


section arrivalparts
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The state after a reset, read off the row: `resetStateAfter` with the
user's CLOSE read from the FIN. -/
theorem resetStateAfter_eq (c : conn.Conn B E) :
    resetStateAfter c = (match c.incarnation.state, c.incarnation.opened, c.incarnation.send.fin with
      | .SynReceived, .Passive, .None => .Listen
      | _, _, _ => .Closed) := by
  unfold resetStateAfter
  cases c.incarnation.state <;> cases c.incarnation.opened <;> cases c.incarnation.send.fin <;> rfl

/-- `beyondTable6` in sequence space: a zero-length segment at the right
window edge, or a nonempty one that starts before RCV.NXT (half a cycle away
counting as before) and reaches the right edge. -/
theorem beyond_eq (B W L : Nat) (q : UInt32) (hB : 4294967296 ≤ B) (hW : W ≤ 1073741824) :
    TcpLayerAcceptable.beyondTable6 B W q.toNat L =
      (decide (L = 0 ∧ W ≠ 0 ∧ (q - UInt32.ofNat B).toNat = W) ||
        decide (L ≠ 0 ∧ W ≠ 0 ∧ 2147483648 ≤ (q - UInt32.ofNat B).toNat ∧
          W + (UInt32.ofNat B - q).toNat + 1 ≤ L)) := by
  have hq : q.toNat < 4294967296 := q.toNat_lt
  have h1 : (q - UInt32.ofNat B).toNat = (q.toNat + 4294967296 - B % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, ofNat32]; omega
  have h2 : (UInt32.ofNat B - q).toNat = (B % 4294967296 + 4294967296 - q.toNat) % 4294967296 := by
    rw [UInt32.toNat_sub, ofNat32]; omega
  rw [h1, h2]
  unfold TcpLayerAcceptable.beyondTable6 lifted dist
  congr 1 <;> (simp only [decide_eq_decide]; split <;> omega)

private theorem syn_again_true' (c : conn.Conn B E) (flags : U8) (pos : U64)
    (hs : c.incarnation.state = .SynReceived) (ho : c.incarnation.opened = .Passive)
    (hm : flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) = arrive.SYN)
    (hp : pos = c.incarnation.recv.irs) (hu : c.incarnation.send.una = c.incarnation.send.iss)
    (hn : c.incarnation.send.next ≠ c.incarnation.send.iss) :
    arrive.Conn.syn_again_in_syn_received iR iM eR eM c flags pos =
      ok (true, if decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
            c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true then
            { c with incarnation.state := c.incarnation.state, incarnation.opened := c.incarnation.opened }
          else { c with
            incarnation.state := c.incarnation.state, incarnation.opened := c.incarnation.opened,
            incarnation.send.next := c.incarnation.send.iss,
            incarnation.recv_cold.invalid_ack_at := c.now, owes := true }) := by
  unfold arrive.Conn.syn_again_in_syn_received
  rw [hs, ho]
  simp only [lift, bind_ok, uncurry_apply_pair, Bool.not_true, Bool.false_or, hm, hp, hu,
    bne_self_eq_false, hn, decide_false, decide_true, not_true_eq_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  by_cases ha : c.incarnation.recv_cold.invalid_ack_at ≤ c.now
  · have ha' : c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val := by scalar_tac
    obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.sub_spec (x := c.now)
      (y := c.incarnation.recv_cold.invalid_ack_at) ha')
    have hiv' : i.val = c.now.val - c.incarnation.recv_cold.invalid_ack_at.val := by
      have := sub_ok _ _ _ hi; omega
    simp only [ha, ↓reduceIte, hi, bind_ok]
    by_cases hr : i < conn.INVALID_RATELIMIT_MS
    · have hd : decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true := by
        simp only [decide_eq_true_eq]; exact ⟨ha', by rw [← hiv']; scalar_tac⟩
      simp only [hr, ↓reduceIte, hd]
    · have hd : decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = false := by
        simp only [decide_eq_false_iff_not, not_and]; intro _ e; exact hr (by rw [← hiv'] at e; scalar_tac)
      simp only [hr, ↓reduceIte, hd, Bool.false_eq_true]
  · have hd : decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = false := by
      simp only [decide_eq_false_iff_not, not_and]; intro e; exact absurd (by scalar_tac) ha
    simp only [ha, ↓reduceIte, hd, Bool.false_eq_true]

/-- A passive SYN-RECEIVED row's peer SYN again (`syn_again_in_syn_received`):
the SYN,ACK goes again unless the pacing holds it back. -/
theorem syn_again_true (c : conn.Conn B E) (flags : U8) (pos : U64)
    (hs : c.incarnation.state = .SynReceived) (ho : c.incarnation.opened = .Passive)
    (hm : flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) = arrive.SYN)
    (hp : pos = c.incarnation.recv.irs) (hu : c.incarnation.send.una = c.incarnation.send.iss)
    (hn : c.incarnation.send.next ≠ c.incarnation.send.iss) :
    arrive.Conn.syn_again_in_syn_received iR iM eR eM c flags pos =
      ok (true, if decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
            c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true then c
          else { c with
            incarnation.send.next := c.incarnation.send.iss,
            incarnation.recv_cold.invalid_ack_at := c.now, owes := true }) :=
  syn_again_true' iR iM eR eM c flags pos hs ho hm hp hu hn

private theorem syn_again_false' (c : conn.Conn B E) (flags : U8) (pos : U64)
    (hn : ¬ (c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive ∧
      flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) = arrive.SYN ∧
      pos = c.incarnation.recv.irs ∧ c.incarnation.send.una = c.incarnation.send.iss ∧
      c.incarnation.send.next ≠ c.incarnation.send.iss)) :
    arrive.Conn.syn_again_in_syn_received iR iM eR eM c flags pos =
      ok (false, { c with incarnation.state := c.incarnation.state, incarnation.opened := c.incarnation.opened }) := by
  unfold arrive.Conn.syn_again_in_syn_received
  simp only [lift, bind_ok]
  cases hst : c.incarnation.state <;> cases hop : c.incarnation.opened <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
      decide_false, decide_true, not_true_eq_false, not_false_eq_true, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]
  have hn' : ¬ (flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) = arrive.SYN ∧
      pos = c.incarnation.recv.irs ∧ c.incarnation.send.una = c.incarnation.send.iss ∧
      c.incarnation.send.next ≠ c.incarnation.send.iss) := fun e => hn ⟨hst, hop, e⟩
  have hg : ((flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) != arrive.SYN ||
      pos != c.incarnation.recv.irs) || c.incarnation.send.una != c.incarnation.send.iss ||
      decide (c.incarnation.send.next = c.incarnation.send.iss)) = true := by
    by_contra hc
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
      Decidable.not_not] at hc
    exact hn' ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  simp only [hg, ↓reduceIte]

/-- Any other segment leaves the row to the other checks. -/
theorem syn_again_false (c : conn.Conn B E) (flags : U8) (pos : U64)
    (hn : ¬ (c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive ∧
      flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) = arrive.SYN ∧
      pos = c.incarnation.recv.irs ∧ c.incarnation.send.una = c.incarnation.send.iss ∧
      c.incarnation.send.next ≠ c.incarnation.send.iss)) :
    arrive.Conn.syn_again_in_syn_received iR iM eR eM c flags pos = ok (false, c) :=
  syn_again_false' iR iM eR eM c flags pos hn

/-- The row an unacceptable segment leaves: the ACK owed unless RFC 5961
section 7's pacing holds it back (`invalidAckPaced`). -/
theorem paced_row_eq (c : conn.Conn B E) (L : Nat) :
    (if (invalidAckPaced c L).1 = true then (invalidAckPaced c L).2
      else { (invalidAckPaced c L).2 with incarnation.ack_owed := true, owes := true }) =
    (if L = 0 ∧ decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true then c
      else { (if L = 0 then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c) with
          incarnation.ack_owed := true, owes := true }) := by
  unfold invalidAckPaced
  by_cases hL : L = 0
  · subst hL
    by_cases hp : c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val
    · rw [ite_eq_right (Nat.lt_irrefl 0), ite_eq_left hp, ite_eq_left rfl, ite_eq_left ⟨rfl, decide_eq_true hp⟩]
    · rw [ite_eq_right (Nat.lt_irrefl 0), ite_eq_right hp, ite_eq_right (by simp), ite_eq_right (fun e => hp (of_decide_eq_true e.2)),
        ite_eq_left rfl]
  · have h0 : 0 < L := Nat.pos_of_ne_zero hL
    rw [ite_eq_left h0, ite_eq_right (by simp), ite_eq_right (fun e => hL e.1), ite_eq_right hL]

/-- The row a dropped ACK leaves (`arrive_ack_with`'s `Drop`, then the
general path's `owes`). -/
theorem dropped_row_eq (c d : conn.Conn B E) (L : Nat)
    (hd : d = if (invalidAckPaced c L).1 = true then (invalidAckPaced c L).2
        else { (invalidAckPaced c L).2 with incarnation.ack_owed := true }) :
    { d with owes := d.incarnation.ack_owed || d.owes } =
    (if L = 0 ∧ decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true then
        { c with owes := c.incarnation.ack_owed || c.owes }
      else { (if L = 0 then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c) with
          incarnation.ack_owed := true, owes := true }) := by
  subst hd
  unfold invalidAckPaced
  by_cases hL : L = 0
  · subst hL
    by_cases hp : c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val
    · have hc : (0 = 0 ∧ decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true) :=
        ⟨rfl, decide_eq_true hp⟩
      rw [ite_eq_right (Nat.lt_irrefl 0), ite_eq_left hp, ite_eq_left hc]
      rfl
    · have hc : ¬ (0 = 0 ∧ decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true) :=
        fun e => hp (of_decide_eq_true e.2)
      rw [ite_eq_right (Nat.lt_irrefl 0), ite_eq_right hp, ite_eq_right hc, ite_eq_left (rfl : (0 : Nat) = 0)]
      rfl
  · have h0 : 0 < L := Nat.pos_of_ne_zero hL
    have hc : ¬ (L = 0 ∧ decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = true) :=
      fun e => hL e.1
    rw [ite_eq_left h0, ite_eq_right hc, ite_eq_right hL]
    rfl

/-- RFC 5961 section 5.2's low edge with MAX.SND.WND capped at the octets
acknowledged is `ackLow`. -/
theorem una_sub_maxWnd (c : conn.Conn B E) (hU : 4294967296 ≤ c.incarnation.send.una.val)
    (hM : c.incarnation.send.max_window.val < 1073741824) :
    c.incarnation.send.una.val - (if c.incarnation.send.iss.val < c.incarnation.send.una.val then
        min c.incarnation.send.max_window.val (c.incarnation.send.una.val - c.incarnation.send.iss.val - 1)
      else c.incarnation.send.max_window.val) = ackLow c := by
  unfold ackLow
  split
  · rw [Nat.min_def, Nat.max_def]; split <;> split <;> omega
  · rfl

theorem maxWnd_lt (c : conn.Conn B E) (hM : c.incarnation.send.max_window.val < 1073741824) :
    (if c.incarnation.send.iss.val < c.incarnation.send.una.val then
        min c.incarnation.send.max_window.val (c.incarnation.send.una.val - c.incarnation.send.iss.val - 1)
      else c.incarnation.send.max_window.val) < 1073741824 := by
  split
  · exact lt_of_le_of_lt (Nat.min_le_left _ _) hM
  · exact hM

/-- When the retransmitted-SYN check does not fire, the general path goes on
with the row it was given. -/
theorem body_of_syn_again {α : Type} (g : Bool) (X : Result (Bool × conn.Conn B E))
    (A K : conn.Conn B E → Result α) (c : conn.Conn B E)
    (hX : g = true → X = ok (false, c)) :
    (if g = true then (do let (b5, s1) ← X; if b5 = true then A s1 else K s1) else K c) = K c := by
  split
  · rename_i hg; rw [hX hg]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rfl

end arrivalparts

/-! ## The arrival -/

/-- The layer's PAWS value is R1 of `rfc/tcp`'s `paws`. -/
theorem paws_value (neg : Bool) (tsr : U32) (sg : arrive.Seg) (s : TcpProtoSpec.Segment)
    (hfl : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (hts : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head?) :
    (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else if neg then (match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat tsr.val))
          else false) = true ↔
      (s.header.flags.rst = false ∧ ∃ v, (if neg then s.tsValues.head?.map (·.1) else none) = some v ∧
        TcpProtoSpec.lt32 v (UInt32.ofNat tsr.val) = true) := by
  rw [hfl, ← hts]
  cases hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    cases neg
    · simp
    · cases sg.stamps with
      | none => simp
      | some p => simp
  · simp

theorem ofNat32_eq (a b : Nat) : UInt32.ofNat a = UInt32.ofNat b ↔ a % 4294967296 = b % 4294967296 := by
  rw [← UInt32.toNat_inj, ofNat32, ofNat32]

/-- The FIN of a segment at SEG.SEQ with SEG.LEN - 1 octets of text lies
just before RCV.NXT: in the row's positions and in sequence numbers alike. -/
theorem fin_again_iff (N q L : Nat) (hN : 4294967296 ≤ N) (hq : q < 4294967296) (hL : L < 65536) :
    lifted N q + L + 1 = N ↔ UInt32.ofNat q + UInt32.ofNat L + 1 = UInt32.ofNat N := by
  rw [← UInt32.toNat_inj]
  simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
  unfold lifted dist
  split <;> omega

theorem inorder_lift (N q : Nat) (hN : 4294967296 ≤ N) (hq : q < 4294967296)
    (hle : (N % 4294967296 + 4294967296 - q) % 4294967296 < 2147483648) :
    lifted N q ≤ N ∧ N - lifted N q = (4294967296 - q + N % 4294967296) % 4294967296 := by
  unfold lifted dist
  split <;> omega

theorem bool_logic (P inW r : Bool) (Q V : Prop) (hpv : P = true ↔ (r = false ∧ Q))
    (e : V ↔ (inW = true ∧ ¬ (r = false ∧ Q))) : V ↔ (P = false ∧ inW = true) := by
  rw [e]
  cases P <;> cases inW <;> cases r <;> simp_all

theorem wire_val (x : U64) : ∃ w, seq.wire x = ok w ∧ w.val = x.val % 4294967296 := by
  refine ⟨UScalar.cast .U32 (x &&& 4294967295#u64), ?_, ?_⟩
  · simp [seq.wire, lift]
  · rw [UScalar.cast_val_eq, and_low]; simp

theorem uscalar_lt_iff {ty : UScalarTy} (a b : UScalar ty) : (a < b) ↔ a.val < b.val := by
  constructor <;> intro h <;> scalar_tac

theorem uscalar_le_iff {ty : UScalarTy} (a b : UScalar ty) : (a ≤ b) ↔ a.val ≤ b.val := by
  constructor <;> intro h <;> scalar_tac

theorem predicted_flags_bits (fl : U8)
    (h : fl &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = arrive.ACK) :
    (TcpProtoSpec.Flags.ofNat fl.val).fin = false ∧
    (TcpProtoSpec.Flags.ofNat fl.val).syn = false ∧
    (TcpProtoSpec.Flags.ofNat fl.val).rst = false ∧
    (TcpProtoSpec.Flags.ofNat fl.val).ack = true := by
  have hm : ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = 247#u8 := by
    apply UScalar.eq_of_val_eq
    simp [arrive.SYN, arrive.RST, arrive.FIN, arrive.URG, arrive.ECE, arrive.CWR, arrive.ACK,
      UScalar.val_or]
  rw [hm] at h
  have hv : fl.val &&& 247 = 16 := by
    have := congrArg (fun x : U8 => x.val) h
    simpa [UScalar.val_and, arrive.ACK] using this
  have hbit : ∀ k, (fl.val &&& 247).testBit k = (16 : Nat).testBit k := fun k => by rw [hv]
  have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h4 := hbit 4
  simp only [Nat.testBit_and] at h0 h1 h2 h4
  have hm0 : (247 : Nat).testBit 0 = true := by decide
  have hm1 : (247 : Nat).testBit 1 = true := by decide
  have hm2 : (247 : Nat).testBit 2 = true := by decide
  have hm4 : (247 : Nat).testBit 4 = true := by decide
  have ha0 : (16 : Nat).testBit 0 = false := by decide
  have ha1 : (16 : Nat).testBit 1 = false := by decide
  have ha2 : (16 : Nat).testBit 2 = false := by decide
  have ha4 : (16 : Nat).testBit 4 = true := by decide
  simp only [hm0, hm1, hm2, hm4, ha0, ha1, ha2, ha4, Bool.and_true] at h0 h1 h2 h4
  exact ⟨h0, h1, h2, h4⟩

private theorem syn_on_crossing_mask (flags : U8)
    (selected : flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)) :
    (TcpProtoSpec.Flags.ofNat flags.val).syn = true := by
  have bit := congrArg (fun x : U8 => x.val.testBit 1) selected
  have mask : (arrive.SYN ||| arrive.ACK).val.testBit 1 = true := by
    have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
      simp [UScalar.val_or, arrive.SYN, arrive.ACK]
    rw [bits]
    decide
  simpa only [TcpProtoSpec.Flags.ofNat, UScalar.val_and, Nat.testBit_and, mask, Bool.and_true] using bit

/-- The crossing mark leaves rows outside an awaited crossing unchanged. -/
theorem crossing_arrived_inactive {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (inactive : c.incarnation.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok c := by
  unfold arrive.Conn.crossing_syn_ack_arrived
  rcases inactive with state | pending
  · cases hs : c.incarnation.state
    case SynReceived => exact False.elim (state hs)
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [← hs]
  · cases hs : c.incarnation.state <;> cases hc : c.incarnation.send_cold.crossing
    all_goals first
      | exact absurd hc pending
      | (simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; rw [← hs, ← hc])
      | (simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; rw [← hs])

/-- The first crossed SYN,ACK is marked `Arrived`, nothing else changed. -/
theorem crossing_arrived_result {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (ack : U64) (state : c.incarnation.state = .SynReceived)
    (pending : c.incarnation.send_cold.crossing = .Awaited) (peer : seq.wire c.incarnation.recv.irs = ok sg.seq)
    (liftedAck : seq.lift_seq c.incarnation.send.iss sg.ack = ok ack)
    (cover : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok {
      c with incarnation.send_cold := { c.incarnation.send_cold with crossing := .Arrived } } := by
  have low : ¬ ack ≤ c.incarnation.send.iss := not_le_of_gt cover.1
  have high : ¬ c.incarnation.send.max < ack := not_lt_of_ge cover.2
  unfold arrive.Conn.crossing_syn_ack_arrived
  simp only [state, pending, peer, liftedAck, low, high, bind_ok,
    uncurry_apply_pair, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]

/-- The crossing mark completes; a change requires an awaited crossing, the
peer's original sequence, and an acknowledgment of sent sequence space. -/
theorem crossing_arrived_run {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (issBound : c.incarnation.send.iss.val < 2 ^ 62) :
    ∃ out, arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok out ∧
      (out = c ∨ c.incarnation.state = .SynReceived ∧ c.incarnation.send_cold.crossing = .Awaited ∧
        seq.wire c.incarnation.recv.irs = ok sg.seq ∧
        ∃ ack, seq.lift_seq c.incarnation.send.iss sg.ack = ok ack ∧
          c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max ∧
          out = { c with incarnation.send_cold := { c.incarnation.send_cold with crossing := .Arrived } }) := by
  by_cases state : c.incarnation.state = .SynReceived
  · by_cases pending : c.incarnation.send_cold.crossing = .Awaited
    · obtain ⟨irs, wire, _⟩ := wire_val c.incarnation.recv.irs
      by_cases peer : sg.seq = irs
      · subst irs
        obtain ⟨ack, liftedAck, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.iss sg.ack issBound)
        by_cases low : ack ≤ c.incarnation.send.iss
        · refine ⟨c, ?_, Or.inl rfl⟩
          unfold arrive.Conn.crossing_syn_ack_arrived
          simp only [state, pending, wire, liftedAck, low,
            bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [← state, ← pending]
        · by_cases high : c.incarnation.send.max < ack
          · refine ⟨c, ?_, Or.inl rfl⟩
            unfold arrive.Conn.crossing_syn_ack_arrived
            simp only [state, pending, wire, liftedAck,
              low, high, bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [← state, ← pending]
          · have cover : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max :=
              ⟨lt_of_not_ge low, le_of_not_gt high⟩
            exact ⟨_, crossing_arrived_result iR iM eR eM c sg ack state pending wire liftedAck cover,
              Or.inr ⟨state, pending, wire, ack, liftedAck, cover.1, cover.2, rfl⟩⟩
      · refine ⟨c, ?_, Or.inl rfl⟩
        have different : (sg.seq != irs) = true := bne_iff_ne.mpr peer
        unfold arrive.Conn.crossing_syn_ack_arrived
        simp only [state, pending, wire, different,
          bind_ok, uncurry_apply_pair, ↓reduceIte]
        rw [← state, ← pending]
    · exact ⟨c, crossing_arrived_inactive iR iM eR eM c sg (Or.inr pending), Or.inl rfl⟩
  · exact ⟨c, crossing_arrived_inactive iR iM eR eM c sg (Or.inl state), Or.inl rfl⟩

/-- Without the `Arrived` mark, taking the crossed SYN,ACK's options changes
nothing. -/
theorem crossing_syn_ack_inactive {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (windowScale : Option U8) (unmarked : c.incarnation.send_cold.crossing ≠ .Arrived) :
    arrive.Conn.crossing_syn_ack iR iM eR eM c sg windowScale = ok c := by
  unfold arrive.Conn.crossing_syn_ack
  cases hc : c.incarnation.send_cold.crossing
  case Arrived => exact absurd hc unmarked
  all_goals
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hc]

/-- Whether the row is in SYN-RECEIVED with its SYN,ACK not yet gone (nothing
sent, nothing acknowledged). -/
theorem syn_ack_unsent_spec {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) :
    user.Conn.syn_ack_unsent iR iM eR eM c =
      ok (match c.incarnation.state with
        | .SynReceived => decide (c.incarnation.send.max = c.incarnation.send.iss) &&
            decide (c.incarnation.send.una = c.incarnation.send.iss)
        | _ => false) := by
  unfold user.Conn.syn_ack_unsent
  cases h : c.incarnation.state <;> simp [h]

/-- A row outside SYN-RECEIVED, or whose SYN,ACK has gone, is not unsent. -/
theorem syn_ack_unsent_false {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E)
    (going : c.incarnation.state ≠ .SynReceived ∨ c.incarnation.send.max ≠ c.incarnation.send.iss) :
    user.Conn.syn_ack_unsent iR iM eR eM c = ok false := by
  rw [syn_ack_unsent_spec iR iM eR eM c]
  rcases going with h | h
  · cases hs : c.incarnation.state <;> simp_all
  · cases hs : c.incarnation.state <;> simp [h]

#print axioms crossing_arrived_inactive
#print axioms crossing_arrived_result
#print axioms crossing_arrived_run
#print axioms crossing_syn_ack_inactive
#print axioms syn_ack_unsent_spec
#print axioms syn_ack_unsent_false

/-- The SYN,ACK's unscaled window moves only RCV.WND's right edge. -/
theorem offer_syn_window_result {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_syn_window iR iM eR eM c = ok c') :
    ∃ e, c' = { c with incarnation.recv := { c.incarnation.recv with edge := e } } := by
  unfold arrive.Conn.offer_syn_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨e, _, h⟩ := bind_ok_inv h
  exact ⟨e, (ok_inj h).symm⟩

#print axioms offer_syn_window_result

theorem heard_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send ∧ d.incarnation.agreed = x.incarnation.agreed ∧
    d.recv_buffer = x.recv_buffer ∧ d.early = x.early := by
  unfold alive.Conn.heard at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · unfold alive.Conn.arm_idle at h
    obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
    have hseq : s = x.incarnation.state := by
      cases hx : x.incarnation.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
    subst hseq
    simp only [uncurry_apply_pair] at h
    iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem heard_ef {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
  unfold alive.Conn.heard at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · exact (arm_idle_ef iR iM eR eM _ _ h :)
  · rw [← ok_inj h]

/-- The general path `arrive_open_general` satisfies the full RFC arrival
theorem. -/
theorem arrive_open_general_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok sg)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hU : 4294967296 ≤ c.incarnation.send.una.val) (hU2 : c.incarnation.send.una.val < 2 ^ 62)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hN2 : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + 1073741824)
    (hM : c.incarnation.send.max_window.val < 1073741824)
    (hsent : c.incarnation.state = .SynReceived → c.incarnation.send.max ≠ c.incarnation.send.iss)
    (h : arrive.Conn.arrive_open_general iR iM eR eM c sg bytes = ok (reply, c')) :
    let rcvNxt := UInt32.ofNat c.incarnation.recv.next.val
    let rcvWnd := c.incarnation.recv.edge.val - c.incarnation.recv.next.val
    let negotiated : Bool := match c.incarnation.agreed.stamps with | .On => true | .Off => false
    let tsVal : Option UInt32 := if negotiated then s.tsValues.head?.map (·.1) else none
    let ts : TcpProtoSpec.TsState :=
      { tsRecent := UInt32.ofNat c.incarnation.ts_recent.val,
        tsRecentValid := decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs),
        lastAckSent := UInt32.ofNat c.incarnation.last_ack_sent.val }
    let beyond : Bool :=
      decide (s.segLen = 0 ∧ rcvWnd ≠ 0 ∧ (s.header.seq - rcvNxt).toNat = rcvWnd) ||
        decide (s.segLen ≠ 0 ∧ rcvWnd ≠ 0 ∧ 2147483648 ≤ (s.header.seq - rcvNxt).toNat ∧
          rcvWnd + (rcvNxt - s.header.seq).toNat + 1 ≤ s.segLen)
    let verdict := (TcpProtoSpec.paws ts s tsVal (TcpProtoSpec.acceptable rcvNxt rcvWnd s || beyond)).1
    let pawsR1 : Prop := ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true
    let f := s.header.flags
    let una := UInt32.ofNat c.incarnation.send.una.val
    let nxt := UInt32.ofNat c.incarnation.send.max.val
    let maxWnd : Nat := if c.incarnation.send.iss.val < c.incarnation.send.una.val then
        min c.incarnation.send.max_window.val (c.incarnation.send.una.val - c.incarnation.send.iss.val - 1)
      else c.incarnation.send.max_window.val
    let synReceived : Bool := match c.incarnation.state with | .SynReceived => true | _ => false
    let synchronized : Bool := match c.incarnation.state with
      | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck => true
      | _ => false
    let skip := (rcvNxt - s.header.seq).toNat
    let cap : Nat := if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
      then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip
    let paced : Bool := decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
      c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
    let pacedLen : Nat := if (f.syn && synchronized) = true then 0 else s.segLen
    let challenge : conn.Conn B E :=
      if pacedLen = 0 ∧ paced = true then c
      else { (if pacedLen = 0 then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c) with
          incarnation.ack_owed := true, owes := true }
    let rejected : Result (conn.Conn B E) :=
      if sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
      else ok challenge
    let dropped : conn.Conn B E :=
      if s.segLen = 0 ∧ paced = true then { c with owes := c.incarnation.ack_owed || c.owes }
      else { (if s.segLen = 0 then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c) with
          incarnation.ack_owed := true, owes := true }
    let synAgain : Prop := c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive ∧
      sg.flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) = arrive.SYN ∧
      seq.lift_seq c.incarnation.recv.next sg.seq = ok c.incarnation.recv.irs ∧
      c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.next ≠ c.incarnation.send.iss
    let synAgainRow : conn.Conn B E :=
      if paced = true then c
      else { c with
        incarnation.send.next := c.incarnation.send.iss,
        incarnation.recv_cold.invalid_ack_at := c.now, owes := true }
    let resetState : conn.State :=
      match c.incarnation.state, c.incarnation.opened, c.incarnation.send.fin with
      | .SynReceived, .Passive, .None => .Listen
      | _, _, _ => .Closed
    let restart : Prop := c.incarnation.state = .TimeWait ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) ∧ f.fin = true ∧
      f.syn = false ∧ c.incarnation.recv.fin = true ∧
      s.header.seq + UInt32.ofNat s.data.length + 1 = rcvNxt
    let zwAllow : Prop := rcvWnd = 0 ∧ f.syn = false ∧
      ((s.header.seq = rcvNxt ∧ (f.ack = true ∨ f.urg = true)) ∨
        (s.header.seq = rcvNxt + 1 ∧ f.ack = true)) ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true)
    TcpProtoSpec.PawsTsInput negotiated s tsVal ∧
    (verdict ≠ .accept → f.rst = false → ¬ pawsR1 → synAgain →
      reply = .None ∧ c' = synAgainRow) ∧
    (verdict ≠ .accept → f.rst = false → ¬ zwAllow → (pawsR1 ∨ ¬ synAgain) → reply = .None ∧
      (pawsR1 → c' = challenge) ∧
      (restart → conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ pawsR1 → ¬ restart → rejected = ok c')) ∧
    (f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c)) ∧
    (verdict = .accept → f.rst = false → f.syn = true →
      ¬ (c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive) →
      reply = .None ∧
        (arrive.Conn.may_hand_off_time_wait iR iM eR eM c sg c.settings.offer_timestamps = ok true →
          c' = { c with incarnation.ack_owed := true, owes := true }) ∧
        (arrive.Conn.may_hand_off_time_wait iR iM eR eM c sg c.settings.offer_timestamps = ok false →
          ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
            (if c1.incarnation.ack_owed then
               (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                  (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
                else ok { c1 with owes := true })
             else ok c1) = ok c')) ∧
    (verdict = .accept → f.rst = false → f.syn = true → c.incarnation.state = .SynReceived →
      c.incarnation.opened = .Passive →
      reply = .None ∧ c'.incarnation.state = resetState) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .replyAck →
      reply = .None ∧ c' = dropped) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true → c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt maxWnd s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes }) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0)) := by
  intro rcvNxt rcvWnd negotiated tsVal ts beyond verdict pawsR1 f una nxt maxWnd synReceived synchronized skip cap
    paced pacedLen challenge rejected dropped synAgain synAgainRow resetState restart zwAllow
  -- What the octets are.
  obtain ⟨hseq, hack, hfl, hdl, hoff, hmax, hts⟩ := decode_facts net bytes s d hdec hd
  obtain ⟨gseq, gack, gfl, -, gat, gtext, goff, gst⟩ := seg_of_facts d _ sg hsg
  have hbl : (Slice.len bytes).val = bytes.length := by simp
  rw [hbl] at gtext goff
  rw [← gseq] at hseq
  rw [← gack] at hack
  rw [← gfl] at hfl
  have hdl' : s.data.length = sg.text.val := by rw [hdl, gtext]
  have htext : sg.text.val < 65536 := by omega
  have hts' : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head? := by
    rw [gst, ← hts, Option.map_map]; rfl
  have hseqn : s.header.seq.toNat = sg.seq.val := by
    rw [hseq]; exact UInt32.toNat_ofNat_of_lt' (by have := sg.seq.hBounds; simpa using this)
  have hrst : f.rst = (TcpProtoSpec.Flags.ofNat sg.flags.val).rst := by simp only [f, hfl]
  have hsyn : f.syn = (TcpProtoSpec.Flags.ofNat sg.flags.val).syn := by simp only [f, hfl]
  have hackb : f.ack = (TcpProtoSpec.Flags.ofNat sg.flags.val).ack := by simp only [f, hfl]
  have hfin : f.fin = (TcpProtoSpec.Flags.ofNat sg.flags.val).fin := by simp only [f, hfl]
  have hurg : f.urg = (TcpProtoSpec.Flags.ofNat sg.flags.val).urg := by simp only [f, hfl]
  have hcwr : f.cwr = (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr := by simp only [f, hfl]
  have hseqeq : s.header.seq = rcvNxt ↔ sg.seq.val = c.incarnation.recv.next.val % 4294967296 := by
    rw [hseq, ofNat32_eq, Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simpa using this)]
  -- The first checks' values.
  obtain ⟨L, hL, hLv⟩ := ok_of_spec (segment_length_spec sg (by omega))
  have hLs : s.segLen = L.val := by
    rw [hLv, TcpProtoSpec.Segment.segLen, hdl', hfl]
  obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM c
  have hLle : L.val ≤ sg.text.val + 2 := by rw [hLv]; split <;> split <;> omega
  have hacc : arrive.acceptable c.incarnation.recv.next W sg.seq L =
      ok (TcpProtoSpec.acceptable rcvNxt rcvWnd s || beyond) := by
    rw [TcpLayerAcceptable.acceptable_rfc c.incarnation.recv.next W sg.seq L s hB hB2
      (by rw [hWv]; exact hW) (by omega) hseqn hLs]
    have hb := beyond_eq c.incarnation.recv.next.val (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
      s.segLen s.header.seq hB hW
    rw [hWv, ← hseqn, ← hLs, hb]
  obtain ⟨pSeq, hpSeq, hpSeqv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sg.seq hB2)
  have hsentEq : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    syn_ack_unsent_false iR iM eR eM c (by
      by_cases hs : c.incarnation.state = .SynReceived
      · exact Or.inr (hsent hs)
      · exact Or.inl hs)
  have hpaws_ts : TcpProtoSpec.PawsTsInput negotiated s tsVal := by
    simp only [TcpProtoSpec.PawsTsInput, tsVal]
    cases negotiated
    · simp
    · simp only [↓reduceIte]
      apply TcpSegmentRfc.choice_of_head
      rw [List.head?_map]
  -- PAWS (RFC 7323 section 5.3), as `paws_rejects` reads it.
  obtain ⟨P, hPr⟩ : ∃ P, arrive.Conn.paws_rejects iR iM eR eM c sg = ok P :=
    ⟨_, paws_rejects_eq iR iM eR eM c sg⟩
  have hP := ok_inj (hPr.symm.trans (paws_rejects_eq iR iM eR eM c sg))
  have hpv0 := paws_value negotiated c.incarnation.ts_recent sg s hfl hts'
  have hpv : P = true ↔ (f.rst = false ∧ ts.tsRecentValid = true ∧
      ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
    have hP_split : P = ((if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
          else if negotiated then (match sg.stamps with
              | none => false
              | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val))
            else false) && ts.tsRecentValid) := by
      rw [hP]
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
      · cases hs : c.incarnation.agreed.stamps
        · simp [negotiated, hs]
        · cases sg.stamps <;> simp [negotiated, hs, ts]
      · simp
    rw [hP_split, Bool.and_eq_true, hpv0]
    exact ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
  set inN : Bool := TcpProtoSpec.acceptable rcvNxt rcvWnd s || beyond with hinN
  have hacc_iff : verdict = .accept ↔ (P || !inN) = false := by
    have e := paws_accept_gen ts s tsVal inN
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false']
    exact bool_logic _ _ _ _ _ hpv e
  set sat1 : U64 := core.num.U64.saturating_add c.incarnation.recv.next 1#u64 with hsat1_def
  have hsat1_val : sat1.val = c.incarnation.recv.next.val + 1 := by
    rw [hsat1_def, core.num.U64.saturating_add_val_eq]
    have hbound : c.incarnation.recv.next.val + 1 ≤ UScalar.max .U64 := by scalar_tac
    have h1 : (1#u64).val = 1 := rfl
    omega
  set zwB : Bool := ((decide (W = 0#u64) && (!f.syn)) &&
      ((decide (pSeq = c.incarnation.recv.next) && (f.ack || f.urg)) ||
       (decide (pSeq = sat1) && f.ack))) with hzwB_def
  have hzwB_iff : f.rst = false → (P = false ∧ zwB = true ↔ zwAllow) := by
    intro hr
    have hW0 : W = 0#u64 ↔ rcvWnd = 0 := by
      constructor
      · intro e; change c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0; rw [← hWv, e]; rfl
      · intro e; change c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0 at e
        exact UScalar.eq_of_val_eq (by rw [hWv, e]; rfl)
    have hp_eq : pSeq = c.incarnation.recv.next ↔ s.header.seq = rcvNxt := by
      have hat := at_next c.incarnation.recv.next.val sg.seq.val hB (by have := sg.seq.hBounds; simpa using this)
      rw [← hpSeqv] at hat
      constructor
      · intro e; exact hseqeq.mpr (hat.mp (congrArg UScalar.val e))
      · intro e; exact UScalar.eq_of_val_eq (hat.mpr (hseqeq.mp e))
    have hp_eq1 : pSeq = sat1 ↔ s.header.seq = rcvNxt + 1 := by
      have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
      constructor
      · intro e
        have hv : pSeq.val = c.incarnation.recv.next.val + 1 := by rw [e, hsat1_val]
        rw [hpSeqv] at hv
        have hm : sg.seq.val = (c.incarnation.recv.next.val + 1) % 4294967296 := by
          unfold lifted dist at hv; split at hv <;> omega
        apply UInt32.toNat_inj.mp
        rw [hseqn, hm]
        simp only [rcvNxt, UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
        omega
      · intro e
        have hv : sg.seq.val = (c.incarnation.recv.next.val + 1) % 4294967296 := by
          have := congrArg UInt32.toNat e
          rw [hseqn] at this
          simp only [rcvNxt, UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow] at this
          omega
        apply UScalar.eq_of_val_eq
        rw [hpSeqv, hsat1_val]
        unfold lifted dist
        have hd : (sg.seq.val + 4294967296 - c.incarnation.recv.next.val % 4294967296) % 4294967296 = 1 := by
          rw [hv]; omega
        rw [hd]; simp
    have hP_f : P = false ↔ ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      constructor
      · intro hp hx; have := hpv.mpr ⟨hr, hx⟩; rw [hp] at this; cases this
      · intro hnx; cases hp : P with
        | false => rfl
        | true => exact absurd (hpv.mp hp).2 hnx
    simp only [hzwB_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      hW0, hp_eq, hp_eq1, hP_f, zwAllow]
    constructor
    · rintro ⟨hp, ⟨hw, hs⟩, hseq_cond⟩
      exact ⟨hw, hs, hseq_cond, hp⟩
    · rintro ⟨hw, hs, hseq_cond, hp⟩
      exact ⟨hp, ⟨hw, hs⟩, hseq_cond⟩
  unfold arrive.Conn.arrive_open_general arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ← hrst] at h
  -- Unconditional RFC 5961 §3.2 + RFC 9293 §3.4 MUST-66 reset check (runs before PAWS/acceptable).
  have rst_rfc : f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c) := by
    intro hr
    simp only [hr, ↓reduceIte] at h
    obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
    have e := ok_inj h; simp only [Prod.mk.injEq] at e
    obtain ⟨a1, a2, a3⟩ := arrive_reset_eq iR iM eR eM c d1 sg.seq hB hB2 hW hd1
    rw [← hseq] at a2 a3
    refine ⟨e.1.symm, fun hs => by rw [← e.2, a1 (hseqeq.mp hs), resetStateAfter_eq],
      fun hs hw => by rw [← e.2]; exact a2 (fun x => hs (hseqeq.mpr x)) hw,
      fun hs hnw => by rw [← e.2]; exact a3 (fun x => hs (hseqeq.mpr x)) hnw⟩
  by_cases hr : f.rst = true
  · refine ⟨hpaws_ts, fun _ e => absurd hr (by rw [e]; decide),
      fun _ e => absurd hr (by rw [e]; decide), rst_rfc, fun _ e => absurd hr (by rw [e]; decide),
      fun _ e => absurd hr (by rw [e]; decide), fun _ e => absurd hr (by rw [e]; decide),
      fun _ e => absurd hr (by rw [e]; decide), fun _ e => absurd hr (by rw [e]; decide),
      fun _ e => absurd hr (by rw [e]; decide)⟩
  have hrf : f.rst = false := by simpa using hr
  simp only [hrf, Bool.false_eq_true, ↓reduceIte, hsentEq, bind_ok] at h
  rw [hL, bind_ok, hPr, bind_ok, hWe, bind_ok, hacc, bind_ok, hpSeq, bind_ok] at h
  simp only [has_syn, has_ack, has_urg, has_cwr, lift, bind_ok] at h
  rw [← hsyn, ← hackb, ← hurg, ← hcwr] at h
  have hzw_eq : (((decide (W = 0#u64) && decide (¬ f.syn = true)) &&
      ((decide (pSeq = c.incarnation.recv.next) && (f.ack || f.urg)) ||
       (decide (pSeq = sat1) && f.ack)))) = zwB := by
    simp [hzwB_def, hsat1_def]
  rw [hzw_eq] at h
  simp only [not_false_eq_true, decide_true, Bool.and_true] at h
  have hpR : P = true ↔ pawsR1 := ⟨fun e => (hpv.mp e).2, fun e => hpv.mpr ⟨hrf, e⟩⟩
  have accepted_parts : verdict = .accept → P = false ∧ inN = true := by
    intro hv
    have h0 := hacc_iff.mp hv
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h0
    exact h0
  have refused_parts : verdict ≠ .accept → P = true ∨ inN = false := by
    intro hv
    cases hp : P
    · cases hi : inN
      · exact Or.inr rfl
      · exact absurd (hacc_iff.mpr (by rw [hp, hi]; rfl)) hv
    · exact Or.inl rfl
  -- A passive SYN-RECEIVED row's peer SYN again.
  have synagain_rfc : verdict ≠ .accept → ¬ pawsR1 → synAgain → reply = .None ∧ c' = synAgainRow := by
    intro hv hnp ⟨a1, a2, a3, a4, a5, a6⟩
    have hPf : P = false := Bool.eq_false_iff.mpr (fun e => hnp (hpR.mp e))
    have hinF : inN = false := by
      rcases refused_parts hv with e | e
      · rw [hPf] at e; cases e
      · exact e
    have hpi : pSeq = c.incarnation.recv.irs := by rw [hpSeq] at a4; exact ok_inj a4
    simp only [hPf, hinF, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and,
      Bool.and_true, ↓reduceIte] at h
    rw [syn_again_true iR iM eR eM c sg.flags pSeq a1 a2 a3 hpi a5 a6] at h
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    have e := Prod.mk.inj (ok_inj h)
    exact ⟨e.1.symm, e.2.symm⟩
  -- Every refused segment other than that SYN: the ACK owed, paced.
  have refused : verdict ≠ .accept → ¬ zwAllow → (pawsR1 ∨ ¬ synAgain) → reply = .None ∧
      (pawsR1 → c' = challenge) ∧
      (restart → conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ pawsR1 → ¬ restart → rejected = ok c') := by
    intro hv hnz hor
    have hG0 : (P || !inN) = true := by
      rcases refused_parts hv with e | e <;> simp [e]
    have hG : (P || (decide (¬ inN = true) && decide (¬ zwB = true))) = true := by
      cases hPv : P with
      | true => simp
      | false =>
        rw [hPv, Bool.false_or] at hG0
        have hinF : inN = false := by
          cases hin : inN with
          | false => rfl
          | true => rw [hin] at hG0; cases hG0
        have hzwF : zwB = false := by
          cases hzv : zwB with
          | false => rfl
          | true => exact absurd ((hzwB_iff hrf).mp ⟨hPv, hzv⟩) hnz
        simp [hinF, hzwF]
    have h1 := h
    rw [body_of_syn_again _ _ _ _ c ?hX] at h1
    case hX =>
      intro hg
      rcases hor with hpr | hns
      · exfalso
        have hPt := hpR.mpr hpr
        simp [hPt] at hg
      · apply syn_again_false iR iM eR eM c sg.flags pSeq
        rintro ⟨a1, a2, a3, a4, a5, a6⟩
        exact hns ⟨a1, a2, a3, by rw [hpSeq, a4], a5, a6⟩
    rw [ite_eq_left hG] at h1
    obtain ⟨⟨s0, sy⟩, hsy, h1⟩ := bind_ok_inv h1
    have hsy' : s0 = c.incarnation.state ∧ sy = synchronized := by
      cases hc : c.incarnation.state <;> rw [hc] at hsy <;>
        exact ⟨(Prod.mk.inj (ok_inj hsy)).1.symm,
          by rw [(Prod.mk.inj (ok_inj hsy)).2.symm]; simp only [synchronized, hc]⟩
    obtain ⟨rfl, rfl⟩ := hsy'
    simp only [uncurry_apply_pair] at h1
    obtain ⟨pl, hpl, h1⟩ := bind_ok_inv h1
    have hplv : pl.val = pacedLen := by
      split at hpl
      · rename_i hc
        rw [← ok_inj hpl]
        show (0#u64).val = (if (f.syn && synchronized) = true then 0 else s.segLen)
        rw [ite_eq_left hc]; rfl
      · rename_i hc
        rw [← ok_inj hpl]
        show L.val = (if (f.syn && synchronized) = true then 0 else s.segLen)
        rw [ite_eq_right hc, hLs]
    obtain ⟨⟨b6, x2⟩, hx2, h1⟩ := bind_ok_inv h1
    have hx2' : arrive.Conn.invalid_ack_paced iR iM eR eM c pl = ok (b6, x2) := hx2
    rw [invalid_ack_paced_eq, hplv] at hx2'
    have e0 := ok_inj hx2'
    have e1 : b6 = (invalidAckPaced c pacedLen).1 := by rw [e0]
    have e2 : x2 = (invalidAckPaced c pacedLen).2 := by rw [e0]
    simp only [uncurry_apply_pair] at h1
    obtain ⟨x3, hx3, h1⟩ := bind_ok_inv h1
    have hx3c : x3 = challenge := by
      have hrow := paced_row_eq c pacedLen
      subst e1 e2
      show x3 = (if pacedLen = 0 ∧ paced = true then c
        else { (if pacedLen = 0 then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c) with
          incarnation.ack_owed := true, owes := true })
      rw [← hrow]
      by_cases hb : (invalidAckPaced c pacedLen).1 = true
      · rw [ite_eq_left hb] at hx3 ⊢; exact (ok_inj hx3).symm
      · rw [ite_eq_right hb] at hx3 ⊢; exact (ok_inj hx3).symm
    subst hx3c
    split at h1
    · rename_i hPt
      have e := Prod.mk.inj (ok_inj h1)
      have hr1 := hpR.mp hPt
      exact ⟨e.1.symm, fun _ => e.2.symm, fun hre => absurd hr1 hre.2.1, fun hn => absurd hr1 hn⟩
    · rename_i hPf'
      have hpf : P = false := by simpa using hPf'
      have hnr1 : ¬ pawsR1 := fun x => by rw [hpR.mpr x] at hpf; cases hpf
      obtain ⟨crossed, hcrossed, h1⟩ := bind_ok_inv h1
      by_cases mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)
      · have syn := syn_on_crossing_mask sg.flags mask
        have synFlag : f.syn = true := hsyn.trans syn
        have hnr : ¬ restart := fun r => Bool.noConfusion (synFlag.symm.trans r.2.2.2.1)
        rw [time_wait_again_of_syn iR iM eR eM crossed sg.flags sg.seq sg.text syn, bind_ok] at h1
        have e := Prod.mk.inj (ok_inj h1)
        refine ⟨e.1.symm, fun x => absurd x hnr1, fun x => absurd x hnr, fun _ _ => ?_⟩
        simpa only [rejected, mask, ↓reduceIte, ← e.2] using hcrossed
      have same : crossed = challenge := (ok_inj (by simpa only [mask, ↓reduceIte] using hcrossed)).symm
      subst crossed
      obtain ⟨d1, hd1, h1⟩ := bind_ok_inv h1
      have e := ok_inj h1
      simp only [Prod.mk.injEq] at e
      have hcs : challenge.incarnation.state = c.incarnation.state ∧ challenge.incarnation.recv = c.incarnation.recv := by
        dsimp only [challenge]; split
        · exact ⟨rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl⟩
      obtain ⟨t1, t2⟩ := time_wait_again_eq iR iM eR eM challenge d1 sg.flags sg.seq sg.text
        (by rw [hcs.2]; exact hB2) hd1
      rw [hcs.1, hcs.2] at t1 t2
      have hcnow : challenge.now = c.now := by
        dsimp only [challenge]; split
        · rfl
        · split <;> rfl
      rw [hcnow] at t1
      have hiff : restart ↔ (c.incarnation.state = .TimeWait ∧
          (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∧ c.incarnation.recv.fin = true ∧
          lifted c.incarnation.recv.next.val sg.seq.val + sg.text.val + 1 = c.incarnation.recv.next.val) := by
        constructor
        · rintro ⟨a, -, b, b2, d, e'⟩
          refine ⟨a, by rw [← hfin]; exact b, by rw [← hsyn]; exact b2, d, ?_⟩
          rw [hseq, hdl'] at e'
          exact (fin_again_iff _ _ _ hB (by have := sg.seq.hBounds; simpa using this) htext).mpr e'
        · rintro ⟨a, b, b2, d, e'⟩
          refine ⟨a, hnr1 ∘ fun x => x, by rw [hfin]; exact b, by rw [hsyn]; exact b2, d, ?_⟩
          rw [hseq, hdl']
          exact (fin_again_iff _ _ _ hB (by have := sg.seq.hBounds; simpa using this) htext).mp e'
      refine ⟨e.1.symm, fun x => absurd x hnr1, fun hre => ?_, fun _ hre => ?_⟩
      · rw [← e.2]; exact t1 (hiff.mp hre)
      · simp only [rejected, mask, ↓reduceIte]
        rw [← e.2, t2 (fun x => hre (hiff.mpr x))]
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hsa : s.header.ack = UInt32.ofNat sg.ack.val := hack
  have hM' : maxWnd < 1073741824 := maxWnd_lt c hM
  have hlow : c.incarnation.send.una.val - maxWnd = ackLow c := una_sub_maxWnd c hU hM
  have syn_acc : verdict = .accept → f.syn = true →
      (c.incarnation.state = .SynReceived → c.incarnation.opened = .Passive →
        reply = .None ∧ c'.incarnation.state = resetState) ∧
      (¬ (c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive) →
        reply = .None ∧
        (arrive.Conn.may_hand_off_time_wait iR iM eR eM c sg c.settings.offer_timestamps = ok true →
          c' = { c with incarnation.ack_owed := true, owes := true }) ∧
        (arrive.Conn.may_hand_off_time_wait iR iM eR eM c sg c.settings.offer_timestamps = ok false →
          ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
            (if c1.incarnation.ack_owed then
               (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                  (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
                else ok { c1 with owes := true })
             else ok c1) = ok c')) := by
    intro hv hs
    obtain ⟨hPf, hinT⟩ := accepted_parts hv
    have h1 := h
    simp only [hPf, hinT, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, decide_false,
      decide_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
      Bool.not_true, ↓reduceIte, hs] at h1
    obtain ⟨self5, hsh, h1⟩ := bind_ok_inv h1
    have e := ok_inj h1; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    unfold arrive.Conn.arrive_open_syn at hsh
    obtain ⟨⟨s0, b⟩, hs0, hsh⟩ := bind_ok_inv hsh
    obtain ⟨⟨o0, b1⟩, ho0, hsh⟩ := bind_ok_inv hsh
    have hs' : s0 = c.incarnation.state ∧ (b = true ↔ c.incarnation.state = .SynReceived) := by
      cases hst : c.incarnation.state <;> rw [hst] at hs0 <;>
        exact ⟨(Prod.mk.inj (ok_inj hs0)).1.symm, by rw [← (Prod.mk.inj (ok_inj hs0)).2]; simp⟩
    have ho' : o0 = c.incarnation.opened ∧ (b1 = true ↔ c.incarnation.opened = .Passive) := by
      cases hop : c.incarnation.opened <;> rw [hop] at ho0 <;>
        exact ⟨(Prod.mk.inj (ok_inj ho0)).1.symm, by rw [← (Prod.mk.inj (ok_inj ho0)).2]; simp⟩
    obtain ⟨rfl, hb⟩ := hs'
    obtain ⟨rfl, hb1⟩ := ho'
    simp only [uncurry_apply_pair] at hsh
    split at hsh
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hst := hb.mp hc.1
      have hop := hb1.mp hc.2
      have hsh' : arrive.Conn.passive_back_to_listen iR iM eR eM c = ok self5 := hsh
      refine ⟨fun _ _ => ⟨rfl, ?_⟩, fun hn => absurd ⟨hst, hop⟩ hn⟩
      show self5.incarnation.state = (match c.incarnation.state, c.incarnation.opened, c.incarnation.send.fin with
        | .SynReceived, .Passive, .None => .Listen
        | _, _, _ => .Closed)
      rw [hst, hop]
      cases hf : c.incarnation.send.fin
      · obtain ⟨l, hl, rfl⟩ := TcpLayerPassiveReturn.passive_back_to_listen_frame iR iM eR eM _ _ hsh' hf
        exact (listen_again_state iR iM eR eM _ _ hl :)
      all_goals
        have hu : c.incarnation.send.fin ≠ .None := by rw [hf]; intro e; cases e
        exact (TcpLayerPassiveReturn.close_flushed_fields iR iM eR eM _ _
          (TcpLayerPassiveReturn.passive_after_user_close iR iM eR eM _ _ hsh' hu)).1
    · rename_i hc
      have hn : ¬ (c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive) := by
        rintro ⟨e1, e2⟩; exact hc (by simp [hb.mpr e1, hb1.mpr e2])
      refine ⟨fun e1 e2 => absurd ⟨e1, e2⟩ hn, fun _ => ?_⟩
      obtain ⟨b2, hb2, hsh⟩ := bind_ok_inv hsh
      have hb2' : arrive.Conn.may_hand_off_time_wait iR iM eR eM c sg c.settings.offer_timestamps = ok b2 := hb2
      split at hsh
      · rename_i hb2t
        refine ⟨rfl, fun _ => (ok_inj hsh).symm, fun hf => ?_⟩
        rw [hb2'] at hf
        have := ok_inj hf
        rw [this] at hb2t; cases hb2t
      · rename_i hb2f
        obtain ⟨d1, hd1, hsh⟩ := bind_ok_inv hsh
        have hd1' : conn.Conn.owe_challenge_ack iR iM eR eM c = ok d1 := hd1
        simp only [TcpLayerArrive.has_ack, bind_ok] at hsh
        refine ⟨rfl, fun ht => ?_, fun _ => ⟨d1, hd1', hsh⟩⟩
        rw [hb2'] at ht
        have := ok_inj ht
        exact absurd this hb2f
  have ack_off : verdict = .accept → f.syn = false → f.ack = false → reply = .None ∧ c' = c := by
    intro hv hs ha
    obtain ⟨hPf, hinT⟩ := accepted_parts hv
    have h1 := h
    simp only [hPf, hinT, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, decide_false,
      decide_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
      Bool.not_true, ↓reduceIte, hs, ha, bind_ok, uncurry_apply_pair] at h1
    have e := ok_inj h1
    simp only [Prod.mk.injEq] at e
    exact ⟨e.1.symm, e.2.symm⟩
  have ack_drop : verdict = .accept → f.syn = false → f.ack = true →
      TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .replyAck →
      reply = .None ∧ c' = dropped := by
    intro hv hs ha hact
    have hout : ¬ (ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) := by
      rw [← hlow]
      rw [hsa] at hact
      cases hsr : synReceived
      · rw [hsr, ackAction_sync _ _ _ _ hU hN hN2 hM' hw] at hact
        intro hin; simp [hin] at hact
      · rw [hsr, ackAction_synReceived _ _ _ _ hU hN hN2 hM' hw] at hact
        intro hin; simp [hin] at hact; split at hact <;> simp at hact
    obtain ⟨hPf, hinT⟩ := accepted_parts hv
    have h1 := h
    simp only [hPf, hinT, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, decide_false,
      decide_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
      Bool.not_true, ↓reduceIte, hs, ha, bind_ok, uncurry_apply_pair] at h1
    obtain ⟨L', hL', hdrop⟩ := arrive_ack_drop iR iM eR eM c sg hU2 (by omega) hout
    rw [hL] at hL'
    obtain rfl := ok_inj hL'
    have hdrop' : arrive.Conn.arrive_ack_with iR iM eR eM c sg
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 =
        ok (.Drop, if (invalidAckPaced c L.val).1 then (invalidAckPaced c L.val).2
          else { (invalidAckPaced c L.val).2 with incarnation.ack_owed := true }) := hdrop
    rw [hdrop'] at h1
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨b7, hb7, h1⟩ := bind_ok_inv h1
    have hb7v : b7 = ((if (invalidAckPaced c L.val).1 then (invalidAckPaced c L.val).2
          else { (invalidAckPaced c L.val).2 with incarnation.ack_owed := true }).incarnation.ack_owed ||
        (if (invalidAckPaced c L.val).1 then (invalidAckPaced c L.val).2
          else { (invalidAckPaced c L.val).2 with incarnation.ack_owed := true }).owes) := by
      revert hb7
      cases hk : (if (invalidAckPaced c L.val).1 then (invalidAckPaced c L.val).2
          else { (invalidAckPaced c L.val).2 with incarnation.ack_owed := true }).incarnation.ack_owed <;>
        intro hb7 <;> simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or] at hb7 ⊢ <;>
        exact (ok_inj hb7).symm
    have e := Prod.mk.inj (ok_inj h1)
    refine ⟨e.1.symm, ?_⟩
    rw [← e.2, hb7v, dropped_row_eq c _ L.val rfl, ← hLs]
  have ack_synrcvd : verdict = .accept → f.syn = false → f.ack = true →
      c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt maxWnd s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes } := by
    intro hv hs ha hst hact
    rw [hsa, ackAction_synReceived _ _ _ _ hU hN hN2 hM' hw] at hact
    have hin_out : (c.incarnation.send.una.val - maxWnd ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) ∧
        ¬ (c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val ∧
          lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) := by
      split at hact
      · rename_i h1
        split at hact
        · cases hact
        · rename_i h2; exact ⟨h1, h2⟩
      · cases hact
    rw [hlow] at hin_out
    obtain ⟨hPf, hinT⟩ := accepted_parts hv
    have h1 := h
    simp only [hPf, hinT, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, decide_false,
      decide_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
      Bool.not_true, ↓reduceIte, hs, ha, bind_ok, uncurry_apply_pair] at h1
    have hrs : arrive.Conn.arrive_ack_with iR iM eR eM c sg
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 =
        ok (.Reset (.Reset sg.ack), c) :=
      arrive_ack_reset iR iM eR eM c sg hU2 hst hin_out.1 hin_out.2
    simp only [hrs, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨b7, hb7, h1⟩ := bind_ok_inv h1
    have hb7v : b7 = (c.incarnation.ack_owed || c.owes) := by
      cases hc : c.incarnation.ack_owed <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.true_or,
        Bool.false_or] at hb7 ⊢ <;> exact (ok_inj hb7).symm
    have e := ok_inj h1
    simp only [Prod.mk.injEq] at e
    exact ⟨⟨sg.ack, e.1.symm, hsa.symm⟩, by rw [← e.2, hb7v]⟩
  have text_taken : verdict = .accept → f.syn = false → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0) := by
    intro hv hs ha hst hact hle hsk
    rw [hsa] at hact
    have hsr : c.incarnation.state = .SynReceived → c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
      intro e
      have hsyn' : synReceived = true := by simp only [synReceived, e]
      rw [hsyn', ackAction_synReceived _ _ _ _ hU hN hN2 hM' hw] at hact
      split at hact
      · split at hact
        · assumption
        · simp at hact
      · simp at hact
    have hsy : c.incarnation.state ≠ .SynReceived →
        ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
      intro e
      have hsyn' : synReceived = false := by
        show (match c.incarnation.state with | .SynReceived => true | _ => false) = false
        cases hc : c.incarnation.state <;> first | rfl | exact absurd hc e
      rw [hsyn', ackAction_sync _ _ _ _ hU hN hN2 hM' hw] at hact
      split at hact
      · rwa [← hlow]
      · simp at hact
    obtain ⟨hPf, hinT⟩ := accepted_parts hv
    have hWndPos : 0 < c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
      by_contra h0
      have hwz : rcvWnd = 0 := by dsimp [rcvWnd]; omega
      have hsegl_ne : s.segLen ≠ 0 := by
        unfold TcpProtoSpec.Segment.segLen; omega
      have hacc_f : TcpProtoSpec.acceptable rcvNxt rcvWnd s = false := by
        unfold TcpProtoSpec.acceptable
        simp [hsegl_ne, hwz]
      have hbey_f : beyond = false := by
        simp only [beyond, hwz, ne_eq, not_true_eq_false, false_and, and_false, decide_false, Bool.or_self]
      rw [hinN, hacc_f, hbey_f] at hinT
      cases hinT
    have h1 := h
    simp only [hPf, hinT, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, decide_false,
      decide_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
      Bool.not_true, ↓reduceIte, hs, ha, bind_ok, uncurry_apply_pair] at h1
    obtain ⟨⟨st0, c1⟩, hc1, h1⟩ := bind_ok_inv h1
    obtain ⟨g1, g2, g3, gBuf, gEarly⟩ := arrive_ack_go iR iM eR eM c sg st0 c1 hU2 hst hsr hsy hc1
    subst g1
    simp only [uncurry_apply_pair, bind_ok, ↓reduceIte] at h1
    obtain ⟨c_h, hc_h, h1⟩ := bind_ok_inv h1
    obtain ⟨hhr, hhs, -, -, heardBuf, heardEarly⟩ := heard_frame iR iM eR eM _ _ _ hc_h
    obtain ⟨c_ts, hc_ts, h1⟩ := bind_ok_inv h1
    have hts_rs : c_ts.incarnation.recv = c.incarnation.recv ∧
        (c_ts.incarnation.state = .Established ∨ c_ts.incarnation.state = .FinWait1 ∨
          c_ts.incarnation.state = .FinWait2) ∧
        c_ts.recv_buffer = c.recv_buffer ∧ c_ts.early = c.early := by
      obtain ⟨⟨s1, b7⟩, hs1, hc_ts⟩ := bind_ok_inv hc_ts
      simp only [uncurry_apply_pair] at hc_ts
      cases hst_ts : c_h.incarnation.agreed.stamps <;> rw [hst_ts] at hs1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
        simp only [Bool.false_eq_true, ↓reduceIte] at hc_ts
        rw [← ok_inj hc_ts]
        exact ⟨hhr.trans g2, by rw [hhs]; exact g3, heardBuf.trans gBuf, heardEarly.trans gEarly⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
        simp only [↓reduceIte] at hc_ts
        obtain ⟨f1, f2, -, -, -, -, -, -, tsBuf, tsEarly⟩ :=
          note_timestamp_full_frame iR iM eR eM _ _ sg hc_ts
        exact ⟨f1.trans (hhr.trans g2), by rw [f2, hhs]; exact g3,
          tsBuf.trans (heardBuf.trans gBuf), tsEarly.trans (heardEarly.trans gEarly)⟩
    obtain ⟨⟨e0, b7⟩, -, h1⟩ := bind_ok_inv h1
    simp only [uncurry_apply_pair] at h1
    obtain ⟨es, -, h1⟩ := bind_ok_inv h1
    obtain ⟨_, -, h1⟩ := bind_ok_inv h1
    obtain ⟨c3, hc3, h1⟩ := bind_ok_inv h1
    obtain ⟨⟨s_end, b10⟩, -, h1⟩ := bind_ok_inv h1
    simp only [uncurry_apply_pair] at h1
    have hc'recv : c'.incarnation.recv = c3.incarnation.recv := by
      split at h1
      · have e := ok_inj h1; simp only [Prod.mk.injEq] at e; rw [← e.2]
      · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨⟨_, _⟩, _, h1⟩ := bind_ok_inv h1
        obtain ⟨⟨_, _⟩, _, h1⟩ := bind_ok_inv h1
        obtain ⟨⟨_, _⟩, _, h1⟩ := bind_ok_inv h1
        simp only [uncurry_apply_pair] at h1
        split at h1 <;> (have e := ok_inj h1; simp only [Prod.mk.injEq] at e; rw [← e.2])
    set c2 : conn.Conn B E := { c_ts with incarnation.agreed.ecn := e0, incarnation.ecn := es }
    have hr2 : c2.incarnation.recv = c.incarnation.recv := hts_rs.1
    have hs2 : c2.incarnation.state = .Established ∨ c2.incarnation.state = .FinWait1 ∨ c2.incarnation.state = .FinWait2 := hts_rs.2.1
    have hb2 : c2.recv_buffer = c.recv_buffer := hts_rs.2.2.1
    have he2 : c2.early = c.early := hts_rs.2.2.2
    have hqlt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hle' : (c.incarnation.recv.next.val % 4294967296 + 4294967296 - sg.seq.val) % 4294967296 < 2147483648 := by
      rw [le32_nat, hseq] at hle
      simp only [rcvNxt, ofNat32, decide_eq_true_eq, Nat.mod_eq_of_lt hqlt] at hle
      exact hle
    obtain ⟨il1, il2⟩ := inorder_lift c.incarnation.recv.next.val sg.seq.val hB hqlt hle'
    have hskv : skip = c.incarnation.recv.next.val - lifted c.incarnation.recv.next.val sg.seq.val := by
      rw [il2]
      simp only [skip, rcvNxt, UInt32.toNat_sub, ofNat32, hseqn]
    have hcap : cap = if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
        then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip := rfl
    rw [hcap, hskv, hdl'] at ⊢
    rw [hskv, hdl'] at hsk
    have hts_ef : c_ts.incarnation.recv_cold.early_fin = c_h.incarnation.recv_cold.early_fin := by
      obtain ⟨⟨s1, b7⟩, hs1, hc_ts⟩ := bind_ok_inv hc_ts
      simp only [uncurry_apply_pair] at hc_ts
      cases hst_ts : c_h.incarnation.agreed.stamps <;> rw [hst_ts] at hs1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
        simp only [Bool.false_eq_true, ↓reduceIte] at hc_ts
        rw [← ok_inj hc_ts]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
        simp only [↓reduceIte] at hc_ts
        exact (note_timestamp_ef iR iM eR eM _ _ sg hc_ts :)
    have hef2 : c2.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      hts_ef.trans ((heard_ef iR iM eR eM _ _ _ hc_h).trans
        (arrive_ack_go_ef iR iM eR eM c sg _ c1 hU2 hst hsr hsy hc1))
    obtain ⟨st, hst', hk⟩ := arrive_text_inorder iR iM eR eM c2 _ sg bytes hs2 (by rw [← hsyn]; exact hs)
      (by rw [hr2]; exact hB2) (by rw [hr2]; exact il1) (by rw [hr2]; exact hsk) htext
      (by rw [hr2]; exact hWndPos) hc3
    have hTC : ∀ a b, takenCount c2 a b = takenCount c a b := fun a b =>
      takenCount_congr c2 c a b (by rw [hr2]) (by rw [hr2]) (by rw [he2]) hef2
    simp only [hTC] at hk
    rw [hb2] at hst' hk
    rw [hr2, he2, hef2] at hk
    refine ⟨st, hst', fun y hy => ?_⟩
    obtain ⟨en, he0, he, hn⟩ := hk y hy
    refine ⟨en, ?_, ?_, ?_⟩
    · rw [hfin]; exact he0
    · rw [hfin]; exact he
    · rw [hc'recv, hfin]; exact hn
  refine ⟨hpaws_ts, fun hv _ hnp hsa' => synagain_rfc hv hnp hsa', fun hv _ hnz hor => refused hv hnz hor,
    fun e => absurd e hr, fun hv _ hs hn => (syn_acc hv hs).2 hn,
    fun hv _ hs hst hop => (syn_acc hv hs).1 hst hop, fun hv _ hs ha => ack_off hv hs ha,
    fun hv _ hs ha hact => ack_drop hv hs ha hact, fun hv _ hs ha hst hact => ack_synrcvd hv hs ha hst hact,
    fun hv _ hs ha hst hact hle hsk => text_taken hv hs ha hst hact hle hsk⟩

/-- RFC 9293 section 3.10.7.4 with RFC 7323 section 5.3 and RFC 5961, for
the octets `bytes` that `rfc/tcp` decodes to the segment `s`, decoded by the
translation (`hd`, `hsg`: the steps `Tcp::take` takes) and taken by a row
`c` in SYN-RECEIVED or a synchronized state (`h`, a step that completes; the
theorem does not prove it never panics). With `verdict` the PAWS and
acceptability verdict of `rfc/tcp` (TS.Recent valid, the TSval the first
Timestamps option when timestamps were agreed, Table 6 at RCV.NXT and
RCV.WND):

* the TSval read is one `PawsTsInput` allows;
* the receive-window refusal owes an ACK and can finish timestamp negotiation
  for a qualifying crossing SYN,ACK. In TIME-WAIT, the peer's FIN again
  (FIN, no SYN, the FIN already taken, and SEG.SEQ + SEG.LEN - 1 just before
  RCV.NXT) restarts the 2 MSL timer if PAWS allows it;
* an accepted reset at RCV.NXT is taken (CLOSED, or LISTEN from a passive
  SYN-RECEIVED); one elsewhere is answered with a challenge ACK; for a reset
  with no text (SEG.LEN = 0) this is RFC 5961 section 3.2 as `rfc/tcp`
  states it, the silent drop outside the current window included;
* a SYN, other than in a passive SYN-RECEIVED, is answered with a challenge
  ACK whatever its sequence number (RFC 5961 section 4); in a passive
  SYN-RECEIVED an accepted SYN returns the row to LISTEN;
* an accepted segment without ACK is dropped;
* in a synchronized state an ACK `ackAction` (with mitigation) answers with
  an ACK is dropped and answered with an ACK; in SYN-RECEIVED one it answers
  with a reset gets `<SEQ=SEG.ACK><CTL=RST>`;
* an ACK `ackAction` processes, in a state that takes text, with text at or
  before RCV.NXT reaching past it: RCV.NXT moves on by the octets taken
  (as many as the text past RCV.NXT, RCV.WND, the receive buffer's room and
  a FIN kept ahead of RCV.NXT allow), over the early text they reach
  (`Runs::reached`), and by one for a FIN when the whole text was taken or
  when RCV.NXT then ends at the kept FIN (RFC 9293 section 3.10.7.4,
  SHLD-31).

Hypotheses, each true of every reachable row: RCV.NXT and SND.UNA are
positions lifted into `[2^32, 2^62)` (`seq.rs`: they start at `CYCLE` plus
the ISN and the row aborts before `LIMIT = 2^62`); RCV.WND is at most
`2^30` and MAX.SND.WND below `2^30` (a window field shifted by at most 14,
RFC 7323 section 2.3); SND.UNA ≤ SND.NXT ≤ SND.UNA + 2^30 (no more than a
window, the SYN and FIN outstanding), SND.NXT being the highest position
sent (`send.max`, rfc/tcp's SND.NXT; `send.next` is where the row resends
from). -/
theorem arrive_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok sg)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hU : 4294967296 ≤ c.incarnation.send.una.val) (hU2 : c.incarnation.send.una.val < 2 ^ 62)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hN2 : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + 1073741824)
    (hM : c.incarnation.send.max_window.val < 1073741824)
    (hsent : c.incarnation.state = .SynReceived → c.incarnation.send.max ≠ c.incarnation.send.iss)
    (h : arrive.Conn.arrive_open iR iM eR eM c sg bytes = ok (reply, c')) :
    let rcvNxt := UInt32.ofNat c.incarnation.recv.next.val
    let rcvWnd := c.incarnation.recv.edge.val - c.incarnation.recv.next.val
    let negotiated : Bool := match c.incarnation.agreed.stamps with | .On => true | .Off => false
    let tsVal : Option UInt32 := if negotiated then s.tsValues.head?.map (·.1) else none
    let ts : TcpProtoSpec.TsState :=
      { tsRecent := UInt32.ofNat c.incarnation.ts_recent.val,
        tsRecentValid := decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs),
        lastAckSent := UInt32.ofNat c.incarnation.last_ack_sent.val }
    let beyond : Bool :=
      decide (s.segLen = 0 ∧ rcvWnd ≠ 0 ∧ (s.header.seq - rcvNxt).toNat = rcvWnd) ||
        decide (s.segLen ≠ 0 ∧ rcvWnd ≠ 0 ∧ 2147483648 ≤ (s.header.seq - rcvNxt).toNat ∧
          rcvWnd + (rcvNxt - s.header.seq).toNat + 1 ≤ s.segLen)
    let verdict := (TcpProtoSpec.paws ts s tsVal (TcpProtoSpec.acceptable rcvNxt rcvWnd s || beyond)).1
    let pawsR1 : Prop := ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true
    let f := s.header.flags
    let una := UInt32.ofNat c.incarnation.send.una.val
    let nxt := UInt32.ofNat c.incarnation.send.max.val
    let maxWnd : Nat := if c.incarnation.send.iss.val < c.incarnation.send.una.val then
        min c.incarnation.send.max_window.val (c.incarnation.send.una.val - c.incarnation.send.iss.val - 1)
      else c.incarnation.send.max_window.val
    let synReceived : Bool := match c.incarnation.state with | .SynReceived => true | _ => false
    let synchronized : Bool := match c.incarnation.state with
      | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck => true
      | _ => false
    let skip := (rcvNxt - s.header.seq).toNat
    let cap : Nat := if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
      then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip
    let paced : Bool := decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
      c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
    let pacedLen : Nat := if (f.syn && synchronized) = true then 0 else s.segLen
    let challenge : conn.Conn B E :=
      if pacedLen = 0 ∧ paced = true then c
      else { (if pacedLen = 0 then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c) with
          incarnation.ack_owed := true, owes := true }
    let rejected : Result (conn.Conn B E) :=
      if sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
      else ok challenge
    let dropped : conn.Conn B E :=
      if s.segLen = 0 ∧ paced = true then { c with owes := c.incarnation.ack_owed || c.owes }
      else { (if s.segLen = 0 then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c) with
          incarnation.ack_owed := true, owes := true }
    let synAgain : Prop := c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive ∧
      sg.flags &&& (((arrive.SYN ||| arrive.ACK) ||| arrive.RST) ||| arrive.FIN) = arrive.SYN ∧
      seq.lift_seq c.incarnation.recv.next sg.seq = ok c.incarnation.recv.irs ∧
      c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.next ≠ c.incarnation.send.iss
    let synAgainRow : conn.Conn B E :=
      if paced = true then c
      else { c with
        incarnation.send.next := c.incarnation.send.iss,
        incarnation.recv_cold.invalid_ack_at := c.now, owes := true }
    let resetState : conn.State :=
      match c.incarnation.state, c.incarnation.opened, c.incarnation.send.fin with
      | .SynReceived, .Passive, .None => .Listen
      | _, _, _ => .Closed
    let restart : Prop := c.incarnation.state = .TimeWait ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) ∧ f.fin = true ∧
      f.syn = false ∧ c.incarnation.recv.fin = true ∧
      s.header.seq + UInt32.ofNat s.data.length + 1 = rcvNxt
    let zwAllow : Prop := rcvWnd = 0 ∧ f.syn = false ∧
      ((s.header.seq = rcvNxt ∧ (f.ack = true ∨ f.urg = true)) ∨
        (s.header.seq = rcvNxt + 1 ∧ f.ack = true)) ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true)
    TcpProtoSpec.PawsTsInput negotiated s tsVal ∧
    (verdict ≠ .accept → f.rst = false → ¬ pawsR1 → synAgain →
      reply = .None ∧ c' = synAgainRow) ∧
    (verdict ≠ .accept → f.rst = false → ¬ zwAllow → (pawsR1 ∨ ¬ synAgain) → reply = .None ∧
      (pawsR1 → c' = challenge) ∧
      (restart → conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ pawsR1 → ¬ restart → rejected = ok c')) ∧
    (f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c)) ∧
    (verdict = .accept → f.rst = false → f.syn = true →
      ¬ (c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive) →
      reply = .None ∧
        (arrive.Conn.may_hand_off_time_wait iR iM eR eM c sg c.settings.offer_timestamps = ok true →
          c' = { c with incarnation.ack_owed := true, owes := true }) ∧
        (arrive.Conn.may_hand_off_time_wait iR iM eR eM c sg c.settings.offer_timestamps = ok false →
          ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
            (if c1.incarnation.ack_owed then
               (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                  (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
                else ok { c1 with owes := true })
             else ok c1) = ok c')) ∧
    (verdict = .accept → f.rst = false → f.syn = true → c.incarnation.state = .SynReceived →
      c.incarnation.opened = .Passive →
      reply = .None ∧ c'.incarnation.state = resetState) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .replyAck →
      reply = .None ∧ c' = dropped) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true → c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt maxWnd s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes }) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0)) := by
  intro rcvNxt rcvWnd negotiated tsVal ts beyond verdict pawsR1 f una nxt maxWnd synReceived synchronized skip cap
    paced pacedLen challenge rejected dropped synAgain synAgainRow resetState restart zwAllow
  have hM' : maxWnd < 1073741824 := maxWnd_lt c hM
  unfold arrive.Conn.arrive_open at h
  obtain ⟨⟨s0, b0⟩, hsb0, h⟩ := bind_ok_inv h
  have hs0 : s0 = c.incarnation.state ∧ (b0 = true → c.incarnation.state = .Established) := by
    cases hc : c.incarnation.state <;> simp only [hc] at hsb0 <;>
      (have e := Prod.mk.inj (ok_inj hsb0);
       exact ⟨e.1.symm, fun hb => by first | rfl | exact absurd (e.2.trans hb) (by decide)⟩)
  obtain ⟨rfl, hb0_est⟩ := hs0
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨i5, hi5, hi5v⟩ := wire_val c.incarnation.recv.next
  rw [hi5, bind_ok] at h
  obtain ⟨⟨f0, b1⟩, hfb1, h⟩ := bind_ok_inv h
  have hf0 : f0 = c.incarnation.send.fin := by
    cases hc : c.incarnation.send.fin <;> simp only [hc] at hfb1 <;>
      exact (Prod.mk.inj (ok_inj hfb1)).1.symm
  obtain rfl := hf0
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨i6, b2⟩, hi6b2, h⟩ := bind_ok_inv h
  have hi6 : i6 = c.incarnation.idle := by
    cases hc : c.incarnation.idle <;> simp only [hc] at hi6b2 <;>
      exact (Prod.mk.inj (ok_inj hi6b2)).1.symm
  obtain rfl := hi6
  simp only [uncurry_apply_pair] at h
  have hrec : ({ c with incarnation.state := c.incarnation.state, incarnation.idle := c.incarnation.idle, incarnation.send := { c.incarnation.send with fin := c.incarnation.send.fin } } : conn.Conn B E) = c := rfl
  simp only [uncurry_apply_pair, hrec] at h
  rw [paws_rejects_fields_eq, bind_ok] at h
  set P0 : Bool := (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else match c.incarnation.agreed.stamps with
          | .Off => false
          | .On => match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs))
    with hP0_def
  split at h
  · rename_i hpred
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpred
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb0_t, hfl_pred⟩, hseq_pred⟩, hearly0⟩, -⟩, -⟩, -⟩, -⟩, hpaws_f⟩ := hpred
    have hst_est : c.incarnation.state = .Established := hb0_est hb0_t
    obtain ⟨hseq, hack, hfl, hdl, -, -, hts⟩ := decode_facts net bytes s d hdec hd
    obtain ⟨gseq, gack, gfl, -, gat, gtext, -, gst⟩ := seg_of_facts d _ sg hsg
    have hbl : (Slice.len bytes).val = bytes.length := by simp
    rw [hbl] at gtext
    rw [← gseq] at hseq
    rw [← gack] at hack
    rw [← gfl] at hfl
    have hdl' : s.data.length = sg.text.val := by rw [hdl, gtext]
    have hts' : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head? := by
      rw [gst, ← hts, Option.map_map]; rfl
    obtain ⟨hfin0, hsyn0, hrst0, hack1⟩ := predicted_flags_bits sg.flags hfl_pred
    have hf_fin : f.fin = false := by simp only [f, hfl, hfin0]
    have hf_syn : f.syn = false := by simp only [f, hfl, hsyn0]
    have hf_rst : f.rst = false := by simp only [f, hfl, hrst0]
    have hf_ack : f.ack = true := by simp only [f, hfl, hack1]
    have hseq_eq : s.header.seq = rcvNxt := by
      rw [hseq, hseq_pred]
      apply UInt32.toNat_inj.mp
      simp only [rcvNxt, ofNat32, hi5v]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hskip0 : skip = 0 := by simp [skip, hseq_eq]
    have hpaws_ts : TcpProtoSpec.PawsTsInput negotiated s tsVal := by
      simp only [TcpProtoSpec.PawsTsInput, tsVal]
      cases negotiated
      · simp
      · simp only [↓reduceIte]
        apply TcpSegmentRfc.choice_of_head
        rw [List.head?_map]
    have hpv := paws_value negotiated c.incarnation.ts_recent sg s hfl hts'
    have hno_paws : ¬ (f.rst = false ∧ ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      rintro ⟨hr0, htv, hex⟩
      have h1 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
          else if negotiated then (match sg.stamps with
              | none => false
              | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val))
            else false) = true := hpv.mpr ⟨hr0, hex⟩
      have h2 : P0 = true := by
        rw [hP0_def]
        cases hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
        · cases hs : c.incarnation.agreed.stamps
          · simp [negotiated, hr, hs] at h1
          · cases hst : sg.stamps
            · simp [negotiated, hr, hs, hst] at h1
            · simp only [negotiated, hr, hs, hst, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
              simpa [ts, h1] using htv
        · simp [hr] at h1
      exact hpaws_f h2
    split at h
    · rename_i htext_pos
      obtain ⟨i7, hi7, hi7v⟩ := wire_val c.incarnation.send.una
      rw [hi7, bind_ok] at h
      obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM c
      rw [hWe, bind_ok] at h
      obtain ⟨rm, hrm, h⟩ := bind_ok_inv h
      obtain ⟨st, hst, hrmv, hlen⟩ := room_val iR iM eR eM c rm hrm
      split at h
      · rename_i hdata
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdata
        obtain ⟨⟨⟨hack_eq, huna_le⟩, hle_win⟩, hle_room⟩ := hdata
        have htxt_cast : (UScalar.cast UScalarTy.U64 sg.text).val = sg.text.val := cast_usize_u64 sg.text
        have htxt_pos : 0 < sg.text.val := (uscalar_lt_iff 0#usize sg.text).mp htext_pos
        have htxt_win : sg.text.val ≤ rcvWnd := by
          have := (uscalar_le_iff _ _).mp hle_win
          omega
        have htxt_room : sg.text.val ≤ st.length - c.recv_buffer.len.val := by
          have := (uscalar_le_iff _ _).mp hle_room
          omega
        have hinW : TcpProtoSpec.acceptable rcvNxt rcvWnd s = true := by
          have hseglen : s.segLen = sg.text.val := by
            have hs0 : s.header.flags.syn = false := hf_syn
            have hf0 : s.header.flags.fin = false := hf_fin
            simp [TcpProtoSpec.Segment.segLen, hdl', hs0, hf0]
          unfold TcpProtoSpec.acceptable
          rw [hseglen]
          have hne0 : ¬ sg.text.val = 0 := by omega
          have hwne0 : ¬ rcvWnd = 0 := by omega
          simp only [hne0, hwne0, ↓reduceIte, Bool.or_eq_true]
          left
          rw [TcpLayerAcceptable.inRange32_eq, hseq_eq]
          simp only [decide_eq_true_eq]
          omega
        have hverdict : verdict = .accept :=
          (paws_accept_gen ts s tsVal _).mpr ⟨by rw [hinW, Bool.true_or], hno_paws⟩
        have hsr_f : synReceived = false := by simp [synReceived, hst_est]
        have hack_proc : TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .process := by
          rw [hsr_f]
          have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
          rw [hack, ackAction_sync _ _ _ _ hU hN hN2 hM' hw]
          have hlft : lifted c.incarnation.send.una.val sg.ack.val = c.incarnation.send.una.val := by
            have := at_next c.incarnation.send.una.val sg.ack.val hU hw
            exact this.mpr (by rw [hack_eq, hi7v])
          rw [hlft]
          simp [hN]
        -- Trace the fast-path data execution to get c'.incarnation.recv.next.val = c.incarnation.recv.next.val + sg.text.val.
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨c1r, c1s, -, c1buf⟩ := update_window_frame iR iM eR eM _ _ _ _ _ hc1
        obtain ⟨⟨s2, b6⟩, hs2b6, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨_, r_ts, _⟩, hr_ts, h⟩ := bind_ok_inv h
        have hr_ts_eq : r_ts = c.incarnation.recv := by
          split at hr_ts
          · cases hst2 : sg.stamps with
            | none => rw [hst2] at hr_ts; have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
            | some p =>
              rw [hst2] at hr_ts
              obtain ⟨⟨_, _⟩, _, hr_ts⟩ := bind_ok_inv hr_ts
              have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
          · have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
        simp only [uncurry_apply_pair] at h
        obtain ⟨i12, hi12, h⟩ := bind_ok_inv h
        obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
        obtain ⟨hsll, -, -⟩ := index_range_len _ _ _ _ hsl
        rw [add_ok _ _ _ hi12] at hsll
        obtain ⟨⟨taken, r⟩, hwr, h⟩ := bind_ok_inv h
        obtain ⟨st', hst', htk⟩ := ring_write_count iR iM _ _ _ _ hwr
        rw [c1buf, hst] at hst'
        obtain rfl := ok_inj hst'
        have htkv : taken.val = sg.text.val := by
          rw [htk]
          have hst_ne : st.length ≠ 0 := by omega
          simp only [hst_ne, ↓reduceIte, hsll, c1buf]
          omega
        obtain ⟨i14, hi14, h⟩ := bind_ok_inv h
        have hi14v : i14.val = c.incarnation.recv.next.val + sg.text.val := by
          rw [add_ok _ _ _ hi14, hr_ts_eq, cast_usize_u64, htkv]
        obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
        obtain ⟨hc3n, -, -, hc3s⟩ := text_taken_frame iR iM eR eM _ _ hc3
        have hc'n : c'.incarnation.recv.next.val = c.incarnation.recv.next.val + sg.text.val := by
          split at h
          · obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
            have e := ok_inj h; simp only [Prod.mk.injEq] at e
            rw [← e.2, reset_next iR iM eR eM _ _ (by rw [hc3s, c1s, hst_est]; simp) hc4, hc3n, hi14v]
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            split at h <;> (have e := ok_inj h; simp only [Prod.mk.injEq] at e; rw [← e.2, hc3n, hi14v])
        refine ⟨hpaws_ts,
          fun hv _ _ _ => absurd hverdict hv,
          fun hv _ _ _ => absurd hverdict hv,
          fun hr => absurd hr (by simp [hf_rst]),
          fun _ _ hs _ => absurd hs (by simp [hf_syn]),
          fun _ _ hs _ _ => absurd hs (by simp [hf_syn]),
          fun _ _ _ ha => absurd ha (by simp [hf_ack]),
          fun _ _ _ _ hact => by rw [hack_proc] at hact; simp at hact,
          fun _ _ _ _ hsr _ => by rw [hst_est] at hsr; simp at hsr,
          fun _ _ _ _ _ _ _ _ => ?_⟩
        refine ⟨st, hst, fun y hy => ?_⟩
        have hcap : cap = s.data.length - skip := ite_eq_right_iff.mpr (fun hc => absurd hearly0 hc.1)
        have hy_eq : y.val = c.incarnation.recv.next.val + sg.text.val := by
          rw [hy, hcap, hskip0, hdl']; omega
        refine ⟨y, fun _ => rfl, fun hne => absurd hearly0 hne, ?_⟩
        · simp only [hf_fin, hearly0, Bool.false_eq_true, false_and, ne_eq, not_true_eq_false,
            or_self, ↓reduceIte, Nat.add_zero, max_self]
          rw [hc'n, hy_eq]
      · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent h
    · rename_i htext_zero
      have htxt0 : sg.text.val = 0 := by
        have := mt (uscalar_lt_iff 0#usize sg.text).mpr htext_zero
        change ¬ 0 < sg.text.val at this
        omega
      obtain ⟨ack, hack_lift, hack_val⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una sg.ack hU2)
      rw [hack_lift, bind_ok] at h
      split at h
      · rename_i hack_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hack_ok
        have huna_lt : c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val := by
          rw [← hack_val]; exact (uscalar_lt_iff _ _).mp hack_ok.1
        have hack_le : lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
          rw [← hack_val]; exact (uscalar_le_iff _ _).mp hack_ok.2
        have hinW : TcpProtoSpec.acceptable rcvNxt rcvWnd s = true := by
          have hseglen : s.segLen = 0 := by
            have hs0 : s.header.flags.syn = false := hf_syn
            have hf0 : s.header.flags.fin = false := hf_fin
            simp [TcpProtoSpec.Segment.segLen, hdl', htxt0, hs0, hf0]
          unfold TcpProtoSpec.acceptable
          rw [hseglen]
          simp only [↓reduceIte]
          by_cases hw0 : rcvWnd = 0
          · simp [hw0, hseq_eq]
          · simp only [hw0, ↓reduceIte, TcpLayerAcceptable.inRange32_eq, hseq_eq, decide_eq_true_eq]
            omega
        have hverdict : verdict = .accept :=
          (paws_accept_gen ts s tsVal _).mpr ⟨by rw [hinW, Bool.true_or], hno_paws⟩
        have hsr_f : synReceived = false := by simp [synReceived, hst_est]
        have hack_proc : TcpProtoSpec.ackAction true synReceived una nxt maxWnd s.header.ack = .process := by
          rw [hsr_f]
          have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
          rw [hack, ackAction_sync _ _ _ _ hU hN hN2 hM' hw]
          have h1 : c.incarnation.send.una.val - maxWnd ≤ lifted c.incarnation.send.una.val sg.ack.val := by omega
          simp [h1, hack_le]
        refine ⟨hpaws_ts,
          fun hv _ _ _ => absurd hverdict hv,
          fun hv _ _ _ => absurd hverdict hv,
          fun hr => absurd hr (by simp [hf_rst]),
          fun _ _ hs _ => absurd hs (by simp [hf_syn]),
          fun _ _ hs _ _ => absurd hs (by simp [hf_syn]),
          fun _ _ _ ha => absurd ha (by simp [hf_ack]),
          fun _ _ _ _ hact => by rw [hack_proc] at hact; simp at hact,
          fun _ _ _ _ hsr _ => by rw [hst_est] at hsr; simp at hsr,
          fun _ _ _ _ _ _ _ hsk => by rw [hdl', htxt0] at hsk; omega⟩
      · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent h
  · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent h








/-! ## The FIN kept ahead of RCV.NXT -/

section keptfin

/-- A FIN kept ahead of RCV.NXT (`recv_cold.early_fin`) inside the window:
`join_early_held` takes it once RCV.NXT ends at it, and held and joined text
stop at it (RFC 9293 section 3.10.7.4). -/
def KeptFin {B E : Type} (c : conn.Conn B E) : Prop :=
  c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧ c.incarnation.recv_cold.early_fin.val < c.incarnation.recv.edge.val

/-- `join_early_held`'s test for the kept FIN, read on the row before the join. -/
theorem join_kept_cond {B E : Type} (c x : conn.Conn B E) (end_ : U64) {α : Type} (t u : Result α)
    (h1 : x.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin) (h2 : x.incarnation.recv.edge = c.incarnation.recv.edge)
    (h3 : x.incarnation.recv.next = end_) :
    (if (decide (end_ = x.incarnation.recv_cold.early_fin) && decide (end_ < x.incarnation.recv.edge)) = true then t else u) =
      (if x.incarnation.recv.next = c.incarnation.recv_cold.early_fin ∧ x.incarnation.recv.next < c.incarnation.recv.edge then t else u) := by
  rw [h1, h2, h3]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- With no FIN kept ahead of RCV.NXT inside the window, the join's test
for the kept FIN fails at any RCV.NXT at or past the row's. -/
theorem join_nokept_ite {B E : Type} (c x : conn.Conn B E) {α : Type} (t u : Result α)
    (hge : c.incarnation.recv.next.val ≤ x.incarnation.recv.next.val) (hnk : ¬ KeptFin c) :
    (if x.incarnation.recv.next = c.incarnation.recv_cold.early_fin ∧ x.incarnation.recv.next < c.incarnation.recv.edge then t else u) = u := by
  have hnc : ¬ (x.incarnation.recv.next = c.incarnation.recv_cold.early_fin ∧ x.incarnation.recv.next < c.incarnation.recv.edge) := by
    rintro ⟨h1, h2⟩
    apply hnk
    have h1v : x.incarnation.recv.next.val = c.incarnation.recv_cold.early_fin.val := by rw [h1]
    have h2v : x.incarnation.recv.next.val < c.incarnation.recv.edge.val := h2
    exact ⟨by omega, by omega⟩
  exact ite_eq_right_of_eq_false _ _ (eq_false hnc)

/-- `fin_room`: the octets from RCV.NXT up to a FIN kept ahead of it, or
`FAR` when the kept position is behind RCV.NXT. -/
theorem fin_room_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) :
    ∃ v, arrive.Conn.fin_room iR iM eR eM x = ok v ∧
      v.val = if x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
        then x.incarnation.recv_cold.early_fin.val - x.incarnation.recv.next.val else 18446744073709551615 := by
  unfold arrive.Conn.fin_room
  split
  · rename_i hge
    have hle : x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hge
    obtain ⟨v, hv, hvv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := x.incarnation.recv_cold.early_fin) (y := x.incarnation.recv.next) hle)
    exact ⟨v, hv, by rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]; exact hvv⟩
  · rename_i hlt
    have hnle : ¬ x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hlt
    refine ⟨seq.FAR, rfl, ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnle)]
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]

/-- The receive count is capped at the stored FIN before it is written. -/
theorem take_text_cap {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {α : Type} (c : conn.Conn B E) (cnt : Usize) (K : Usize → Result α) :
    ∃ actual : Usize,
      actual.val = min cnt.val
        (if c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
          then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else seq.FAR.val) ∧
      (do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        K count1) = K actual := by
  obtain ⟨fr, hfr, hfrv⟩ := fin_room_spec iR iM eR eM c
  obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 cnt) fr = ok m := by
    unfold seq.min64; split <;> exact ⟨_, rfl⟩
  have hmv := min64_val _ _ _ hm
  rw [cast_usize_u64] at hmv
  refine ⟨UScalar.cast .Usize m, ?_, by simp only [lift, bind_ok, hfr, hm]⟩
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  rw [UScalar.cast_val_eq, hmv, hfrv, hfar]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) cnt.hBounds)

/-- With no FIN kept ahead of RCV.NXT inside the window, the cap at the
kept FIN leaves a count inside the window as it was. -/
theorem take_text_cap_nokept {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {α : Type} (c : conn.Conn B E) (cnt : Usize)
    (hcnt_win : cnt.val ≤ c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
    (hnk : ¬ KeptFin c) (K : Usize → Result α) :
    (do
      let i5 ← lift (UScalar.cast .U64 cnt)
      let i6 ← arrive.Conn.fin_room iR iM eR eM c
      let i7 ← seq.min64 i5 i6
      let count1 ← lift (UScalar.cast .Usize i7)
      K count1) = K cnt := by
  obtain ⟨fr, hfr, hfrv⟩ := fin_room_spec iR iM eR eM c
  have hfr_ge : cnt.val ≤ fr.val := by
    have := usize_lt cnt
    rw [hfrv]; unfold KeptFin at hnk; split <;> omega
  have hcnt64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_usize_u64 cnt
  obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 cnt) fr = ok m := by
    unfold seq.min64; split <;> exact ⟨_, rfl⟩
  have hmv := min64_val _ _ _ hm
  have hmc : UScalar.cast .Usize m = cnt := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hmv, hcnt64, Nat.min_eq_left hfr_ge]
    exact Nat.mod_eq_of_lt (by simpa using cnt.hBounds)
  simp only [lift, bind_ok, hfr, hm, hmc]

end keptfin

end TcpLayerArrive
#print axioms TcpLayerArrive.arrive_rfc
