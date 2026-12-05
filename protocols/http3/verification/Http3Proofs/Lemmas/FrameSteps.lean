import Http3Proofs.Lemmas.Kinds
import Http3Proofs.Lemmas.Basics

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The frame reader, one call at a time (RFC 9114 section 7.1)

Closed forms of the parts of `ReadFrame`: `full`, `settle`, the frame
header's rules, `begin` (the header is read) and `finish` (the payload is
read). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings Http3Rfc.Kinds

deriving instance DecidableEq for fictionet_proto_http3.http3.FrameAt

namespace Http3Rfc.Frame

/-- The pair rules of a frame header. -/
noncomputable abbrev FPI := http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair

/-- One octet to the frame reader. -/
noncomputable abbrev frByte := http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte

theorem at_eq (a b : http3.FrameAt) :
    http3.FrameAt.Insts.CoreCmpPartialEqFrameAt.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [http3.FrameAt.Insts.CoreCmpPartialEqFrameAt.eq, http3.FrameAt.read_discriminant]

theorem full_eq (s : http3.ReadFrame) :
    http3.ReadFrame.Insts.Fictionet_codecParseBytewise.full s =
      ok (decide (s.at = .Done) || s.out.isSome) := by
  simp only [http3.ReadFrame.Insts.Fictionet_codecParseBytewise.full, at_eq,
    core.option.Option.is_some, bind_ok]
  split <;> simp_all

theorem full_open (s : http3.ReadFrame) (ha : s.at ≠ .Done) (ho : s.out = none) :
    http3.ReadFrame.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  rw [full_eq]; simp [ha, ho]

theorem byte_done (s : http3.ReadFrame) (h : s.at = .Done) (b : U8) : frByte s b = ok s := by
  simp [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte, full_eq, h]

theorem next_eq (s : http3.ReadFrame) :
    http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s =
      ok (s.out, { s with out := none }) := rfl

theorem settle_none (s : http3.ReadFrame) : http3.ReadFrame.settle s (.Ok none) = ok s := rfl

theorem settle_some (s : http3.ReadFrame) (f : http3.Frame) :
    http3.ReadFrame.settle s (.Ok (some f)) = ok { s with «at» := .Done, out := some (.Ok (.Last f)) } := rfl

theorem settle_err (s : http3.ReadFrame) (e : http3.Error) :
    http3.ReadFrame.settle s (.Err e) = ok { s with «at» := .Done, out := some (.Err e) } := rfl

/-- The frame header's first rule: a reserved HTTP/2 type is refused
(section 7.2.8). -/
theorem header_first (x : quic.varint.VarInt) :
    FPI.first x = ok (if Http3Spec.isReservedH2FrameType x.value.val then .Err .Kind else .Ok ()) := by
  simp only [http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.first, allowed_kind_rfc, bind_ok]
  cases Http3Spec.isReservedH2FrameType x.value.val <;> rfl

/-- Types whose payload is one integer: `CANCEL_PUSH`, `GOAWAY`,
`MAX_PUSH_ID`. -/
def OneInt (t : Nat) : Prop := t = 3 ∨ t = 7 ∨ t = 13

instance (t : Nat) : Decidable (OneInt t) := by unfold OneInt; infer_instance

theorem allowed_length_eq (k n : U64) :
    http3.allowed_length k n = ok (decide (¬ OneInt k.val ∨ (1 ≤ n.val ∧ n.val ≤ 8))) := by
  unfold http3.allowed_length
  have hlen : (if 1#u64 ≤ n then (if n ≤ 8#u64 then ok true else ok false) else ok false : Result Bool) =
      ok (decide (1 ≤ n.val ∧ n.val ≤ 8)) := by
    by_cases h1 : 1 ≤ n.val
    · have h1' : 1#u64 ≤ n := by scalar_tac
      by_cases h8 : n.val ≤ 8
      · have h8' : n ≤ 8#u64 := by scalar_tac
        simp [h1', h8', h1, h8]
      · have h8' : ¬ n ≤ 8#u64 := by scalar_tac
        simp [h1', h8', h8]
    · have h1' : ¬ 1#u64 ≤ n := by scalar_tac
      simp [h1', h1]
  split
  · simp (config := { decide := true }) only [bind_ok, ↓reduceIte, hlen, false_or]
  · simp (config := { decide := true }) only [bind_ok, ↓reduceIte, hlen, false_or]
  · simp (config := { decide := true }) only [bind_ok, ↓reduceIte, hlen, false_or]
  · rename_i h3 h7 h13
    have e3 : k.val ≠ 3 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have e7 : k.val ≠ 7 := fun e => h7 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have e13 : k.val ≠ 13 := fun e => h13 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp [OneInt, e3, e7, e13]

/-- The frame header's second rule: a payload of one integer has one to
eight octets (sections 7.1, 7.2.3, 7.2.6, 7.2.7). -/
theorem header_second (x y : quic.varint.VarInt) :
    FPI.second x y = ok (if OneInt x.value.val ∧ ¬ (1 ≤ y.value.val ∧ y.value.val ≤ 8) then .Err .Length else .Ok ()) := by
  simp only [http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.second, allowed_length_eq, bind_ok]
  by_cases h : OneInt x.value.val <;> by_cases h2 : (1 ≤ y.value.val ∧ y.value.val ≤ 8) <;>
    simp [h, h2]

theorem header_of (x y : quic.varint.VarInt) : FPI.of x y = ok ⟨x, y⟩ := rfl

theorem first_total (x : quic.varint.VarInt) : ∃ r, FPI.first x = ok r := ⟨_, header_first x⟩
theorem second_total (x y : quic.varint.VarInt) : ∃ r, FPI.second x y = ok r :=
  ⟨_, header_second x y⟩
theorem of_total (x y : quic.varint.VarInt) : ∃ t, FPI.of x y = ok t := ⟨_, header_of x y⟩

/-- Where the payload of a type is read: its integer first, a SETTINGS
payload, or octets. -/
def atOf (t : Nat) : http3.FrameAt :=
  if IdType t then .Id else if t = 4 then .Settings else .Bytes

/-- The payload the reader keeps no room for (section 7.2.4.1 leaves the
size of SETTINGS to the receiver; RFC 9218 bounds `PRIORITY_UPDATE`). -/
def OverLimit (t len : Nat) : Prop :=
  (t = 4 ∧ 2048 < len) ∨ ((t = 984832 ∨ t = 984833) ∧ 4104 < len)

instance (t len : Nat) : Decidable (OverLimit t len) := by unfold OverLimit; infer_instance

/-- The reader after `begin` with a payload to read. -/
def begun (s : http3.ReadFrame) (H : http3.FrameHeader) : http3.ReadFrame :=
  { s with header := H, «at» := atOf H.kind.value.val, body := s.used, start := s.used, left := H.length.value }

theorem len_zero (H : http3.FrameHeader) : H.length.value = 0#u64 ↔ H.length.value.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem gt_lim (n l : U64) : n > l ↔ l.val < n.val := by
  constructor <;> intro h <;> scalar_tac

/-- Closes a case of `begin_eq` whose frame type is a literal. -/
macro "begin_lit" : tactic => `(tactic| (
  (try simp_all (config := { decide := true }) [OverLimit, gt_lim, at_eq, len_zero])
  all_goals (try (split <;> (try (rename_i heq; exfalso; revert heq; decide)) <;> (try omega)))
  all_goals (try (split <;> (try (rename_i heq; exfalso; revert heq; decide)) <;> (try omega)))
  all_goals (try simp_all (config := { decide := true }) [IdType, at_eq, len_zero])
  all_goals (try rfl)))

/-- `begin` on a header: refused when the reader keeps no room for its
payload; then, with a payload, ready to read it; with none, refused when the
type's payload starts with an integer, else finished. -/
theorem begin_eq (s : http3.ReadFrame) (H : http3.FrameHeader) :
    (OverLimit H.kind.value.val H.length.value.val →
      http3.ReadFrame.begin s H = ok (.Err .Limit, { s with header := H })) ∧
    (¬ OverLimit H.kind.value.val H.length.value.val → H.length.value.val ≠ 0 →
      http3.ReadFrame.begin s H = ok (.Ok none, begun s H)) ∧
    (¬ OverLimit H.kind.value.val H.length.value.val → H.length.value.val = 0 →
      IdType H.kind.value.val → http3.ReadFrame.begin s H = ok (.Err .Length, begun s H)) ∧
    (¬ OverLimit H.kind.value.val H.length.value.val → H.length.value.val = 0 →
      ¬ IdType H.kind.value.val →
      http3.ReadFrame.begin s H = (do
        let (r, s1) ← http3.ReadFrame.finish (begun s H)
        match r with
        | .Ok v => ok (.Ok (some v), s1)
        | .Err e => ok (.Err e, s1))) := by
  obtain ⟨o, ho, h4, hp, hn⟩ := local_limit_eq H.kind.value
  have hz := len_zero H
  unfold http3.ReadFrame.begin begun atOf
  rw [ho, bind_ok]
  have lit : ∀ n : Nat, ∀ lit : U64, lit.val = n → H.kind.value.val = n → H.kind.value = lit :=
    fun n lit hl h => UScalar.eq_of_val_eq (by rw [h, hl])
  by_cases t4 : H.kind.value.val = 4
  · obtain ⟨l, rfl, hl⟩ := h4 t4
    simp only [lit 4 4#u64 rfl t4]
    refine ⟨fun h => ?_, fun h hn0 => ?_, fun h hz0 hid => ?_, fun h hz0 hid => ?_⟩ <;>
      begin_lit
  by_cases tp : H.kind.value.val = 984832 ∨ H.kind.value.val = 984833
  · obtain ⟨l, rfl, hl⟩ := hp tp
    rcases tp with tp | tp
    · simp only [lit _ 984832#u64 rfl tp]
      refine ⟨fun h => ?_, fun h hn0 => ?_, fun h hz0 hid => ?_, fun h hz0 hid => ?_⟩ <;>
        begin_lit
    · simp only [lit _ 984833#u64 rfl tp]
      refine ⟨fun h => ?_, fun h hn0 => ?_, fun h hz0 hid => ?_, fun h hz0 hid => ?_⟩ <;>
        begin_lit
  have hq1 : H.kind.value.val ≠ 984832 := fun h => tp (Or.inl h)
  have hq2 : H.kind.value.val ≠ 984833 := fun h => tp (Or.inr h)
  rw [hn t4 hq1 hq2]
  have hnl : ¬ OverLimit H.kind.value.val H.length.value.val := by
    simp [OverLimit, t4, hq1, hq2]
  refine ⟨fun h => absurd h hnl, ?_⟩
  simp only [hnl, not_false_eq_true, forall_const]
  by_cases t3 : H.kind.value.val = 3
  · simp only [lit 3 3#u64 rfl t3]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  by_cases t5 : H.kind.value.val = 5
  · simp only [lit 5 5#u64 rfl t5]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  by_cases t7 : H.kind.value.val = 7
  · simp only [lit 7 7#u64 rfl t7]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  by_cases t13 : H.kind.value.val = 13
  · simp only [lit 13 13#u64 rfl t13]
    refine ⟨fun hn0 => ?_, fun hz0 hid => ?_, fun hz0 hid => ?_⟩ <;> begin_lit
  have hnid : ¬ IdType H.kind.value.val := by simp [IdType, t3, t5, t7, t13, hq1, hq2]
  have ht4 : ¬ IdType 4 := by decide
  refine ⟨fun hn0 => ?_, fun hz0 hid => absurd hid hnid, fun hz0 hid => ?_⟩ <;>
  split <;> first
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t3)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t5)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t7)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t13)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) hq1)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) hq2)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) t4)
    | skip
  · simp only [bind_ok, hz, hn0, ↓reduceIte, hnid, t4]
  · simp only [bind_ok, hz, hz0, ↓reduceIte, hnid, t4, at_eq]
    rfl


/-- The payload of a frame whose payload is only spanned. -/
def spanned (t : Nat) (sp : fictionet_codec.parse.Span) : http3.Payload :=
  if t = 0 then .Data sp else if t = 1 then .Headers sp else .Unknown sp

/-- A type this document does not define and that is not reserved by
HTTP/2 or RFC 9218's `PRIORITY_UPDATE`. -/
def Unknown (t : Nat) : Prop := 9 < t ∧ t ≠ 13 ∧ t ≠ 984832 ∧ t ≠ 984833

theorem known_kind_unknown (k : U64) (h : Unknown k.val) : http3.known_kind k = ok false := by
  obtain ⟨h9, h13, h1, h2⟩ := h
  unfold http3.known_kind
  have hz : (0#u64) ≤ k := by scalar_tac
  have hn9 : ¬ k ≤ 9#u64 := by scalar_tac
  simp only [hz, ↓reduceIte, hn9]
  split <;> first
    | (exfalso; revert h13; decide)
    | (exfalso; revert h1; decide)
    | (exfalso; revert h2; decide)
    | rfl

/-- Closes a case of a `finish` lemma whose frame type is a literal. -/
macro "fin_lit" : tactic => `(tactic| (
  (try (split <;> (try (exfalso; simp (config := { decide := true }) at *; done))))
  all_goals (try simp_all (config := { decide := true }) [http3.ReadFrame.finish_frame, http3.Payload.fits])
  all_goals (try rfl)))

/-- `finish` on a frame whose payload is only spanned: DATA, HEADERS, or
a type this document does not define. -/
theorem finish_spanned (S : http3.ReadFrame) (h : S.header.kind.value.val = 0 ∨
    S.header.kind.value.val = 1 ∨ Unknown S.header.kind.value.val) :
    http3.ReadFrame.finish S =
      ok (.Ok ⟨S.header, spanned S.header.kind.value.val ⟨S.start, S.used⟩⟩, { S with «at» := .Done }) := by
  rcases h with h | h | h
  · have hk : S.header.kind.value = 0#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    fin_lit
  · have hk : S.header.kind.value = 1#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    fin_lit
  · have hu := h
    obtain ⟨h9, h13, h1, h2⟩ := h
    have h0 : S.header.kind.value.val ≠ 0 := by omega
    have h1' : S.header.kind.value.val ≠ 1 := by omega
    have h3 : S.header.kind.value.val ≠ 3 := by omega
    have h4 : S.header.kind.value.val ≠ 4 := by omega
    have h5 : S.header.kind.value.val ≠ 5 := by omega
    have h7 : S.header.kind.value.val ≠ 7 := by omega
    simp only [http3.ReadFrame.finish, spanned, h0, h1', ↓reduceIte]
    split <;> first
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h0)
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h1')
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h3)
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h4)
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h5)
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h7)
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h13)
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h1)
      | (rename_i heq; exact absurd (by rw [heq]; rfl) h2)
      | skip
    simp [http3.ReadFrame.finish_frame, http3.Payload.fits, known_kind_unknown _ hu]

/-- The payload of a frame that is one integer. -/
def oneInt (t : Nat) (v : quic.varint.VarInt) : http3.Payload :=
  if t = 3 then .CancelPush v else if t = 7 then .Goaway v else .MaxPushId v

/-- `finish` on `CANCEL_PUSH`, `GOAWAY` or `MAX_PUSH_ID`. -/
theorem finish_one (S : http3.ReadFrame) (h : OneInt S.header.kind.value.val) :
    http3.ReadFrame.finish S =
      ok (.Ok ⟨S.header, oneInt S.header.kind.value.val S.id⟩, { S with «at» := .Done }) := by
  rcases h with h | h | h
  · have hk : S.header.kind.value = 3#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    fin_lit
  · have hk : S.header.kind.value = 7#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    fin_lit
  · have hk : S.header.kind.value = 13#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    fin_lit

/-- `finish` on `PUSH_PROMISE`. -/
theorem finish_push (S : http3.ReadFrame) (h : S.header.kind.value.val = 5) :
    http3.ReadFrame.finish S =
      ok (.Ok ⟨S.header, .PushPromise ⟨S.id, ⟨S.start, S.used⟩⟩⟩, { S with «at» := .Done }) := by
  have hk : S.header.kind.value = 5#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp only [http3.ReadFrame.finish, hk]
  fin_lit

/-- `finish` on `PRIORITY_UPDATE` gives an outcome, the octets counted as
they were. -/
theorem finish_priority (S : http3.ReadFrame)
    (h : S.header.kind.value.val = 984832 ∨ S.header.kind.value.val = 984833) :
    ∃ r S', http3.ReadFrame.finish S = ok (r, S') ∧ S'.used = S.used := by
  rcases h with h | h
  · have hk : S.header.kind.value = 984832#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    simp only [http3.ReadFrame.finish_frame, http3.Payload.fits, core.num.U64.is_multiple_of,
      UScalar.is_multiple_of]
    by_cases hc : S.id.value.val % 4 = 0 <;> simp [hc, hk]
  · have hk : S.header.kind.value = 984833#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    simp only [http3.ReadFrame.finish_frame, http3.Payload.fits]
    simp [hk]

/-- What `finish` gives on `PRIORITY_UPDATE`, when it gives a frame: the
header, and the element ID and the span of the octets after it. -/
theorem finish_priority_out (S : http3.ReadFrame)
    (h : S.header.kind.value.val = 984832 ∨ S.header.kind.value.val = 984833)
    (f : http3.Frame) (S' : http3.ReadFrame) (hf : http3.ReadFrame.finish S = ok (.Ok f, S')) :
    f.header = S.header ∧ ∃ p : http3.PriorityUpdate,
      (f.payload = .PriorityUpdateRequest p ∨ f.payload = .PriorityUpdatePush p) ∧
      p.element = S.id ∧ p.value = ⟨S.start, S.used⟩ := by
  rcases h with h | h
  · have hk : S.header.kind.value = 984832#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk] at hf
    split at hf <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    simp only [http3.ReadFrame.finish_frame, http3.Payload.fits, core.num.U64.is_multiple_of,
      UScalar.is_multiple_of] at hf
    by_cases hc : S.id.value.val % 4 = 0
    · simp [hc, hk] at hf
      obtain ⟨rfl, -⟩ := hf
      exact ⟨rfl, _, Or.inl rfl, rfl, rfl⟩
    · simp [hc, hk] at hf
  · have hk : S.header.kind.value = 984833#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk] at hf
    split at hf <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    simp only [http3.ReadFrame.finish_frame, http3.Payload.fits] at hf
    simp [hk] at hf
    obtain ⟨rfl, -⟩ := hf
    exact ⟨rfl, _, Or.inr rfl, rfl, rfl⟩

/-- `finish` on a SETTINGS frame whose payload ends after a whole
parameter: the settings, their span moved to where the payload is. -/
theorem finish_settings_whole (S : http3.ReadFrame) (h : S.header.kind.value.val = 4)
    (ps : List Http3Spec.Setting) (e : List U8) (hs : SetAt S.settings ps e [])
    (hov : S.body.val + S.settings.used.val ≤ Usize.max) :
    ∃ sp : fictionet_codec.parse.Span, sp.start.val = S.body.val ∧
      sp.end.val = S.settings.used.val + S.body.val ∧
      ∃ S', http3.ReadFrame.finish S =
        ok (.Ok ⟨S.header, .Settings ⟨⟨sp, S.settings.count⟩⟩⟩, S') ∧ S'.at = .Done ∧
        S'.used = S.used := by
  have hk : S.header.kind.value = 4#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  obtain ⟨hend, -⟩ := set_end_whole S.settings ps e hs
  obtain ⟨a, ha, hav⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := S.body)
    (by have : (0#usize).val = 0 := rfl; scalar_tac))
  have hca : Usize.checked_add 0#usize S.body = some a := by
    have hc := Usize.checked_add_bv_spec 0#usize S.body
    split at hc
    · rename_i z hz
      rw [hz]; congr 1; apply UScalar.eq_of_val_eq; rw [hc.2.1, hav]
    · have : (0#usize).val = 0 := rfl; scalar_tac
  obtain ⟨b, hcb, hbv⟩ : ∃ b : Usize, Usize.checked_add S.settings.used S.body = some b ∧
      b.val = S.settings.used.val + S.body.val := by
    have hc := Usize.checked_add_bv_spec S.settings.used S.body
    split at hc
    · rename_i z hz; exact ⟨z, hz, hc.2.1⟩
    · omega
  refine ⟨⟨a, b⟩, by rw [hav]; simp, hbv,
    { S with settings := { S.settings with done := true, out := none }, «at» := .Done }, ?_, rfl, rfl⟩
  simp only [http3.ReadFrame.finish, hk]
  split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
  simp only [hend, Library.result_branch_ok, bind_ok, Library.option_take,
    http3.ReadSettings.Insts.Fictionet_codecMachineSourceResultFedSettingsError.next, uncurry_apply_pair,
    core.option.Option.ok_or, fictionet_codec.parse.Fed.found, http3.Settings.shifted,
    fictionet_codec.parse.Span.shifted, lift, hca, hcb, http3.SettingList.new,
    http3.ReadFrame.finish_frame, http3.Payload.fits]
  simp [h]

/-- `finish` on a SETTINGS frame whose payload ends inside a parameter. -/
theorem finish_settings_cut (S : http3.ReadFrame) (h : S.header.kind.value.val = 4)
    (ps : List Http3Spec.Setting) (e r : List U8) (hs : SetAt S.settings ps e r) (hr : r ≠ []) :
    http3.ReadFrame.finish S = ok (.Err (.Shape .Cut), S) := by
  have hk : S.header.kind.value = 4#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  obtain ⟨hend, -⟩ := set_end_cut S.settings ps e r hs hr
  simp only [http3.ReadFrame.finish, hk]
  split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
  simp only [hend, Library.result_branch_err, bind_ok, uncurry_apply_pair,
    Library.result_residual_same]

end Http3Rfc.Frame
