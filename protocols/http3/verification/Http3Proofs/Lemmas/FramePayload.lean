import Http3Proofs.Lemmas.FrameSteps

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One octet of a frame payload: `payload_byte` in closed form

By where the reader is (`FrameAt`) and the frame type. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings Http3Rfc.Kinds

namespace Http3Rfc.Frame

theorem u64_ne (x : U64) : (x != 0#u64) = decide (x.val ≠ 0) := by
  by_cases h : x.val = 0
  · have : x = 0#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst this; simp
  · have hne : x ≠ 0#u64 := fun e => h (by rw [e]; rfl)
    simp [hne, h]

theorem u64_eq0 (x : U64) : (x = 0#u64) ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

/-- The payload octets of a frame whose payload is only spanned. -/
theorem pb_bytes (S : http3.ReadFrame) (c : U8) (ha : S.at = .Bytes)
    (hp : S.header.kind.value.val ≠ 984832 ∧ S.header.kind.value.val ≠ 984833) :
    http3.ReadFrame.payload_byte S c = ok (.Ok (), S) := by
  simp only [http3.ReadFrame.payload_byte, ha]
  split <;> first
    | (rename_i heq; exact absurd (by rw [heq]; rfl) hp.1)
    | (rename_i heq; exact absurd (by rw [heq]; rfl) hp.2)
    | simp

/-- A `PRIORITY_UPDATE` payload octet: kept or refused. -/
theorem pb_bytes_priority (S : http3.ReadFrame) (c : U8) (ha : S.at = .Bytes) :
    ∃ r, http3.ReadFrame.payload_byte S c = ok (r, S) := by
  have key : ∀ x, http3.ReadFrame.payload_byte S c = x → ∃ r, x = ok (r, S) := by
    intro x hx
    simp only [http3.ReadFrame.payload_byte, ha] at hx
    repeat' (first
      | (subst hx; exact ⟨_, rfl⟩)
      | (simp only [bind_ok] at hx)
      | (split at hx))
  exact key _ rfl

/-- A SETTINGS payload octet goes to the SETTINGS reader. -/
theorem pb_settings (S : http3.ReadFrame) (c : U8) (ha : S.at = .Settings) (rs : http3.ReadSettings)
    (hrs : setByte S.settings c = ok rs) :
    (rs.out = none →
      http3.ReadFrame.payload_byte S c = ok (.Ok (), { S with settings := rs })) ∧
    (∀ e, rs.out = some (.Err e) →
      http3.ReadFrame.payload_byte S c = ok (.Err e, { S with settings := { rs with out := none } })) := by
  constructor
  · intro ho
    simp only [setByte] at hrs
    simp only [http3.ReadFrame.payload_byte, ha, hrs, bind_ok,
      http3.ReadSettings.Insts.Fictionet_codecMachineSourceResultFedSettingsError.next, Library.option_take,
      uncurry_apply_pair, ho, found_none, Library.result_branch_ok]
    congr
    cases rs; simp_all
  · intro e ho
    simp only [setByte] at hrs
    simp only [http3.ReadFrame.payload_byte, ha, hrs, bind_ok,
      http3.ReadSettings.Insts.Fictionet_codecMachineSourceResultFedSettingsError.next, Library.option_take,
      uncurry_apply_pair, ho, found_err, Library.result_branch_err, Library.result_residual_same]

/-- An octet of the payload's leading integer that does not end it. -/
theorem pb_id_more (S : http3.ReadFrame) (c : U8) (ha : S.at = .Id) (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte S.integer c = ok i)
    (ho : i.out = none) :
    http3.ReadFrame.payload_byte S c =
      ok (if S.left.val = 0 then .Err .Length else .Ok (), { S with integer := i }) := by
  simp only [http3.ReadFrame.payload_byte, ha, hi, bind_ok, int_next_eq, uncurry_apply_pair, ho,
    found_none, Library.result_branch_ok, clear_out i ho, u64_eq0]
  split <;> rfl

/-- The last octet of the payload's leading integer `v`, of a frame whose
payload is one integer: refused when octets of the payload are left, else
the integer, the payload read. -/
theorem pb_id_one (S : http3.ReadFrame) (c : U8) (ha : S.at = .Id) (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte S.integer c = ok i)
    (v : quic.varint.VarInt) (ho : i.out = some (.Ok (.Last v))) (ht : OneInt S.header.kind.value.val) :
    http3.ReadFrame.payload_byte S c =
      ok (if S.left.val ≠ 0 then .Err .Length else .Ok (),
        if S.left.val ≠ 0 then { S with integer := { i with out := none }, id := v, start := S.used }
        else { S with integer := { i with out := none }, id := v, «at» := .Bytes, start := S.used }) := by
  have hnp : S.header.kind.value.val ≠ 984832 ∧ S.header.kind.value.val ≠ 984833 := by
    rcases ht with h | h | h <;> omega
  simp only [http3.ReadFrame.payload_byte, ha, hi, bind_ok, int_next_eq, uncurry_apply_pair, ho,
    found_last, Library.result_branch_ok]
  rcases ht with h | h | h
  · have hk : S.header.kind.value = 3#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    by_cases hl : S.left.val = 0 <;> simp (config := { decide := true }) [u64_ne, hl]
  · have hk : S.header.kind.value = 7#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    by_cases hl : S.left.val = 0 <;> simp (config := { decide := true }) [u64_ne, hl]
  · have hk : S.header.kind.value = 13#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    by_cases hl : S.left.val = 0 <;> simp (config := { decide := true }) [u64_ne, hl]

/-- The last octet of a `PUSH_PROMISE`'s push ID: the field section
follows. -/
theorem pb_id_push (S : http3.ReadFrame) (c : U8) (ha : S.at = .Id) (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte S.integer c = ok i)
    (v : quic.varint.VarInt) (ho : i.out = some (.Ok (.Last v))) (ht : S.header.kind.value.val = 5) :
    http3.ReadFrame.payload_byte S c =
      ok (.Ok (), { S with integer := { i with out := none }, id := v, «at» := .Bytes, start := S.used }) := by
  have hk : S.header.kind.value = 5#u64 := UScalar.eq_of_val_eq (by rw [ht]; rfl)
  simp only [http3.ReadFrame.payload_byte, ha, hi, bind_ok, int_next_eq, uncurry_apply_pair, ho,
    found_last, Library.result_branch_ok, hk]
  split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
  simp (config := { decide := true })

/-- The last octet of a `PRIORITY_UPDATE`'s element ID: some outcome; when
it is kept, the priority field value follows. -/
theorem pb_id_priority (S : http3.ReadFrame) (c : U8) (ha : S.at = .Id) (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte S.integer c = ok i)
    (v : quic.varint.VarInt) (ho : i.out = some (.Ok (.Last v)))
    (ht : S.header.kind.value.val = 984832 ∨ S.header.kind.value.val = 984833) :
    ∃ r S', http3.ReadFrame.payload_byte S c = ok (r, S') ∧
      (r = .Ok () → S' = { S with integer := { i with out := none }, id := v, «at» := .Bytes, start := S.used }) := by
  have hne : ¬ OneInt S.header.kind.value.val := by rcases ht with h | h <;> simp [OneInt, h]
  have key : ∀ x, http3.ReadFrame.payload_byte S c = x → ∃ r S', x = ok (r, S') ∧
      (r = .Ok () → S' = { S with integer := { i with out := none }, id := v, «at» := .Bytes, start := S.used }) := by
    intro x hx
    simp only [http3.ReadFrame.payload_byte, ha, hi, bind_ok, int_next_eq, uncurry_apply_pair, ho,
      found_last, Library.result_branch_ok] at hx
    repeat' (first
      | (subst hx; exact ⟨_, _, rfl, fun _ => rfl⟩)
      | (subst hx; exact ⟨_, _, rfl, fun h => nomatch h⟩)
      | (simp only [bind_ok, lift, core.num.U64.is_multiple_of, UScalar.is_multiple_of] at hx)
      | (split at hx))
    all_goals (exfalso; simp_all (config := { decide := true }) [OneInt])
  exact key _ rfl

end Http3Rfc.Frame
