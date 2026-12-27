import Http3Proofs.Effect.PayloadFits
import Http3Proofs.Lemmas.Settings

set_option autoImplicit false

/-! # Effect lemmas for `http3.ReadFrame.{finish_frame, finish, finish_byte}`

Single owning `Effect` module for `http3.ReadFrame.finish_frame`,
`http3.ReadFrame.finish`, and `http3.ReadFrame.finish_byte`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Settings Http3Rfc.Kinds

namespace Http3Rfc.Frame

/-- The payload of a frame whose payload is only spanned. -/
def spanned (t : Nat) (sp : fictionet_codec.parse.Span) : http3.Payload :=
  if t = 0 then .Data sp else if t = 1 then .Headers sp else .Unknown sp

/-- The payload of a frame that is one integer. -/
def oneInt (t : Nat) (v : quic.varint.VarInt) : http3.Payload :=
  if t = 3 then .CancelPush v else if t = 7 then .Goaway v else .MaxPushId v

theorem finish_byte_more (s : http3.ReadFrame) (h : s.left.val ≠ 0) :
    http3.ReadFrame.finish_byte s = ok (.Ok none, s) := by
  have : ¬ s.left = 0#u64 := fun e => h (by rw [e]; rfl)
  simp [http3.ReadFrame.finish_byte, this]

theorem finish_byte_last (s : http3.ReadFrame) (h : s.left.val = 0) :
    http3.ReadFrame.finish_byte s = (do
      let (r, s1) ← http3.ReadFrame.finish s
      match r with
      | .Ok v => ok (.Ok (some v), s1)
      | .Err e => ok (.Err e, s1)) := by
  have : s.left = 0#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp only [http3.ReadFrame.finish_byte, this, ↓reduceIte]
  rfl

/-- Closes a case of a `finish` lemma whose frame type is a literal. -/
macro "fin_lit" : tactic => `(tactic| (
  (try (split <;> (try (exfalso; simp (config := { decide := true }) at *; done))))
  all_goals (try (
    unfold http3.ReadFrame.finish_frame
    first
      | rw [payload_fits_data]
      | rw [payload_fits_headers]
      | rw [payload_fits_cancelPush]
      | rw [payload_fits_settings]
      | rw [payload_fits_pushPromise]
      | rw [payload_fits_goaway]
      | rw [payload_fits_maxPushId]
    simp_all (config := { decide := true })))
  all_goals (try rfl)))

/-- `finish` on a frame whose payload is only spanned: DATA, HEADERS, or
a type this document does not define. -/
theorem finish_spanned (S : http3.ReadFrame) (h : S.header.kind.value.val = 0 ∨
    S.header.kind.value.val = 1 ∨ Unknown S.header.kind.value.val) :
    http3.ReadFrame.finish S =
      ok (.Ok { http3.Frame.EMPTY with
        header := S.header
        payload := spanned S.header.kind.value.val
          { fictionet_codec.parse.Span.EMPTY with start := S.start, «end» := S.used } },
        { S with «at» := .Done }) := by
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
      | (unfold http3.ReadFrame.finish_frame; rw [payload_fits_unknown_true _ _ hu]; simp)

/-- `finish` on `CANCEL_PUSH`, `GOAWAY` or `MAX_PUSH_ID`. -/
theorem finish_one (S : http3.ReadFrame) (h : OneInt S.header.kind.value.val) :
    http3.ReadFrame.finish S =
      ok (.Ok { http3.Frame.EMPTY with
        header := S.header
        payload := oneInt S.header.kind.value.val S.id }, { S with «at» := .Done }) := by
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

/-- Result of `finish` on `PUSH_PROMISE`. -/
structure PushFinishOut (S : http3.ReadFrame) where
  frame : http3.Frame
  pp : http3.PushPromise
  fin_eq : http3.ReadFrame.finish S = ok (.Ok frame, { S with «at» := .Done })
  header_eq : frame.header = S.header
  payload_eq : frame.payload = .PushPromise pp
  id_eq : pp.push_id = S.id
  start_eq : pp.field_section.start = S.start
  end_eq : pp.field_section.end = S.used

/-- `finish` on `PUSH_PROMISE`. -/
theorem finish_push (S : http3.ReadFrame) (h : S.header.kind.value.val = 5) :
    Nonempty (PushFinishOut S) := by
  have hk : S.header.kind.value = 5#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  let pp : http3.PushPromise := http3.PushPromise.mk S.id (fictionet_codec.parse.Span.mk S.start S.used)
  have hfe : http3.ReadFrame.finish S =
      ok (.Ok { http3.Frame.EMPTY with header := S.header, payload := .PushPromise pp },
        { S with «at» := .Done }) := by
    simp only [http3.ReadFrame.finish, hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    unfold http3.ReadFrame.finish_frame
    rw [payload_fits_pushPromise]
    simp [hk, pp]
  exact ⟨{
    frame := { http3.Frame.EMPTY with header := S.header, payload := .PushPromise pp }
    pp := pp
    fin_eq := hfe
    header_eq := rfl
    payload_eq := rfl
    id_eq := rfl
    start_eq := rfl
    end_eq := rfl
  }⟩

/-- `finish` on `PRIORITY_UPDATE` gives an outcome, the octets counted as they were. -/
theorem finish_priority (S : http3.ReadFrame)
    (h : S.header.kind.value.val = 984832 ∨ S.header.kind.value.val = 984833) :
    ∃ r S', http3.ReadFrame.finish S = ok (r, S') ∧ S'.used = S.used := by
  rcases h with h | h
  · have hk : S.header.kind.value = 984832#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    unfold http3.ReadFrame.finish_frame
    rw [payload_fits_priorityUpdateRequest]
    simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of]
    by_cases hc : S.id.value.val % 4 = 0 <;> simp [hc, hk]
  · have hk : S.header.kind.value = 984833#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    unfold http3.ReadFrame.finish_frame
    rw [payload_fits_priorityUpdatePush]
    simp [hk]

/-- Output of `finish` on `PRIORITY_UPDATE` when it succeeds. -/
structure PriorityFinishOut (S : http3.ReadFrame) (f : http3.Frame) where
  header_eq : f.header = S.header
  update : http3.PriorityUpdate
  payload_eq : f.payload = .PriorityUpdateRequest update ∨ f.payload = .PriorityUpdatePush update
  element_eq : update.element = S.id
  start_eq : update.value.start = S.start
  end_eq : update.value.end = S.used

/-- What `finish` gives on `PRIORITY_UPDATE`, when it gives a frame: the
header, and the element ID and the span of the octets after it. -/
theorem finish_priority_out (S : http3.ReadFrame)
    (h : S.header.kind.value.val = 984832 ∨ S.header.kind.value.val = 984833)
    (f : http3.Frame) (S' : http3.ReadFrame) (hf : http3.ReadFrame.finish S = ok (.Ok f, S')) :
    Nonempty (PriorityFinishOut S f) := by
  rcases h with h | h
  · have hk : S.header.kind.value = 984832#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk] at hf
    split at hf <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    unfold http3.ReadFrame.finish_frame at hf
    rw [payload_fits_priorityUpdateRequest] at hf
    simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of] at hf
    by_cases hc : S.id.value.val % 4 = 0
    · simp [hc, hk] at hf
      obtain ⟨rfl, -⟩ := hf
      exact ⟨{
        header_eq := rfl, update := _, payload_eq := Or.inl rfl,
        element_eq := rfl, start_eq := rfl, end_eq := rfl }⟩
    · simp [hc, hk] at hf
  · have hk : S.header.kind.value = 984833#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [http3.ReadFrame.finish, hk] at hf
    split at hf <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    unfold http3.ReadFrame.finish_frame at hf
    rw [payload_fits_priorityUpdatePush] at hf
    simp [hk] at hf
    obtain ⟨rfl, -⟩ := hf
    exact ⟨{
      header_eq := rfl, update := _, payload_eq := Or.inr rfl,
      element_eq := rfl, start_eq := rfl, end_eq := rfl }⟩

/-- Output of `finish` on a whole SETTINGS frame. -/
structure SettingsFinishOut (S : http3.ReadFrame) where
  sp : fictionet_codec.parse.Span
  start_eq : sp.start.val = S.body.val
  end_eq : sp.end.val = S.settings.used.val + S.body.val
  S' : http3.ReadFrame
  fin_eq : http3.ReadFrame.finish S =
    ok (.Ok { http3.Frame.EMPTY with
      header := S.header
      payload := .Settings { http3.Settings.EMPTY with entries := { http3.SettingList.EMPTY with
        span := sp, count := S.settings.count } } }, S')
  at_done : S'.at = .Done
  used_eq : S'.used = S.used

/-- `finish` on a SETTINGS frame whose payload ends after a whole
parameter: the settings, their span moved to where the payload is. -/
theorem finish_settings_whole (S : http3.ReadFrame) (h : S.header.kind.value.val = 4)
    (ps : List Http3Spec.Setting) (e : List U8) (hs : SetAt S.settings ps e [])
    (hov : S.body.val + S.settings.used.val ≤ Usize.max) :
    Nonempty (SettingsFinishOut S) := by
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
  let sp : fictionet_codec.parse.Span := { fictionet_codec.parse.Span.EMPTY with start := a, «end» := b }
  exact ⟨{
    sp := sp
    start_eq := by show a.val = S.body.val; rw [hav]; simp
    end_eq := hbv
    S' := { S with settings := { S.settings with done := true, out := none }, «at» := .Done }
    fin_eq := by
      simp only [http3.ReadFrame.finish, hk]
      split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
      have hca' : Usize.checked_add fictionet_codec.parse.Span.EMPTY.start S.body = some a := by
        rw [span_empty_start]
        exact hca
      have hsh := settings_shifted_spec
        { http3.Settings.EMPTY with entries := { http3.SettingList.EMPTY with
            span := { fictionet_codec.parse.Span.EMPTY with «end» := S.settings.used },
            count := S.settings.count } } S.body a b hca' hcb
      simp only [hend, Library.result_branch_ok, bind_ok, uncurry_apply_pair,
        readSettings_next_eq, core.option.Option.ok_or]
      rw [fed_found_last]
      simp only [bind_ok, hsh, Library.result_branch_ok]
      unfold http3.ReadFrame.finish_frame
      rw [payload_fits_settings]
      simp [hk, sp]
    at_done := rfl
    used_eq := rfl
  }⟩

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
