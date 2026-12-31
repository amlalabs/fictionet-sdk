import Http1Engine.Effect.Http1.RetryEncoderSafe
import Http1BridgeStartLineSpec

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1Bridge Http1Bridge.Encoder Http1Rfc.SendHead http1.encoder http1.send
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts

variable {K H : Type} {L : Usize} (api : http1.send.Knowledge K)

theorem write_returns (out : Slice U8) (i : Usize) (v : Slice U8) :
    ∃ result, http1.encoder.write out i v = ok result := by
  obtain ⟨r, ran, _⟩ := write_spec out i v
  exact ⟨_, ran⟩

theorem request_line_returns (e : Encoder K L) (out method target : Slice U8)
    (v : http1.start.Version) :
    ∃ result, Encoder.request_line api e out method target v = ok result := by
  obtain ⟨a, version, _⟩ := version_octets_spec v
  unfold Encoder.request_line
  cases state : e.state <;>
    simp only [sendable_spec, lift, bind_ok, uncurry_apply_pair, refuse_eq,
      version] <;> try exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  obtain ⟨⟨first, o₁⟩, m⟩ := write_returns out 0#usize method
  simp only [m, bind_ok, uncurry_apply_pair]
  cases first with
  | none => simp [bind_ok, uncurry_apply_pair]
  | some p =>
    let sp := (Array.make 1#usize [32#u8]).to_slice
    obtain ⟨⟨space, o₂⟩, s⟩ := write_returns o₁ p sp
    simp only [sp] at s
    simp only [s, bind_ok, uncurry_apply_pair]
    cases space with
    | none => simp [bind_ok, uncurry_apply_pair]
    | some i =>
      obtain ⟨⟨stop, o₃⟩, t⟩ := write_returns o₂ i target
      simp only [t, bind_ok, uncurry_apply_pair]
      cases stop with
      | none => simp [bind_ok, uncurry_apply_pair]
      | some j =>
        obtain ⟨⟨space, o₄⟩, sep⟩ := write_returns o₃ j sp
        simp only [sp] at sep
        simp only [sep, bind_ok, uncurry_apply_pair]
        cases space with
        | none => simp [bind_ok, uncurry_apply_pair]
        | some k =>
          obtain ⟨⟨last, o₅⟩, ver⟩ := write_returns o₄ k a.to_slice
          simp only [ver, bind_ok, uncurry_apply_pair]
          cases last with
          | none => simp
          | some finish =>
            obtain ⟨view, part, _⟩ := part_spec o₅ 0#usize finish
            obtain ⟨_, parsed, _⟩ := request_line_spec view true
            simp only [part, parsed, bind_ok]
            split
            · obtain ⟨⟨n, _⟩, crlf⟩ := write_returns o₅ finish
                (Array.make 2#usize [13#u8, 10#u8]).to_slice
              simp only [crlf, bind_ok, uncurry_apply_pair]
              cases n <;> simp only [exact_spec, bind_ok] <;> exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩

theorem write_fields_returns (head : fields.Head H) (reads : HeadCalls head)
    {e : Encoder K L} {out : Slice U8} (start : Started e out) (h : H) :
    ∃ result, rules.write_fields head api e out h = ok result ∧
      (result.1 = true → Started result.2.1 result.2.2) := by
  obtain ⟨bytes, read⟩ := reads.octets h
  obtain ⟨n, count⟩ := reads.count h
  simp only [rules.write_fields, read, count, bind_ok]
  exact write_loop_preserves api head reads Started
    (fun ⟨_, written⟩ => .inl written.st) (fun w run => field_started api w run) h bytes n 0#usize e out start

open Http1Rfc.SendBody

/-- Validation is attempted only when there is room for the final CRLF.
The headers and name index are exactly those read from the written rows. -/
def HeadValidation (e : Encoder K L) (out : Slice U8)
    (ctx : SendContext) (kind : http1.head.BodyKind) : Prop :=
  ¬ core.num.Usize.saturating_sub out.len e.filled < 2#usize →
  ∀ sec rows bytes h names,
    http1.head.written_section e.rows.list.deref e.count = ok (sec, rows) →
    http1.class.part out 0#usize e.filled = ok bytes →
    Headers.new bytes rows e.count sec = ok h →
    Names.build e.head_names h = ok names →
    ∃ facts, Encoder.head_facts api
      { e with state := .Head, rows := Http1BridgeLines.tableOf (L := L) rows, head_names := names }
      h names ctx kind = ok facts

theorem head_iff_validation {e : Encoder K L} {out : Slice U8} (started : Started e out)
    (ctx : SendContext) (kind : http1.head.BodyKind) :
    (∃ result, Encoder.head api e out ctx kind = ok result) ↔ HeadValidation api e out ctx kind := by
  obtain ⟨fs, written⟩ := started
  have held : e.count.val ≤ e.rows.list.val.length := by rw [written.cnt]; exact written.held
  have width : (Array.make 2#usize [13#u8, 10#u8]).to_slice.len = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp
  simp only [Encoder.head, written.st, lift, bind_ok, uncurry_apply_pair, ↓reduceIte,
    Http1BridgeLines.all_mut_eq, Http1BridgeLines.all_eq, Http1BridgeLines.back_deref,
    refuse_eq, width]
  split
  · rename_i short
    exact ⟨fun _ fit => False.elim (fit short), fun _ => ⟨_, rfl⟩⟩
  rename_i fit
  constructor
  · rintro ⟨_, run⟩ _ sec rows bytes h names sectionRun part made built
    simp only [sectionRun, part, made, built, bind_ok, uncurry_apply_pair] at run
    obtain ⟨facts, call, _⟩ := bind_eq_ok.mp run
    exact ⟨_, call⟩
  · intro validate
    obtain ⟨sec, rows, sectionRun, after⟩ := written_section_spec e.rows.list.deref e.count
      (by simpa using held) (by rw [written.cnt]; exact written.small)
      (fun i lt => by rw [written.cnt] at lt; exact And.left (And.right (And.right (written.rows i lt))))
    obtain ⟨bytes, part, _⟩ := part_spec out 0#usize e.filled
    have headers : ∃ h, Headers.new bytes rows e.count sec = ok h :=
      ⟨_, headers_new_eq _ _ _ _⟩
    obtain ⟨h, made⟩ := headers
    have counts : h.count.val ≤ h.rows.val.length := by
      rw [headers_new_eq] at made
      cases Result.ok_injective made
      simpa [after.2.length] using held
    obtain ⟨names, built, _⟩ := names_build_returns e.head_names h
    obtain ⟨facts, call⟩ := validate fit sec rows bytes h names sectionRun part made built
    obtain ⟨saved, keep⟩ := kept_returns e.accepted h counts
    simp only [sectionRun, part, made, built, call, bind_ok, uncurry_apply_pair, keep]
    obtain ⟨⟨last, buf⟩, write⟩ := write_returns out e.filled
      (Array.make 2#usize [13#u8, 10#u8]).to_slice
    cases kind <;> simp only [write, bind_ok, uncurry_apply_pair] <;>
      (repeat' first | exact ⟨_, rfl⟩ | rw [bind_ok] | split)

end Http1EnginePorts
