import Http1Engine.Effect.Http1.RetryWrittenChecks

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K)

open Http1EngineLengthBody (bind_eq_ok)

variable {h : Headers} {names : Names L} {ctx : http1.send.ClientSendCtx}
  {kind : http1.head.BodyKind}

/-- The sender consults both sets of field rules for a valid start line
with a complete absolute URI, even if the first returns false. -/
def RequestTests (k : K) (ctx : http1.send.ClientSendCtx) (line : http1.start.RequestLine)
    (h : Headers) : Prop :=
  ∀ modern old u,
    http1.start.Version.Insts.CoreCmpPartialEqVersion.eq line.version
      http1.start.Version.HTTP_11 = ok modern →
    http1.start.Version.is_10 line.version = ok old →
    ¬ ((¬ line.valid) || (¬ (modern || (old && ctx.server_rejected_higher_version)))) = true →
    http1.uri.absolute_form ctx.target_uri 0#usize = ok (some u) →
    ¬ (u.end != ctx.target_uri.len) = true →
    (∃ b, http1.send.fields_ok h = ok b) ∧
    (∃ b, http1.send.request_connection api k ctx h = ok b)

private theorem request_head (calls : Queries api) (k : K) (line : http1.start.RequestLine)
    (good : Prepared h) (indexed : names.indexed = true) :
    (∃ b, http1.send.request_head api k ctx line h names kind = ok b) ↔
      RequestTests api k ctx line h := by
  obtain ⟨_, _, chain⟩ := good
  obtain ⟨_, rep⟩ := repeats api calls k h indexed 0#usize true
  obtain ⟨_, trace⟩ := request_content api calls k ctx line h kind
  obtain ⟨_, _, first, expect⟩ := expectations chain false
  have wait : ∃ b, http1.send.request_expect ctx h kind = ok b := by
    cases kind <;> simp only [http1.send.request_expect, Headers.first, first, expect, bind_ok] <;>
      exact ⟨_, rfl⟩
  obtain ⟨_, wait⟩ := wait
  have body (u : http1.uri.Absolute) := target api calls k ctx u line h.bytes
  unfold http1.send.request_head RequestTests
  obtain ⟨uri, parsed, _⟩ := absolute_form_spec ctx.target_uri 0#usize
  constructor
  · rintro ⟨_, run⟩ modern old u ver ten allowed view full
    obtain ⟨_, dest⟩ := body u
    obtain ⟨_, host⟩ := request_host ctx.target_uri u h
    simp only [ver, ten, allowed, view, full, http1.send.repeats, rep,
      host, dest, trace, wait, bind_ok] at run
    obtain ⟨_, fields, more⟩ := bind_eq_ok.mp run
    obtain ⟨_, conn, _⟩ := bind_eq_ok.mp more
    exact ⟨⟨_, fields⟩, ⟨_, conn⟩⟩
  · intro checks
    have ver := version_eq_spec line.version http1.start.Version.HTTP_11
    have ten := is_10_spec line.version
    rw [ver, bind_ok, ten, bind_ok]
    generalize (if line.version.major = http1.start.Version.HTTP_11.major then
      decide (line.version.minor = http1.start.Version.HTTP_11.minor) else false) = modern at ver ⊢
    split
    · exact ⟨_, rfl⟩
    rename_i allowed
    rw [parsed, bind_ok]
    cases uri with
    | none => exact ⟨_, rfl⟩
    | some u =>
      dsimp only
      split
      · exact ⟨_, rfl⟩
      rename_i full
      obtain ⟨_, dest⟩ := body u
      obtain ⟨_, host⟩ := request_host ctx.target_uri u h
      obtain ⟨⟨_, fields⟩, ⟨_, conn⟩⟩ := checks _ _ _ ver ten allowed parsed full
      simp only [fields, http1.send.repeats, rep, host, dest, trace, conn, wait, bind_ok]
      exact ⟨_, rfl⟩

def RequestFields (e : Encoder K L) (h : Headers) (ctx : http1.send.ClientSendCtx) : Prop :=
  match e.line with
  | some line => RequestTests api e.knowledge ctx line h
  | none => ∀ bytes line, http1.class.part h.bytes 0#usize e.start_end = ok bytes →
      http1.start.request_line bytes true = ok line → RequestTests api e.knowledge ctx line h

theorem request_facts (calls : Queries api) (e : Encoder K L)
    (good : Prepared h) (indexed : names.indexed = true) :
    (∃ facts, Encoder.head_facts api e h names (.Request ctx) kind = ok facts) ↔
      RequestFields api e h ctx := by
  have rest (line : http1.start.RequestLine) (cached : Option http1.start.RequestLine) :
      (∃ facts, (do
        let method ← http1.class.part h.bytes 0#usize line.method_end
        let allow_content ← http1.send.request_allows_content method h
        let i ← http1.head.first_of h.section http1.field.EXPECT
        let exp ← http1.field.expect h.bytes h.rows i false
        let s ← lift (Array.to_slice (Array.make 5#usize [84#u8, 82#u8, 65#u8, 67#u8, 69#u8]))
        let trace ← http1.class.exact method s
        let b ← Encoder.request_ok api { e with line := cached } h.bytes h.rows h.section kind
        let b1 ← http1.send.request_head api e.knowledge ctx line h names kind
        ok (HeadFacts.mk (valid := (e.request && b) && b1) (allow_content := allow_content)
          (need_content := exp.continue_100) (trace := trace) (has_clock := false))) = ok facts) ↔
        RequestTests api e.knowledge ctx line h := by
    obtain ⟨m, method⟩ := part h.bytes 0#usize line.method_end
    obtain ⟨_, allow⟩ := allows m h
    have reads := request_head api (kind := kind) (ctx := ctx) calls e.knowledge line good indexed
    obtain ⟨_, _, chain⟩ := good
    obtain ⟨_, _, first, expect⟩ := expectations chain false
    obtain ⟨_, checked⟩ := request_ok api chain { e with line := cached } kind
    simp only [method, allow, first, expect, lift, exact_spec, checked, bind_ok]
    rw [← reads]
    constructor
    · rintro ⟨_, run⟩
      obtain ⟨_, call, _⟩ := bind_eq_ok.mp run
      exact ⟨_, call⟩
    · rintro ⟨_, call⟩
      rw [call, bind_ok]
      exact ⟨_, rfl⟩
  simp only [Encoder.head_facts, Encoder.request_facts, RequestFields]
  cases cached : e.line with
  | some line =>
    simp only [bind_ok, uncurry_apply_pair]
    exact rest line (some line)
  | none =>
    obtain ⟨bytes, view⟩ := part h.bytes 0#usize e.start_end
    obtain ⟨line, read, _⟩ := request_line_spec bytes true
    simp only [view, read, bind_ok, uncurry_apply_pair]
    rw [rest line none]
    exact ⟨fun test _ _ eq parsed => by cases Result.ok_injective eq; rw [read] at parsed
                                        cases Result.ok_injective parsed; exact test,
      fun tests => tests _ _ rfl read⟩

def WrittenTests (e : Encoder K L) (out : Slice U8)
    (test : Encoder K L → Headers → Prop) : Prop :=
  ¬ core.num.Usize.saturating_sub out.len e.filled < 2#usize →
  ∀ sec rows bytes h names,
    http1.head.written_section e.rows.to_slice e.count = ok (sec, rows) →
    http1.class.part out 0#usize e.filled = ok bytes →
    Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec = ok h →
    Names.build e.head_names h = ok names →
    test { e with state := .Head, rows := e.rows.from_slice rows, head_names := names } h

theorem head_tests {e : Encoder K L} {out : Slice U8} (clean : Clean e out)
    (context : SendContext) (kind : http1.head.BodyKind) (test : Encoder K L → Headers → Prop)
    (check : ∀ updated h, Prepared h → updated.head_names.indexed = true →
      ((∃ facts, Encoder.head_facts api updated h updated.head_names context kind = ok facts) ↔
        test updated h)) :
    HeadValidation api e out context kind ↔ WrittenTests e out test := by
  have tests {sec rows bytes h names}
      (sectionRead : http1.head.written_section e.rows.to_slice e.count = ok (sec, rows))
      (view : http1.class.part out 0#usize e.filled = ok bytes)
      (made : Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec = ok h)
      (built : Names.build e.head_names h = ok names) :=
    check { e with state := .Head, rows := e.rows.from_slice rows, head_names := names } h
      (prepare clean sectionRead view made) (by
        have fit : h.count.val ≤ L.val := by
          obtain ⟨_, written, _⟩ := clean
          rw [headers_new_eq] at made
          cases Result.ok_injective made
          exact written.cnt.symm ▸ written.tbl
        obtain ⟨_, ran, valid, _⟩ := names_build_returns e.head_names h fit
        cases Result.ok_injective (ran.symm.trans built)
        exact valid.1)
  constructor <;> intro all fit sec rows bytes h names read view made built
  · exact (tests read view made built).mp (all fit sec rows bytes h names read view made built)
  · exact (tests read view made built).mpr (all fit sec rows bytes h names read view made built)

end Http1EnginePorts.Sender
