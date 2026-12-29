import Http1SendContinue
import Http1Engine.Effect.Http1.RetryRequestTests
import Http1Engine.Effect.Http1.RetryResponseEncoding

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K)

open Http1EngineLengthBody (bind_eq_ok)

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

private theorem bodiless (asked : http1.head.Asked) (status : U16) :
    ∃ result, http1.head.bodiless asked status = ok result := by
  cases asked <;> simp only [http1.head.bodiless, bind_ok] <;>
    repeat' first | exact ⟨_, rfl⟩ | split

theorem response_ok (c : Chained h src fs) (e : Encoder K L) (asked : http1.head.Asked)
    (kind : http1.head.BodyKind) :
    ∃ b, Encoder.response_ok api e h.bytes h.rows h.section asked kind = ok b := by
  obtain ⟨_, list⟩ := lists api c e
  obtain ⟨_, body⟩ := framed c false kind
  obtain ⟨found, result⟩ := bodiless asked e.status
  have same (a : http1.head.BodyKind) : ∃ b, http1.encoder.same_kind a kind = ok b := by
    cases a <;> cases kind <;> exact ⟨_, rfl⟩
  simp only [Encoder.response_ok, list, Head.lines_of_spec, at_least_11_spec, result, body, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | exact same _ | split | rw [bind_ok]

private theorem count (h : Headers) (nm : Slice U8) (i n : Usize) :
    ∃ result, Headers.count_of_loop h.bytes h.rows h.count h.section nm i n = ok result := by
  rw [Headers.count_of_loop.eq_1]
  split
  · obtain ⟨_, read⟩ := name_returns h i
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have more := count h nm j
    cases h
    simp only [read, send_same_spec, inc, bind_ok]
    split <;> rw [bind_ok] <;> exact more _
  · exact ⟨_, rfl⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

private theorem dates (h : Headers) (now : Slice U8) (i : Usize) (correct : Bool) :
    ∃ b, http1.send.dates_equal_loop h.bytes h.rows h.count h.section now i correct = ok b := by
  rw [http1.send.dates_equal_loop.eq_1]
  split
  · obtain ⟨_, read⟩ := name_returns h i
    obtain ⟨_, value⟩ := value_returns h i
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have more := dates h now j
    cases h
    simp only [read, value, lift, send_same_spec, exact_spec, inc, bind_ok]
    exact more _
  · exact ⟨_, rfl⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

private theorem response_dates (ctx : http1.send.ServerSendCtx) (h : Headers) (status : U16) :
    ∃ b, http1.send.response_dates ctx h status = ok b := by
  simp only [http1.send.response_dates, Headers.count_of, http1.send.dates_equal, lift, bind_ok]
  refine CodecInputProofs.bind_total _ _ (count h _ _ _) fun _ => ?_
  repeat' first | exact ⟨_, rfl⟩ | exact dates h _ _ _ | split

private theorem response_body (ctx : http1.send.ServerSendCtx) (status : U16) (kind : http1.head.BodyKind) :
    ∃ b, http1.send.response_body ctx status kind = ok b := by
  simp only [http1.send.response_body, lift, exact_spec, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split

/-- These calls all run once the preliminary field checks have passed.
A negative verdict is a result too. -/
structure ResponseValues (k : K) (ctx : http1.send.ServerSendCtx) (h : Headers)
    (version : http1.start.Version) (status : U16) : Prop where
  codings : ∃ b, http1.send.response_codings ctx h version status = ok b
  length : ∃ b, http1.send.response_length ctx h status = ok b
  upgrade : ∃ b, http1.send.response_upgrade api k ctx h status = ok b
  connection : ∃ b, http1.send.response_connection api k ctx h status = ok b

def ResponseTests (e : Encoder K L) (h : Headers) (ctx : http1.send.ServerSendCtx) : Prop :=
  ∀ modern old legacy,
    http1.start.Version.Insts.CoreCmpPartialEqVersion.eq e.version
      http1.start.Version.HTTP_11 = ok modern →
    http1.start.Version.is_10 e.version = ok old →
    http1.start.Version.is_10 ctx.request_version = ok legacy →
    (modern || (old && (legacy || ctx.client_needs_downgrade))) = true →
    ∃ b, http1.send.fields_ok h = ok b ∧
      (b = true → http1.send.repeats api e.knowledge h e.head_names = ok true →
        ∀ recent, http1.start.Version.at_least_11 ctx.request_version = ok recent →
          ¬ ((e.status < 200#u16) && (¬ recent)) = true →
          ResponseValues api e.knowledge ctx h e.version e.status)


variable {ctx : http1.send.ServerSendCtx} {kind : http1.head.BodyKind}

private theorem response_head (calls : Queries api) (e : Encoder K L)
    (indexed : e.head_names.indexed = true) :
    (∃ b, http1.send.response_head api e.knowledge ctx h e.head_names (e.version, e.status) kind =
      ok b) ↔ ResponseTests api e h ctx := by
  obtain ⟨_, datesEq⟩ := response_dates ctx h e.status
  obtain ⟨_, body⟩ := response_body ctx e.status kind
  unfold http1.send.response_head
  simp only [uncurry_apply_pair]
  constructor
  · rintro ⟨_, run⟩ modern old legacy ver ten req version
    simp only [ver, ten, req, version, bind_ok, ↓reduceIte] at run
    obtain ⟨b, fields, run⟩ := bind_eq_ok.mp run
    refine ⟨b, fields, ?_⟩
    intro yes repeatOk recent read allowed
    simp only [yes, repeatOk, read, allowed, not_true_eq_false, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, body, datesEq, bind_ok] at run
    obtain ⟨_, codings, run⟩ := bind_eq_ok.mp run
    obtain ⟨_, length, run⟩ := bind_eq_ok.mp run
    obtain ⟨_, upgrade, run⟩ := bind_eq_ok.mp run
    obtain ⟨_, connection, _⟩ := bind_eq_ok.mp run
    exact { codings := ⟨_, codings⟩, length := ⟨_, length⟩, upgrade := ⟨_, upgrade⟩,
            connection := ⟨_, connection⟩ }
  · intro checks
    have ver := version_eq_spec e.version http1.start.Version.HTTP_11
    have ten := is_10_spec e.version
    have req := is_10_spec ctx.request_version
    rw [ver, bind_ok, ten, bind_ok, req, bind_ok]
    generalize (if e.version.major = http1.start.Version.HTTP_11.major then
      decide (e.version.minor = http1.start.Version.HTTP_11.minor) else false) = modern at ver ⊢
    split
    case isFalse => exact ⟨_, rfl⟩
    rename_i version
    obtain ⟨_, fields, check⟩ := checks _ _ _ ver ten req version
    have repeated : ∃ b, http1.send.repeats api e.knowledge h e.head_names = ok b :=
      repeats api calls e.knowledge h indexed _ _
    obtain ⟨_, rep⟩ := repeated
    rw [fields, bind_ok, rep, bind_ok]
    split
    · exact ⟨_, rfl⟩
    rename_i valid
    simp at valid
    rw [at_least_11_spec, bind_ok]
    split
    · exact ⟨_, rfl⟩
    rename_i allowed
    have values := check valid.1 (by rw [rep, valid.2]) _ (at_least_11_spec _) allowed
    obtain ⟨codings, length, upgrade, connection⟩ := values
    refine codings.elim fun _ code => length.elim fun _ len => upgrade.elim fun _ up =>
      connection.elim fun _ conn => ?_
    simp only [code, len, body, up, conn, datesEq, bind_ok]
    exact ⟨_, rfl⟩

theorem response_facts (calls : Queries api) (e : Encoder K L)
    (good : Prepared h) (indexed : e.head_names.indexed = true) :
    (∃ facts, Encoder.head_facts api e h e.head_names (.Response ctx) kind = ok facts) ↔
      ResponseTests api e h ctx := by
  obtain ⟨_, _, chain⟩ := good
  obtain ⟨a, asked⟩ := Http1Rfc.SendContinue.asked_ok ctx.method
  obtain ⟨_, checked⟩ := response_ok api chain e a kind
  simp only [Encoder.head_facts, response_facts_eq, asked, checked, bind_ok]
  rw [← response_head api (kind := kind) calls e indexed]
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨_, call, _⟩ := bind_eq_ok.mp run
    exact ⟨_, call⟩
  · rintro ⟨_, call⟩
    rw [call, bind_ok]
    exact ⟨_, rfl⟩

end Http1EnginePorts.Sender
