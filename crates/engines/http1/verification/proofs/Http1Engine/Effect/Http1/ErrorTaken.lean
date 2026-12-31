import Http1Engine.Effect.Http1.ErrorChecks
import Http1Engine.Effect.Http1.ErrorOpening

/-! # The encoder takes the head of the error response -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K) {base e : Encoder K L} {out : Slice U8}
  {status : U16} {n : Nat} {date : Option (Slice U8)} {ctx : http1.send.ServerSendCtx}
  {kind : http1.head.BodyKind}

theorem Opening.head {r : core.result.Result Usize Refused} {e₂ : Encoder K L} {o : Slice U8}
    (open_ : Opening base status (errorFields (date.map sb)) n e out)
    (own : ErrorContext ctx date status kind)
    (stamp : ∀ now ∈ date, (parseImfFixdate (sb now)).isSome = true)
    (room : n + 2 ≤ 128) (begun : 13 ≤ n) (size : n - 13 ≤ base.limits.max_header.val)
    (run : Encoder.head api e out (.Response ctx) kind = ok (r, e₂, o)) :
    ∃ w, r = .Ok w ∧ w.val = n + 2 := by
  have written := open_.written
  have filled := open_.filled
  have long := open_.room
  have start := open_.start
  have table : e.count.val ≤ L.val := by rw [written.cnt]; exact written.tbl
  obtain ⟨sec, rows, sectionRun, _⟩ := written_section_spec e.rows.to_slice e.count
    (by simpa using table) (by rw [written.cnt]; exact written.small)
    (fun i lt => by rw [written.cnt] at lt; exact And.left (And.right (And.right (written.rows i lt))))
  obtain ⟨bytes, view, _⟩ := part_spec out 0#usize e.filled
  obtain ⟨h, made, same⟩ : ∃ h, Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec =
      ok h ∧ h.count = e.count := ⟨_, headers_new_eq _ _ _ _, rfl⟩
  obtain ⟨src, chain, count⟩ := prepare_written written open_.values sectionRun view made
  obtain ⟨names, built, valid, apart⟩ := names_build_returns e.head_names h (by rw [same]; exact table)
  have checks {facts} := error_facts (facts := facts) api
    (e := { e with state := .Head, rows := e.rows.from_slice rows, head_names := names }) valid.1
    (apart (error_distinct chain count)) ⟨chain, count⟩ stamp own open_.code open_.version
    open_.response
  obtain ⟨⟨w, last⟩, wrote, _, stop⟩ := Encoder.write_spec out e.filled
    (Array.make 2#usize [13#u8, 10#u8]).to_slice
  have two : (Array.make 2#usize [13#u8, 10#u8]).to_slice.val.length = 2 := rfl
  rw [two, ite_eq_left (by omega)] at stop
  obtain ⟨w, rfl, wide⟩ := Option.map_eq_some_iff.mp stop
  have fits : ¬ core.num.Usize.saturating_sub out.len e.filled <
      (Array.make 2#usize [13#u8, 10#u8]).to_slice.len := by
    simp only [UScalar.lt_equiv, OctetsProofs.usize_saturating_sub_val, Slice.len_val, Slice.length, two]
    omega
  have short : ¬ core.num.Usize.wrapping_sub e.filled e.start_end > e.limits.max_header := by
    rw [gt_iff_lt, UScalar.lt_equiv, wsub_val _ _ (by omega), open_.limits]
    omega
  simp only [Encoder.head, written.st, lift, Std.Array.to_slice_mut, sectionRun, view, made, built,
    fits, bind_ok, ↓reduceIte, uncurry_apply_pair] at run
  obtain ⟨facts, check, rest⟩ := bind_eq_ok.mp run
  have good := checks check
  have which := own.kind_eq
  split at which <;> subst which <;>
    simp only [good, wrote, short, Bool.and_false, not_true_eq_false, decide_false, Bool.or_self,
      Bool.false_eq_true, bind_ok, ↓reduceIte, uncurry_apply_pair] at rest <;>
    cases Result.ok_injective rest <;> exact ⟨_, rfl, by omega⟩

end Http1EnginePorts.Sender
