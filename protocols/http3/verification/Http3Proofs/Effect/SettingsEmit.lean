import Http3Proofs.Effect.ReadSettings
import CodecRfc.Span

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Effect lemmas for `http3.Settings.emitter_loop` and `http3.Settings.emitter`

Single owning `Effect` module for `http3.Settings.emitter_loop` and
`http3.Settings.emitter`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Settings

namespace Http3Rfc.SettingsEmit

theorem loop_eq (entries : Slice U8) : ∀ (k : Nat) (parser : http3.ReadSettings) (i : Usize),
    entries.val.length - i.val = k →
    http3.Settings.emitter_loop entries parser i = (entries.val.drop i.val).foldlM setByte parser := by
  intro k
  induction k with
  | zero =>
    intro parser i hk
    rw [http3.Settings.emitter_loop]
    have hc : ¬ i < Slice.len entries := by scalar_tac
    simp only [hc, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro parser i hk
    rw [http3.Settings.emitter_loop]
    have hlt : i.val < entries.val.length := by omega
    have hc : i < Slice.len entries := by scalar_tac
    obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec entries i (by scalar_tac))
    obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
      (by have := entries.property; scalar_tac))
    simp only [hc, ↓reduceIte, hb, bind_ok, hj]
    subst hbv
    rw [List.drop_eq_getElem_cons hlt, List.foldlM_cons]
    simp only [setByte]
    congr 1
    funext p1
    rw [ih p1 j (by rw [hjv]; simp; omega), hjv]
    rfl

theorem settings_emitter_ok_eff (st : http3.Settings) (bytes sl : Slice U8)
    (ho : fictionet_codec.parse.Span.of st.entries.span bytes = ok (some sl))
    (s0 s' s2 : http3.ReadSettings) (hs0 : http3.Settings.parser = ok s0)
    (hrun : sl.val.foldlM setByte s0 = ok s')
    (hend : http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s' = ok (.Ok (), s2))
    (found : http3.Settings) (hout : s2.out = some (.Ok (.Last found)))
    (hcnt : found.entries.count = st.entries.count)
    (pb : fictionet_codec.emit.PutBytes) (hpb : fictionet_codec.emit.PutBytes.new sl = ok pb) :
    http3.Settings.emitter st bytes = ok (.Ok pb) := by
  have h0 : (0#usize).val = 0 := rfl
  simp only [http3.Settings.emitter, ho, core.option.Option.ok_or, Library.result_branch_ok,
    bind_ok, hs0, loop_eq sl _ s0 0#usize rfl, h0, List.drop_zero, hrun, hend, uncurry_apply_pair,
    readSettings_next_eq, hout, fed_found_last, hcnt, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, hpb]

/-- Inversion of `http3.Settings.emitter st bytes = ok (.Ok pb)`. -/
structure SettingsEmitInv (st : http3.Settings) (bytes : Slice U8)
    (pb : fictionet_codec.emit.PutBytes) where
  sl : Slice U8
  span_eq : fictionet_codec.parse.Span.of st.entries.span bytes = ok (some sl)
  put_eq : fictionet_codec.emit.PutBytes.new sl = ok pb
  s0 : http3.ReadSettings
  parser_eq : http3.Settings.parser = ok s0
  s' : http3.ReadSettings
  ran : sl.val.foldlM setByte s0 = ok s'
  s2 : http3.ReadSettings
  ended : http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s' = ok (.Ok (), s2)
  fed : fictionet_codec.parse.Fed http3.Settings
  out_eq : s2.out = some (.Ok fed)

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  rw [bind_tc_eq] at h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem settings_emitter_inv_eff (st : http3.Settings) (bytes : Slice U8)
    (pb : fictionet_codec.emit.PutBytes) (h : http3.Settings.emitter st bytes = ok (.Ok pb)) :
    Nonempty (SettingsEmitInv st bytes pb) := by
  obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc st.entries.span bytes)
  rcases o with _ | sl
  · simp [http3.Settings.emitter, ho, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, residual_flaw] at h
  obtain ⟨s0, hs0, -⟩ := settings_parser_eff
  have h0 : (0#usize).val = 0 := rfl
  simp only [http3.Settings.emitter, ho, core.option.Option.ok_or, Library.result_branch_ok,
    bind_ok, hs0, loop_eq sl _ s0 0#usize rfl, h0, List.drop_zero] at h
  obtain ⟨s', hrun, h1⟩ := bind_ok_inv h
  obtain ⟨⟨r1, s2⟩, hend, h2⟩ := bind_ok_inv h1
  rcases r1 with u | e1
  · cases u
    simp only [Library.result_branch_ok, bind_ok, uncurry_apply_pair, readSettings_next_eq] at h2
    rcases hout : s2.out with _ | ⟨fed | e2⟩
    · simp [hout, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        residual_flaw] at h2
    · rcases fed with found | found
      · simp only [hout, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
          fed_found_more] at h2
        split at h2
        · simp at h2
        · obtain ⟨pb', hpb', -⟩ := putBytes_new_spec sl
          simp only [hpb', bind_ok, ok.injEq, core.result.Result.Ok.injEq] at h2
          subst h2
          exact ⟨{
            sl := sl, span_eq := ho, put_eq := hpb', s0 := s0, parser_eq := hs0,
            s' := s', ran := hrun, s2 := s2, ended := hend, fed := .More found,
            out_eq := hout
          }⟩
      · simp only [hout, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
          fed_found_last] at h2
        split at h2
        · simp at h2
        · obtain ⟨pb', hpb', -⟩ := putBytes_new_spec sl
          simp only [hpb', bind_ok, ok.injEq, core.result.Result.Ok.injEq] at h2
          subst h2
          exact ⟨{
            sl := sl, span_eq := ho, put_eq := hpb', s0 := s0, parser_eq := hs0,
            s' := s', ran := hrun, s2 := s2, ended := hend, fed := .Last found,
            out_eq := hout
          }⟩
    · simp [hout, core.option.Option.ok_or, Library.result_branch_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at h2
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h2

end Http3Rfc.SettingsEmit
