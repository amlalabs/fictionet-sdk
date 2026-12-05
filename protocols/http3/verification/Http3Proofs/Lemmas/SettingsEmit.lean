import Http3Proofs.Lemmas.Settings
import Http3Proofs.Effect.SettingsEmit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Writing a SETTINGS payload (RFC 9114 section 7.2.4)

`Settings::emitter` reads the payload's octets back with the SETTINGS reader
before it copies them. `settings_emitter_ok`: on octets that encode
(`SettingsEncoding`) the parameters `ps`, each allowed, none repeated, as
many as the value counts, within the reader's 2048 octets and 128
parameters, it gives a writer of exactly those octets. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings

namespace Http3Rfc.SettingsEmit

/-- Result of running `ReadSettings` over a valid prefix of octets. -/
structure SetRunResult (s : http3.ReadSettings) (e r l : List U8) where
  s' : http3.ReadSettings
  ps' : List Http3Spec.Setting
  e' : List U8
  r' : List U8
  ran : l.foldlM setByte s = ok s'
  at' : SetAt s' ps' e' r'
  eq_bytes : e' ++ r' = e ++ r ++ l

/-- The SETTINGS reader over octets of a payload the spec reads with no
error and this reader keeps: it never refuses, and ends where it started a
parameter or inside one. -/
theorem set_run (l : List U8) : ∀ (s : http3.ReadSettings) (ps : List Http3Spec.Setting)
    (e r : List U8), SetAt s ps e r → (e ++ r ++ l).length ≤ 2048 →
    ¬ SettingsSpec.Bad (octs (e ++ r ++ l)) →
    Nonempty (SetRunResult s e r l) := by
  induction l with
  | nil =>
    intro s ps e r hs _ _
    exact ⟨{ s' := s, ps' := ps, e' := e, r' := r, ran := rfl, at' := hs, eq_bytes := by simp }⟩
  | cons c l ih =>
    intro s ps e r hs hlen hbad
    have hroom : e.length + r.length < 2048 := by simp at hlen; omega
    obtain ⟨s1, h1, hn⟩ := set_step s ps e r hs hroom c
    cases hn with
    | cont hA =>
      obtain ⟨res⟩ := ih s1 ps e (r ++ [c]) hA (by simpa using hlen) (by simpa using hbad)
      exact ⟨{
        s' := res.s', ps' := res.ps', e' := res.e', r' := res.r'
        ran := by rw [foldlM_step _ s s1 c l h1]; exact res.ran
        at' := res.at'
        eq_bytes := by simp [res.eq_bytes]
      }⟩
    | entry st hB =>
      obtain ⟨res⟩ := ih s1 (ps ++ [st]) (e ++ r ++ [c]) [] hB
        (by simpa using hlen) (by simpa using hbad)
      exact ⟨{
        s' := res.s', ps' := res.ps', e' := res.e', r' := res.r'
        ran := by rw [foldlM_step _ s s1 c l h1]; exact res.ran
        at' := res.at'
        eq_bytes := by simp [res.eq_bytes]
      }⟩
    | err _ _ hb => exact absurd (by simpa using hb l) hbad

/-- Result of `Settings::emitter` on valid settings octets. -/
structure SettingsEmitOk (st : http3.Settings) (bytes : Slice U8) where
  sl : Slice U8
  pb : fictionet_codec.emit.PutBytes
  val_eq : sl.val = (bytes.val.drop st.entries.span.start.val).take
      (st.entries.span.end.val - st.entries.span.start.val)
  put_eq : fictionet_codec.emit.PutBytes.new sl = ok pb
  emitted : http3.Settings.emitter st bytes = ok (.Ok pb)

/-- `Settings::emitter` on octets that encode allowed, unrepeated parameters,
as many as the value counts, within the reader's limits. -/
theorem settings_emitter_ok (st : http3.Settings) (bytes : Slice U8)
    (hspan : st.entries.span.start.val ≤ st.entries.span.end.val ∧
      st.entries.span.end.val ≤ bytes.val.length)
    (ps : List Http3Spec.Setting)
    (henc : Http3Spec.SettingsEncoding ps
      (octs ((bytes.val.drop st.entries.span.start.val).take
        (st.entries.span.end.val - st.entries.span.start.val))))
    (hvalid : ∀ x ∈ ps, Http3Spec.isReservedH2Setting x.id = false ∧ ¬ (x.id = 8 ∧ 1 < x.value))
    (hnodup : (ps.map Http3Spec.Setting.id).Nodup) (hcount : ps.length = st.entries.count.val)
    (hmax : ps.length ≤ 128) (hlen : st.entries.span.end.val - st.entries.span.start.val ≤ 2048) :
    Nonempty (SettingsEmitOk st bytes) := by
  obtain ⟨o, ho, hos, hov⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc st.entries.span bytes)
  obtain ⟨sl, rfl⟩ := Option.isSome_iff_exists.mp (hos.mpr hspan)
  have hsl := hov sl rfl
  simp only [Wire.Span.of, Wire.Span.len] at hsl
  obtain ⟨s0, hs0, hat0⟩ := Settings.parser_at
  have hP := Http3Spec.Properties.Wire.settingsParams_encoding henc
  have hnb : ¬ SettingsSpec.Bad (octs sl.val) := by
    rw [hsl]
    unfold SettingsSpec.Bad
    rw [hP]
    simp only [Bool.true_eq_false, false_or, not_or]
    refine ⟨?_, ?_, by omega, ?_⟩
    · simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
      intro x hx; exact (hvalid x hx).1
    · rw [SettingsSpec.hasDup_iff]; simpa using hnodup
    · rintro ⟨x, hx, h8⟩; exact (hvalid x hx).2 h8
  obtain ⟨res⟩ := set_run sl.val s0 [] [] [] hat0
    (by simp [hsl]; omega) (by simpa using hnb)
  have heq := res.eq_bytes
  simp only [List.nil_append] at heq
  have hr : res.r' = [] := by
    by_contra hne
    have := (set_end_cut res.s' res.ps' res.e' res.r' res.at' hne).2
    rw [heq, hsl, hP] at this
    cases this
  have hat' : SetAt res.s' res.ps' res.e' [] := by
    have h := res.at'
    revert h
    generalize res.r' = rr at hr
    subst hr
    exact id
  rw [hr, List.append_nil] at heq
  obtain ⟨hend, hparams⟩ := set_end_whole res.s' res.ps' res.e' hat'
  have hparams' : Http3Spec.settingsParams (octs sl.val) = (res.ps', true) :=
    (congrArg (fun x => Http3Spec.settingsParams (octs x)) heq.symm).trans hparams
  have hparams2 : (ps, true) = (res.ps', true) :=
    hP.symm.trans ((congrArg (fun x => Http3Spec.settingsParams (octs x)) hsl.symm).trans hparams')
  have hps_eq : ps = res.ps' := (Prod.mk.inj hparams2).1
  have hcnt : res.s'.count = st.entries.count :=
    UScalar.eq_of_val_eq (by rw [hat'.count, ← hps_eq, hcount])
  obtain ⟨pb, hpb, -⟩ := putBytes_new_spec sl
  exact ⟨{
    sl := sl
    pb := pb
    val_eq := hsl
    put_eq := hpb
    emitted := settings_emitter_ok_eff st bytes sl ho s0 res.s' _ hs0 res.ran hend _ rfl hcnt pb hpb
  }⟩

#print axioms Http3Rfc.SettingsEmit.settings_emitter_ok

end Http3Rfc.SettingsEmit
