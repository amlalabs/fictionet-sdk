import Http3Proofs.Lemmas.Settings
import CodecRfc.Span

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

/-- The SETTINGS reader over octets of a payload the spec reads with no
error and this reader keeps: it never refuses, and ends where it started a
parameter or inside one. -/
theorem set_run (l : List U8) : ∀ (s : http3.ReadSettings) (ps : List Http3Spec.Setting)
    (e r : List U8), SetAt s ps e r → (e ++ r ++ l).length ≤ 2048 →
    ¬ SettingsSpec.Bad (octs (e ++ r ++ l)) →
    ∃ s' ps' e' r', l.foldlM setByte s = ok s' ∧ SetAt s' ps' e' r' ∧ e' ++ r' = e ++ r ++ l := by
  induction l with
  | nil => intro s ps e r hs _ _; exact ⟨s, ps, e, r, rfl, hs, by simp⟩
  | cons c l ih =>
    intro s ps e r hs hlen hbad
    have hroom : e.length + r.length < 2048 := by simp at hlen; omega
    obtain ⟨s1, h1, hn⟩ := set_step s ps e r hs hroom c
    rw [foldlM_step _ s s1 c l h1]
    rcases hn with hA | ⟨st, hB⟩ | ⟨-, -, hb⟩
    · obtain ⟨s', ps', e', r', h', hs', heq⟩ := ih s1 ps e (r ++ [c]) hA (by simpa using hlen)
        (by simpa using hbad)
      exact ⟨s', ps', e', r', h', hs', by simp [heq]⟩
    · obtain ⟨s', ps', e', r', h', hs', heq⟩ := ih s1 (ps ++ [st]) (e ++ r ++ [c]) [] hB
        (by simpa using hlen) (by simpa using hbad)
      exact ⟨s', ps', e', r', h', hs', by simp [heq]⟩
    · exact absurd (by simpa using hb l) hbad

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
    ∃ sl : Slice U8, sl.val = (bytes.val.drop st.entries.span.start.val).take
        (st.entries.span.end.val - st.entries.span.start.val) ∧
      http3.Settings.emitter st bytes = ok (.Ok ⟨sl⟩) := by
  obtain ⟨o, ho, hos, hov⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc st.entries.span bytes)
  obtain ⟨sl, rfl⟩ := Option.isSome_iff_exists.mp (hos.mpr hspan)
  have hsl := hov sl rfl
  simp only [Wire.Span.of, Wire.Span.len] at hsl
  refine ⟨sl, hsl, ?_⟩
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
  obtain ⟨s', ps', e', r', hrun, hs', heq⟩ := set_run sl.val s0 [] [] [] hat0
    (by simp [hsl]; omega) (by simpa using hnb)
  simp only [List.nil_append] at heq
  have hr : r' = [] := by
    by_contra hne
    have := (set_end_cut s' ps' e' r' hs' hne).2
    rw [heq, hsl, hP] at this
    cases this
  subst hr
  simp only [List.append_nil] at heq
  obtain ⟨hend, hparams⟩ := set_end_whole s' ps' e' hs'
  rw [heq, hsl, hP] at hparams
  simp only [Prod.mk.injEq, and_true] at hparams
  subst hparams
  have h0 : (0#usize).val = 0 := rfl
  have hcnt : s'.count = st.entries.count := UScalar.eq_of_val_eq (by rw [hs'.count, hcount])
  simp only [http3.Settings.emitter, ho, core.option.Option.ok_or, Library.result_branch_ok,
    bind_ok, hs0, loop_eq sl _ s0 0#usize rfl, h0, List.drop_zero, hrun, hend, uncurry_apply_pair,
    http3.ReadSettings.Insts.Fictionet_codecMachineSourceResultFedSettingsError.next, Library.option_take,
    fictionet_codec.parse.Fed.found, hcnt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    fictionet_codec.emit.PutBytes.new]

#print axioms Http3Rfc.SettingsEmit.settings_emitter_ok

end Http3Rfc.SettingsEmit
