import SshProofs.Lemmas.Writers
import SshProofs.Lemmas.Messages

/-! # The transport message writers of `protocols/ssh/src/ssh.rs`

Each body writer (`Disconnect::write`, `Ignore::write`, `Debug::write`,
`Service::write`, `KexInit::write`) against the RFC 4251 section 5
encodings of its fields: when it succeeds it wrote exactly those bytes, of
fields that follow the sender rules (`Msg.SendValid`); when it fails, its
fields break a rule, run past `input`, make more than a payload, or `out`
has no room. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshMessageWriters

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters

/-- A span within `input`. -/
def SpanIn (input : Slice U8) (sp : fictionet_codec.parse.Span) : Prop :=
  sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ input.length

theorem spanIn_length {input : Slice U8} {sp : fictionet_codec.parse.Span} (h : SpanIn input sp) :
    (spb input.val sp).length = sp.end.val - sp.start.val :=
  spb_length input.val sp h.1 (by simpa [Slice.length] using h.2)

theorem code_ok (dr : ssh.DisconnectReason) : ∃ c, ssh.DisconnectReason.code dr = ok c := by
  cases dr <;> exact ⟨_, rfl⟩

theorem sendable_eq (c : U32) :
    ((decide (c ≥ 1#u32) && decide (c ≤ 15#u32)) || decide (c ≥ 4261412864#u32)) =
      disconnectReasonSendable (UInt32.ofNat c.val) := by
  have hc := c.hBounds
  unfold disconnectReasonSendable
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le,
    UInt32.toNat_ofNat', UScalar.le_equiv, ge_iff_le]
  have e : c.val % 2 ^ 32 = c.val := Nat.mod_eq_of_lt (by simpa using hc)
  simp only [e]
  have u1 : UInt32.toNat 1 = 1 := rfl
  have u15 : UInt32.toNat 15 = 15 := rfl
  have u4 : UInt32.toNat 4261412864 = 4261412864 := rfl
  rw [u1, u15, u4]
  constructor <;> intro h <;> scalar_tac

/-- The length check of DISCONNECT and DEBUG: `fixed` octets and two
strings. -/
theorem fits2_eq (k : Nat) (x : Usize) (hx : x.val = k) (hk : k ≤ 32) (l1 l2 : Usize) :
    (core.num.Usize.saturating_add (core.num.Usize.saturating_add x l1) l2).val ≤ 32768 ↔
      k + l1.val + l2.val ≤ 32768 := by
  rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq]
  have := usize_max_ge
  omega

/-! ## SSH_MSG_DISCONNECT -/

def DiscWrote (input : Slice U8) (d : ssh.Disconnect) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
      SpanIn input d.description ∧ SpanIn input d.language ∧
      (Msg.disconnect (UInt32.ofNat c.val) (spb input.val d.description)
        (spb input.val d.language)).SendValid ∧
      13 + (spb input.val d.description).length + (spb input.val d.language).length ≤ 32768 ∧
      Wrote out a (encU32 (UInt32.ofNat c.val) ++ encStr (spb input.val d.description) ++
        encStr (spb input.val d.language)) n out'
  | .Err _, _ => ∀ c : U32, ssh.DisconnectReason.code d.reason = ok c →
      ¬ (SpanIn input d.description ∧ SpanIn input d.language ∧
        (Msg.disconnect (UInt32.ofNat c.val) (spb input.val d.description)
          (spb input.val d.language)).SendValid ∧
        13 + (spb input.val d.description).length + (spb input.val d.language).length ≤ 32768 ∧
        a.val + 12 + (spb input.val d.description).length + (spb input.val d.language).length ≤
          out.length)

theorem disconnect_write_spec (d : ssh.Disconnect) (input out : Slice U8) (a : Usize) :
    ssh.Disconnect.write d input out a ⦃ r out' => DiscWrote input d out a r out' ⦄ := by
  unfold ssh.Disconnect.write ssh.Disconnect.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq d.description
  obtain ⟨l2, hl2, hl2v⟩ := span_len_eq d.language
  obtain ⟨c, hc⟩ := code_ok d.reason
  simp only [hl1, hl2, bind_ok, ssh.DISCONNECT_FIXED]
  step*
  rename_i x _ hx
  simp only [lift, bind_ok]
  rw [fits_eq]
  have hx13 : x.val = 13 := by scalar_tac
  by_cases hfit : 13 + l1.val + l2.val ≤ 32768
  · rw [ite_pos' ((fits2_eq 13 x hx13 (by norm_num) l1 l2).mpr hfit), bind_ok]
    tryok
    unfold ssh.DisconnectReason.sendable
    simp only [hc, bind_ok]
    by_cases hs : disconnectReasonSendable (UInt32.ofNat c.val) = true
    · rw [ite_pos' (by rw [sendable_eq]; exact hs)]
      apply WP.spec_bind (put_uint32_spec out a c)
      rintro ⟨r1, out1⟩ h1
      simp only [WP.uncurry'_pair] at h1
      simp only [uncurry_apply_pair]
      rcases r1 with n1 | e1
      · tryok
        apply WP.spec_bind (put_field_spec input d.description out1 n1 .Utf8)
        rintro ⟨r2, out2⟩ h2
        simp only [WP.uncurry'_pair] at h2
        simp only [uncurry_apply_pair]
        rcases r2 with n2 | e2
        · obtain ⟨s1, s1', w2, b2, c2⟩ := h2
          tryok
          apply WP.spec_mono (put_field_spec input d.language out2 n2 .Language)
          rintro ⟨r3, out3⟩ h3
          simp only [WP.uncurry'_pair] at h3 ⊢
          rcases r3 with n3 | e3
          · obtain ⟨t1, t1', w3, b3, c3⟩ := h3
            refine ⟨c, hc, ⟨s1, s1'⟩, ⟨t1, t1'⟩, ⟨hs, c2, c3⟩,
              by rw [spanIn_length ⟨s1, s1'⟩, spanIn_length ⟨t1, t1'⟩]; omega, ?_⟩
            have := wrote_trans (wrote_trans h1 w2) w3
            simpa only [List.append_assoc] using this
          · rintro c' hc' ⟨sp1, sp2, hv, hsum, hroom⟩
            apply h3
            obtain ⟨hn1, -, hl1', -⟩ := h1
            obtain ⟨hn2, -, hl2', -⟩ := w2
            simp only [encU32_length, encStr_length] at hn1 hn2
            exact ⟨sp2.1, sp2.2, by simp only [climit]; omega, hv.2.2, by omega⟩
        · tryerr
          simp only [WP.uncurry'_pair, DiscWrote]
          rintro c' hc' ⟨sp1, sp2, hv, hsum, hroom⟩
          apply h2
          obtain ⟨hn1, -, hl1', -⟩ := h1
          simp only [encU32_length] at hn1
          exact ⟨sp1.1, sp1.2, by simp only [climit]; omega, hv.2.1, by omega⟩
      · tryerr
        simp only [WP.uncurry'_pair, DiscWrote]
        rintro c' hc' ⟨sp1, sp2, hv, hsum, hroom⟩
        obtain ⟨-, -, hlt⟩ := h1
        omega
    · rw [ite_neg' (by rw [sendable_eq]; exact hs)]
      simp only [WP.spec_ok, WP.uncurry'_pair, DiscWrote]
      rintro c' hc' ⟨sp1, sp2, hv, -⟩
      rw [hc] at hc'
      simp only [ok.injEq] at hc'
      subst hc'
      exact hs hv.1
  · rw [ite_neg' (fun h => hfit ((fits2_eq 13 x hx13 (by norm_num) l1 l2).mp h)), bind_ok]
    tryerr
    simp only [WP.uncurry'_pair, DiscWrote]
    rintro c' hc' ⟨sp1, sp2, hv, hsum, hroom⟩
    rw [spanIn_length sp1, spanIn_length sp2] at hsum
    omega

/-! ## SSH_MSG_IGNORE, SSH_MSG_DEBUG, the service messages, other messages -/

def IgnWrote (input : Slice U8) (d : ssh.Ignore) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input d.data ∧ 5 + (spb input.val d.data).length ≤ 32768 ∧
      Wrote out a (encStr (spb input.val d.data)) n out'
  | .Err _, _ => ¬ (SpanIn input d.data ∧ 5 + (spb input.val d.data).length ≤ 32768 ∧
      a.val + 4 + (spb input.val d.data).length ≤ out.length)

theorem ignore_write_spec (d : ssh.Ignore) (input out : Slice U8) (a : Usize) :
    ssh.Ignore.write d input out a ⦃ r out' => IgnWrote input d out a r out' ⦄ := by
  unfold ssh.Ignore.write ssh.Ignore.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq d.data
  simp only [hl1, bind_ok, ssh.MAX_DATA, ssh.MAX_PAYLOAD]
  step*
  by_cases hfit : l1.val ≤ 32763
  · rw [ite_pos' (by scalar_tac), bind_ok]
    tryok
    apply WP.spec_mono (put_field_spec input d.data out a .Binary)
    rintro ⟨r1, out1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨s1, s1', w1, -, -⟩ := h1
      exact ⟨⟨s1, s1'⟩, by rw [spanIn_length ⟨s1, s1'⟩]; omega, w1⟩
    · rintro ⟨sp, hsum, hroom⟩
      exact h1 ⟨sp.1, sp.2, by simp only [climit]; omega, rfl, hroom⟩
  · rw [ite_neg' (by scalar_tac), bind_ok]
    tryerr
    simp only [WP.uncurry'_pair, IgnWrote]
    rintro ⟨sp, hsum, hroom⟩
    rw [spanIn_length sp] at hsum
    omega

def DebWrote (input : Slice U8) (d : ssh.Debug) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input d.message ∧ SpanIn input d.language ∧
      (Msg.debug (oct d.always_display.value != 0) (spb input.val d.message)
        (spb input.val d.language)).SendValid ∧
      10 + (spb input.val d.message).length + (spb input.val d.language).length ≤ 32768 ∧
      Wrote out a (encBool (oct d.always_display.value != 0) ++ encStr (spb input.val d.message) ++
        encStr (spb input.val d.language)) n out'
  | .Err _, _ => ¬ (SpanIn input d.message ∧ SpanIn input d.language ∧
      (Msg.debug (oct d.always_display.value != 0) (spb input.val d.message)
        (spb input.val d.language)).SendValid ∧
      10 + (spb input.val d.message).length + (spb input.val d.language).length ≤ 32768 ∧
      a.val + 9 + (spb input.val d.message).length + (spb input.val d.language).length ≤ out.length)

theorem debug_write_spec (d : ssh.Debug) (input out : Slice U8) (a : Usize) :
    ssh.Debug.write d input out a ⦃ r out' => DebWrote input d out a r out' ⦄ := by
  unfold ssh.Debug.write ssh.Debug.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq d.message
  obtain ⟨l2, hl2, hl2v⟩ := span_len_eq d.language
  simp only [hl1, hl2, bind_ok, ssh.DEBUG_FIXED]
  step*
  rename_i x _ hx
  simp only [lift, bind_ok]
  rw [fits_eq]
  have hx10 : x.val = 10 := by scalar_tac
  by_cases hfit : 10 + l1.val + l2.val ≤ 32768
  · rw [ite_pos' ((fits2_eq 10 x hx10 (by norm_num) l1 l2).mpr hfit), bind_ok]
    tryok
    apply WP.spec_bind (boolean_write_spec d.always_display out a)
    rintro ⟨r1, out1⟩ h1
    simp only [WP.uncurry'_pair] at h1
    simp only [uncurry_apply_pair]
    rcases r1 with n1 | e1
    · tryok
      apply WP.spec_bind (put_field_spec input d.message out1 n1 .Utf8)
      rintro ⟨r2, out2⟩ h2
      simp only [WP.uncurry'_pair] at h2
      simp only [uncurry_apply_pair]
      rcases r2 with n2 | e2
      · obtain ⟨s1, s1', w2, b2, c2⟩ := h2
        tryok
        apply WP.spec_mono (put_field_spec input d.language out2 n2 .Language)
        rintro ⟨r3, out3⟩ h3
        simp only [WP.uncurry'_pair] at h3 ⊢
        rcases r3 with n3 | e3
        · obtain ⟨t1, t1', w3, b3, c3⟩ := h3
          refine ⟨⟨s1, s1'⟩, ⟨t1, t1'⟩, ⟨c2, c3⟩,
            by rw [spanIn_length ⟨s1, s1'⟩, spanIn_length ⟨t1, t1'⟩]; omega, ?_⟩
          have := wrote_trans (wrote_trans h1 w2) w3
          simpa only [List.append_assoc] using this
        · rintro ⟨sp1, sp2, hv, hsum, hroom⟩
          apply h3
          obtain ⟨hn1, -, hl1', -⟩ := h1
          obtain ⟨hn2, -, hl2', -⟩ := w2
          simp only [encBool_length, encStr_length] at hn1 hn2
          exact ⟨sp2.1, sp2.2, by simp only [climit]; omega, hv.2, by omega⟩
      · tryerr
        simp only [WP.uncurry'_pair, DebWrote]
        rintro ⟨sp1, sp2, hv, hsum, hroom⟩
        apply h2
        obtain ⟨hn1, -, hl1', -⟩ := h1
        simp only [encBool_length] at hn1
        exact ⟨sp1.1, sp1.2, by simp only [climit]; omega, hv.1, by omega⟩
    · tryerr
      simp only [WP.uncurry'_pair, DebWrote]
      rintro ⟨sp1, sp2, hv, hsum, hroom⟩
      obtain ⟨-, -, hlt⟩ := h1
      omega
  · rw [ite_neg' (fun h => hfit ((fits2_eq 10 x hx10 (by norm_num) l1 l2).mp h)), bind_ok]
    tryerr
    simp only [WP.uncurry'_pair, DebWrote]
    rintro ⟨sp1, sp2, hv, hsum, hroom⟩
    rw [spanIn_length sp1, spanIn_length sp2] at hsum
    omega

def SvcWrote (input : Slice U8) (sv : ssh.Service) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input sv.name ∧ validAlgName (spb input.val sv.name) = true ∧
      Wrote out a (encStr (spb input.val sv.name)) n out'
  | .Err _, _ => ¬ (SpanIn input sv.name ∧ validAlgName (spb input.val sv.name) = true ∧
      a.val + 4 + (spb input.val sv.name).length ≤ out.length)

theorem service_write_spec (sv : ssh.Service) (input out : Slice U8) (a : Usize) :
    ssh.Service.write sv input out a ⦃ r out' => SvcWrote input sv out a r out' ⦄ := by
  unfold ssh.Service.write
  apply WP.spec_mono (put_field_spec input sv.name out a .Name)
  rintro ⟨r1, out1⟩ h1
  simp only [WP.uncurry'_pair] at h1 ⊢
  rcases r1 with n1 | e1
  · obtain ⟨s1, s1', w1, -, c1⟩ := h1
    exact ⟨⟨s1, s1'⟩, c1, w1⟩
  · rintro ⟨sp, hv, hroom⟩
    exact h1 ⟨sp.1, sp.2, by simp only [climit]; exact validAlgName_length _ hv, hv, hroom⟩

def UnkWrote (input : Slice U8) (u : ssh.Unknown) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input u.data ∧ 1 + (spb input.val u.data).length ≤ 32768 ∧
      Wrote out a (spb input.val u.data) n out'
  | .Err _, _ => ¬ (SpanIn input u.data ∧ 1 + (spb input.val u.data).length ≤ 32768 ∧
      a.val + (spb input.val u.data).length ≤ out.length)

theorem unknown_write_spec (u : ssh.Unknown) (input out : Slice U8) (a : Usize) :
    ssh.Unknown.write u input out a ⦃ r out' => UnkWrote input u out a r out' ⦄ := by
  unfold ssh.Unknown.write ssh.Unknown.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq u.data
  simp only [hl1, bind_ok, lift]
  rw [fits_eq]
  have hmax := usize_max_ge
  by_cases hfit : l1.val + 1 ≤ 32768
  · rw [ite_pos' (by rw [core.num.Usize.saturating_add_val_eq]; scalar_tac), bind_ok]
    tryok
    apply WP.spec_bind (part_spec input u.data)
    intro r2 h2
    rcases r2 with d | e2 <;> simp only at h2
    · obtain ⟨h1, h1', hd⟩ := h2
      tryok
      apply WP.spec_mono (put_spec out a d)
      rintro ⟨r3, out3⟩ h3
      simp only [WP.uncurry'_pair] at h3 ⊢
      have hspb : octs d.val = spb input.val u.data := by rw [hd]; rfl
      rcases r3 with n3 | e3
      · rw [hspb] at h3
        exact ⟨⟨h1, h1'⟩, by rw [spanIn_length ⟨h1, h1'⟩]; omega, h3⟩
      · rintro ⟨sp, hsum, hroom⟩
        obtain ⟨-, -, hlt⟩ := h3
        have : d.length = (spb input.val u.data).length := by
          rw [← hspb, octs_length]
        omega
    · obtain ⟨-, hbad⟩ := h2
      tryerr
      simp only [WP.uncurry'_pair, UnkWrote]
      rintro ⟨sp, -⟩
      exact hbad ⟨sp.1, sp.2⟩
  · rw [ite_neg' (by rw [core.num.Usize.saturating_add_val_eq]; scalar_tac), bind_ok]
    tryerr
    simp only [WP.uncurry'_pair, UnkWrote]
    rintro ⟨sp, hsum, hroom⟩
    rw [spanIn_length sp] at hsum
    omega

end SshMessageWriters
