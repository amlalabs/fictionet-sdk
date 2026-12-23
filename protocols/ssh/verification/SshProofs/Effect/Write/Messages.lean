import SshProofs.Lemmas.Writers
import SshProofs.Effect.Messages.Read

/-! # Effect lemmas for transport message body writers

`Disconnect.write`, `DisconnectReason.sendable`, `Ignore.write`, `Debug.write`,
`Service.write`, and `Unknown.write`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshMessageWriters

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshRfcMessages

/-- A span within `input`. -/
def SpanIn (input : Slice U8) (sp : fictionet_codec.parse.Span) : Prop :=
  sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ input.length

theorem spanIn_length {input : Slice U8} {sp : fictionet_codec.parse.Span} (h : SpanIn input sp) :
    (spb input.val sp).length = sp.end.val - sp.start.val :=
  spb_length input.val sp h.1 (by simpa [Slice.length] using h.2)

theorem code_ok (dr : ssh.DisconnectReason) : ∃ c, ssh.DisconnectReason.code dr = ok c :=
  SshReaders.disconnect_code_ok dr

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

/-! ## SSH_MSG_DISCONNECT -/

/-- Named postcondition of a successful `ssh.Disconnect.write`. -/
structure DiscWroteOk (input : Slice U8) (d : ssh.Disconnect) (out : Slice U8) (a n : Usize)
    (out' : Slice U8) (c : U32) : Prop where
  code_eq : ssh.DisconnectReason.code d.reason = ok c
  desc_in : SpanIn input d.description
  lang_in : SpanIn input d.language
  send_valid : (Msg.disconnect (UInt32.ofNat c.val) (spb input.val d.description)
    (spb input.val d.language)).SendValid
  total_le : 13 + (spb input.val d.description).length + (spb input.val d.language).length ≤ 32768
  wrote : Wrote out a (encU32 (UInt32.ofNat c.val) ++ encStr (spb input.val d.description) ++
    encStr (spb input.val d.language)) n out'

/-- Preconditions sufficient for `ssh.Disconnect.write` to succeed. -/
structure DiscWriteReq (input : Slice U8) (d : ssh.Disconnect) (out : Slice U8) (a : Usize)
    (c : U32) : Prop where
  desc_in : SpanIn input d.description
  lang_in : SpanIn input d.language
  send_valid : (Msg.disconnect (UInt32.ofNat c.val) (spb input.val d.description)
    (spb input.val d.language)).SendValid
  total_le : 13 + (spb input.val d.description).length + (spb input.val d.language).length ≤ 32768
  has_room : a.val + 12 + (spb input.val d.description).length + (spb input.val d.language).length ≤
    out.length

def DiscWrote (input : Slice U8) (d : ssh.Disconnect) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => ∃ c : U32, DiscWroteOk input d out a n out' c
  | .Err _, _ => ∀ c : U32, ssh.DisconnectReason.code d.reason = ok c → ¬ DiscWriteReq input d out a c

theorem disconnect_write_spec (d : ssh.Disconnect) (input out : Slice U8) (a : Usize) :
    ssh.Disconnect.write d input out a ⦃ r out' => DiscWrote input d out a r out' ⦄ := by
  unfold ssh.Disconnect.write
  obtain ⟨c, hc⟩ := code_ok d.reason
  apply WP.spec_bind (disconnect_fits_spec d)
  intro rf hrf
  rw [hrf]
  by_cases hfit : 13 + (d.description.end.val - d.description.start.val) +
      (d.language.end.val - d.language.start.val) ≤ 32768
  · rw [ite_pos' hfit]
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
        · have sp1 : SpanIn input d.description := ⟨h2.span_ordered, h2.span_in_bounds⟩
          tryok
          apply WP.spec_mono (put_field_spec input d.language out2 n2 .Language)
          rintro ⟨r3, out3⟩ h3
          simp only [WP.uncurry'_pair] at h3 ⊢
          rcases r3 with n3 | e3
          · have sp2 : SpanIn input d.language := ⟨h3.span_ordered, h3.span_in_bounds⟩
            refine ⟨c, {
              code_eq := hc
              desc_in := sp1
              lang_in := sp2
              send_valid := ⟨hs, h2.rule_ok, h3.rule_ok⟩
              total_le := by rw [spanIn_length sp1, spanIn_length sp2]; omega
              wrote := by
                have := wrote_trans (wrote_trans h1 h2.wrote) h3.wrote
                simpa only [List.append_assoc] using this
            }⟩
          · intro c' hc' req
            apply h3
            obtain ⟨hn1, -, hl1', -⟩ := h1
            obtain ⟨hn2, -, hl2', -⟩ := h2.wrote
            simp only [encU32_length, encStr_length] at hn1 hn2
            have hsum := req.total_le
            have hroom := req.has_room
            exact {
              span_ordered := req.lang_in.1
              span_in_bounds := req.lang_in.2
              len_le := by simp only [climit]; omega
              rule_ok := req.send_valid.2.2
              has_room := by omega
            }
        · tryerr
          simp only [WP.uncurry'_pair, DiscWrote]
          intro c' hc' req
          apply h2
          obtain ⟨hn1, -, hl1', -⟩ := h1
          simp only [encU32_length] at hn1
          have hsum := req.total_le
          have hroom := req.has_room
          exact {
            span_ordered := req.desc_in.1
            span_in_bounds := req.desc_in.2
            len_le := by simp only [climit]; omega
            rule_ok := req.send_valid.2.1
            has_room := by omega
          }
      · tryerr
        simp only [WP.uncurry'_pair, DiscWrote]
        intro c' hc' req
        obtain ⟨-, -, hlt⟩ := h1
        have hroom := req.has_room
        omega
    · rw [ite_neg' (by rw [sendable_eq]; exact hs)]
      simp only [WP.spec_ok, WP.uncurry'_pair, DiscWrote]
      intro c' hc' req
      rw [hc] at hc'
      simp only [ok.injEq] at hc'
      subst hc'
      exact hs req.send_valid.1
  · rw [ite_neg' hfit]
    tryerr
    simp only [WP.uncurry'_pair, DiscWrote]
    intro c' hc' req
    have hsum := req.total_le
    rw [spanIn_length req.desc_in, spanIn_length req.lang_in] at hsum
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
  unfold ssh.Ignore.write
  apply WP.spec_bind (ignore_fits_spec d)
  intro rf hrf
  rw [hrf]
  by_cases hfit : 5 + (d.data.end.val - d.data.start.val) ≤ 32768
  · rw [ite_pos' hfit]
    tryok
    apply WP.spec_mono (put_field_spec input d.data out a .Binary)
    rintro ⟨r1, out1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · have sp1 : SpanIn input d.data := ⟨h1.span_ordered, h1.span_in_bounds⟩
      exact ⟨sp1, by rw [spanIn_length sp1]; omega, h1.wrote⟩
    · rintro ⟨sp, hsum, hroom⟩
      exact h1 {
        span_ordered := sp.1
        span_in_bounds := sp.2
        len_le := by simp only [climit]; omega
        rule_ok := rfl
        has_room := hroom
      }
  · rw [ite_neg' hfit]
    tryerr
    simp only [WP.uncurry'_pair, IgnWrote]
    rintro ⟨sp, hsum, hroom⟩
    rw [spanIn_length sp] at hsum
    omega

/-- Named postcondition of a successful `ssh.Debug.write`. -/
structure DebWroteOk (input : Slice U8) (d : ssh.Debug) (out : Slice U8) (a n : Usize)
    (out' : Slice U8) : Prop where
  msg_in : SpanIn input d.message
  lang_in : SpanIn input d.language
  send_valid : (Msg.debug (oct d.always_display.value != 0) (spb input.val d.message)
    (spb input.val d.language)).SendValid
  total_le : 10 + (spb input.val d.message).length + (spb input.val d.language).length ≤ 32768
  wrote : Wrote out a (encBool (oct d.always_display.value != 0) ++ encStr (spb input.val d.message) ++
    encStr (spb input.val d.language)) n out'

/-- Preconditions sufficient for `ssh.Debug.write` to succeed. -/
structure DebWriteReq (input : Slice U8) (d : ssh.Debug) (out : Slice U8) (a : Usize) : Prop where
  msg_in : SpanIn input d.message
  lang_in : SpanIn input d.language
  send_valid : (Msg.debug (oct d.always_display.value != 0) (spb input.val d.message)
    (spb input.val d.language)).SendValid
  total_le : 10 + (spb input.val d.message).length + (spb input.val d.language).length ≤ 32768
  has_room : a.val + 9 + (spb input.val d.message).length + (spb input.val d.language).length ≤ out.length

def DebWrote (input : Slice U8) (d : ssh.Debug) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => DebWroteOk input d out a n out'
  | .Err _, _ => ¬ DebWriteReq input d out a

theorem debug_write_spec (d : ssh.Debug) (input out : Slice U8) (a : Usize) :
    ssh.Debug.write d input out a ⦃ r out' => DebWrote input d out a r out' ⦄ := by
  unfold ssh.Debug.write
  apply WP.spec_bind (debug_fits_spec d)
  intro rf hrf
  rw [hrf]
  by_cases hfit : 10 + (d.message.end.val - d.message.start.val) +
      (d.language.end.val - d.language.start.val) ≤ 32768
  · rw [ite_pos' hfit]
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
      · have sp1 : SpanIn input d.message := ⟨h2.span_ordered, h2.span_in_bounds⟩
        tryok
        apply WP.spec_mono (put_field_spec input d.language out2 n2 .Language)
        rintro ⟨r3, out3⟩ h3
        simp only [WP.uncurry'_pair] at h3 ⊢
        rcases r3 with n3 | e3
        · have sp2 : SpanIn input d.language := ⟨h3.span_ordered, h3.span_in_bounds⟩
          exact {
            msg_in := sp1
            lang_in := sp2
            send_valid := ⟨h2.rule_ok, h3.rule_ok⟩
            total_le := by rw [spanIn_length sp1, spanIn_length sp2]; omega
            wrote := by
              have := wrote_trans (wrote_trans h1 h2.wrote) h3.wrote
              simpa only [List.append_assoc] using this
          }
        · intro req
          apply h3
          obtain ⟨hn1, -, hl1', -⟩ := h1
          obtain ⟨hn2, -, hl2', -⟩ := h2.wrote
          simp only [encBool_length, encStr_length] at hn1 hn2
          have hsum := req.total_le
          have hroom := req.has_room
          exact {
            span_ordered := req.lang_in.1
            span_in_bounds := req.lang_in.2
            len_le := by simp only [climit]; omega
            rule_ok := req.send_valid.2
            has_room := by omega
          }
      · tryerr
        simp only [WP.uncurry'_pair, DebWrote]
        intro req
        apply h2
        obtain ⟨hn1, -, hl1', -⟩ := h1
        simp only [encBool_length] at hn1
        have hsum := req.total_le
        have hroom := req.has_room
        exact {
          span_ordered := req.msg_in.1
          span_in_bounds := req.msg_in.2
          len_le := by simp only [climit]; omega
          rule_ok := req.send_valid.1
          has_room := by omega
        }
    · tryerr
      simp only [WP.uncurry'_pair, DebWrote]
      intro req
      obtain ⟨-, -, hlt⟩ := h1
      have hroom := req.has_room
      omega
  · rw [ite_neg' hfit]
    tryerr
    simp only [WP.uncurry'_pair, DebWrote]
    intro req
    have hsum := req.total_le
    rw [spanIn_length req.msg_in, spanIn_length req.lang_in] at hsum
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
  · exact ⟨⟨h1.span_ordered, h1.span_in_bounds⟩, h1.rule_ok, h1.wrote⟩
  · rintro ⟨sp, hv, hroom⟩
    exact h1 {
      span_ordered := sp.1
      span_in_bounds := sp.2
      len_le := by simp only [climit]; exact validAlgName_length _ hv
      rule_ok := hv
      has_room := hroom
    }

def UnkWrote (input : Slice U8) (u : ssh.Unknown) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input u.data ∧ 1 + (spb input.val u.data).length ≤ 32768 ∧
      Wrote out a (spb input.val u.data) n out'
  | .Err _, _ => ¬ (SpanIn input u.data ∧ 1 + (spb input.val u.data).length ≤ 32768 ∧
      a.val + (spb input.val u.data).length ≤ out.length)

theorem unknown_write_spec (u : ssh.Unknown) (input out : Slice U8) (a : Usize) :
    ssh.Unknown.write u input out a ⦃ r out' => UnkWrote input u out a r out' ⦄ := by
  unfold ssh.Unknown.write
  apply WP.spec_bind (unknown_fits_spec u)
  intro rf hrf
  rw [hrf]
  by_cases hfit : 1 + (u.data.end.val - u.data.start.val) ≤ 32768
  · rw [ite_pos' hfit]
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
  · rw [ite_neg' hfit]
    tryerr
    simp only [WP.uncurry'_pair, UnkWrote]
    rintro ⟨sp, hsum, hroom⟩
    rw [spanIn_length sp] at hsum
    omega

end SshMessageWriters
