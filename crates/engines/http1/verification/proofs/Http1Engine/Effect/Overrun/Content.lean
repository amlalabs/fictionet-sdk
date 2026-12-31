import Http1Engine.Effect.Http1.RetryWriter
import Http1Engine.Effect.Overrun.Close
import Http1BridgeEncoderBody

/-! # What a piece of content puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EnginePorts (Agrees)
open Http1EngineLengthBody (bind_eq_ok usub_ok)
open Http1Bridge.Encoder (content_eq_invalid content_eq_length content_end_eq_plain finish_eq_ended)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem send_encoder {w}
    (run : rules.Http1.send aR aM cB hH kK cC s w = ok next) : next.encoder = s.encoder := by
  cases (send_iff ..).mp run <;> grind only

/-- A piece takes its length off what the encoder still expects. -/
theorem sent_encoder {bytes length before left rest}
    (state : s.encoder.state = .Length left) (some : length ≠ 0#usize)
    (sub : left - UScalar.cast .U64 length = ok rest)
    (h : SendDataSent aR aM cB hH kK cC s next bytes length before) :
    next.encoder.state = .Length rest ∧ next.encoder.saw_content = true := by
  have wide : (UScalar.cast .U64 length).val = length.val := by simp
  have within := usub_ok sub
  have left_ : core.num.U64.wrapping_sub left (UScalar.cast .U64 length) = rest := by
    apply UScalar.eq_of_val_eq
    simp
    scalar_tac
  rw [← left_]
  have allow : s.encoder.allow_content = true := by
    cases allow : s.encoder.allow_content
    · cases Result.ok_injective
        ((content_eq_invalid kK s.encoder length h.s0 (.inr allow)).symm.trans h.hcont)
    · rfl
  have content := (content_eq_length kK s.encoder length h.s0 some allow left state (by omega)).symm.trans
    h.hcont
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at content
  have front := h.hs1
  rw [← content.1, ← content.2.1] at front
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at front
  have body := send_encoder aR aM cB hH kK cC h.hs2
  rw [← front] at body
  have done := (content_end_eq_plain kK h.s2.encoder h.s2_sl (.inl ⟨_, by rw [body]⟩)).symm.trans
    h.hce
  simp only [ok.injEq, Prod.mk.injEq] at done
  have suffix := h.hs3
  rw [← done.1] at suffix
  have active := h.hact
  grind only [sendDataSuffix, active_eq, ok.injEq]

/-- The last piece of a body with a length finishes the message. -/
theorem sent_finishes {bytes length before left out r e buf} (state : s.encoder.state = .Length left)
    (some : length ≠ 0#usize) (sub : left - UScalar.cast .U64 length = ok 0#u64)
    (sent : SendDataSent aR aM cB hH kK cC s next bytes length before)
    (finish : fictionet_proto_http1.http1.encoder.Encoder.finish kK next.encoder out = ok (r, e, buf)) :
    r = .Ok 0#usize ∧ e.state = .Idle := by
  obtain ⟨state, saw⟩ := sent_encoder aR aM cB hH kK cC state some sub sent
  have ended := (finish_eq_ended kK next.encoder out (.inr saw) state).symm.trans finish
  grind only [ok.injEq]

private theorem sent_fits {bytes length before}
    (h : SendDataSent aR aM cB hH kK cC s next bytes length before) : Fits s next 0 3 := by
  have front := h.hs1
  have body := send_fits aR aM cB hH kK cC h.hs2
  have active := h.hact
  have suffix := h.hs3
  unfold sendDataSuffix at suffix
  split at front <;> split at suffix <;> try split at suffix
  all_goals grind only [Fits, bind_eq_ok, → send_fits, active_eq, ok.injEq]

theorem content_fits {bytes done} (agrees : Agrees s)
    (run : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done, next)) :
    Fits s next 2 5 := by
  cases (send_data_iff ..).mp run
  case someFinish w length left wide _ mid _ out _ _ _ _ _ body _ _ some _ known cast within sub _
      sent _ finish checked close _ =>
    cases Result.ok_injective cast
    obtain ⟨rfl, _⟩ := sent_finishes aR aM cB hH kK cC (agrees.2 w left body known) some sub sent finish
    cases Result.ok_injective checked
    have := sent_fits aR aM cB hH kK cC sent
    have := finish_sending_fits aR aM cB hH kK cC close
    grind only [Fits]
  case noneSent sent _ | someKeep sent _ =>
    have := sent_fits aR aM cB hH kK cC sent
    grind only [Fits]
  all_goals grind only [Fits]

theorem end_fits {trailers done}
    (run : rules.Http1.send_end aR aM cB hH kK cC s trailers = ok (done, next)) :
    Fits s next 2 3 := by
  cases (send_end_iff ..).mp run
  case run tail => cases tail <;> grind only [Fits, → send_fits, → finish_sending_fits]
  all_goals grind only [Fits]

end Http1Timeout
