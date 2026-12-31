import SshEngine.Effect.Actions
import SshEngine.Effect.Disconnect

/-! # The application port and the first server offer -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

private def answer (B N : Type) : step.Decision →
    core.result.Result Unit (step.TakeError (step.Command B N))
  | .Accepted => .Ok ()
  | .Disabled => .Err .Disabled
  | .Refused => .Err .Refused

theorem Seen.identification (h : Seen read peer chosen first s outs) {d}
    (run : step.Server.on_identify buf w a s = ok (d, next)) :
    Seen read peer (identifiedOffer w s chosen .Identify (answer B N d)) first next outs := by
  rw [step.Server.on_identify] at run
  split at run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    cases chosen <;> exact h
  split at run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    cases chosen <;> exact h
  rename_i live id
  obtain ⟨offer, ho, run⟩ := bind_ok_inv run
  obtain ⟨line, _, run⟩ := bind_ok_inv run
  obtain ⟨added, q, push, run⟩ := pair_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
  obtain ⟨sent, out, stage⟩ := h
  refine ⟨sent, out.control rfl push rfl, ?_⟩
  cases stage with
  | cold open_ _ _ plain fresh idle queue =>
    obtain ⟨n, holds⟩ := queue
    simp only [answer, identifiedOffer, ho]
    exact .lists open_ rfl plain fresh idle rfl holds
      ⟨rfl, by simp, fun _ => ⟨rfl, .inl rfl⟩⟩
  | lists _ fixed => exact absurd fixed id
  | talking _ talk => exact absurd talk.identified id
  | stopped closed => exact absurd closed live
  | free safe => exact .free safe

theorem Seen.preamble (h : Seen read peer chosen first s outs) {d text}
    (run : step.Server.on_preamble buf w a s text = ok (d, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.on_preamble] at run
  local_frame run
  all_goals try exact h
  rename_i push
  obtain ⟨sent, out, stage⟩ := h
  exact ⟨sent, out.control rfl push rfl, stage⟩

theorem Seen.on_disconnect (h : Seen read peer chosen first s outs) {d reason}
    (run : step.Server.on_disconnect buf w a s reason = ok (d, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.on_disconnect] at run
  local_frame run
  all_goals
    first
    | exact h
    | exact h.disconnect (by simp_all only [Bool.not_eq_true]) (by assumption)

variable (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)

include copies in
theorem Seen.rekey (h : Seen read peer chosen first s outs) {d}
    (run : step.Server.on_rekey buf w a s = ok (d, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.on_rekey] at run
  local_frame run
  all_goals try exact h
  rename_i live id idle begin
  exact h.begin copies (Bool.eq_false_iff.mpr live) id
    (by cases hx : s.exchange <;> simp [hx, core.option.Option.is_some] at idle ⊢) begin

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr copies in
theorem Seen.command (h : Seen read peer chosen first s outs) {d cmd}
    (run : step.Server.command buf w a s cmd = ok (d, next)) :
    Seen read peer (identifiedOffer w s chosen cmd (answer B N d)) first next outs := by
  have recorded : identifiedOffer w s chosen cmd (answer B N d) =
      (match cmd with
       | .Identify => identifiedOffer w s chosen .Identify (answer B N d)
       | _ => chosen) := by cases cmd <;> cases chosen <;> rfl
  rw [recorded]
  cases cmd <;> simp only [step.Server.command] at run
  case Identify => exact h.identification run
  case Preamble => exact h.preamble run
  case Rekey => exact h.rekey copies run
  case Banner => exact (frame_banner run).keep h
  case SendGeneric => exact h.send_generic hr run
  case AnswerOpen => exact (frame_answer_open run).keep h
  case AnswerGlobal => exact (frame_answer_global run).keep h
  case AnswerRequest => exact (frame_answer_request run).keep h
  case OpenLocal => exact (frame_open_local run).keep h
  case GlobalRequest => exact (frame_global_request run).keep h
  case ChannelRequest => exact (frame_channel_request run).keep h
  case SendData => exact (frame_send_data run).keep h
  case EndOutput => exact (frame_end_output run).keep h
  case CloseChannel => exact (frame_on_close_channel run).keep h
  case GrantWindow => exact (frame_grant_window run).keep h
  case Read => exact (frame_read run).keep h
  case DeliverEof => exact (frame_deliver_eof run).keep h
  case ProgramExit => exact (frame_program_exit run).keep h
  case CloseAfterExit => exact (frame_close_after_exit run).keep h
  case Retire => exact (frame_retire run).keep h
  case Disconnect => exact h.on_disconnect run

include hr copies in
theorem Seen.take_above (h : Seen read peer chosen first s outs) {now cmd result}
    (run : step.Server.take_above buf w a s now cmd = ok (result, next)) :
    Seen read peer (identifiedOffer w s chosen cmd result) first next outs := by
  rw [step.Server.take_above] at run
  obtain ⟨ready, -, run⟩ := bind_ok_inv run
  cases ready with
  | false =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    cases chosen <;> cases cmd <;> exact h
  | true =>
    obtain ⟨d, mid, act, run⟩ := pair_ok run
    have kept := h.command copies hr act
    cases d with
    | Accepted =>
      obtain ⟨t, -, run⟩ := bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
      exact kept.frame rfl rfl rfl
    | Refused | Disabled =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
      exact kept

end SshEngine.StrictRun
