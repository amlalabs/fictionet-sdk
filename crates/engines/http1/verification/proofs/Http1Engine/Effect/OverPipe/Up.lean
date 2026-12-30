import Http1Engine.Effect.OverPipe.Cut

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (cB : core.clone.Clone B)
  {p : pipe.Pipe N} (o : over.Over pipe.End B) (t : fictionet_core.Time)
local notation "endpoint" => pipe.Status.Insts.Fictionet_interface_streamsOverEnding

private theorem end_returns (past : Connected p) :
    Returns (over.Over.end aR cB (inPlace N) endpoint o p) := by
  obtain ⟨_, valid⟩ := past.inv
  obtain ⟨info, status⟩ := pipe_status valid o.slot
  obtain ⟨a,b, read, sum⟩ := pipe_read valid o.slot
  obtain ⟨_, add⟩ := sum
  unfold over.Over.end
  cases o.told
  all_goals try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [bind_ok, ↓reduceIte]
  apply chain status
  cases info
  · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  rename_i info
  simp only [status_ended_eq]
  cases info.ending
  all_goals try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [bind_ok, ↓reduceIte]
  apply chain read
  rw [uncurry_apply_pair]
  simp only [add, bind_ok]
  split <;> exact ⟨_, rfl⟩

private theorem report_returns (past : Connected p) :
    Returns (over.Over.report aR cB (inPlace N) endpoint o p) := by
  obtain ⟨_, valid⟩ := past.inv
  obtain ⟨info, status⟩ := pipe_status valid o.slot
  rw [over.Over.report, status, bind_ok]
  cases info with
  | none =>
    simp only [over.Over.report_gone]
    cases o.told <;> cases o.sending <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl⟩
  | some info =>
    have queued : (endpoint).queued info = ok info.queued := rfl
    apply chain queued
    unfold over.Over.report_finish
    cases o.sending <;> cases o.finish <;>
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true] <;>
      first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩

theorem up_returns {mk : over.Make M B} (law : Streams.Over.MakeLaw aR mk)
    (make : Makes mk) (read : ∀ b, Returns (aR.as_ref b)) (past : Connected p) (m : M) :
    ∃ ev adapter q world,
      over.Over.up aR cB (inPlace N) (calls N) endpoint mk o p m t =
        ok (ev, adapter, q, world) ∧ Connected q := by
  obtain ⟨⟨ev,q,world⟩, piece⟩ := piece_returns aR cB o t make read past m
  have next : Connected q := by
    obtain ⟨start, log, made, prior⟩ := past
    rw [← ends_eq] at prior
    obtain ⟨_, reached, _⟩ := Streams.Over.piece_ok law prior piece
    rw [ends_eq] at reached
    exact ⟨start, _, made, reached⟩
  simp only [over.Over.up, piece, bind_ok, uncurry_apply_pair]
  cases ev
  case some => exact Exists.intro _ <| Exists.intro _ ⟨_, _, rfl, next⟩
  obtain ⟨⟨event, adapter⟩, ended⟩ := end_returns aR cB o next
  simp only [ended, bind_ok, uncurry_apply_pair]
  cases event
  case some => exact Exists.intro _ <| Exists.intro _ ⟨_, _, rfl, next⟩
  obtain ⟨⟨_,_⟩, report⟩ := report_returns aR cB adapter next
  simp only [report, bind_ok, uncurry_apply_pair]
  exact Exists.intro _ <| Exists.intro _ ⟨_, _, rfl, next⟩

end Http1EngineOverPipe
