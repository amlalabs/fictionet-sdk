import Http1Engine.Effect.OverPipe.Send
import Http1Engine.Effect.OverPipe.Draw

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

local notation "pull" => streamCommands (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC
local notation "endpoint" => pipe.Status.Insts.Fictionet_interface_streamsOverEnding

variable {p q : pipe.Pipe N} {o adapter : over.Over pipe.End B} {t : fictionet_core.Time}

private theorem sent_connected {going} (past : Connected p)
    (sent : over.Over.write_some aR cB (inPlace N) (calls N) o p t = ok (going,adapter,q) ∨
      over.Over.carry_control aR cB (inPlace N) (calls N) o p t = ok (going,adapter,q)) :
    Connected q := by
  obtain ⟨_, _, start, before⟩ := past
  rw [← ends_eq] at before
  rcases sent with data | control
  · obtain ⟨_, _, result⟩ := Streams.Over.write_some_ok before data
    obtain ⟨_, after, _⟩ := result
    rw [ends_eq] at after
    exact ⟨_,_,start,after⟩
  · obtain ⟨_, _, _, result⟩ := Streams.Over.carry_control_ok before control
    obtain ⟨_, after, _⟩ := result
    rw [ends_eq] at after
    exact ⟨_,_,start,after⟩

private theorem next_pull {s : Engine} (past : Public aR aM cB hH kK cC s)
    (ops : Supplied aR aM cB hH kK cC) (o : over.Over pipe.End B) :
    ∃ answer, over.Over.next_command aR cB pull o s = ok answer ∧
      Public aR aM cB hH kK cC answer.2.2 ∧
      (answer.1 = true → answer.2.2.wire.len.val < s.wire.len.val ∨
        answer.2.2.wire.len = s.wire.len ∧ frontSize answer.2.2.front < frontSize s.front) := by
  obtain ⟨⟨item,next⟩, draw⟩ := (past.calls ops).give_below
  have ready : Public aR aM cB hH kK cC next := past.more (.giveBelow item) draw
  simp only [over.Over.next_command, streamCommands, draw, bind_ok, uncurry_apply_pair]
  cases item with
  | none => exact ⟨_, rfl, ready, by simp⟩
  | some cmd =>
    have less := draw_less past draw
    cases cmd <;> exact ⟨_, rfl, ready, fun _ => less⟩

/-- Pulling a command decreases the wire queue or shortens its front.
Between pulls only the adapter's remaining work can decrease. -/
theorem down_returns (ops : Supplied aR aM cB hH kK cC)
    (t : fictionet_core.Time) (s : Engine) (o : over.Over pipe.End B) (p : pipe.Pipe N)
    (ready : Public aR aM cB hH kK cC s) (past : Connected p) :
    ∃ answer, over.Over.down aR cB (inPlace N) (calls N) pull o p t s = ok answer ∧
      Connected answer.2.1 ∧ Public aR aM cB hH kK cC answer.2.2 := by
  unfold over.Over.down
  rw [over.Over.down_loop.eq_1, ite_eq_left rfl]
  dsimp only
  split
  · rename_i has
    obtain ⟨out, full⟩ := Option.isSome_iff_exists.mp (show o.out.isSome = true from has)
    obtain ⟨⟨going,adapter,q⟩, sent, progress⟩ := write_returns aR cB o t past ops.read full
    have after := sent_connected aR cB past (.inl sent)
    rw [sent, bind_ok, uncurry_apply_pair]
    cases going
    · simp only [over.Over.down_loop.eq_1, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, after, ready⟩
    have less : work adapter < work o := progress rfl
    exact down_returns ops t s adapter q ready after
  rename_i empty
  split
  · rename_i has
    obtain ⟨ctl, full⟩ := Option.isSome_iff_exists.mp (show o.control.isSome = true from has)
    have free := Streams.Over.is_some_false empty
    obtain ⟨⟨going,adapter,q⟩, sent, progress⟩ := control_returns aR cB o t past free full
    have after := sent_connected aR cB past (.inr sent)
    rw [sent, bind_ok, uncurry_apply_pair]
    cases going
    · simp only [over.Over.down_loop.eq_1, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, after, ready⟩
    have less : work adapter < work o := progress rfl
    exact down_returns ops t s adapter q ready after
  obtain ⟨⟨going,adapter,next⟩, get, after, progress⟩ := next_pull aR aM cB hH kK cC ready ops o
  rw [get, bind_ok, uncurry_apply_pair]
  cases going
  · simp only [over.Over.down_loop.eq_1, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, past, after⟩
  have less := progress rfl
  exact down_returns ops t next adapter p after past
termination_by (s.wire.len.val, frontSize s.front, work o)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.right _ less)
  · exact Prod.Lex.right _ (Prod.Lex.right _ less)
  · rcases less with smaller | ⟨same, shorter⟩
    · exact Prod.Lex.left _ _ smaller
    · dsimp only at same shorter
      rw [same]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ shorter)

end Http1EngineOverPipe
