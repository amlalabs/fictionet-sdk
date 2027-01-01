import Http1Engine.Effect.Overrun.Duty
import Http1Engine.Effect.Timeout.TurnSpace
import Http1Engine.Overrun

/-! # A turn of the engine keeps to its room -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EnginePorts
open Http1EngineReturns (RunInv)
open fictionet_core.byte_stream.octets (Octets)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- What a run keeps for the claim that nothing overruns. -/
structure Calm (s : Engine) : Prop where
  agrees : Agrees s
  whole : Whole aR s
  wide : 6 ≤ WIRE.val
  calm : s.overrun = false

/-- The same between the rules of a turn, with what each rule relies on. -/
structure Clear (s : Engine) : Prop extends Calm aR s where
  inv : RunInv s
  queues : RetryQueues s
  writer : WriterSafe s
  safe : Safe s

/-- All the octets that the range announces can be read. -/
def Entire (range : Octets B) : Prop :=
  ∀ bytes, Octets.bytes aR range = ok bytes → bytes.length = (OctetsProofs.length range).val

/-- Where a rule begins, for what it leaves alone. -/
def begun (s : Engine) : Origin B := { WriterSafe.originOf s with octets := Entire aR }

theorem Calm.observed (calm : Calm aR s) (writer : WriterSafe s) (request agreed : Bool) :
    Observed { begun aR s with request, agreed } s := by
  refine ⟨writer, ⟨rfl, rfl, .inl rfl, ?_⟩, ?_⟩
  · exact ⟨fun _ _ write _ => .inr write, fun _ _ => calm.agrees⟩
  · exact ⟨trivial, trivial, fun held seg bytes => calm.whole held bytes seg⟩

theorem whole_of {origin : Origin B} (seen : Observed origin s) (known : origin.octets = Entire aR) :
    Whole aR s := by
  obtain ⟨_, _, incoming⟩ := seen
  rw [Incoming, known] at incoming
  exact fun held bytes seg => incoming.2.2 held seg bytes

theorem Clear.advance {b} (clear : Clear aR s)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (b, next)) : Clear aR next := by
  have calm : next.overrun = s.overrun := by
    cases (advance_iff ..).mp run
    case transportFailed room call _ =>
      exact transport_keeps aR aM cB hH kK cC clear.queues (by have := clear.wide; omega) room call
    case transportNoRoom | deadHanded => subst next; rfl
    case drove live _ call _ =>
      obtain ⟨_, held⟩ := clear.queues.2.holds
      exact drive_keeps aR aM cB hH kK cC clear.inv live clear.writer clear.agrees (clear.safe live)
        (held.1 ▸ held.2.1) call
    case received live _ mid drive read =>
      have same : mid = s := by cases (drive_iff ..).mp drive <;> grind only
      subst mid
      exact receive_keeps aR aM cB hH kK cC clear.inv live
        (clear.observed aR clear.writer false true).ready clear.whole read
    case deadRelease call => cases (release_segment_iff ..).mp call <;> subst next <;> rfl
  have seen := WriterSafe.advance (origin := { begun aR s with agreed := true }) aR aM cB hH kK cC
    run (clear.observed aR clear.writer false true)
  have whole := whole_of aR seen rfl
  obtain ⟨writer, ⟨_, _, _, writing⟩, _⟩ := seen
  exact {
    agrees := writing.2 rfl (calm.trans clear.calm)
    whole
    wide := clear.wide
    calm := calm.trans clear.calm
    inv := clear.inv.advance aR aM cB hH kK cC run
    queues := advance_retryQueues aR aM cB hH kK cC clear.queues run
    writer
    safe := advance_safe aR aM cB hH kK cC clear.safe run }

theorem Clear.turn {b} (turn : Turn driver Checked s b next) (clear : Clear aR s) :
    Clear aR next := by
  induction turn with
  | done stop _ => exact clear.advance aR aM cB hH kK cC stop
  | more move _ _ ih => exact ih (clear.advance aR aM cB hH kK cC move)

include aM cB hH kK cC in
theorem Clear.time (now : fictionet_core.Time) (clear : Clear aR s) :
    Clear aR { s with now := max s.now now.micros } where
  agrees := clear.agrees
  whole := clear.whole
  wide := clear.wide
  calm := clear.calm
  inv := clear.inv.time aR aM cB hH kK cC (time_max aR aM cB hH kK cC s now)
  queues := clear.queues
  writer := clear.writer
  safe := clear.safe

/-- A range of the agreed size does not count as an overrun. -/
theorem Clear.feed {ev} (clear : Clear aR s) (empty : s.segment = none)
    (agreed : Agreed aR s.config ev)
    (run : rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok next) : Clear aR next := by
  have fed : next.overrun = false ∧ Whole aR next ∧ Agrees next ∧ Safe next := by
    cases (http1_take_below_iff ..).mp run
    case dataOverrun span same _ _ len backing bad _ =>
      subst same
      obtain ⟨_, _, _, sizes⟩ := agreed
      obtain ⟨long, large, short, small⟩ := sizes
      cases Result.ok_injective (len.symm.trans long)
      cases Result.ok_injective (backing.symm.trans large)
      simp [empty] at bad
      scalar_tac
    case dataLoaded span same _ _ len _ _ held bytes _ _ _ _ =>
      subst same next
      obtain ⟨_, _, read, sizes⟩ := agreed
      refine ⟨clear.calm, ?_, clear.agrees, clear.safe⟩
      rintro _ _ ⟨⟩ again
      rw [bytes] at again ⊢
      cases Result.ok_injective (read.symm.trans again)
      rw [Result.ok_injective ((OctetsProofs.len_spec aR span).symm.trans sizes.1)]
      simp
    all_goals subst next; exact ⟨clear.calm, clear.whole, clear.agrees, clear.safe⟩
  exact {
    agrees := fed.2.2.1
    whole := fed.2.1
    wide := clear.wide
    calm := fed.1
    inv := clear.inv.stream aR aM cB hH kK cC run
    queues := receive_stream_retryQueues aR aM cB hH kK cC clear.queues run
    writer := WriterSafe.stream aR aM cB hH kK cC run clear.writer
    safe := fed.2.2.2 }

end Http1Timeout
