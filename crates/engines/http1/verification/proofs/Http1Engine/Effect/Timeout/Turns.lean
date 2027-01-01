import Http1Engine.Effect.Timeout.Invariant

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout
open Http1EngineReturns Http1EnginePorts
open Http1EngineLengthBody (Ok)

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

structure Checked (s next : Engine) : Prop where
  clock : Activity s next
  write : Writer s next
  events : ∃ es, Pushed s.user next.user es

private theorem appended_events {b} (state : RunInv s)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (b, next)) :
    ∃ es, Pushed s.user next.user es := by
  cases state with
  | server h =>
    obtain ⟨post⟩ := server_advance_step aR aM cB hH kK cC h _ run
    exact ⟨_, post.pushed⟩
  | client h =>
    obtain ⟨post⟩ := client_advance_step aR aM cB hH kK cC h _ run
    obtain ⟨queue⟩ := post.push
    exact ⟨_, queue.pushed⟩

private theorem checked {b did} (path : Underway aR aM cB hH kK cC s did) (clean : ReadsBody s)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (b, next)) :
    Checked s next ∧ ReadsBody next := by
  have mark := mark_of_read aR aM cB hH kK cC clean run
  have events := appended_events aR aM cB hH kK cC path.invariant run
  have tracks := (WriterSafe.advance (origin := WriterSafe.originOf s) aR aM cB hH kK cC run
    (WriterSafe.watch (request := false) path.safe.2.1)).2.1
  refine ⟨{ clock := ⟨tracks.2.1, ?_⟩, write := mark.1, events }, fun live => (mark.2 live).1⟩
  intro live
  obtain ⟨es, push⟩ := events
  exact ⟨Bool.eq_true_of_not_eq_false (fun dead =>
    Bool.false_ne_true ((dead_advance aR aM cB hH kK cC dead run).1.symm.trans live)),
    es, push, (mark.2 live).2 es push⟩

def LoopPost (s : Engine) (prior : Bool) (out : Bool × Engine) :=
  Underway aR aM cB hH kK cC s prior → ReadsBody s →
    ∃ did, out.1 = (prior || did) ∧ Turn driver Checked s did out.2

theorem checked_loop (s : Engine) (prior : Bool) :
    Ok (Http1.settle_loop aR aM cB hH kK cC s prior) (LoopPost aR aM cB hH kK cC s prior) := by
  revert s prior
  apply Http1.settle_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s b, Ok (f s b) (LoopPost aR aM cB hH kK cC s b))
  · exact Ok.admissible2 (LoopPost aR aM cB hH kK cC)
  · intro f ih before b out run path clean
    dsimp only at run
    obtain ⟨⟨did, mid⟩, move, tail⟩ := bind_eq_ok.mp run
    obtain ⟨check, nextClean⟩ := checked aR aM cB hH kK cC path clean move
    cases did
    · have eq : (b, mid) = out := Result.ok_injective tail
      subst out
      exact ⟨false, by simp, .done move check⟩
    obtain ⟨_, eq, rest⟩ := ih mid true out tail (.more path move) nextClean
    exact ⟨true, by simpa using eq, .more move check rest⟩

theorem checked_step {cfg opened turns t did} (run : Run driver cfg opened turns s)
    (call : Http1.step aR aM cB hH kK cC s t = ok (did,next)) :
    Turn driver Checked {s with now := max s.now t.micros} did next := by
  rw [clock_step] at call
  obtain ⟨b, eq, result⟩ := checked_loop aR aM cB hH kK cC _ false _ call
    (.step run (time_max ..)) (reads_body (s := s) aR aM cB hH kK cC run)
  have same : did = b := by simpa using eq
  exact same.symm ▸ result

theorem http1_step_activity : StepActivity driver := by
  intro cfg opened turns s run now did final answer
  have checked := checked_step aR aM cB hH kK cC run answer
  generalize {s with now := max s.now now.micros} = start at checked ⊢
  clear answer
  induction checked with
  | done stop check => exact .done stop check.clock
  | more move check _ ih => exact .more move check.clock ih

end Http1Timeout
