import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Ready
import Http1Engine.Effect.Returns.RankReceive
import Http1Engine.Effect.Returns.RankDrive

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EngineLengthBody (Ok bind_eq_ok)

/-- A further iteration is taken only on a true result. -/
def Further (next s : Engine) : Prop :=
  rules.Http1.advance aR aM cB hH kK cC s = ok (true, next)

private theorem finite_of_run (s : Engine) (did : Bool) :
    Ok (Http1.settle_loop aR aM cB hH kK cC s did)
      (fun _ => Acc (Further aR aM cB hH kK cC) s) := by
  revert s did
  apply Http1.settle_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s did, Ok (f s did)
      (fun _ => Acc (Further aR aM cB hH kK cC) s))
  · exact Ok.admissible2 (fun s _ (_ : Bool × Engine) => Acc (Further aR aM cB hH kK cC) s)
  · intro f ih before flag result run
    dsimp only at run
    obtain ⟨⟨more, mid⟩, first, rest⟩ := bind_eq_ok.mp run
    constructor
    intro next move
    have eq := Result.ok_injective (first.symm.trans move)
    cases eq
    exact ih mid true result rest


theorem advance_less {did} (path : Underway aR aM cB hH kK cC s did)
    (work : Working aR aM cB hH kK cC s) (after : Working aR aM cB hH kK cC next)
    (move : Further aR aM cB hH kK cC next s) : Less next s := by
  cases (advance_iff ..).mp move with
  | transportFailed _ broken => exact absurd broken work.below
  | transportNoRoom | deadHanded => contradiction
  | deadRelease dead => exact absurd work.live (by simp [dead])
  | drove _ _ run _ =>
    exact drive_less aR aM cB hH kK cC path.invariant work.live after.live run
  | received _ _ mid drive read =>
    have eq := http1_drive_false_eq aR aM cB hH kK cC s mid drive
    subst mid
    exact receive_less aR aM cB hH kK cC path.safe.right.left after.live after.below read

/-- Successive true returns cannot continue indefinitely, even with
empty segments, rejected heads and outstanding writer work. -/
theorem Underway.finite {did} (path : Underway aR aM cB hH kK cC s did) :
    Acc (Further aR aM cB hH kK cC) s := by
  induction s using less_wf.induction generalizing did with
  | h s ih =>
    by_cases work : Working aR aM cB hH kK cC s
    case neg =>
      obtain ⟨_, done⟩ := settle_unless_working aR aM cB hH kK cC path work
      exact finite_of_run aR aM cB hH kK cC _ _ _ done
    constructor
    intro next move
    have later := Underway.more path move
    by_cases after : Working aR aM cB hH kK cC next
    · exact ih next (advance_less aR aM cB hH kK cC path work after move) later
    · obtain ⟨_, done⟩ := settle_unless_working aR aM cB hH kK cC later after
      exact finite_of_run aR aM cB hH kK cC _ _ _ done

end Http1EngineReturns
