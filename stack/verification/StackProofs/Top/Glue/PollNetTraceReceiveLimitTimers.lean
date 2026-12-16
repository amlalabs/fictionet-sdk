import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersRun

/-! The link's timer pass, its expiry of anycast advertisements and its prune
run the same on the comparison Link, for any clock, medium and Link state. The
actual returned Link keeps the actual receive limit. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `call` runs the same with any receive limit and returns the one it got. -/
def Kept {M A N O N6 R6 D6 Ow OU : Type}
    (call : Link M A N O N6 R6 D6 Ow OU → Result (Link M A N O N6 R6 D6 Ow OU)) : Prop :=
  ∀ {before after : Link M A N O N6 R6 D6 Ow OU}, call before = ok after →
    (∀ limit : Usize, call (withLimit limit before) = ok (withLimit limit after)) ∧
      after.receive_limit = before.receive_limit

/-- A call that gives its own receive limit back to a run that does not read it. -/
theorem kept_of_free {M A N O N6 R6 D6 Ow OU : Type}
    {call callN : Link M A N O N6 R6 D6 Ow OU → Result (Link M A N O N6 R6 D6 Ow OU)}
    (free : ∀ (s : Link M A N O N6 R6 D6 Ow OU) (limit : Usize),
      call (withLimit limit s) = (callN (withLimit 0#usize s) >>= fun r => ok (withLimit limit r))) :
    Kept call := by
  intro before after run
  have own := free before before.receive_limit
  rw [show withLimit before.receive_limit before = before from rfl, run] at own
  obtain ⟨plain, ran, same⟩ := Library.bind_ok_inv own.symm
  obtain rfl := Library.ok_inj same
  refine ⟨fun limit => ?_, rfl⟩
  rw [free before limit, ran, bind_tc_eq, Std.bind_ok]
  rfl

theorem timers_kept {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    Kept (fun s => discovery.Link.timers mem s now) :=
  kept_of_free (call := fun s => discovery.Link.timers mem s now)
    (callN := fun s => timersN mem s now) (by rintro ⟨⟩ limit; exact timers_limit ..)

theorem expire_anycast_owed_kept {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    Kept (fun s => discovery.Link.expire_anycast_owed mem s now) :=
  kept_of_free (call := fun s => discovery.Link.expire_anycast_owed mem s now)
    (callN := fun s => expireAnycastOwedN mem s now) (by rintro ⟨⟩ limit; exact expireAnycastOwed_limit ..)

theorem prune_owed_kept {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    Kept (fun s => discovery.Link.prune_owed mem s now) :=
  kept_of_free (call := fun s => discovery.Link.prune_owed mem s now)
    (callN := fun s => pruneOwedN mem s now) (by rintro ⟨⟩ limit; exact pruneOwed_limit ..)

end ReceiveLimit

theorem unboundedReceive_timers {before after : ArrayLink} {now : U64}
    (run : discovery.Link.timers Mem before now = ok after) :
    discovery.Link.timers Mem (unboundedReceive before) now = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit :=
  (ReceiveLimit.timers_kept Mem now run).imp_left (· core.num.Usize.MAX)

theorem unboundedReceive_expire_anycast_owed {before after : ArrayLink} {now : U64}
    (run : discovery.Link.expire_anycast_owed Mem before now = ok after) :
    discovery.Link.expire_anycast_owed Mem (unboundedReceive before) now = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit :=
  (ReceiveLimit.expire_anycast_owed_kept Mem now run).imp_left (· core.num.Usize.MAX)

theorem unboundedReceive_prune_owed {before after : ArrayLink} {now : U64}
    (run : discovery.Link.prune_owed Mem before now = ok after) :
    discovery.Link.prune_owed Mem (unboundedReceive before) now = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit :=
  (ReceiveLimit.prune_owed_kept Mem now run).imp_left (· core.num.Usize.MAX)

#print axioms ReceiveLimit.timers_kept
#print axioms ReceiveLimit.expire_anycast_owed_kept
#print axioms ReceiveLimit.prune_owed_kept
#print axioms unboundedReceive_timers
#print axioms unboundedReceive_expire_anycast_owed
#print axioms unboundedReceive_prune_owed

end StackGlue.Poll
