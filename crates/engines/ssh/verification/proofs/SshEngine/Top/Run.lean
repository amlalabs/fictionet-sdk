import SshEngine.Effect.ProcessAll

/-! # Initial packet order over every public SSH history -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


private theorem possible_prefix {ins more : List (types.Msg B N)}
    (possible : firstOffer (ins ++ more) = none ∨ firstOffer (ins ++ more) = some peer) :
    firstOffer ins = none ∨ firstOffer ins = some peer := by
  cases eq : firstOffer ins with
  | none => exact .inl rfl
  | some client =>
    rw [first_prefix (List.prefix_append _ _) eq] at possible
    exact possible

/-- Fix a prospective peer offer. It is either still in the future or
the first KEXINIT already accepted. Polls need no progress assumption. -/
theorem Calls.seen
    (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)
    {ins : List (types.Msg B N)} (run : Calls buf w a chosen s ins outs)
    (possible : firstOffer ins = none ∨ firstOffer ins = some peer) :
    Seen read peer chosen (firstOffer ins) s outs := by
  induction run with
  | new call => exact .new call
  | takeBelow _ _ _ input call ih =>
    exact (ih (possible_prefix possible)).take_below hr copies input call possible
  | giveBelow _ call ih => exact (ih possible).give_below call
  | takeAbove _ call ih => exact (ih possible).take_above copies hr call
  | giveAbove _ call ih => exact (frame_give_above call).keep (ih possible)
  | recv _ call ih => exact (frame_recv call).keep (ih possible)
  | advance _ call ih => exact (ih possible).step hr call
  | processAll _ call ih => exact (ih possible).process_all hr call
  | roomBelow _ _ ih | roomAbove _ _ ih | wake _ _ ih => exact ih possible

end SshEngine.StrictRun

namespace SshEngine

theorem strict_run : StrictRun := by
  intro B W A N M buf w a read hr copies chosen s ins outs run peer own first offer strict
  exact (run.seen hr copies (.inr first)).correct own offer strict

end SshEngine
