import DnsEngine.Lemmas.Responder.Store.Returns.AddZone
import DnsEngine.Lemmas.Responder.Store.Returns.Block
import DnsEngine.Lemmas.Responder.Store.Returns.Kept
import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Loaded.Loads

/-! # The server that runs returns from every call that loads it

Whatever calls a program made, the tables can be read and written (`reached_loadable`), and that is all that `add_zone`, `add_record` and
`block` need to return (`engine_loads`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsStoreReturns

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}

theorem Reached.inRust (reached : Reached (engineInRust MI) s) : Reached (engine MI) s := by
  induction reached with
  | made made => exact .made made.1
  | zone _ origin call before => exact .zone before origin call
  | record _ owner call before => exact .record before owner call
  | blocked _ isName call before => exact .blocked before isName call
  | answered _ call before => exact .answered before call
  | truncated _ call before => exact .truncated before call
  | served _ call before => exact .served before call

theorem reached_loadable (lawful : DnsResponderArena.MemoryLawful MI) (reached : Reached (engineInRust MI) s) :
    ∃ capacity, Loadable MI capacity s := by
  have short {s : responder.Server M Z R B O S X} (reached : Reached (engineInRust MI) s) :=
    DnsResponderLookup.storeGood_rowsShort MI lawful (reached_good lawful reached.inRust).choose_spec
  have after {T : Type} {call : Result (T × responder.Server M Z R B O S X)} {result s' capacity}
      (returns : call ⦃ _ s' => Loadable MI capacity s' ⦄) (run : call = ok (result, s')) : ∃ capacity, Loadable MI capacity s' :=
    ⟨capacity, by simpa [run] using returns⟩
  induction reached with
  | made made =>
    obtain ⟨⟨_, _, _, run, -⟩, few⟩ := made
    exact built_loadable lawful run few
  | zone _ _ call before => exact after (add_zone_returns lawful _ before.choose_spec) call
  | record _ _ call before => exact after (WP.spec_mono (add_record_returns lawful _ _ before.choose_spec) fun _ => And.left) call
  | blocked _ _ call before => exact after (block_returns lawful _ before.choose_spec) call
  | answered reached call before => exact before.imp fun _ loadable => loadable.framed (DnsResponderWrites.answer_writes lawful (short reached) call).frame
  | truncated reached call before =>
    exact before.imp fun _ loadable => loadable.framed (DnsResponderWrites.truncated_writes lawful (short reached) call).frame
  | served reached call before => exact before.imp fun _ loadable => loadable.framed (DnsResponderWrites.serve_frame lawful (short reached) call)

/-- The server that runs returns from every call that loads it, whatever the octets of a record's data are. -/
theorem engine_loads (lawful : DnsResponderArena.MemoryLawful MI) : ReturnsFromEveryLoad (engineInRust MI) where
  zone reached _ _ :=
    let ⟨_, loadable⟩ := reached_loadable lawful reached
    (Library.ok_of_spec (add_zone_returns lawful _ loadable)).imp fun _ => And.left
  record reached _ _ _ :=
    let ⟨_, loadable⟩ := reached_loadable lawful reached
    (Library.ok_of_spec (add_record_returns lawful _ _ loadable)).imp fun _ => And.left
  block reached _ _ :=
    let ⟨_, loadable⟩ := reached_loadable lawful reached
    (Library.ok_of_spec (block_returns lawful _ loadable)).imp fun _ => And.left

end DnsLoaded
