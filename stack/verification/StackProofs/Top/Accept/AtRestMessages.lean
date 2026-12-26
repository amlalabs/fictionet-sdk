import StackProofs.Top.Accept.AtRestIp
import StackProofs.Top.Accept.FinalOpenMessages
import StackProofs.Top.Accept.PutOffByRecords

/-! # The message IP owes, in a stack at rest

`messages_at_rest`: the field `messages` of `NothingLeft` with no frame refused, in a stack that stood between two calls. The
first message that IP owes was put off, so it waits for its next hop, or no request
for the hop may go yet.

NOT PROVED for an IPv6 hop: it reads the lemma of `FinalOpenMessages`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {clock : Int}

theorem messages_at_rest (stood : Stood o s n state m g r) (rest : AtRest state (msOf clock)) :
    IpNow s r fun st => ∀ f rest, st.q.owed = f :: rest →
      LinkWaits s r f.nextHop ∨ NoRequestYet s r (msOf clock) f.nextHop := by
  obtain ⟨st, run, waits⟩ := stood.with_.reached.ip_put_off stood.with_.table.ready
  refine ⟨st, ?_, fun f more owed => ?_⟩
  · unfold ipStart
    rw [stood.with_.holds.ip, stood.with_.records.ipLog]
    exact run.any_start
  have small : msOf clock < U64.max := by unfold msOf; scalar_tac
  obtain ⟨t, same⟩ : ∃ t : U64, t.val = msOf clock := ⟨U64.ofNatCore (msOf clock) (by scalar_tac), by simp⟩
  rw [← same] at rest small ⊢
  have put := (waits f more owed t rest small).resolve_right (put_off_named stood)
  cases medium : s.medium with
  | Ip => exact (put_off_bare stood medium _ put).elim
  | Ethernet =>
    obtain ⟨to_, _, -, is, -⟩ := id put
    rw [← is] at put ⊢
    cases to_ with
    | V4 hop => exact put_off_waits4 stood rest medium put
    | V6 hop => exact FinalOpen.put_off_waits6 stood rest medium put

end StackAccept
