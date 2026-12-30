import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.AtRestIp
import StackProofs.Top.Accept.OwedSource6
import StackProofs.Top.Accept.PutOffByRecords
import StackProofs.Top.Accept.PutOffByRecords6

/-! # The message IP owes, in a stack at rest

`messages_at_rest`: the field `messages` of `NothingLeft` with no frame refused, in a stack that stood between two calls. The
first message that IP owes goes to no address that stays inside the host. It was put off, so it waits for its next hop, or no
request for the hop may go yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {clock : Int}

theorem messages_at_rest (stood : Stood o s n state m g r) (rest : LowerAtRest state (msOf clock)) :
    IpNow s r fun st => ∀ f rest, st.q.owed = f :: rest →
      (∀ address ∈ frameDestinations f, ¬ st.Keeps s.ip (s.medium = .Ip) (msOf clock) address) ∧
        (LinkWaits s r f.nextHop ∨ NoRequestYet s r (msOf clock) f.nextHop) := by
  obtain ⟨st, run, waits⟩ := stood.with_.reached.ip_put_off
  refine ⟨st, ?_, fun f more owed => ?_⟩
  · unfold ipStart
    rw [stood.with_.holds.ip, stood.with_.records.ipLog]
    exact run.control.any_start
  obtain ⟨t, same, small⟩ := time_of_ms clock
  rw [← same] at rest ⊢
  obtain ⟨leaves, put⟩ := waits f more owed t rest small
  rw [stood.medium, ← stood.with_.holds.ip] at leaves
  refine ⟨leaves, ?_⟩
  replace put := put.resolve_right (put_off_named stood)
  cases medium : s.medium with
  | Ip => exact (put_off_bare stood medium _ put).elim
  | Ethernet =>
    obtain ⟨to_, _, -, is, -⟩ := id put
    rw [← is] at put ⊢
    cases to_ with
    | V4 hop => exact put_off_waits4 stood rest put
    | V6 hop =>
      exact put_off_waits6 stood rest small put fun single =>
        (stood.assigned (stood.with_.holds.medium.symm.trans medium)).owed_source6 stood.with_.reached run
          (owed ▸ .head _) (by rw [← is]; simp [IpLayerWire.addrOf]) (is ▸ single)

end StackAccept
