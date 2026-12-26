import StackProofs.Top.Accept.ToldGave
import TcpLayer.Top.Calls.SentNames

/-! # The octets TCP's log holds for a connection are those the program gave

`SentTold l events`: the octets of the SENDs that TCP's log `l` has for a name are those the name was given on record since
the OPEN that named it (`sentOn`). `SentTold.step` carries it over a call from what the call told, and from two facts
of TCP: where a new SEND of its log comes from, and that no OPEN names a connection that has one.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LayerEvSettle NameSent project)
open TcpProtoSpec.HostCalls (tcpNameId tcpOcts toHostLog)
open TcpProtoSpec.HostForm (subLog)
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace StackAccept

/-- The octets of the SENDs that TCP's log `l` holds for `nm`, in order. -/
def sentLogged (l : List TcpLayerTopJoin.TcpSettleEv) (nm : TcpName) : TcpProtoSpec.Bytes :=
  (TcpTop.sendsOf (subLog (tcpNameId nm) (toHostLog (project l)))).flatten

theorem sentLogged_append (l l' : List TcpLayerTopJoin.TcpSettleEv) (nm : TcpName) :
    sentLogged (l ++ l') nm = sentLogged l nm ++ sentLogged l' nm := by
  unfold sentLogged
  rw [TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append, TcpTop.sendsOf_append, List.flatten_append]

open Classical in
/-- The octets that calls of the user gave `nm`. -/
noncomputable def sentIn (nm : TcpName) (calls : List UserCall) : List U8 :=
  (calls.filterMap fun | .sent n octets => if n = nm then some octets else none | _ => none).flatten

def SentTold (l : List TcpLayerTopJoin.TcpSettleEv) (events : List LayerEvSettle) : Prop :=
  ∀ nm, sentLogged l nm = tcpOcts (sentOn nm events)

theorem SentTold.start : SentTold [] [] := fun _ => rfl

/-- While no OPEN names `nm`, the octets go on. -/
private theorem given_of_unopened {nm : TcpName} {calls : List UserCall} (unopened : ∀ call, .opened call nm ∉ calls)
    (now : List U8) : calls.foldl (givenBy nm) now = now ++ sentIn nm calls := by
  induction calls generalizing now with
  | nil => exact (List.append_nil now).symm
  | cons c rest ih =>
    rw [List.foldl_cons, ih fun call here => unopened call (List.mem_cons_of_mem _ here)]
    cases c with
    | opened call n =>
      have other : n ≠ nm := by rintro rfl; exact unopened call List.mem_cons_self
      simp [givenBy, sentIn, other]
    | sent n octets => by_cases same : n = nm <;> simp [givenBy, sentIn, same]
    | _ => rfl

private theorem sentIn_quiet {nm : TcpName} {calls : List UserCall} (none_ : ∀ octets, .sent nm octets ∉ calls) :
    sentIn nm calls = [] := by
  refine List.flatten_eq_nil_iff.mpr fun octets here => ?_
  obtain ⟨c, inside, is⟩ := List.mem_filterMap.mp here
  cases c with
  | sent n _ =>
    obtain ⟨rfl, -⟩ := Option.ite_none_right_eq_some.mp is
    exact (none_ _ inside).elim
  | _ => cases is

/-- An OPEN is with calls that are quiet. -/
private theorem OpensOnce.only {calls : List UserCall} {old : Option TcpName} {call : TcpHostCall} {n : TcpName}
    (opens : OpensOnce calls old call n) {c : UserCall} (here : c ∈ calls) : c = .opened call n ∨ c.Quiet := by
  obtain ⟨first, last, rfl, around⟩ := opens
  rcases List.mem_append.mp here with here | here
  · exact .inr (around _ (List.mem_append_left _ here)).quiet
  · exact (List.mem_cons.mp here).imp_right fun here => (around _ (List.mem_append_right _ here)).quiet

variable {g told : Program} {l steps : List TcpLayerTopJoin.TcpSettleEv} {events more : List LayerEvSettle}

/-- `added` and `fresh` are what TCP says of the call: `sent_entry` or `no_send_entry`, and `TcpRel.unsent_of_named`. -/
theorem SentTold.step (before : SentTold l events) (moves : ToldGave (userCalls more) g told)
    (answered : ∀ q, UserCall.unanswered q ∉ userCalls events)
    (added : ∀ nm, sentLogged steps nm = tcpOcts (sentIn nm (userCalls more)))
    (fresh : ∀ nm out, .up (.answer (.inl (.Named nm, out))) ∈ more → ¬ NameSent (project l) (tcpNameId nm)) :
    SentTold (l ++ steps) (events ++ more) := by
  intro nm
  rw [sentLogged_append, added, sentOn_append nm events more answered]
  by_cases opened : ∃ call, .opened call nm ∈ userCalls more
  · obtain ⟨call, here⟩ := opened
    obtain ⟨out, named⟩ := named_of_opened here
    have none_ : sentLogged l nm = [] := not_not.mp (TcpTop.nameSent_iff.not.mp (fresh nm out named))
    cases moves with
    | quiet quiet | gone _ quiet => exact (quiet _ here).elim
    | sent _ _ _ _ sends => obtain ⟨_, is, -⟩ := sends; simp [is] at here
    | opened _ _ _ opens =>
      obtain is | quiet := opens.only here
      · cases is
        rw [none_, given_opens opens, sentIn_quiet fun _ there => (opens.only there).elim nofun id]
        rfl
      · exact quiet.elim
  · rw [given_of_unopened (not_exists.mp opened), before]
    exact (List.map_append ..).symm

#print axioms SentTold.step

end StackAccept
