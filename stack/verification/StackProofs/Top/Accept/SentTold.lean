import StackProofs.Top.Accept.ToldGave
import TcpLayer.Top.Join.NameSent

/-! # The octets TCP's log holds for a connection are octets the program gave

`SentTold l events`: a name on which TCP's log `l` has a SEND of at least one octet was given octets on record since
the OPEN that named it (`sentOn`). `SentTold.step` carries it over a call from what the call told, and from two facts
of TCP: where a new SEND of its log comes from, and that no OPEN names a connection that has one.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LayerEvSettle NameSent project)
open TcpProtoSpec.HostCalls (tcpNameId tcpNameId_inj)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

def SentTold (l : List TcpLayerTopJoin.TcpSettleEv) (events : List LayerEvSettle) : Prop :=
  ∀ nm, NameSent (project l) (tcpNameId nm) → sentOn nm events ≠ []

theorem SentTold.start : SentTold [] [] := fun _ sent => by obtain ⟨_, here, _⟩ := sent; cases here

private theorem mem_userCalls (a b : List LayerEvSettle) (call data answer out) :
    userCallOf call data answer out ∈
      userCalls (a ++ .above (.call (.inl (call, data))) :: .up (.answer (.inl (answer, out))) :: b) := by
  fun_induction userCalls a with
  | case1 _ _ _ _ _ ih => simp only [List.cons_append, userCalls]; exact List.mem_cons_of_mem _ ih
  | case2 call' _ rest other ih =>
    cases rest with
    | nil => simp [userCalls]
    | cons e _ =>
      rw [List.cons_append, List.cons_append, userCalls]
      · exact List.mem_cons_of_mem _ ih
      · intro _ _ _ is; cases is; exact other _ _ _ rfl
  | case3 e rest noPair noCall ih =>
    rw [List.cons_append, userCalls]
    · exact ih
    · intro _ _ _ _ _ is; exact (noCall _ _ is).elim
    · exact noCall
  | case4 => simp [userCalls]

private theorem named_of_opened {events : List LayerEvSettle} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {nm : TcpName} (opened : .opened call nm ∈ userCalls events) :
    ∃ out, .up (.answer (.inl (.Named nm, out))) ∈ events := by
  fun_induction userCalls events with
  | case1 _ _ answer out _ ih =>
    rcases List.mem_cons.mp opened with is | later
    · unfold userCallOf at is
      split at is <;> cases is <;> exact ⟨out, by simp⟩
    · obtain ⟨out, here⟩ := ih later
      exact ⟨out, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here)⟩
  | case2 _ _ _ _ ih =>
    obtain ⟨out, here⟩ := ih ((List.mem_cons.mp opened).resolve_left nofun)
    exact ⟨out, List.mem_cons_of_mem _ here⟩
  | case3 _ _ _ _ ih =>
    obtain ⟨out, here⟩ := ih opened
    exact ⟨out, List.mem_cons_of_mem _ here⟩
  | case4 => cases opened

variable {g told : Program} {l l' : List TcpLayerTopJoin.TcpSettleEv} {events more : List LayerEvSettle}

/-- `added` and `fresh` are what TCP says of the call: `TcpRel.sent_of_step` and `TcpRel.unsent_of_named`. -/
theorem SentTold.step (before : SentTold l events) (moves : ToldGave (userCalls more) g told)
    (answered : ∀ q, UserCall.unanswered q ∉ userCalls events)
    (added : ∀ nm, NameSent (project l') nm → NameSent (project l) nm ∨ ∃ a b who count urgent, ∃ data : Slice U8, ∃ out,
      tcpNameId who = nm ∧ data.val ≠ [] ∧ more = a ++ .above (.call (.inl (.SendWritten who count urgent, data))) ::
        .up (.answer (.inl (.Taken, out))) :: b)
    (fresh : ∀ nm out, .up (.answer (.inl (.Named nm, out))) ∈ more → ¬ NameSent (project l) (tcpNameId nm)) :
    SentTold l' (events ++ more) := by
  intro nm sent
  have sent : NameSent (project l) (tcpNameId nm) ∨ ∃ octets ≠ [], .sent nm octets ∈ userCalls more := by
    refine (added _ sent).imp_right ?_
    rintro ⟨a, b, who, count, urgent, data, out, named, some_, rfl⟩
    cases tcpNameId_inj named
    exact ⟨data.val, some_, mem_userCalls a b _ data _ out⟩
  have old (not_ : ∀ octets, .sent nm octets ∉ userCalls more) : sentOn nm events ≠ [] :=
    before nm (sent.resolve_right fun ⟨octets, _, here⟩ => not_ octets here)
  rw [sentOn_append nm events more answered]
  cases moves with
  | quiet quiet | gone _ quiet =>
    rw [given_quiet nm quiet]; exact old fun _ here => quiet _ here
  | opened _ call n opens =>
    have not_ : ∀ octets, .sent nm octets ∉ userCalls more := by
      obtain ⟨first, last, is, around⟩ := opens
      intro octets here
      rw [is] at here
      rcases List.mem_append.mp here with here | here
      · exact (around _ (List.mem_append_left _ here)).quiet
      · exact (around _ (List.mem_append_right _ ((List.mem_cons.mp here).resolve_left nofun))).quiet
    by_cases same : n = nm
    · subst same
      obtain ⟨first, last, is, -⟩ := opens
      obtain ⟨out, here⟩ := named_of_opened (is ▸ by simp : .opened call n ∈ userCalls more)
      exact (fresh n out here (sent.resolve_right fun ⟨octets, _, here⟩ => not_ octets here)).elim
    · rw [given_opens_other opens same]; exact old not_
  | sent _ n octets _ sends =>
    by_cases same : n = nm
    · subst same
      rw [given_sends sends]
      obtain ⟨parts, is, rfl⟩ := sends
      rcases sent with sent | ⟨octets, some_, here⟩
      · exact fun none_ => before n sent (List.append_eq_nil_iff.mp none_).1
      · rw [is] at here
        obtain ⟨_, part, same⟩ := List.mem_map.mp here
        cases same
        exact fun none_ => some_ (List.flatten_eq_nil_iff.mp (List.append_eq_nil_iff.mp none_).2 _ part)
    · rw [given_sends_other sends same]
      refine old fun _ here => ?_
      obtain ⟨_, is, -⟩ := sends
      rw [is] at here
      obtain ⟨_, _, is⟩ := List.mem_map.mp here
      cases is; exact same rfl

#print axioms SentTold.step

end StackAccept
