import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.ProgramOfFrame
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanPull

/-! # Relating TCP host calls to `userCalls`, `reportsOn`, `OpensOnce` and `tcpEntryAfterCalls`

When `Saw.tcp` names the host calls `calls` of a TCP table call, `recordsSeen (tcpRanSeen steps calls) []`
adds `steps` to `tcpLog` and `tcpHostEvents calls` to `tcpEvents`, leaving every other record unchanged.
This file bridges `tcpHostEvents calls` to:
* `userCalls (tcpHostEvents calls)` (and the tie from `OpensOnce` to the `Named nm` call in `calls`),
* `reportsOn nm (tcpHostEvents calls)` and `tcpEntryAfterCalls` (matching `Program.after`'s `icmp` and
  `abandoned` updates on every socket). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem udps_tcpRanSeen (steps : List TcpLayerTopJoin.TcpSettleEv)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    PublicObservation.udps (tcpRanSeen (p := p) steps calls) = [] := by
  simp [tcpRanSeen, PublicObservation.udps, List.filterMap_map]

theorem recordsSeen_tcpRanSeen (steps : List TcpLayerTopJoin.TcpSettleEv)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := by
  simp [recordsSeen, tcpRanSeen, PublicObservation.linkSteps, PublicObservation.links,
    PublicObservation.ipSteps, PublicObservation.ips, PublicObservation.tcpSteps,
    PublicObservation.tcps, PublicObservation.udpSteps, PublicObservation.udpEnds,
    List.filterMap_map]

theorem userCalls_tcpHostEvents_nil : userCalls (tcpHostEvents []) = [] := rfl

theorem userCalls_tcpHostEvents_cons_inl (call : TcpHostCall) (data : Slice U8)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (out : List U8)
    (rest : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (tcpHostEvents ((.inl (call, data), .inl (answer, out)) :: rest)) =
      userCallOf call data answer out :: userCalls (tcpHostEvents rest) := rfl

theorem userCalls_tcpHostEvents_cons_inr (q : Usize ⊕ Unit) (a : TcpSettleAnswer)
    (rest : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (tcpHostEvents ((.inr q, a) :: rest)) = userCalls (tcpHostEvents rest) := rfl

/-- A call on record is a call of the user. -/
theorem userCalls_ne_nil {events : List LayerEvSettle} {call data}
    (here : .above (.call (.inl (call, data))) ∈ events) : userCalls events ≠ [] := by
  fun_induction userCalls events with
  | case1 | case2 => exact List.cons_ne_nil _ _
  | case3 _ _ _ noCall ih =>
    rcases List.mem_cons.mp here with is | later
    · exact (noCall _ _ is.symm).elim
    · exact ih later
  | case4 => cases here

/-- A user call on record is a call among the events, with an answer among them or with none. -/
theorem mem_userCalls {events : List LayerEvSettle} {c : UserCall} (here : c ∈ userCalls events) :
    ∃ call data, .above (.call (.inl (call, data))) ∈ events ∧ (c = .unanswered call ∨
      ∃ answer out, .up (.answer (.inl (answer, out))) ∈ events ∧ c = userCallOf call data answer out) := by
  fun_induction userCalls events <;> grind

/-- A call on record is a call of the user. -/
theorem userCalls_ne_nil {events : List LayerEvSettle} {call data}
    (here : .above (.call (.inl (call, data))) ∈ events) : userCalls events ≠ [] := by
  fun_induction userCalls events with
  | case1 | case2 => exact List.cons_ne_nil _ _
  | case3 _ _ _ noCall ih =>
    rcases List.mem_cons.mp here with is | later
    · exact (noCall _ _ is.symm).elim
    · exact ih later
  | case4 => cases here

/-- An OPEN on record has its name among the answers. -/
theorem named_of_opened {events : List LayerEvSettle} {call : TcpHostCall} {nm : TcpName}
    (opened : .opened call nm ∈ userCalls events) : ∃ out, .up (.answer (.inl (.Named nm, out))) ∈ events := by
  obtain ⟨_, _, -, is | ⟨answer, out, there, is⟩⟩ := mem_userCalls opened
  · cases is
  · obtain rfl : answer = .Named nm := by unfold userCallOf at is; grind
    exact ⟨out, there⟩

/-- The user calls of two lists of events joined, where the second does not begin with the answer of a call. -/
theorem userCalls_append {b : List LayerEvSettle} (starts : ∀ a, b.head? ≠ some (.up (.answer (.inl a))))
    (a : List LayerEvSettle) : userCalls (a ++ b) = userCalls a ++ userCalls b := by
  induction a using userCalls.induct with
  | case1 call data answer out rest ih => simp only [List.cons_append, userCalls, ih]
  | case2 call data rest none_ ih =>
    have still : ∀ answer out more, rest ++ b = .up (.answer (.inl (answer, out))) :: more → False := by
      intro answer out more is
      cases rest with
      | nil => exact starts (answer, out) (by rw [← List.nil_append b, is]; rfl)
      | cons y ys => obtain ⟨rfl, -⟩ := List.cons.inj is; exact none_ _ _ _ rfl
    rw [List.cons_append, userCalls.eq_2 _ _ _ still, userCalls.eq_2 _ _ _ none_, ih, List.cons_append]
  | case3 event rest _ none_ ih =>
    rw [List.cons_append, userCalls.eq_3 _ _ (by simp_all) (by simp_all), userCalls.eq_3 _ _ (by simp_all) none_, ih]
  | case4 => rfl

/-- The host calls of a call begin with no answer, whatever was on record before. -/
theorem userCalls_append_tcpHostEvents (prior : List LayerEvSettle)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (prior ++ tcpHostEvents calls) = userCalls prior ++ userCalls (tcpHostEvents calls) :=
  userCalls_append (by cases calls <;> rintro _ ⟨⟩) prior

theorem userCalls_tcpHostEvents_append (a b : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (tcpHostEvents (a ++ b)) = userCalls (tcpHostEvents a) ++ userCalls (tcpHostEvents b) := by
  rw [← userCalls_append_tcpHostEvents, tcpHostEvents, List.flatMap_append]; rfl

/-- Any `.opened c₂ n₂` present in `calls` is the unique one `OpensOnce` names. -/
theorem OpensOnce.eq_of_mem {calls : List UserCall} {old : Option TcpName}
    {c₁ c₂ : TcpHostCall} {n₁ n₂ : TcpName}
    (once : OpensOnce calls old c₁ n₁) (mem : UserCall.opened c₂ n₂ ∈ calls) : c₁ = c₂ ∧ n₁ = n₂ := by
  obtain ⟨b, a, rfl, around⟩ := once
  rcases List.mem_append.mp mem with m | m
  · exact False.elim (around _ (List.mem_append_left _ m))
  · rcases List.mem_cons.mp m with h | m
    · cases h; exact ⟨rfl, rfl⟩
    · exact False.elim (around _ (List.mem_append_right _ m))

/-- An OPEN that was answered with a name is on record. -/
theorem mem_userCalls_open {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {nm : TcpName}
    (opening : TcpLayerTopJoin.opensCall call = true) : UserCall.opened call nm ∈
      userCalls (tcpHostEvents (pre ++ [(.inl (call, tcpNoOctets), .inl (.Named nm, []))] ++ post)) := by
  rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
  cases call <;> first | (simp [userCallOf]; done) | cases opening

theorem reportsOn_tcpHostEvents_nil (nm : TcpName) : reportsOn nm (tcpHostEvents []) = [] := rfl

theorem reportsOn_tcpHostEvents_append (nm : TcpName) (a b : List (TcpSettleCall × TcpSettleAnswer)) :
    reportsOn nm (tcpHostEvents (a ++ b)) =
      reportsOn nm (tcpHostEvents a) ++ reportsOn nm (tcpHostEvents b) := by
  simp [reportsOn, tcpHostEvents, List.filterMap_append]

private theorem option_orElse_assoc {α : Type} (a b c : Option α) :
    (a.orElse (fun _ => b)).orElse (fun _ => c) = a.orElse (fun _ => b.orElse (fun _ => c)) := by
  cases a <;> rfl

private theorem getLast?_cons_orElse {α : Type} (x : α) (xs : List α) (d : Option α) :
    ((x :: xs).getLast?).orElse (fun _ => d) = (xs.getLast?).orElse (fun _ => some x) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [List.getLast?_cons_cons]
    cases last : (y :: ys).getLast? with
    | none => simp at last
    | some _ => rfl

/-- An entry without a connection takes no report. -/
theorem tcpEntryAfterCalls_unopened {slot : Usize} {e : sockets.TcpEntry} (unopened : e.opened = none)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) : tcpEntryAfterCalls slot e calls = e := by
  induction calls with
  | nil => rfl
  | cons first rest ih =>
    rw [← List.singleton_append, tcpEntryAfterCalls_append, show tcpEntryAfterCalls slot e [first] = e from ?_, ih]
    simp only [tcpEntryAfterCalls, List.foldl_cons, List.foldl_nil]
    split <;> simp [StackEffect.entryReported, unopened]

/-- An entry takes the reports on its connection: the last ICMP message, and the sum of the octets abandoned. -/
theorem tcpEntryAfterCalls_reports {slot : Usize} {generation : U64} {e : sockets.TcpEntry}
    (opened : e.opened = some generation) (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    let reports := reportsOn ⟨slot, generation⟩ (tcpHostEvents calls)
    (tcpEntryAfterCalls slot e calls).icmp = ((reports.filterMap icmpOf).getLast?).orElse (fun _ => e.icmp) ∧
    (tcpEntryAfterCalls slot e calls).abandoned.val =
      min (e.abandoned.val + (reports.map abandonedOf).sum) U64.max := by
  induction calls generalizing e with
  | nil => exact ⟨rfl, (Nat.min_eq_left (show e.abandoned.val ≤ U64.max by scalar_tac)).symm⟩
  | cons first rest ih =>
    obtain ⟨question, answer⟩ := first
    match answer with
    | .inl _ | .inr (.inl _) | .inr (.inr .Taken) | .inr (.inr .Nothing) | .inr (.inr (.Up (.Readable _)))
    | .inr (.inr (.Up (.Refused _))) => exact ih opened
    | .inr (.inr (.Up (.Report ⟨on, report⟩))) =>
      have step : tcpEntryAfterCalls slot e ((question, .inr (.inr (.Up (.Report ⟨on, report⟩)))) :: rest) =
          tcpEntryAfterCalls slot (if on.row = slot then StackEffect.entryReported e on report else e) rest := rfl
      by_cases mine : on = ⟨slot, generation⟩
      · subst mine
        rw [step, ite_eq_left rfl]
        have ih := ih (e := StackEffect.entryReported e ⟨slot, generation⟩ report)
          ((entryReported_keeps ..).2.2.2.1.trans opened)
        have handed : reportsOn ⟨slot, generation⟩ (tcpHostEvents ((question, .inr (.inr (.Up (.Report ⟨⟨slot, generation⟩, report⟩)))) :: rest)) =
          report :: reportsOn ⟨slot, generation⟩ (tcpHostEvents rest) := by simp [reportsOn, tcpHostEvents]
        rw [handed, ih.1, ih.2]
        unfold StackEffect.entryReported
        rw [ite_eq_left opened]
        cases report with
        | Icmp _ _ _ => exact ⟨(getLast?_cons_orElse ..).symm, by simp [abandonedOf]⟩
        | Abandoned _ => exact ⟨rfl, by simp [abandonedOf, core.num.U64.saturating_add_val_eq]; omega⟩
        | _ => exact ⟨rfl, by simp [abandonedOf]⟩
      · rw [step, show (if on.row = slot then StackEffect.entryReported e on report else e) = e from ?_]
        · have handed : reportsOn ⟨slot, generation⟩ (tcpHostEvents ((question, .inr (.inr (.Up (.Report ⟨on, report⟩)))) :: rest)) =
            reportsOn ⟨slot, generation⟩ (tcpHostEvents rest) := by simp [reportsOn, tcpHostEvents, mine]
          rw [handed]; exact ih opened
        · split
          · next row =>
            have : generation ≠ on.generation := by rintro rfl; subst row; exact mine rfl
            simp [StackEffect.entryReported, opened, this]
          · rfl

#print axioms tcpEntryAfterCalls_reports

end StackAccept
