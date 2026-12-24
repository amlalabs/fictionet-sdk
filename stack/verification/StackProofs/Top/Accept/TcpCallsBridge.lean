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

theorem userCalls_tcpHostEvents_append (a b : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (tcpHostEvents (a ++ b)) = userCalls (tcpHostEvents a) ++ userCalls (tcpHostEvents b) := by
  induction a with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨q, ans⟩ := head
    cases q with
    | inr _ => exact ih
    | inl qa =>
      cases ans with
      | inl ao =>
        change userCallOf qa.1 qa.2 ao.1 ao.2 :: userCalls (tcpHostEvents (rest ++ b)) =
          userCallOf qa.1 qa.2 ao.1 ao.2 :: (userCalls (tcpHostEvents rest) ++ userCalls (tcpHostEvents b))
        rw [ih]
      | inr _ => exact ih

/-- Appending `tcpHostEvents calls` to any prior TCP event list splits `userCalls` cleanly, because
`tcpHostEvents calls` never starts with an `.up (.answer _)` event. -/
theorem userCalls_append_tcpHostEvents (prior : List LayerEvSettle)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (prior ++ tcpHostEvents calls) = userCalls prior ++ userCalls (tcpHostEvents calls) := by
  have hNotUp : ∀ b, (∀ a, b.head? ≠ some (.up (.answer (.inl a)))) →
      ∀ n (l : List LayerEvSettle), l.length ≤ n → userCalls (l ++ b) = userCalls l ++ userCalls b := by
    intro b hHead n
    induction n with
    | zero =>
      intro l hLen
      cases l with
      | nil => rfl
      | cons _ _ => simp at hLen
    | succ n ih =>
      intro l hLen
      cases l with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil =>
          cases b with
          | nil => simp [userCalls]
          | cons y ys =>
            have hNe : ∀ a, y ≠ .up (.answer (.inl a)) := fun a h => hHead a (by simp [h])
            cases x with
            | above ev =>
              cases ev with
              | call q =>
                cases q with
                | inl qa =>
                  cases y with
                  | up u =>
                    cases u with
                    | answer ans =>
                      cases ans with
                      | inl ao => exact (hNe ao rfl).elim
                      | inr _ => simp [userCalls]
                    | _ => simp [userCalls]
                  | _ => simp [userCalls]
                | inr _ => simp [userCalls]
              | _ => simp [userCalls]
            | _ => simp [userCalls]
        | cons y ys =>
          have hLen1 : (y :: ys).length ≤ n := by simp at hLen ⊢; omega
          have hLen2 : ys.length ≤ n := by simp at hLen ⊢; omega
          cases x with
          | above ev =>
            cases ev with
            | call q =>
              cases q with
              | inl qa =>
                cases y with
                | up u =>
                  cases u with
                  | answer ans =>
                    cases ans with
                    | inl ao =>
                      change userCallOf qa.1 qa.2 ao.1 ao.2 :: userCalls (ys ++ b) =
                        userCallOf qa.1 qa.2 ao.1 ao.2 :: (userCalls ys ++ userCalls b)
                      rw [ih ys hLen2]
                    | inr _ =>
                      change userCalls ((.up (.answer (.inr _)) :: ys) ++ b) =
                        userCalls (.up (.answer (.inr _)) :: ys) ++ userCalls b
                      exact ih _ hLen1
                  | _ =>
                    change userCalls ((.up _ :: ys) ++ b) = userCalls (.up _ :: ys) ++ userCalls b
                    exact ih _ hLen1
                | _ =>
                  change userCalls ((_ :: ys) ++ b) = userCalls (_ :: ys) ++ userCalls b
                  exact ih _ hLen1
              | inr _ =>
                change userCalls ((y :: ys) ++ b) = userCalls (y :: ys) ++ userCalls b
                exact ih _ hLen1
            | _ =>
              change userCalls ((y :: ys) ++ b) = userCalls (y :: ys) ++ userCalls b
              exact ih _ hLen1
          | _ =>
            change userCalls ((y :: ys) ++ b) = userCalls (y :: ys) ++ userCalls b
            exact ih _ hLen1
  exact hNotUp _ (by
    cases calls with
    | nil => intro _ h; cases h
    | cons head _ => intro _ h; cases h) prior.length prior le_rfl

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

theorem mem_userCalls_openPassive {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    {slot : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound} {nm : TcpName} :
    UserCall.opened (.OpenPassive slot port bound) nm ∈
      userCalls (tcpHostEvents (pre ++ [(.inl (.OpenPassive slot port bound, tcpNoOctets), .inl (.Named nm, []))] ++ post)) := by
  rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
  simp [userCallOf]

theorem mem_userCalls_openActive {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    {slot : Usize} {la ra : addresses.Address} {lp rp : U16} {nm : TcpName} :
    UserCall.opened (.OpenActive slot la lp ra rp) nm ∈
      userCalls (tcpHostEvents (pre ++ [(.inl (.OpenActive slot la lp ra rp, tcpNoOctets), .inl (.Named nm, []))] ++ post)) := by
  rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
  simp [userCallOf]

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
  | cons y ys => simp [List.getLast?_cons_cons]

/-- Folding `entryReported` over `calls` matches `reportsOn nm (tcpHostEvents calls)` for both `icmp`
and `abandoned`, and leaves both fields alone when the entry has no opened connection. -/
theorem tcpEntryAfterCalls_reports (slot : Usize) (e : sockets.TcpEntry)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    (e.opened = none →
      (tcpEntryAfterCalls slot e calls).icmp = e.icmp ∧
      (tcpEntryAfterCalls slot e calls).abandoned = e.abandoned) ∧
    (∀ gen : U64, e.opened = some gen →
      let nm : TcpName := ⟨slot, gen⟩
      (tcpEntryAfterCalls slot e calls).icmp =
        (((reportsOn nm (tcpHostEvents calls)).filterMap icmpOf).getLast?).orElse (fun _ => e.icmp) ∧
      (tcpEntryAfterCalls slot e calls).abandoned.val =
        min (e.abandoned.val + ((reportsOn nm (tcpHostEvents calls)).map abandonedOf).sum) U64.max) := by
  induction calls generalizing e with
  | nil =>
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun gen _ => ⟨rfl, ?_⟩⟩
    simp only [tcpEntryAfterCalls, reportsOn_tcpHostEvents_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    have hBound : e.abandoned.val ≤ U64.max := by
      have := e.abandoned.hBounds
      have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      omega
    exact (Nat.min_eq_left hBound).symm
  | cons head rest ih =>
    have stepNone : ∀ (q : TcpSettleCall) (a : TcpSettleAnswer),
        (∀ told, (q, a) ≠ (.inr (.inr ()), .inr (.inr (.Up (.Report told))))) →
        (∀ nm, reportsOn nm (tcpHostEvents ((q, a) :: rest)) = reportsOn nm (tcpHostEvents rest)) ∧
        tcpEntryAfterCalls slot e ((q, a) :: rest) = tcpEntryAfterCalls slot e rest := by
      intro q a hNe
      constructor
      · intro nm
        cases a with
        | inl _ => rfl
        | inr a =>
          cases a with
          | inl _ => rfl
          | inr p =>
            cases p with
            | Up n =>
              cases n with
              | Report told =>
                cases q with
                | inl _ => rfl
                | inr q =>
                  cases q with
                  | inl _ => rfl
                  | inr u => cases u; exact (hNe told rfl).elim
              | _ => rfl
            | _ => rfl
      · change tcpEntryAfterCalls slot _ rest = tcpEntryAfterCalls slot e rest
        congr 1
        cases q with
        | inl _ => rfl
        | inr q =>
          cases q with
          | inl _ => rfl
          | inr u =>
            cases u
            cases a with
            | inl _ => rfl
            | inr a =>
              cases a with
              | inl _ => rfl
              | inr p =>
                cases p with
                | Up n =>
                  cases n with
                  | Report told => exact (hNe told rfl).elim
                  | _ => rfl
                | _ => rfl
    obtain ⟨q, a⟩ := head
    by_cases hRep : ∃ told, (q, a) = (.inr (.inr ()), .inr (.inr (.Up (.Report told))))
    · obtain ⟨told, hEq⟩ := hRep
      cases hEq
      let e1 := if told.name.row = slot then StackEffect.entryReported e told.name told.report else e
      have hOpened1 : e1.opened = e.opened := by
        dsimp only [e1]
        split
        · exact (entryReported_keeps e told.name told.report).2.2.2.1
        · rfl
      obtain ⟨ihNone, ihSome⟩ := ih e1
      constructor
      · intro hNone
        have hEq1 : e1 = e := by
          dsimp only [e1]
          split
          · simp [StackEffect.entryReported, hNone]
          · rfl
        simpa [tcpEntryAfterCalls, e1, hEq1] using ihNone (by rw [hEq1]; exact hNone)
      · intro gen hSome
        let nm : TcpName := ⟨slot, gen⟩
        obtain ⟨ihIcmp, ihAb⟩ := ihSome gen (hOpened1.trans hSome)
        have hRepEq : reportsOn nm (tcpHostEvents ((.inr (.inr ()), .inr (.inr (.Up (.Report told)))) :: rest)) =
            (if told.name = nm then [told.report] else []) ++ reportsOn nm (tcpHostEvents rest) := by
          simp [reportsOn, tcpHostEvents]
          split <;> simp
        by_cases hMatch : told.name = nm
        · have hRow : told.name.row = slot := congrArg TcpName.row hMatch
          have hGen : told.name.generation = gen := congrArg TcpName.generation hMatch
          have hE1 : e1 = StackEffect.entryReported e told.name told.report := by
            dsimp only [e1]; rw [ite_eq_left hRow]
          change (tcpEntryAfterCalls slot e1 rest).icmp = _ ∧ (tcpEntryAfterCalls slot e1 rest).abandoned.val = _
          rw [ihIcmp, ihAb, hRepEq, ite_eq_left hMatch, List.singleton_append]
          cases hr : told.report with
          | Icmp hard kind code =>
            have hI1 : e1.icmp = some { kind, code, rest := Array.repeat 4#usize 0#u8 } := by
              rw [hE1]; simp [StackEffect.entryReported, hSome, hGen, hr]
            have hA1 : e1.abandoned = e.abandoned := by
              rw [hE1]; simp [StackEffect.entryReported, hSome, hGen, hr]
            rw [hI1, hA1]
            exact ⟨(getLast?_cons_orElse _ _ _).symm, by simp [abandonedOf]⟩
          | Abandoned octets =>
            have hI1 : e1.icmp = e.icmp := by
              rw [hE1]; simp [StackEffect.entryReported, hSome, hGen, hr]
            have hA1 : e1.abandoned.val = min (e.abandoned.val + octets.val) U64.max := by
              rw [hE1]; simp [StackEffect.entryReported, hSome, hGen, hr,
                core.num.U64.saturating_add_val_eq]
            rw [hI1, hA1]
            refine ⟨by simp [icmpOf], ?_⟩
            simp only [List.map_cons, List.sum_cons, abandonedOf]
            omega
          | ClosedNormally | Aborted | Refused | UserTimeout | Closing | ExcessiveRetransmission | Urgent _ =>
            have hI1 : e1.icmp = e.icmp := by
              rw [hE1]; simp [StackEffect.entryReported, hSome, hGen, hr]
            have hA1 : e1.abandoned = e.abandoned := by
              rw [hE1]; simp [StackEffect.entryReported, hSome, hGen, hr]
            rw [hI1, hA1]
            exact ⟨by simp [icmpOf], by simp [abandonedOf]⟩
        · have hEq1 : e1 = e := by
            dsimp only [e1]
            split
            next hRow =>
              have hNeGen : gen ≠ told.name.generation := by
                intro eq
                apply hMatch
                cases told.name
                simp only at hRow eq
                subst hRow eq
                rfl
              simp [StackEffect.entryReported, hSome, hNeGen]
            next => rfl
          change (tcpEntryAfterCalls slot e1 rest).icmp = _ ∧ (tcpEntryAfterCalls slot e1 rest).abandoned.val = _
          rw [ihIcmp, ihAb, hRepEq, ite_eq_right hMatch, List.nil_append, hEq1]
          exact ⟨rfl, rfl⟩
    · have hNe : ∀ told, (q, a) ≠ (.inr (.inr ()), .inr (.inr (.Up (.Report told)))) :=
        fun told h => hRep ⟨told, h⟩
      obtain ⟨hRepSame, hEntrySame⟩ := stepNone q a hNe
      obtain ⟨ihNone, ihSome⟩ := ih e
      rw [hEntrySame]
      exact ⟨ihNone, fun gen hSome => by rw [hRepSame]; exact ihSome gen hSome⟩

/-- `Program.after` for a non-poll call that took no frame from the device and added nothing to UDP's
log: every field but `icmp` and `abandoned` stays as in `g`, and those two fold `reportsOn`. -/
theorem Program.after_tcp_step (o : Offsets) (s : Settings) (g : Program) (step : Step) (r more : Records)
    (tcpNow : Nat) (noPoll : step.noPoll) (read : step.read = []) (udp : more.udpLog = []) :
    let g' := g.after o s step r more tcpNow
    g'.tcps = g.tcps ∧ g'.nm = g.nm ∧ g'.listens = g.listens ∧ g'.room = g.room ∧ g'.shown = g.shown ∧
    g'.options = g.options ∧ g'.udps = g.udps ∧ g'.port = g.port ∧ g'.bound = g.bound ∧
    g'.draft = g.draft ∧ g'.drafted = g.drafted ∧ g'.next = g.next ∧ g'.udpOptions = g.udpOptions ∧
    g'.leaving = g.leaving ∧ g'.tcpRows = g.tcpRows ∧ g'.udpRows = g.udpRows ∧ g'.over = g.over ∧
    g'.udpError = g.udpError ∧ g'.permitted = g.permitted ∧
    (∀ h, g'.icmp h = ((g.nm h).bind fun nm => ((reportsOn nm more.tcpEvents).filterMap icmpOf).getLast?).orElse
      fun _ => g.icmp h) ∧
    (∀ h, g'.abandoned h = g.abandoned h +
      ((g.nm h).elim 0 fun nm => ((reportsOn nm more.tcpEvents).map abandonedOf).sum)) := by
  unfold Step.noPoll at noPoll
  have noReset : ∀ d, ¬ ResetCame s g step d := by
    rintro d ⟨_, _, _, _, _, _, _, _, _, came, _⟩
    rw [read] at came; cases came
  have noOctets : ∀ d, ¬ OctetsCame s g step d := by
    rintro d ⟨_, some, _⟩; exact some read
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, rfl, fun _ => rfl, fun _ => rfl⟩
  · simp only [Program.after]; cases call : step.call <;> simp_all
  · funext h; simp only [Program.after]; split
    · rename_i came; obtain ⟨d, _, _, came⟩ := came; exact (noOctets d came).elim
    · rfl
  · simp only [Program.after]; cases call : step.call <;> simp_all
  · funext h; simp only [Program.after]; split
    · rename_i came; obtain ⟨d, _, _, came⟩ := came; exact (noReset d came).elim
    · rfl
  · funext h; simp only [Program.after, udp, passedIn, errorsOn]; cases g.port h <;> simp

#print axioms tcpEntryAfterCalls_reports
#print axioms Program.after_tcp_step

end StackAccept
