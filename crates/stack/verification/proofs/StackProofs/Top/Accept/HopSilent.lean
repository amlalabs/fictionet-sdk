import StackProofs.Top.Accept.AskedEarlier

/-! # An IPv6 hop that did not answer was asked for three times

"If no Neighbor Advertisement is received after MAX_MULTICAST_SOLICIT solicitations, address resolution has failed" (RFC 4861
7.2.2). So when Link's record says that nobody answered for a hop, three frames that ask for it are among those Link made. The
last of them went one retransmission time before, so in an earlier call (`silent_asked`). -/

open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackAccept

variable {c : Config} {a : Ip6}

private theorem act_silent {n : NdState} {b : Ip6} {acts : List Action} {cap : Option Nat}
    (is : .unreachable a.toList true ∈ (n.act b acts cap).owedUp) :
    .unreachable a.toList true ∈ n.owedUp ∨ a = b ∧ acts.contains .addressUnreachable = true := by
  simp only [NdState.act, pushOwedUp] at is
  split at is
  · exact .inl is
  · refine (List.mem_append.mp is).imp_right fun new => ?_
    split at new
    next failed => exact ⟨by simpa [Vector.toList_inj] using new, failed⟩
    · cases new

/-- Only a neighbor whose third solicitation had no answer is said to be silent. -/
private theorem nud_silent {n : NdState} {t : Nat} {b : Ip6} {ev : Event} {router : Option Ip6}
    (sent : ∀ k, ev = .retransTimeout k → k = n.sent b)
    (is : .unreachable a.toList true ∈ (n.afterNud c t b ev router).owedUp) :
    .unreachable a.toList true ∈ n.owedUp ∨ a = b ∧ 3 ≤ n.sent a ∧ ∃ k, ev = .retransTimeout k := by
  have applied : .unreachable a.toList true ∈ (n.applyNud c.resolutionOwedUp t b ev).owedUp := by
    unfold NdState.afterNud NdState.passedNud NdState.tell at is
    grind
  have acted : .unreachable a.toList true ∈ n.owedUp ∨
      .unreachable a.toList true ∈ ((n.setEntry t b (nudStep (n.cache b) ev).1 false).act b (nudStep (n.cache b) ev).2
        c.resolutionOwedUp).owedUp := by
    unfold NdState.applyNud at applied
    dsimp only at applied
    split at applied
    · exact .inl applied
    · refine .inr ?_
      cases ev <;> split at applied <;> exact applied
  refine acted.elim .inl fun acted => (act_silent acted).imp_right fun ⟨same, failed⟩ => ⟨same, ?_⟩
  subst same
  obtain ⟨k, is, three⟩ := fails_after failed
  exact ⟨sent k is ▸ three, k, is⟩

/-- The notice that a hop did not answer: Link owed it before the event, or the hop was asked for three times and its timer ran
out. -/
private theorem step_silent {q q' : State} {e : Ev} (step : Step c q e q')
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped) (is : .unreachable a.toList true ∈ q'.nd.owedUp) :
    .unreachable a.toList true ∈ q.nd.owedUp ∨ 3 ≤ solicits q.nd a ∧
      ∃ t, (rfc c).time e = some t ∧ q.nd.since a + q.nd.vars.retransTimer ≤ t := by
  cases e with
  | nud =>
    obtain ⟨-, when_, after, _, -, -, rfl⟩ := step
    refine (nud_silent (by rintro k rfl; exact (show k = _ ∧ _ by simpa using when_).1) is).imp_right ?_
    rintro ⟨rfl, three, _, rfl⟩
    exact ⟨three.trans (Nat.le_max_left ..), _, rfl, after⟩
  | ns => obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := step; exact .inl is
  | _ => exact .inl ((NoNewLookup.of_step step nofun nofun told).silent is)

/-- Three frames that ask for `a` are among those Link made. -/
def AskedThrice (c : Config) (log : List LinkEvent) (a : Ip6) : Prop :=
  ∃ wires : List _root_.Link.Bytes, (wires.map .frame).Sublist ((linkForm c).madeDown log) ∧ 3 ≤ wires.length ∧
    ∀ wire ∈ wires, c.bareIp = false ∧ SolicitationFor wire a.toList

/-- A packet handed up is no such notice. -/
private theorem no_packet {out : Option (StackBoundary.IpInput _root_.Link.Bytes)} :
    .unreachable a.toList true ∉ out.toList.map Up.ip := by
  simp

/-- **A hop that Link says did not answer was asked for three times**, in the calls before the one whose events, `part`, all have
the time `T`. -/
theorem silent_asked {l part : List LinkEvent} {x : LinkHost} {T : Nat}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) (l ++ part) x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ l ++ part) (plain : PlainSolicits (l ++ part))
    (timer : 0 < c.vars₀.retransTimer) (at_ : (linkForm c).At T part)
    (silent : .unreachable a.toList true ∈ x.state.nd.owedUp ∨ ∃ e ∈ l ++ part, .unreachable a.toList true ∈ (linkForm c).up e) :
    AskedThrice c l a := by
  generalize whole : l ++ part = log at runs told plain silent
  induction runs generalizing l part T with
  | nil first => cases first; rcases silent with no | ⟨_, no, _⟩ <;> cases no
  | @snoc log q q' e ran step ih =>
    obtain ⟨l', part', T', rfl, at', late, more⟩ : ∃ l' part' T', l' ++ part' = log ∧ (linkForm c).At T' part' ∧
        (∀ t, (linkForm c).time e = some t → t ≤ T') ∧ (AskedThrice c l' a → AskedThrice c l a) := by
      rcases part.eq_nil_or_concat with rfl | ⟨part, last, rfl⟩
      · rw [List.append_nil] at whole
        refine ⟨log, [], ((linkForm c).time e).getD 0, List.append_nil _, List.forall_mem_nil _,
          fun t is => by rw [is, Option.getD_some], ?_⟩
        rintro ⟨wires, made, asked⟩
        refine ⟨wires, ?_, asked⟩
        unfold Machines.Rfc.madeDown
        rw [whole, List.flatMap_append]; exact made.trans (List.sublist_append_left ..)
      · rw [List.concat_eq_append, ← List.append_assoc] at whole
        obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
        cases same
        exact ⟨l, part, T, rfl, fun e mem => at_ e (by simp [mem]), fun t is => (at_ e (by simp) t is).le, id⟩
    have earlier why dropped (mem : .rule (.deviceRefusedOwn why dropped) ∈ l' ++ part') : False :=
      told why dropped (List.mem_append_left _ mem)
    have plainly : PlainSolicits (l' ++ part') := fun _ _ _ _ _ _ _ _ mem => plain _ _ _ _ _ _ _ _ (List.mem_append_left _ mem)
    have owed (is : .unreachable a.toList true ∈ q.state.nd.owedUp) := more (ih at' rfl earlier plainly (.inl is))
    have thrice (three : 3 ≤ solicits q.state.nd a)
        (after : ∃ t, (linkForm c).time e = some t ∧ q.state.nd.since a + q.state.nd.vars.retransTimer ≤ t) :
        AskedThrice c l a := by
      obtain ⟨t, is, after⟩ := after
      obtain ⟨wires, made, count, asks⟩ | ⟨started, runs_⟩ := solicits_earlier (a := a) ran earlier
        (fun _ _ _ _ _ _ _ _ mem => plainly _ _ _ _ _ _ _ _ (List.mem_append_left _ mem)) timer at'
      · exact more ⟨wires, made, three.trans count, asks⟩
      · have := late t is; omega
    rcases silent with now | ⟨e', there, up⟩
    · cases e with
      | rule | address4 | address6 =>
        obtain ⟨_, stepped, rfl⟩ : ∃ state, Step (q.settings c) q.state _ state ∧
            q' = { q with state } := by first | exact step.2 | exact step
        exact (step_silent stepped (fun why dropped is => told why dropped (by grind)) now).elim owed
          fun ⟨three, after⟩ => thrice three after
      | broadcasts | neighbour | station => cases step; exact owed now
      | dropped => obtain ⟨-, rfl⟩ := id step; exact owed now
    · rcases List.mem_append.mp there with old | new
      · exact more (ih at' rfl earlier plainly (.inr ⟨e', old, up⟩))
      · cases List.mem_singleton.mp new
        cases e with
        | rule e =>
          obtain ⟨-, _, stepped, -⟩ := step
          cases e with
          | up =>
            cases List.mem_singleton.mp up
            obtain ⟨_, is, -⟩ := stepped
            exact owed (by simp [is])
          | station e => cases e <;> first | exact (no_packet up).elim | cases up
          | bareIpIn => exact (no_packet up).elim
          | _ => first | cases List.mem_singleton.mp up | cases up
        | _ => cases up

#print axioms silent_asked

end StackAccept
