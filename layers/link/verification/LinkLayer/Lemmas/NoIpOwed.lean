import RfcFormLinkCalls

/-! # What the rules let the link owe up is no IP packet

A packet goes up in the event of its frame. What waits to go up is a report, the parameters of the link or a next
hop that did not answer. -/

open _root_.Link.Calls

set_option autoImplicit false

namespace LinkLayerForm

/-- No IP packet waits to go up. -/
def NoIpOwed (n : NdState) : Prop := ∀ u ∈ n.owedUp, ∀ x, u ≠ .ip x

variable {c : Config} {n n' : NdState} {cap : Option Nat}

theorem NoIpOwed.same (none_ : NoIpOwed n) (is : n'.owedUp = n.owedUp) : NoIpOwed n' := by
  unfold NoIpOwed; rw [is]; exact none_

theorem NoIpOwed.push (none_ : NoIpOwed n) {extra : List Up} (new : ∀ u ∈ extra, ∀ x, u ≠ .ip x)
    (is : n'.owedUp = pushOwedUp cap n.owedUp extra ∨ n'.owedUp = n.owedUp ++ extra) : NoIpOwed n' := by
  unfold NoIpOwed at *
  unfold pushOwedUp at is
  grind

theorem NoIpOwed.act (none_ : NoIpOwed n) (a : _root_.Link.Nd.Ip6) (acts : List _root_.Link.Nd.Host.Action) :
    NoIpOwed (n.act a acts cap) :=
  none_.push (by grind) (.inl rfl)

theorem NoIpOwed.tell (none_ : NoIpOwed n) (router : Option _root_.Link.Nd.Ip6) : NoIpOwed (n.tell cap router) := by
  unfold NdState.tell
  split
  · exact none_
  · exact none_.push (cap := cap) (by simp) (.inr rfl)

theorem NoIpOwed.reports (none_ : NoIpOwed n) {reports : List StackBoundary.AddressReport}
    (is : n'.owedUp = pushOwedUp cap n.owedUp (reports.map .report)) : NoIpOwed n' :=
  none_.push (by simp) (.inl is)

theorem NoIpOwed.routersChanged (none_ : NoIpOwed n) {router : Option _root_.Link.Nd.Ip6}
    (changed : n.RoutersChanged cap router n') : NoIpOwed n' := by
  obtain ⟨-, rfl⟩ := changed
  split
  · exact none_
  · exact none_.tell _

theorem NoIpOwed.ends (none_ : NoIpOwed n) {a : _root_.Link.Nd.Ip6} {v : _root_.Link.Nd.Host.DadVerdict}
    (ends : n.Ends c a v n') : NoIpOwed n' := by
  obtain ⟨_, _, _, rfl⟩ := ends
  exact none_.reports rfl

theorem NoIpOwed.afterNud (none_ : NoIpOwed n) (t : Nat) (a : _root_.Link.Nd.Ip6) (ev : _root_.Link.Nd.Host.Event)
    (router : Option _root_.Link.Nd.Ip6) : NoIpOwed (n.afterNud c t a ev router) := by
  have applied : NoIpOwed (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev) := by
    have acted := NoIpOwed.act (cap := c.resolutionOwedUp)
      (show NoIpOwed (n.setEntry t a (_root_.Link.Nd.Host.nudStep (n.cache a) ev).1 false) from none_) a
      (_root_.Link.Nd.Host.nudStep (n.cache a) ev).2
    unfold NdState.applyNud
    cases ev <;> dsimp only <;> split_ifs <;> first | exact none_ | exact acted
  have passed : NoIpOwed (n.passedNud c t a ev) := by
    unfold NdState.passedNud
    split <;> exact applied
  unfold NdState.afterNud
  dsimp only
  split
  · exact passed.tell _
  · exact passed

theorem NoIpOwed.observed (none_ : NoIpOwed n) {t : Nat} {a : _root_.Link.Nd.Ip6}
    {e : Option _root_.Link.Nd.Host.Entry} {declined : Bool} : NoIpOwed (n.observe t a e declined) := by
  cases declined <;> exact none_

theorem NoIpOwed.accepts (none_ : NoIpOwed n) {t : Nat} {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {body : _root_.Link.Nd.Body} {os : List _root_.Link.Nd.Option'} {declined : Bool}
    {router : Option _root_.Link.Nd.Ip6} (accepts : Accepts c n t ip icmp body os n' declined router) : NoIpOwed n' := by
  unfold Accepts at accepts
  cases body with
  | ns target =>
    dsimp only at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact none_.ends accepts
      | exact NoIpOwed.ends (n := n.setTest _ _) none_ accepts
      | (subst accepts; exact none_)
      | (obtain ⟨-, rfl⟩ := accepts; exact none_.observed)
  | na _ _ _ _ =>
    dsimp only at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact none_.ends accepts
      | exact NoIpOwed.routersChanged (NoIpOwed.act (n := n.setObservedEntry _ _ _ _) none_ _ _) accepts
      | (subst accepts; first | exact none_ | exact NoIpOwed.act (n := n.setObservedEntry _ _ _ _) none_ _ _)
  | ra _ _ _ _ _ _ =>
    obtain ⟨_, _, -, -, -, ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := accepts <;> split <;>
      first
        | exact none_.observed
        | (refine NoIpOwed.tell ?_ _; exact none_.observed)
  | redirect _ _ => obtain ⟨-, rfl⟩ := accepts; exact none_.observed
  | rs =>
    dsimp only at accepts
    split at accepts
    · exact accepts.elim
    · subst accepts; exact none_

/-- Go through the parts of a rule to the state it names, which owes up what it started with, and no IP packet more. -/
local syntax "owes " term:max ppSpace term:max : tactic
macro_rules
  | `(tactic| owes $none_ $h) => `(tactic| first
      | exact NoIpOwed.same $none_ (congrArg (fun q : State => q.nd.owedUp) $h :)
      | exact Exists.elim $h fun _ held => by owes $none_ held
      | exact And.elim (fun _ rest => by owes $none_ rest) $h
      | exact Or.elim $h (fun held => by owes $none_ held) (fun held => by owes $none_ held))

/-- An event adds no IP packet to what the link owes up. -/
theorem noIpOwed_of_step {q q' : State} {e : Ev} (step : Step c q e q') (none_ : NoIpOwed q.nd) : NoIpOwed q'.nd := by
  cases e with
  | station _ => obtain ⟨_, _, -, -, rfl, -⟩ := step; exact none_
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨-, rfl, -⟩ := step; exact none_
  | arpResolutionFailed _ =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := step
    exact none_.push (cap := none) (by simp) (.inr rfl)
  | nd _ _ _ _ _ out _ declined _ =>
    obtain ⟨_, _, _, _, _, _, _, next⟩ := step
    cases out with
    | routerRedirect => cases next
    | discard => cases declined <;> [(obtain ⟨-, rfl⟩ := next; exact none_); cases next]
    | accept _ _ =>
      obtain ⟨_, accepts, -, rfl⟩ := next
      have after := none_.accepts accepts
      exact after
  | dadEnd _ _ =>
    obtain ⟨-, _, -, -, _, _, ends, -, rfl⟩ := step
    have after := none_.ends ends
    exact after
  | nud _ _ _ _ =>
    obtain ⟨-, -, -, _, -, -, rfl⟩ := step
    exact none_.afterNud _ _ _ _
  | resolve _ _ =>
    obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    exact none_.push (cap := none) (by grind) (.inl rfl)
  | send6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, next⟩ := step
    dsimp only at next
    split at next
    · rw [next]; split <;> exact none_
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := next
      refine NoIpOwed.act (n := NdState.setEntry _ _ _ _ _) ?_ _ _
      split <;> exact none_
  | evict _ claim _ =>
    obtain ⟨_, _, _, _, _, _, removes⟩ := step
    cases claim with
    | peer _ => rcases removes with ⟨_, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact none_
    | send _ =>
      rcases removes with ⟨_, -, -, -, -, rfl⟩ | ⟨_, -, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact none_
      · exact none_.push (cap := none) (by simp) (.inr rfl)
      · exact none_
    | router _ =>
      rcases removes with ⟨_, -, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact none_.push (cap := none) (by simp) (.inr rfl)
      · exact none_
      · exact none_
  | nsEnds _ _ =>
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact none_.push (cap := none) (by simp) (.inr rfl)
    · exact none_
  | collectRouter _ _ _ =>
    obtain ⟨-, -, _, -, _, changed, rfl⟩ := step
    exact NoIpOwed.routersChanged (by exact none_) changed
  | routerExpires _ _ _ =>
    obtain ⟨-, _, -, -, _, -, _, changed, rfl⟩ := step
    exact NoIpOwed.routersChanged (by exact none_) changed
  | age _ _ _ => obtain ⟨-, -, _, -, rfl⟩ := step; exact none_.reports rfl
  | address4 rq =>
    cases rq with
    | install _ => rw [step]; split <;> exact none_
    | withdraw _ => rw [step]; exact none_
  | request _ _ _ _ =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact none_
    · exact none_.reports (cap := c.maxOwedUp) rfl
  | confirm _ _ =>
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact none_.push (cap := none) (by grind) (.inl rfl)
    · exact none_
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | reply _ _ | request _ _ _ _ _ => obtain ⟨_, _, -, -, rfl, -⟩ := step; exact none_
    | _ => owes none_ step
  | up _ _ =>
    obtain ⟨before, rest, owed, next⟩ := step
    have less : NoIpOwed { q.nd with owedUp := before ++ rest } := fun u there =>
      none_ u (by rw [owed]; exact List.mem_append.mpr ((List.mem_append.mp there).imp_right (.tail _)))
    dsimp only at next
    split at next
    · obtain ⟨-, rfl⟩ := next
      split
      · exact less
      · exact less.tell _
    · subst next; exact less
  | _ => owes none_ step

end LinkLayerForm
