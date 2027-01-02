import TcpLayer.Lemmas.Calls.HeldSyn
import RfcFormTcpHeldReadback
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Top.Calls.LastUntilHeard
import TcpLayer.Top.Form.OwedAtOpening

/-! # A connection opens once

No event opens a connection again: not one that had taken its SYN before (`TookBefore.unopened`), and not one with an active OPEN
(`unopened_of_dialled`). Without a segment nothing opens on a record that has begun (`unopened_of_unheard`). A connection that was
being opened and still is had taken its SYN before (`TookBefore.of_still_open`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {tl₁ tl₂ : List (Tagged Msg)} {ys : List (Inc Msg)} {s : Inc Msg → Nat → List (Option Bool)} {h : Inc Msg → Bool} {nm : Nat}

/-- An OPEN is the first event of a record. -/
private theorem no_later_open (r : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s h) (some_ : tl₁ ≠ []) {x : Tagged Msg}
    (inside : x ∈ tl₂) : x.ev.isOpen = false := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inside
  have at_ : (tl₁ ++ tl₂)[tl₁.length + i]? = some x := by
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, at_]
  have := List.length_pos_iff.mpr some_
  obtain ⟨c, -, -, -, -, opens⟩ := r.reads.2.2.2.2.2.2.2.1 _ x at_
  by_contra yes
  unfold Ev.isOpen at yes
  split at yes
  · next t la b route is =>
    cases op : x.opens with
    | none => rw [op, is] at opens; simp [OpensOk, Ev.openCall] at opens
    | some op' => have := r.openFirst _ x t la b route op' at_ is op; omega
  · next t la is => have := r.passiveFirst _ x t la at_ is; omega
  · exact yes rfl

/-- **Without a segment from IP only the first event of a record opens a connection.** -/
theorem unopened_of_unheard (r : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s h) (some_ : tl₁ ≠ [])
    (unheard : ∀ x ∈ tl₂, ∀ rx more, x.ev ≠ .entry (.received rx more)) (unbuilt : ∀ x ∈ tl₂, ∀ e, x.ev ≠ .rebuilt e) :
    ∀ x ∈ tl₂, opens nm (.host (.conn nm x)) = false := by
  intro x inside
  have closed := no_later_open r some_ inside
  have unheard := unheard x inside
  have unbuilt := unbuilt x inside
  obtain ⟨_, _, ev⟩ := x
  by_contra opened
  unfold opens at opened
  split at opened
  · next is => cases is; exact Bool.false_ne_true (closed.symm.trans rfl)
  · next is => cases is; exact unheard _ _ rfl
  · next is => cases is; exact unbuilt _ rfl
  · exact opened rfl

/-- No event of the call is an OPEN, so the last OPEN of the log was there before. -/
private theorem active_before {l m : List (Ev Msg)} (active : activeOpen (l ++ m) = true)
    (later : ∀ e ∈ entries m, e.openCall = false) : activeOpen l = true := by
  unfold activeOpen lastCall at active ⊢
  rwa [entries_append, List.reverse_append, List.filterMap_append, List.filterMap_eq_nil_iff.mpr fun e there => ?_,
    List.nil_append] at active
  have := later e (List.mem_reverse.mp there)
  cases e with
  | user _ call => cases call <;> first | rfl | cases this
  | _ => rfl

/-- The last connection had taken a SYN before the events `tl₂`, which are all its own. -/
def TookBefore (ys : List (Inc Msg)) (tl₂ : List (Tagged Msg)) : Prop :=
  ∃ (k : Nat) (c : Inc Msg) (mine : List (Ev Msg)), ys[k]? = some c ∧ c.own = mine ++ tl₂.map Tagged.ev ∧
    (peerSyn (proj (entries mine))).isSome = true

/-- The connection of `xs` that took its SYN is the last one of `ys` too. -/
theorem TookBefore.of_still_open {xs : List (Inc Msg)} {s₁ : Inc Msg → Nat → List (Option Bool)} {h₁ : Inc Msg → Bool}
    (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁) (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s h)
    (same : xs.length = ys.length) {c₀ : Inc Msg} (last₀ : xs.getLast? = some c₀) (known₀ : (peerSyn c₀.proto).isSome = true) :
    TookBefore ys tl₂ := by
  have at₀ : xs[xs.length - 1]? = some c₀ := by rwa [← List.getLast?_eq_getElem?]
  have proto₀ : c₀.proto = pevs c₀ := by
    rw [proto_eq_carried_append_pevs, carried_quiet one.reads one.stays one.cleanListen at₀, List.nil_append]
  obtain ⟨y, _, _, mine, later, atY, -, -, -, -, -, -, laterIs, told, events, -⟩ :=
    TcpLayerReceiveGives.cut one.reads two.reads one.cleanReopen one.cleanListen last₀ fun none_ => by
      simp [proto₀, none_, peerSyn, rxs] at known₀
  rw [laterIs, same, List.drop_length, List.map_nil, List.flatten_nil, List.append_nil] at told
  exact ⟨_, y, mine, atY, told, by rwa [events, ← proto₀]⟩

/-- It takes no SYN again. -/
theorem TookBefore.untaken (r : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s h) (took : TookBefore ys tl₂) {x : Tagged Msg}
    (inside : x ∈ tl₂) {rx : Rx} {more : RecvMore} (is : x.ev = .entry (.received rx more)) (process : rx.d.action = .process) :
    rx.seg.isInitialSyn = false := by
  obtain ⟨_, c, mine, atC, own, known⟩ := took
  obtain ⟨_, _, _, trace⟩ := r.reads.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? atC)
  obtain ⟨front, back, rfl⟩ := List.append_of_mem inside
  rw [show entries c.log = entries (c.carried ++ (mine ++ front.map Tagged.ev)) ++ .received rx more :: entries
      (back.map Tagged.ev) by
    rw [Conn.log, own]; simp [entries_append, entries, is]] at trace
  refine TcpLayerCalls.untaken_after_heard trace ?_ process
  rw [entries_append, proj_append, carried_quiet r.reads r.stays r.cleanListen atC, List.nil_append, entries_append, proj_append]
  exact peerSyn_isSome_mono _ _ known

/-- **A connection that has taken its SYN does not open again.** -/
theorem TookBefore.unopened (r : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s h) (took : TookBefore ys tl₂) :
    ∀ x ∈ tl₂, opens nm (.host (.conn nm x)) = false := by
  intro x inside
  have some_ : tl₁ ≠ [] := fun none_ => by
    obtain ⟨_, c, mine, atC, own, known⟩ := took
    have told := congrArg List.length r.reads.2.2.2.2.2.1
    have within := ((List.singleton_sublist.mpr (List.mem_map_of_mem (f := fun c : Inc Msg => c.own)
      (List.mem_of_getElem? atC))).flatten).length_le
    rw [none_, List.nil_append] at told
    rw [← told, List.flatten_singleton, own, List.length_append] at within
    simp [List.length_eq_zero_iff.mp (show mine.length = 0 by omega), entries, proj, peerSyn, rxs] at known
  have closed := no_later_open r some_ inside
  have untaken {rx more} := took.untaken r inside (rx := rx) (more := more)
  obtain ⟨_, _, ev⟩ := x
  by_contra opened
  unfold opens at opened
  split at opened
  · next is => cases is; exact Bool.false_ne_true (closed.symm.trans rfl)
  · next is =>
    cases is
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at opened
    exact Bool.false_ne_true ((untaken rfl opened.2).symm.trans opened.1.1.2)
  · next is =>
    cases is
    obtain ⟨_, c, mine, atC, own, known⟩ := took
    obtain ⟨front, back, rfl⟩ := List.append_of_mem inside
    have unheard := (r.listened c (List.mem_of_getElem? atC) (mine ++ front.map Tagged.ev) _ _ _
        (by rw [own]; simp; exact ⟨rfl, rfl, rfl⟩)).1
    refine Bool.false_ne_true (unheard.symm.trans ?_)
    rw [entries_append, proj_append]; exact peerSyn_isSome_mono _ _ known
  · exact opened rfl

/-- **The connection of an active OPEN does not open again.** -/
theorem unopened_of_dialled (r : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s h) (some_ : tl₁ ≠ []) {c : Inc Msg}
    (last : ys.getLast? = some c) (dialled : activeOpen c.log = true) : ∀ x ∈ tl₂, opens nm (.host (.conn nm x)) = false := by
  intro x inside
  -- Its record has no other connection.
  obtain ⟨others, rfl⟩ := List.getLast?_eq_some_iff.mp last
  have atC : (others ++ [c])[others.length]? = some c := by simp
  obtain rfl : others = [] := by
    by_contra more
    exact Bool.false_ne_true ((later_activeOpen r.reads r.openFirst r.passiveFirst r.noPassiveIcmp atC
      (List.length_pos_iff.mpr more)).symm.trans dialled)
  obtain ⟨_, _, _, trace⟩ := r.reads.2.2.2.2.2.2.2.2 c (by simp)
  have closed := no_later_open r some_ inside
  obtain ⟨front, back, rfl⟩ := List.append_of_mem inside
  have own : c.own = (tl₁.map Tagged.ev ++ front.map Tagged.ev) ++ x.ev :: back.map Tagged.ev := by
    have := r.reads.2.2.2.2.2.1
    simpa using this.symm
  have log : c.log = (c.carried ++ (tl₁.map Tagged.ev ++ front.map Tagged.ev)) ++ x.ev :: back.map Tagged.ev := by
    rw [Conn.log, own]; simp
  have active : activeOpen (c.carried ++ (tl₁.map Tagged.ev ++ front.map Tagged.ev)) = true := by
    refine active_before (log ▸ dialled) fun e here => ?_
    obtain ⟨v, inBack, of_⟩ := TcpLayerReceiveGives.mem_entries.mp here
    obtain ⟨y, there, rfl⟩ := List.mem_map.mp (show v ∈ (x :: back).map Tagged.ev from inBack)
    have closed := no_later_open r some_ (List.mem_append_right _ there)
    cases ev : y.ev with
    | entry e' =>
      rw [ev] at closed of_
      cases List.mem_singleton.mp of_
      cases e with
      | user _ call => cases call <;> first | rfl | cases closed
      | _ => rfl
    | rebuilt e' =>
      rw [ev] at of_
      cases List.mem_singleton.mp of_
      obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := rebuilt_segment_of_reads r.reads atC (e := e) (by
        rw [log, ← ev]; exact List.mem_append_right _ inBack) <;> rfl
    | dropped => rw [ev] at of_; cases of_
    | reset => rw [ev] at of_; cases List.mem_singleton.mp of_; rfl
  obtain ⟨_, _, ev⟩ := x
  by_contra opened
  unfold opens at opened
  split at opened
  · next is => cases is; exact Bool.false_ne_true (closed.symm.trans rfl)
  · next rx more is =>
    cases is
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at opened
    obtain ⟨⟨⟨-, initial⟩, mark⟩, process⟩ := opened
    rw [log, entries_append] at trace
    by_cases known : (peerSyn (proj (entries (c.carried ++ (tl₁.map Tagged.ev ++ front.map Tagged.ev))))).isSome = true
    · exact nomatch initial.symm.trans (TcpLayerCalls.untaken_after_heard trace known process)
    · have := ((trace.syn_requires_open _ (Uniq.mem_prefixes_split _ _ _)).2 (by simpa using known)
        (Bool.and_eq_true_iff.mp initial).1 process).1
      exact Bool.false_ne_true ((mark.symm.trans this).trans active)
  · next is => cases is; exact Bool.false_ne_true ((r.listened c (by simp) _ _ _ _ own).2.symm.trans active)
  · exact opened rfl

end TcpTop
