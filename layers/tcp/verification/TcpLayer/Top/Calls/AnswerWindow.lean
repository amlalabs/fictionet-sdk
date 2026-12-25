import TcpLayer.Top.Calls.AnswerLog

/-! # The window after the answer to a SYN

`Answers a p iss window`: the one segment on the record is a `<SYN,ACK>` that acknowledges the SYN `iss` and offers `window`
octets (`AnswerIn.answers`). Then that is the window the log has (`Answers.reads`), and all of it is open. -/

open TcpProtoSpec TcpProtoSpec.ZeroWindow TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {a : Agreed} {p q : List Event} {iss : UInt32} {window : Nat}

/-- The peer's `<SYN,ACK>` for the SYN `iss` is the one segment that came. -/
structure Answers (a : Agreed) (p : List Event) (iss : UInt32) (window : Nat) : Prop where
  split : ∃ before x later, p = before ++ .received x :: later ∧ rxs before = [] ∧ rxs later = [] ∧
    (sndState a before).iss = some iss ∧ (sndState a before).una = iss ∧ le32 (iss + 1) (sndState a before).nxt = true ∧
    x.d.action = .process ∧ x.seg.isSyn = true ∧ x.seg.header.flags.ack = true ∧ x.seg.header.ack = iss + 1 ∧
    x.seg.header.window.toNat = window

/-- What the log says of the peer's window: SND.UNA, SND.WND, MAX.SND.WND and the highest edge offered. -/
private def peers (a : Agreed) (p : List Event) : Option UInt32 × UInt32 × Option Nat × Nat × Bool × Option UInt32 :=
  let st := sndState a p
  (st.iss, st.una, st.wnd.map (·.2.2), st.maxWnd, st.synAcked, maxOfferedEdge a p)

private theorem maxOfferedEdge_snoc (e : Event) :
    maxOfferedEdge a (p ++ [e]) = laterEdge (maxOfferedEdge a p) (offeredEdge a (p, e)) := by
  unfold maxOfferedEdge
  rw [withPrefix_snoc_inv, List.foldl_append]; rfl

/-- Before a segment came there is no window. -/
theorem window_of_unheard (unheard : rxs p = []) : (sndState a p).wnd = none ∧ (sndState a p).maxWnd = 0 ∧
    (sndState a p).synAcked = false ∧ maxOfferedEdge a p = none := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | append_singleton p e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at unheard
    obtain ⟨wnd, most, acked, edge⟩ := ih unheard.1
    have none_ := (received_of_unheard (a := a) unheard.1).2
    rw [maxOfferedEdge_snoc, edge, sndState_append]
    cases e with
    | received => simp [Event.rx?] at unheard
    | sent =>
      cases is : (sndState a p).iss <;> simp only [sndStep, none_, offeredEdge, laterEdge, is] <;>
        repeat' split <;> simp_all
    | _ => exact ⟨wnd, most, acked, rfl⟩

/-- Once the ISS is chosen, events that bring no segment leave what the log says of the window. -/
private theorem peers_still (selected : (sndState a p).iss = some iss) (quiet : rxs q = []) :
    peers a (p ++ q) = peers a p := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    rw [← ih quiet.1, ← List.append_assoc]
    have is : (sndState a (p ++ q)).iss = some iss := (congrArg Prod.fst (ih quiet.1)).trans selected
    unfold peers
    rw [maxOfferedEdge_snoc, sndState_append]
    have same (e : Option UInt32) : laterEdge e none = e := by cases e <;> rfl
    cases e with
    | received => simp [Event.rx?] at quiet
    | sent => simp only [sndStep, is, offeredEdge, same]; split <;> simp only [is]
    | _ => simp [sndStep, offeredEdge, same]

/-- **After the answer alone** SND.UNA is the octet after our SYN, and the peer's window, the largest it had, and the
highest edge it offered are those of the answer. -/
theorem Answers.reads (answers : Answers a p iss window) : (sndState a p).iss = some iss ∧ (sndState a p).una = iss + 1 ∧
    established a p = true ∧ peerAckWindow a p = some (iss + 1, window) ∧ (sndState a p).maxWnd = window ∧
    maxOfferedEdge a p = some (iss + 1 + UInt32.ofNat window) := by
  obtain ⟨before, x, later, rfl, unheard, quiet, selected, una, sent, processed, syn, ack, acks, offers⟩ := answers
  obtain ⟨wnd, most, acked, edge⟩ := window_of_unheard (a := a) unheard
  have none_ := (received_of_unheard (a := a) unheard).2
  have ahead : lt32 iss (iss + 1) = true := by
    rw [SendStream.lt32_toNat, UInt32.add_comm, UInt32.add_sub_cancel]; rfl
  have reach : le32 iss (iss + 1) = true := by simp [le32, ahead]
  have first : peers a (before ++ [.received x]) =
      (some iss, iss + 1, some window, window, true, some (iss + 1 + UInt32.ofNat window)) := by
    unfold peers
    rw [maxOfferedEdge_snoc, edge, sndState_append]
    simp [sndStep, offeredEdge, laterEdge, peerWindow, processed, ack, selected, una, acks, ahead, sent, reach, acked, wnd,
      most, syn, offers]
  have opened : (peerSyn (before ++ .received x :: later)).isSome = true := by
    rw [peerSyn, rxs, List.filterMap_append, ← rxs, unheard]
    simp [Event.rx?, syn, processed]
  rw [List.append_cons] at opened ⊢
  have last := (peers_still (congrArg Prod.fst first) quiet).trans first
  simp only [peers, Prod.mk.injEq, Option.map_eq_some_iff] at last
  obtain ⟨iss_, una_, ⟨w, is, wide⟩, most_, acked_, edge_⟩ := last
  exact ⟨iss_, una_, by rw [established, opened, acked_]; rfl, by
    rw [peerAckWindow, is, una_, Option.map_some, wide], most_, edge_⟩

/-- An ISS that was chosen while no segment came is SND.UNA. -/
private theorem una_of_first (none_ : (sndState a p).iss = none) (quiet : rxs q = [])
    (selected : (sndState a (p ++ q)).iss = some iss) : (sndState a (p ++ q)).una = iss := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil, none_] at selected; cases selected
  | append_singleton q e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    have ih := ih quiet.1
    rw [← List.append_assoc, sndState_append] at selected ⊢
    cases e with
    | received => simp [Event.rx?] at quiet
    | sent =>
      cases is : (sndState a (p ++ q)).iss <;> simp only [sndStep, is] at selected ih ⊢ <;>
        repeat' split at selected <;> simp_all
    | _ => exact ih selected

/-- **The one segment that came**, a SYN after which our SYN is acknowledged, is the answer to our SYN. -/
theorem AnswerIn.answers {x : Rx} (answer : AnswerIn p x) (peer : (peerSyn p).isSome)
    (selected : (sndState a p).iss = some iss) (una : (sndState a p).una = iss + 1) :
    Answers a p iss x.seg.header.window.toNat := by
  obtain ⟨⟨before, later, rfl, unheard, quiet, -⟩, taken, -⟩ := answer
  have processed : x.d.action = .process := by simp [Rx.taken] at taken; exact taken.2
  have syn : x.seg.isSyn = true := by
    rw [peerSyn, rxs, List.filterMap_append, ← rxs, unheard, List.nil_append, List.filterMap_cons_some (by rfl), ← rxs,
      quiet] at peer
    by_contra other
    simp [other] at peer
  have moved : iss + 1 ≠ iss := by simp
  have start : (sndState a (before ++ [.received x])).iss = (sndState a before).iss := by
    simp only [sndState_append, sndStep, apply_ite SndState.iss, ite_self]
  rw [List.append_cons] at selected una
  cases was : (sndState a before).iss with
  | none => exact (moved (una.symm.trans (una_of_first (start.trans was) quiet selected))).elim
  | some first =>
    obtain ⟨is, still⟩ := una_still (start.trans was) rfl quiet
    obtain rfl := Option.some_inj.mp (is.symm.trans selected)
    have low : (sndState a before).una = first := una_of_first (p := []) (q := before) rfl unheard was
    have step := still.symm.trans una
    rw [sndState_append] at step
    simp only [sndStep, processed, was, low] at step
    split at step
    · rename_i ack
      split at step
      · rename_i ahead
        exact ⟨before, x, later, rfl, unheard, quiet, was, low,
          by rw [← step]; exact (Bool.and_eq_true_iff.mp ahead).2, processed, syn, by simpa using ack, step, rfl⟩
      · exact (moved step.symm).elim
    · split at step <;> [exact (moved step.symm).elim; exact (moved (step.symm.trans low)).elim]

theorem Answers.still (answers : Answers a p iss window) (quiet : rxs q = []) : Answers a (p ++ q) iss window := by
  obtain ⟨before, x, later, rfl, unheard, silent, came⟩ := answers
  exact ⟨before, x, later ++ q, by simp, unheard, by rw [rxs, List.filterMap_append, ← rxs, ← rxs, silent, quiet]; rfl, came⟩

/-- What answers a SYN does not depend on the options. -/
theorem Answers.agreed (answers : Answers a p iss window) (b : Agreed) : Answers b p iss window := by
  obtain ⟨before, x, later, is, unheard, quiet, selected, una, sent, came⟩ := answers
  have same := una_agreed a b before
  simp only [Prod.mk.injEq] at same
  obtain ⟨iss_, nxt_, una_, -⟩ := same
  exact ⟨before, x, later, is, unheard, quiet, iss_ ▸ selected, una_ ▸ una, nxt_ ▸ sent, came⟩

#print axioms Answers.reads
#print axioms AnswerIn.answers

end TcpTop
