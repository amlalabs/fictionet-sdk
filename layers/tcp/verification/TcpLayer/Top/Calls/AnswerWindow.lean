import TcpLayer.Top.Calls.AnswerLog

/-! # The window after the answer to a SYN

`Answers a p iss window`: the one segment on the record is a `<SYN,ACK>` without options that acknowledges the SYN `iss` and
offers `window` octets. Then that is the window the log has (`Answers.reads`), and all of it is open. -/

open TcpProtoSpec TcpProtoSpec.ZeroWindow TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {a : Agreed} {p q : List Event} {iss : UInt32} {window : Nat}

/-- The peer's `<SYN,ACK>` for the SYN `iss`, with no option, is the one segment that came. -/
structure Answers (a : Agreed) (p : List Event) (iss : UInt32) (window : Nat) : Prop where
  split : ∃ before x later, p = before ++ .received x :: later ∧ rxs before = [] ∧ rxs later = [] ∧
    (sndState a before).iss = some iss ∧ (sndState a before).una = iss ∧ le32 (iss + 1) (sndState a before).nxt = true ∧
    x.d.action = .process ∧ x.seg.header.flags = Flags.ofNat 18 ∧ x.seg.header.ack = iss + 1 ∧
    x.seg.header.window.toNat = window ∧ x.seg.tsValues = []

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
  obtain ⟨before, x, later, rfl, unheard, quiet, selected, una, sent, processed, flags, acks, offers, -⟩ := answers
  obtain ⟨wnd, most, acked, edge⟩ := window_of_unheard (a := a) unheard
  have none_ := (received_of_unheard (a := a) unheard).2
  have syn : x.seg.isSyn = true := by rw [Segment.isSyn, flags]; rfl
  have ack : x.seg.header.flags.ack = true := by rw [flags]; rfl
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

#print axioms Answers.reads

end TcpTop
