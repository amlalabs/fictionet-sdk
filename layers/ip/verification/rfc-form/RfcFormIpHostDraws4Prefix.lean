import RfcFormIpHostDraws4

/-! What a step does to the record of draws (`Draws4.next`): it only adds to
`drawn` and `sent`, and leaving or owing touches `waiting` only as stated. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

theorem draws4_foldl_prefix {α : Type} (f : Draws4 → α → Draws4)
    (hf : ∀ b x, b.drawn <+: (f b x).drawn ∧ b.sent <+: (f b x).sent) :
    ∀ (l : List α) (b : Draws4), b.drawn <+: (l.foldl f b).drawn ∧ b.sent <+: (l.foldl f b).sent
  | [], _ => ⟨List.prefix_refl _, List.prefix_refl _⟩
  | x :: l, b =>
      let ih := draws4_foldl_prefix f hf l (f b x)
      ⟨(hf b x).1.trans ih.1, (hf b x).2.trans ih.2⟩

theorem draws4_send_prefix (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) :
    a.drawn <+: (a.send added).drawn ∧ a.sent <+: (a.send added).sent := by
  unfold Draws4.send
  exact draws4_foldl_prefix _ (fun b x => by simp) added a

theorem draws4_out_prefix (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) :
    a.drawn <+: (a.out added).drawn ∧ a.sent <+: (a.out added).sent := by
  unfold Draws4.out
  split <;> simp

theorem draws4_owe_prefix (ch : Choices) (a : Draws4) (fs : List StackBoundary.Frame) :
    a.drawn <+: (a.owe ch fs).drawn ∧ a.sent <+: (a.owe ch fs).sent :=
  draws4_foldl_prefix _ (fun b f => by unfold Draws4.oweOne; split <;> simp) fs a

/-- A step only adds to the draws and to the datagrams that left. -/
theorem draws4_next_prefix (H : Hosts) (ch : Choices) (q : State) (e : Ev) (q' : State) (a : Draws4) :
    a.drawn <+: (a.next H ch q e q').drawn ∧ a.sent <+: (a.next H ch q e q').sent := by
  unfold Draws4.next
  split <;> first
    | simp [draws4_send_prefix, draws4_out_prefix, draws4_owe_prefix]
    | split <;> simp

theorem draws4_foldl_waiting {α : Type} (f : Draws4 → α → Draws4)
    (hf : ∀ b x, (f b x).waiting = b.waiting) :
    ∀ (l : List α) (b : Draws4), (l.foldl f b).waiting = b.waiting
  | [], _ => rfl
  | x :: l, b => (draws4_foldl_waiting f hf l (f b x)).trans (hf b x)

theorem draws4_send_waiting (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) :
    (a.send added).waiting = a.waiting := by
  unfold Draws4.send
  exact draws4_foldl_waiting (fun b (x : Nat × Nat × Ipv4Datagram) =>
    { b with drawn := b.drawn ++ [x.2.2], sent := b.sent ++ [(x.1, x.2.1, b.drawn.length)] })
    (fun _ _ => rfl) added a

theorem draws4_out_waiting (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) :
    (a.out added).waiting = a.waiting.tail := by
  unfold Draws4.out
  split <;> rfl

end FictionetSpec.Ip.Host.Whole
