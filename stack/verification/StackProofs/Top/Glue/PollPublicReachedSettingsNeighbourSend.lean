import StackProofs.Top.Glue.PollPublicReachedSettingsNeighbourKeep
import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Top.Glue.PollEgressFrameLower
import FictionetStack

/-! # Sending keeps the ARP table ready

Every transmit function of the stack, for TCP, UDP and the lower layers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}

/-- The stack's ARP table is ready. -/
abbrev StackNeighbourReady (s : Stack R MB) : Prop := NeighbourTableReady s.link

private theorem sync {a b : Stack R MB} (ran : Stack.sync_link_due a = ok b) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold StackNeighbourReady
  rw [(sync_link_due_frame ran).1]
  exact ready

private theorem resolving {a b : ArrayLink} {request answer}
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem a request = ok (answer, b)) :
    b = a := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 at ran
  split at ran
  · exact (Library.ok_pair_inj ran).2.symm
  · pop ran; pop ran; exact (Library.ok_pair_inj ran).2.symm

private theorem prepare_link {a b : Stack R MB} {plan} (ran : tx.Stack.prepare_link a = ok (plan, b))
    (ready : StackNeighbourReady a) : StackNeighbourReady b := by
  unfold tx.Stack.prepare_link at ran
  obtain ⟨⟨next, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨mid, due, ran⟩ := Library.bind_ok_inv ran
  have kept : StackNeighbourReady mid := sync due (prepare_preserves neighbourReadyKeeper ready prepared)
  cases next with
  | none => cases (Library.ok_pair_inj ran).2; exact kept
  | some _ => dsimp only at ran; split at ran <;> (cases (Library.ok_pair_inj ran).2; exact kept)

private theorem prepare_ip {a b : Stack R MB} {step} (ran : tx.Stack.prepare_ip a = ok (step, b))
    (ready : StackNeighbourReady a) : StackNeighbourReady b := by
  unfold tx.Stack.prepare_ip at ran
  obtain ⟨⟨unit, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases unit with
  | none => cases (Library.ok_pair_inj ran).2; exact ready
  | some unit =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨s, l⟩, headed, ran⟩ := Library.bind_ok_inv ran
    have first := NeighbourTableReady.header ready headed
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨l1, _, _⟩, decided, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    refine sync due ?_
    change NeighbourTableReady l1
    cases s with
    | Now _ =>
      pop decided; pop decided
      cases (Prod.mk.inj (Library.ok_inj decided)).1; exact first
    | Later =>
      obtain ⟨⟨_, _⟩, want, decided⟩ := Library.bind_ok_inv decided
      cases (Prod.mk.inj (Library.ok_inj decided)).1; exact first.want_retry want
    | Never _ =>
      pop decided
      cases (Prod.mk.inj (Library.ok_inj decided)).1; exact first

private theorem prepare_lower_ip {a b : Stack R MB} {step} (ran : tx.Stack.prepare_lower_ip a = ok (step, b))
    (ready : StackNeighbourReady a) : StackNeighbourReady b := by
  unfold tx.Stack.prepare_lower_ip at ran
  obtain ⟨⟨o, s1⟩, ip, ran⟩ := Library.bind_ok_inv ran
  have first := prepare_ip ip ready
  simp only [Std.uncurry_apply_pair] at ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; exact first
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj ran).2; exact first
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, link, ran⟩ := Library.bind_ok_inv ran
      have second := prepare_link link first
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨s3, waits, ran⟩ := Library.bind_ok_inv ran
      have third : StackNeighbourReady s3 := by
        cases retry with
        | none => cases Library.ok_inj waits; exact second
        | some retry1 =>
          obtain ⟨⟨s4, _⟩, woke, waits⟩ := Library.bind_ok_inv waits
          simp only [Std.uncurry_apply_pair] at waits
          have same : s4 = s2 := by
            split at woke
            · pop woke
              split at woke
              · pop woke; pop woke; exact (Library.ok_pair_inj woke).1.symm
              · exact (Library.ok_pair_inj woke).1.symm
            · exact (Library.ok_pair_inj woke).1.symm
          pop waits
          cases Library.ok_inj waits
          change NeighbourTableReady s4.link
          rw [same]
          exact second
      cases next <;> (cases (Library.ok_pair_inj ran).2; exact third)

theorem prepare_lower_neighbour {a b : Stack R MB} {step} (ran : tx.Stack.prepare_lower a = ok (step, b))
    (ready : StackNeighbourReady a) : StackNeighbourReady b := by
  unfold tx.Stack.prepare_lower at ran
  obtain ⟨drain, _, ran⟩ := Library.bind_ok_inv ran
  cases drain with
  | true =>
    simp only [↓reduceIte] at ran
    unfold tx.Stack.prepare_lower_link at ran
    obtain ⟨⟨o, _⟩, link, ran⟩ := Library.bind_ok_inv ran
    have first := prepare_link link ready
    cases o with
    | none =>
      simp only [Std.uncurry_apply_pair] at ran
      pop ran
      split at ran
      · exact prepare_lower_ip ran first
      · pop ran; cases (Library.ok_pair_inj ran).2; exact first
    | some _ => cases (Library.ok_pair_inj ran).2; exact first
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨l, advance, ran⟩ := Library.bind_ok_inv ran
    have first : NeighbourTableReady l := NeighbourTableReady.unchanged ready (advance_arp_unchanged advance)
    pop ran
    split at ran
    · exact prepare_lower_ip ran first
    · pop ran; cases (Library.ok_pair_inj ran).2; exact first

theorem emit_lower_neighbour {a b : Stack R MB} {step out out'} (ran : tx.Stack.emit_lower a step out = ok (b, out'))
    (ready : StackNeighbourReady a) : StackNeighbourReady b := by
  unfold tx.Stack.emit_lower at ran
  cases step with
  | Link plan =>
    unfold tx.Stack.emit_link at ran
    dsimp only at ran
    split at ran
    · pop2 ran
      obtain ⟨⟨_, _⟩, emitted, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      pop ran; pop ran
      obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).1
      exact sync due (emit_preserves neighbourReadyKeeper ready emitted)
    · cases (Library.ok_pair_inj ran).1; exact ready
  | Ip plan =>
    unfold tx.Stack.emit_ip at ran
    dsimp only at ran
    split at ran
    · pop2 ran; pop2 ran; pop2 ran
      obtain ⟨⟨_, _⟩, wrapped, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      pop ran
      obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).1
      exact sync due (wrap_preserves neighbourReadyKeeper ready wrapped)
    · cases (Library.ok_pair_inj ran).1; exact ready

section Tcp

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}

theorem prepare_tcp_ip_neighbour {a b : Stack R MB} {host host' step}
    (ran : tx.Stack.prepare_tcp_ip mem a host = ok (step, b, host')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.prepare_tcp_ip at ran
  obtain ⟨⟨unit, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases unit with
  | none => cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
  | some _ =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨s, _, ran⟩ := Library.bind_ok_inv ran
    cases s with
    | Now _ => pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
    | Later => pop ran; pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
    | Never _ => pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready

theorem prepare_tcp_eth_neighbour {a b : Stack R MB} {host host' step}
    (ran : tx.Stack.prepare_tcp_eth mem a host = ok (step, b, host')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.prepare_tcp_eth at ran
  obtain ⟨⟨unit, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases unit with
  | none => cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
  | some _ =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨s, _, ran⟩ := Library.bind_ok_inv ran
    cases s with
    | Now _ =>
      obtain ⟨⟨st, l⟩, sent, ran⟩ := Library.bind_ok_inv ran
      have first : NeighbourTableReady l := NeighbourTableReady.send_to ready sent
      simp only [Std.uncurry_apply_pair] at ran
      cases st with
      | Now _ =>
        pop ran; pop ran
        split at ran <;> (cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact first)
      | Later =>
        obtain ⟨⟨_, _⟩, waits, ran⟩ := Library.bind_ok_inv ran
        cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1
        unfold tx.Stack.defer_tcp_eth at waits
        obtain ⟨_, want, waits⟩ := Library.bind_ok_inv waits
        have second := want_preserves neighbourReadyKeeper first want
        obtain ⟨⟨_, _⟩, asked, waits⟩ := Library.bind_ok_inv waits
        rw [← resolving asked] at second
        simp only [Std.uncurry_apply_pair] at waits
        pop waits
        obtain ⟨_, due, waits⟩ := Library.bind_ok_inv waits
        pop waits
        cases (Library.ok_pair_inj waits).1
        have last := sync due second
        exact last
      | Never _ => pop ran; pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact first
    | Later => pop ran; pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
    | Never _ => pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready

theorem emit_tcp_ip_neighbour {a b : Stack R MB} {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_ip mem a host plan out = ok (b, host', out')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.emit_tcp_ip at ran
  dsimp only at ran
  split at ran
  · pop2 ran
    split at ran
    · pop2 ran; pop2 ran; pop2 ran; pop2 ran
      cases (Library.ok_pair_inj ran).1; exact ready
    · cases (Library.ok_pair_inj ran).1; exact ready
  · cases (Library.ok_pair_inj ran).1; exact ready

theorem emit_tcp_eth_neighbour {a b : Stack R MB} {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_eth mem a host plan out = ok (b, host', out')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.emit_tcp_eth at ran
  dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨s1, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have first : StackNeighbourReady s1 := by
      split at wrote
      · pop2 wrote; pop wrote; pop wrote; pop2 wrote; pop wrote; pop wrote; pop2 wrote; pop wrote; pop wrote
        cases (Library.ok_pair_inj wrote).1; exact ready
      · pop2 wrote
        obtain ⟨⟨_, _⟩, wrapped, wrote⟩ := Library.bind_ok_inv wrote
        simp only [Std.uncurry_apply_pair] at wrote
        obtain ⟨_, due, wrote⟩ := Library.bind_ok_inv wrote
        cases (Library.ok_pair_inj wrote).1
        exact sync due (wrap_resolved_preserves neighbourReadyKeeper ready wrapped)
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact first
    · cases (Library.ok_pair_inj ran).1; exact first
  · cases (Library.ok_pair_inj ran).1; exact ready

end Tcp

section Udp

variable {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}

theorem prepare_udp_ip_neighbour {a b : Stack R MB} {layer layer' step}
    (ran : tx.Stack.prepare_udp_ip mem a layer = ok (step, b, layer')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.prepare_udp_ip at ran
  obtain ⟨⟨unit, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases unit with
  | none => cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
  | some _ =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨s, _, ran⟩ := Library.bind_ok_inv ran
    cases s with
    | Now _ => pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
    | Later => pop ran; pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
    | Never _ => pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready

theorem prepare_udp_eth_neighbour {a b : Stack R MB} {layer layer' step}
    (ran : tx.Stack.prepare_udp_eth mem a layer = ok (step, b, layer')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.prepare_udp_eth at ran
  obtain ⟨⟨unit, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases unit with
  | none => cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
  | some _ =>
    simp only [Std.uncurry_apply_pair] at ran
    unfold tx.Stack.prepare_udp_eth_unit at ran
    obtain ⟨⟨s, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases s with
    | Now _ =>
      obtain ⟨⟨st, l⟩, sent, ran⟩ := Library.bind_ok_inv ran
      have first : NeighbourTableReady l := NeighbourTableReady.send_to ready sent
      simp only [Std.uncurry_apply_pair] at ran
      cases st with
      | Now _ =>
        pop ran; pop ran
        split at ran <;> (cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact first)
      | Later =>
        obtain ⟨⟨_, _⟩, waits, ran⟩ := Library.bind_ok_inv ran
        cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1
        unfold tx.Stack.prepare_udp_unresolved_eth at waits
        obtain ⟨_, want, waits⟩ := Library.bind_ok_inv waits
        have second := want_preserves neighbourReadyKeeper first want
        obtain ⟨⟨_, _⟩, asked, waits⟩ := Library.bind_ok_inv waits
        rw [← resolving asked] at second
        simp only [Std.uncurry_apply_pair] at waits
        pop waits
        obtain ⟨_, due, waits⟩ := Library.bind_ok_inv waits
        pop waits
        cases (Library.ok_pair_inj waits).1
        have last := sync due second
        exact last
      | Never _ => pop ran; pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact first
    | Later => pop ran; pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready
    | Never _ => pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact ready

theorem emit_udp_ip_neighbour {a b : Stack R MB} {layer layer' plan out out'}
    (ran : tx.Stack.emit_udp_ip mem a layer plan out = ok (b, layer', out')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.emit_udp_ip at ran
  dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran
    cases (Library.ok_pair_inj ran).1; exact ready
  · cases (Library.ok_pair_inj ran).1; exact ready

theorem emit_udp_eth_neighbour {a b : Stack R MB} {layer layer' plan out out'}
    (ran : tx.Stack.emit_udp_eth mem a layer plan out = ok (b, layer', out')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold tx.Stack.emit_udp_eth at ran
  dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨l, _⟩, wrapped, ran⟩ := Library.bind_ok_inv ran
    have first : NeighbourTableReady l := wrap_resolved_preserves neighbourReadyKeeper ready wrapped
    simp only [Std.uncurry_apply_pair] at ran
    pop2 ran
    obtain ⟨s1, due, ran⟩ := Library.bind_ok_inv ran
    have second : StackNeighbourReady s1 := by
      split at due
      · exact sync due first
      · cases Library.ok_inj due; exact first
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact second
    · cases (Library.ok_pair_inj ran).1; exact second
  · cases (Library.ok_pair_inj ran).1; exact ready

end Udp

#print axioms prepare_lower_neighbour
#print axioms emit_lower_neighbour
#print axioms prepare_tcp_eth_neighbour
#print axioms emit_tcp_eth_neighbour
#print axioms prepare_udp_eth_neighbour
#print axioms emit_udp_eth_neighbour

end StackGlue.Poll
