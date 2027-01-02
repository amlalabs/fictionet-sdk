import StackProofs.Top.Glue.TurnKept

/-! # What a turn of one packet does to a fact

`Holds` stands until a transport gives its packet, and `Gave` stands after that. A turn of one packet ends there, so it leaves one of
the two, by whether it gave the packet (`OneGiven.turn`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What each part of a turn of one packet does to the two facts. -/
structure OneGiven (p : PublicProfile) (Holds Gave : p.State → Prop) : Prop where
  tcp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Holds s →
    iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → (went ≠ .Sent → Holds after) ∧ (went = .Sent → Gave after)
  udp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Holds s →
    iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → (went ≠ .Sent → Holds after) ∧ (went = .Sent → Gave after)
  /-- The table around TCP may change. -/
  withTcp : ∀ {s : p.State} {next : p.TcpTable}, Holds s → next.host = s.sockets.tcp.host → Holds (s.withTcp next)
  gaveTcp : ∀ {s : p.State} {next : p.TcpTable}, Gave s → next.host = s.sockets.tcp.host → Gave (s.withTcp next)

namespace OneGiven

/-- What stands after a turn that gave a packet or none. -/
def After {p : PublicProfile} (Holds Gave : p.State → Prop) : Bool → p.State → Prop
  | false => Holds
  | true => Gave

variable {p : PublicProfile} {Holds Gave : p.State → Prop} {isIp sent : Bool} {now : fictionet_core.Time} {went : iface.Went}
  (kept : OneGiven p Holds Gave) {start after : p.State}

private theorem anything (p : PublicProfile) : TurnKept p fun _ => True := 
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩

include kept

private theorem tcp_turn (here : PublicTurnState p isIp start) (holds : Holds start)
    (ran : iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
      start.sockets true false = ok (went, after.ifaceState, after.dev, after.sockets, sent)) :
    PublicTurnState p isIp after ∧ After Holds Gave sent after := by
  refine ⟨((anything p).tcp_turn ⟨here, trivial⟩ ran).here, ?_⟩
  obtain ⟨_, _, _⟩ := after
  obtain ⟨_, _, _, run, done, rfl, rfl⟩ := tcp_turn_to_run ran
  have host := (public_egress_done done).1
  cases run with
  | stop none_ step => exact kept.withTcp ((kept.tcp (after := ⟨_, _, _⟩) here holds step).1 none_) host
  | @sentIdle _ _ _ _ _ set' _ _ step | @sentYield _ _ _ _ _ set' _ _ step =>
    exact kept.gaveTcp ((kept.tcp (after := ⟨_, _, set'⟩) here holds step).2 rfl) host
  | sentMore _ _ _ more => cases more

/-- A turn of UDP that gave a packet says so. -/
private theorem udp_turn (here : PublicTurnState p isIp start) (holds : Holds start)
    (ran : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
      start.sockets true false = ok (went, after.ifaceState, after.dev, after.sockets, sent)) :
    PublicTurnState p isIp after ∧ After Holds Gave sent after ∧ (went = .Nothing → sent = false) := by
  refine ⟨((anything p).udp_turn ⟨here, trivial⟩ ran).here, ?_⟩
  obtain ⟨_, _, _⟩ := after
  obtain ⟨_, run, rfl⟩ := udp_turn_to_run ran
  cases run with
  | stop none_ step => exact ⟨(kept.udp (after := ⟨_, _, _⟩) here holds step).1 none_, fun _ => rfl⟩
  | sentYield step => exact ⟨(kept.udp (after := ⟨_, _, _⟩) here holds step).2 rfl, nofun⟩
  | sentMore _ more => cases more

/-- **A turn of one packet.** -/
theorem turn {due waits : Bool} (here : PublicTurnState p isIp start) (holds : Holds start)
    (ran : iface.egress.InterfaceOf.turn isIp true p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
      start.sockets (due, waits) false = ok (went, after.ifaceState, after.dev, after.sockets, sent)) :
    After Holds Gave sent after := by
  cases order : start.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first _ _ _ _ _ _ _ _ _ _ _ _ order, Bool.true_or] at ran
    obtain ⟨⟨first, face, dev, set, gave⟩, leg, rest⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at rest
    have ⟨there, mid⟩ : PublicTurnState p isIp ⟨face, dev, set⟩ ∧ After Holds Gave gave ⟨face, dev, set⟩ := by
      split at leg
      · exact kept.tcp_turn here holds leg
      · cases Library.ok_inj leg; exact ⟨here, holds⟩
    cases first with
    | Nothing =>
      dsimp only at rest
      split at rest
      · cases gave with
        | true => simp at *
        | false => exact (kept.udp_turn there mid rest).2.1
      · cases Library.ok_inj rest; exact mid
    | _ => cases Library.ok_inj rest; exact mid
  | Second =>
    rw [turn_udp_first _ _ _ _ _ _ _ _ _ _ _ _ order, Bool.true_or] at ran
    obtain ⟨⟨first, face, dev, set, gave⟩, leg, rest⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at rest
    have ⟨there, mid, none_⟩ : PublicTurnState p isIp ⟨face, dev, set⟩ ∧ After Holds Gave gave ⟨face, dev, set⟩ ∧
        (first = .Nothing → gave = false) := by
      split at leg
      · exact kept.udp_turn here holds leg
      · cases Library.ok_inj leg; exact ⟨here, holds, fun _ => rfl⟩
    cases first with
    | Nothing =>
      cases none_ rfl
      dsimp only at rest
      split at rest
      · exact (kept.tcp_turn there mid rest).2
      · cases Library.ok_inj rest; exact mid
    | _ => cases Library.ok_inj rest; exact mid

#print axioms turn

end OneGiven

end StackGlue.Poll
