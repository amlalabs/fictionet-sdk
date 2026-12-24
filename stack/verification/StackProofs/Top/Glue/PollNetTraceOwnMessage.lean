import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Glue.PollNativeUnifiedIpOwnMessage
import StackProofs.Top.Glue.PollNetTraceReached
import UdpLayer.Top.Form.Unreachable

/-! # A long message that IP offers comes from a packet, in a reached state

TCP and UDP refuse only a datagram that IP handed them. So the message of `ipNativeUnifiedRel_long_offer` that
no packet explains is none a program reaches. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackIpTold UdpLayerTop UdpLayerRfc Machines Machines.Calls
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- UDP refuses a datagram only in its ordinary run. -/
private theorem PublicUdpCrossing.refusal {old : List PublicUdpSend} {log : PublicUdpLog}
    {crossed : List PublicUdpHistoryItem} (crossing : PublicUdpCrossing old log crossed)
    {f} (here : .down (.refusal f) ∈ crossed) :
    .down (.refusal f) ∈ log.model := by
  induction crossing with
  | nil => cases here
  | model item _ _ ih =>
    rw [PublicUdpLog.model_append]
    exact (List.mem_append.mp here).elim (List.mem_append_left _ <| ih ·) (List.mem_append_right _)
  | expired _ _ ih | inside _ _ ih => rw [PublicUdpLog.model_append]; exact List.mem_append_left _ (ih here)
  | _ =>
    rename_i ih
    rw [PublicUdpLog.model_append]
    exact (List.mem_append.mp here).elim (List.mem_append_left _ <| ih ·) fun new => by simp at new

/-- The datagrams of the ordinary run crossed. -/
private theorem PublicUdpCrossing.took {old : List PublicUdpSend} {log : PublicUdpLog}
    {crossed : List PublicUdpHistoryItem} (crossing : PublicUdpCrossing old log crossed)
    {b} (here : .below b ∈ log.model) : .below b ∈ crossed := by
  induction crossing with
  | nil => cases here
  | model item _ _ ih =>
    rw [PublicUdpLog.model_append] at here
    exact (List.mem_append.mp here).elim (List.mem_append_left _ <| ih ·) (List.mem_append_right _)
  | expired _ _ ih =>
    rw [PublicUdpLog.model_append] at here
    exact (List.mem_append.mp here).elim ih fun new => nomatch new
  | inside quiet _ ih =>
    rename_i event _
    rw [PublicUdpLog.model_append] at here
    refine (List.mem_append.mp here).elim ih fun new => ?_
    cases event with
    | model _ => exact quiet.elim
    | _ => cases new
  | _ =>
    rename_i ih
    rw [PublicUdpLog.model_append] at here
    exact (List.mem_append.mp here).elim (List.mem_append_left _ <| ih ·) fun new => nomatch new

private theorem udp_took_arrival {h : List PublicUdpHistoryItem} {a : Udp.Host.Arrival} :
    ∀ {done : List PublicUdpHistoryItem}, .inl (.arrival a) ∈ tookBelow publicUdpReading done h →
      ∃ b, .below b ∈ h := by
  induction h with
  | nil => intro _ here; cases here
  | cons e rest ih =>
    intro done here
    rcases List.mem_append.mp here with first | later
    · cases e with
      | below b => exact ⟨b, List.mem_cons_self⟩
      | _ => simp [publicUdpReading, udpPullReading, Udp.Host.withResolution, Udp.Host.udpReading] at first
    · obtain ⟨b, inside⟩ := ih later
      exact ⟨b, List.mem_cons_of_mem _ inside⟩

private theorem came_of_arrivals {Bl Ab Rq Ur Rd Rf Q A N : Type} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (here : b ∈ arrivals h) : .record b ∈ came h := by
  obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp here
  exact List.mem_filterMap.mpr ⟨e, inside, by cases e <;> simp_all [Ev.asArrival]⟩

/-- A refusal the pair gives is of a record its number names to neither layer, or one of the layers gave it. -/
private theorem merge_refusal {Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N : Type} {num : layer.Routed Bl}
    {n₁ n₂ : U8} {H h₁ h₂}
    (merged : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂) (Rd := Rd)
      (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    {why} (here : .down (.refusal why) ∈ H) :
    (∃ b, .record b ∈ came H) ∨ (∃ f, .down (.refusal f) ∈ h₁) ∨ ∃ f, .down (.refusal f) ∈ h₂ := by
  induction merged with
  | nil => cases here
  | neither b _ _ _ _ _ _ => exact .inl ⟨b, by simp⟩
  | failed _ _ ih =>
    have old := (List.mem_append.mp here).resolve_right (by simp)
    grind [came_append]
  | first es _ _ _ ih | second es _ _ _ ih =>
    rcases List.mem_append.mp here with old | new
    · grind [came_append]
    · obtain ⟨e, inside, is⟩ := List.mem_map.mp new
      rcases e with _ | _ | _ | _ | _ | (_ | f | _) | _ <;> cases is
      grind

/-- What IP took back it had handed up. -/
theorem PublicCrossed.refused_after_up {p : PublicProfile} {m : PublicModel p} (reached : PublicCrossed p m) {why}
    (refused : .above (.refusal why) ∈ m.ipEvents) : ∃ x, .up (.record x) ∈ m.ipEvents := by
  obtain ⟨crossed, H, cross, -, linked, merged⟩ := reached.upper
  suffices ∃ b, .record b ∈ came H by
    obtain ⟨b, here⟩ := this
    exact ⟨b, (List.mem_filter.mp (StackJoinParts.handed_up_of_came linked here)).1⟩
  have above : .refusal why ∈ aboves (unlesson ipLessonCall ipLessonAnswer m.ipEvents) :=
    List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨refused, rfl⟩, rfl⟩
  rw [linked.down] at above
  obtain ⟨d, down, is⟩ := List.mem_map.mp above
  obtain ⟨e, inside, asDown⟩ := List.mem_filterMap.mp down
  cases d with
  | refusal f =>
    cases e with
    | down _ =>
      cases asDown
      rcases merge_refusal merged inside with came | ⟨f, tcp⟩ | ⟨f, udp⟩
      · exact came
      · obtain ⟨_, _, reads⟩ := IpLayerTop.forall₂_left_mem reached.tcp.down (List.mem_filterMap.mpr ⟨_, tcp, rfl⟩)
        exact reads.elim
      · have model := cross.refusal udp
        obtain ⟨o, made, reads⟩ := IpLayerTop.forall₂_left_mem reached.udp.down (List.mem_filterMap.mpr ⟨_, model, rfl⟩)
        cases o with
        | portUnreachable a =>
          obtain ⟨e, logged, gives⟩ := List.mem_flatMap.mp made
          have took := List.mem_flatMap.mpr ⟨e, logged, retainedUdpForm_unreachable gives⟩
          rw [reached.udp.below] at took
          obtain ⟨b, below⟩ := udp_took_arrival took
          have arrived : b ∈ arrivals crossed := List.mem_filterMap.mpr ⟨_, cross.took below, rfl⟩
          rw [merged.arrivals_second] at arrived
          exact ⟨b, came_of_arrivals (List.mem_filter.mp arrived).1⟩
        | _ => exact reads.elim
    | _ => cases asDown
  | _ => cases is

/-- In a reached state, a message of more than 76 octets that IP offers says that the link gave IP a packet. -/
theorem PublicReached.long_offer {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {now : U64} (clock : state.ifaceState.stack.ip.host.now.val ≤ callTime now)
    {unit : layer.Header (fictionet_interface_packets.Frame U32)} {ip : StackDriven.IpState p.R p.MB}
    (run : (ipTakes p.R p.MB).LayerInst.prepare state.ifaceState.stack.ip now = ok (some unit, ip))
    (long : 76 < unit.len.val) : ∃ packet, .below (.Packet packet) ∈ m.ipEvents := by
  have rel := reached.lower.lower.elim (·.ip) (·.ip)
  rcases ipNativeUnifiedRel_long_offer rel clock run long with came | ⟨⟨_, refused, _⟩, none_⟩
  · exact came
  · obtain ⟨x, up⟩ := reached.crossed.refused_after_up refused
    exact absurd up (none_ x)

#print axioms PublicReached.long_offer

end StackGlue.Poll
