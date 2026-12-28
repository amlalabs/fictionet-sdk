import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.SocketMarks
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollPublicPollJoinParts

/-! # Quiet Link and IP event predicate for public poll steps

Every step inside a poll (`poll`, `pollEgress`, `pollIngressSingle`), or in
what new addresses tell the sockets and IP, leaves `cx.addressing` unchanged, never turns a clean
`changed = false` interface dirty, emits no IP setting event and only normal Link
events, and attributes every IP configuration commit to a deferred `routes_due` call.
Such a configuration has the addresses Link holds, so it sets nothing there.
What UDP logged in the step reads as what crossed its sides in the step (`PublicUdpCrossing`).
What the transports heard in it is told: by the marks of the sockets, or where they are read, by that answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm UdpLayerTop Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- An event of a call of the program on TCP: the call, or its answer. -/
def TcpUserEvent : TcpLayerTopJoin.LayerEvSettle → Prop
  | .above (.call (.inl _)) | .up (.answer (.inl _)) => True
  | _ => False

/-- A report that TCP handed up, by itself or as the answer of a pull. -/
def TellsReport : TcpLayerTopJoin.LayerEvSettle → Prop
  | .up (.record (.Report _)) | .up (.answer (.inr (.inr (.Up (.Report _))))) => True
  | _ => False

/-- TCP took no record from IP, and neither transport handed anything up. -/
structure PublicUnheard {p : PublicProfile} (seen : List (PublicObservation p)) : Prop where
  taken : belows (PublicObservation.tcps seen) = []
  reports : ∀ e ∈ PublicObservation.tcps seen, ¬ TellsReport e
  udp : ∀ t, .model (.up t) ∉ PublicObservation.udps seen

theorem PublicUnheard.append {p : PublicProfile} {one two : List (PublicObservation p)} (first : PublicUnheard one)
    (then_ : PublicUnheard two) : PublicUnheard (one ++ two) where
  taken := by
    rw [PublicObservation.tcps, List.filterMap_append, belows_append]
    exact List.append_eq_nil_iff.mpr ⟨first.taken, then_.taken⟩
  reports e here := by
    rw [PublicObservation.tcps, List.filterMap_append] at here
    exact (List.mem_append.mp here).elim (first.reports e) (then_.reports e)
  udp t here := by
    rw [PublicObservation.udps, List.filterMap_append] at here
    exact (List.mem_append.mp here).elim (first.udp t) (then_.udp t)

/-- A step that shows nothing of the transports heard nothing. -/
theorem PublicUnheard.of_none {p : PublicProfile} {seen : List (PublicObservation p)}
    (tcp : PublicObservation.tcps seen = []) (udp : PublicObservation.udps seen = []) : PublicUnheard seen :=
  ⟨by rw [tcp]; rfl, by simp [tcp], by simp [udp]⟩

/-- A step that heard nothing and cleared no mark leaves the sockets marked where they were. -/
theorem PublicUnheard.marked {p : PublicProfile} {seen : List (PublicObservation p)} {before after : p.Sockets}
    (unheard : PublicUnheard seen) (kept : SocketMarksKept before after) :
    SocketsMarked before ∨ ¬ PublicUnheard seen → SocketsMarked after :=
  fun told => told.elim kept.marked (absurd unheard)

/-- Quiet-log invariant preserved across every native step of a public poll. -/
structure PublicPollQuiet {p : PublicProfile} (before after : p.State)
    (seen : List (PublicObservation p)) (prior : List PublicUdpSend)
    (told : Prop := SocketsMarked after.sockets) : Prop where
  changed : after.ifaceState.changed = true → before.ifaceState.changed = true
  addressing : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing
  noIpSetting : ∀ e ∈ PublicObservation.ipSteps seen, ∀ ev, e ≠ .evolved (.setting ev)
  linkNormal : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e
  /-- A commit is that of the deferred configuration, which ran at a reached state with the addressing owed, on the
  clock the poll leaves. -/
  commitOfRoutes : ∀ ch, .evolved (.commit ch) ∈ PublicObservation.ipSteps seen →
    before.ifaceState.changed = true ∧
    ∃ (timed : p.State) (m : PublicModel p) (configured : p.Iface),
      PublicReached p timed m ∧
      iface.InterfaceOf.routes_due timed.ifaceState = ok configured ∧
      timed.ifaceState.cx.addressing = before.ifaceState.cx.addressing ∧
      timed.ifaceState.stack.last_now = after.ifaceState.stack.last_now ∧
      ch = commitOf (clocked timed.ifaceState.stack) configured.stack
  noUserCall : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e
  noSend : (PublicObservation.udps seen).sends = []
  udpCrossed : ∃ crossed, PublicUdpCrossing prior (PublicObservation.udps seen) crossed
  noUdpCall : ∀ item ∈ (PublicObservation.udps seen).model, ¬ UdpUserEvent item
  heard : SocketsMarked before.sockets ∨ ¬ PublicUnheard seen → told

theorem PublicPollQuiet.refl {p : PublicProfile} (state : p.State) {prior : List PublicUdpSend} :
    PublicPollQuiet state state [] prior where
  changed := id
  addressing := rfl
  noIpSetting _ h := nomatch h
  linkNormal _ h := nomatch h
  commitOfRoutes _ h := nomatch h
  noUserCall _ h := nomatch h
  noSend := rfl
  udpCrossed := ⟨[], .nil⟩
  noUdpCall _ h := nomatch h
  heard := (PublicUnheard.of_none rfl rfl).marked (.refl _)

theorem PublicPollQuiet.of_normal {p : PublicProfile} {before after : p.State}
    {seen : List (PublicObservation p)} {prior : List PublicUdpSend} {told : Prop}
    (hch : after.ifaceState.changed = before.ifaceState.changed)
    (haddr : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (hip : ∀ e ∈ PublicObservation.ipSteps seen, IpEvQuiet e)
    (hlink : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e)
    (udp : ∃ crossed, PublicUdpCrossing prior (PublicObservation.udps seen) crossed)
    (calls : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e) (sends : (PublicObservation.udps seen).sends = [])
    (udpCalls : ∀ item ∈ (PublicObservation.udps seen).model, ¬ UdpUserEvent item)
    (heard : SocketsMarked before.sockets ∨ ¬ PublicUnheard seen → told) :
    PublicPollQuiet before after seen prior told where
  changed h := hch ▸ h
  addressing := haddr
  noIpSetting e he := (hip e he).1
  linkNormal := hlink
  commitOfRoutes ch hmem := ((hip _ hmem).2 ch rfl).elim
  noUserCall := calls
  noSend := sends
  udpCrossed := udp
  noUdpCall := udpCalls
  heard := heard

theorem PublicPollQuiet.of_empty {p : PublicProfile} {before after : p.State}
    {seen : List (PublicObservation p)} {prior : List PublicUdpSend} {told : Prop}
    (hch : after.ifaceState.changed = before.ifaceState.changed)
    (haddr : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (hip : PublicObservation.ipSteps seen = [])
    (hlink : PublicObservation.linkSteps seen = [])
    (heard : SocketsMarked before.sockets ∨ ¬ PublicUnheard seen → told)
    (udp : PublicObservation.udps seen = [] := by rfl)
    (calls : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e := by exact fun _ h => nomatch h) :
    PublicPollQuiet before after seen prior told :=
  .of_normal hch haddr (by rw [hip]; exact fun _ h => nomatch h) (by rw [hlink]; exact fun _ h => nomatch h)
    ⟨[], by rw [udp]; exact .nil⟩ calls (by rw [udp]; rfl) (by rw [udp]; exact fun _ h => nomatch h) heard

/-- What tells of the step may say less. -/
theorem PublicPollQuiet.tells {p : PublicProfile} {before after : p.State} {seen : List (PublicObservation p)}
    {prior : List PublicUdpSend} {told told' : Prop} (quiet : PublicPollQuiet before after seen prior told)
    (tells : told → told') : PublicPollQuiet before after seen prior told' :=
  { quiet with heard := tells ∘ quiet.heard }

theorem PublicPollQuiet.trans {p : PublicProfile} {a b c : p.State}
    {seen₁ seen₂ : List (PublicObservation p)} {prior : List PublicUdpSend} {told₁ told₂ : Prop}
    (h₁ : PublicPollQuiet a b seen₁ prior told₁)
    (h₂ : PublicPollQuiet b c seen₂ (prior ++ (PublicObservation.udps seen₁).sends) told₂)
    (carry : told₁ → SocketsMarked b.sockets ∨ told₂)
    (clock : c.ifaceState.stack.last_now = b.ifaceState.stack.last_now) :
    PublicPollQuiet a c (seen₁ ++ seen₂) prior told₂ where
  changed hc := h₁.changed (h₂.changed hc)
  addressing := h₂.addressing.trans h₁.addressing
  noIpSetting e he := by
    rw [PublicObservation.ipSteps, List.filterMap_append] at he
    rcases List.mem_append.mp he with h | h
    · exact h₁.noIpSetting e h
    · exact h₂.noIpSetting e h
  linkNormal e he := by
    rw [PublicObservation.linkSteps, List.filterMap_append] at he
    rcases List.mem_append.mp he with h | h
    · exact h₁.linkNormal e h
    · exact h₂.linkNormal e h
  noUdpCall item hi := by
    rw [PublicObservation.udps_append, PublicUdpLog.model_append] at hi
    rcases List.mem_append.mp hi with h | h
    · exact h₁.noUdpCall item h
    · exact h₂.noUdpCall item h
  commitOfRoutes ch he := by
    rw [PublicObservation.ipSteps, List.filterMap_append] at he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨hb, timed, m, configured, reached, hdue, haddr, hnow, hch⟩ := h₁.commitOfRoutes ch h
      exact ⟨hb, timed, m, configured, reached, hdue, haddr, hnow.trans clock.symm, hch⟩
    · obtain ⟨hb, timed, m, configured, reached, hdue, haddr, rest⟩ := h₂.commitOfRoutes ch h
      exact ⟨h₁.changed hb, timed, m, configured, reached, hdue, haddr.trans h₁.addressing, rest⟩
  noUserCall e he := by
    rw [PublicObservation.tcps, List.filterMap_append] at he
    exact (List.mem_append.mp he).elim (h₁.noUserCall e) (h₂.noUserCall e)
  noSend := by
    rw [PublicObservation.udps, List.filterMap_append, PublicUdpLog.sends_append]
    exact List.append_eq_nil_iff.mpr ⟨h₁.noSend, h₂.noSend⟩
  udpCrossed := by
    obtain ⟨_, first⟩ := h₁.udpCrossed
    obtain ⟨_, next⟩ := h₂.udpCrossed
    rw [PublicObservation.udps, List.filterMap_append]
    exact ⟨_, first.append next⟩
  heard before := by
    have second (one : told₁) := (carry one).elim (h₂.heard ∘ .inl) id
    rcases before with marked | loud
    · exact second (h₁.heard (.inl marked))
    · by_cases one : PublicUnheard seen₁
      · exact h₂.heard (.inr fun two => loud (one.append two))
      · exact second (h₁.heard (.inr one))

#print axioms PublicPollQuiet.trans

end StackGlue.Poll
