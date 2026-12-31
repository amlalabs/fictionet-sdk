import StackProofs.Top.Accept.ToldGave

/-! # A program that never had a UDP socket sent no datagram

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- No row of UDP was ever given out, so there is no socket, no port and no datagram on record. -/
def UdpUnused (g : Program) (r : Records) : Prop :=
  g.udpRows = [] → g.udps = [] ∧ (g.port = fun _ => none) ∧ acceptedIn r.udpLog = []

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {now : Step}

theorem UdpUnused.start (limit : Usize) (started : Int) : UdpUnused { limit := limit, now := started } {} :=
  fun _ => ⟨rfl, rfl, rfl⟩

/-- A call on a TCP socket leaves the UDP sockets. -/
private theorem same_tcp {calls : List UserCall} {call : ProgramCall} (tcp : onTcp call = true)
    (tells : TellsTcp o s r now calls g told call) :
    told.udpRows = g.udpRows ∧ told.udps = g.udps ∧ told.port = g.port := by
  unfold TellsTcp at tells
  split at tells
  all_goals first
    | grind [Program.withoutTcp, Program.opened, Program.ending]
    | (cases call <;> first | (cases tcp; done) | (casesm* core.result.Result _ _, Closing <;> grind))

/-- A call on a UDP socket gives out a row, or leaves a program without one as it was. -/
private theorem unused_udp {sends : List Datagram} {calls : List UdpCall} {addressing : iface.Addressing} {clock : Nat}
    {denied : Denied → Prop}
    {call : ProgramCall} (tcp : onTcp call = false) (own : (onInterface call || onListener call) = false) (none_ : told.udpRows = [])
    (udps : g.udpRows = [] → g.udps = [] ∧ g.port = fun _ => none)
    (tells : TellsUdp s r addressing clock denied sends calls g told call) :
    g.udpRows = [] ∧ told.udps = [] ∧ (told.port = fun _ => none) ∧ sends = [] := by
  unfold TellsUdp at tells
  split at tells
  all_goals first
    | grind [Program.withoutUdp, QueuedAs]
    | (casesm ProgramCall <;> first
      | (cases tcp; done)
      | (cases own; done)
      | (casesm* core.result.Result _ _, _ × _, Bool <;> grind))

/-- What a call that is not on a UDP socket sent. -/
private theorem no_sends {sends : List Datagram} {calls : List UdpCall} {addressing : iface.Addressing} {clock : Nat}
    {denied : Denied → Prop}
    {call : ProgramCall} (other : onTcp call = true ∨ (onInterface call || onListener call) = true)
    (tells : TellsUdp s r addressing clock denied sends calls g told call) : sends = [] := by
  unfold TellsUdp at tells
  split at tells <;> first | exact tells.1 | (rcases other with other | other <;> cases other)

theorem UdpUnused.step {tcpNow : Nat} (before : UdpUnused g r) (tells : TellsOne o s r more g told now) :
    UdpUnused (told.after o s now (r.and more) more tcpNow) (r.and more) := by
  obtain ⟨tcp, udp, own⟩ := tells
  intro none_
  change told.udpRows = [] at none_
  change told.udps = [] ∧ (told.port = fun _ => none) ∧ acceptedIn (r.udpLog ++ more.udpLog) = []
  suffices all : g.udpRows = [] ∧ told.udps = [] ∧ (told.port = fun _ => none) ∧ acceptedIn more.udpLog = [] by
    obtain ⟨old, udps, ports, sends⟩ := all
    exact ⟨udps, ports, by
      rw [acceptedIn, List.filterMap_append]
      exact List.append_eq_nil_iff.mpr ⟨(before old).2.2, sends⟩⟩
  cases onT : onTcp now.call with
  | true =>
    obtain ⟨rows, udps, ports⟩ := same_tcp onT tcp
    have old := rows.symm.trans none_
    exact ⟨old, udps.trans (before old).1, ports.trans (before old).2.1, no_sends (.inl onT) udp⟩
  | false =>
    cases onI : onInterface now.call || onListener now.call with
    | true =>
      obtain rfl := own onI
      exact ⟨none_, (before none_).1, (before none_).2.1, no_sends (.inr onI) udp⟩
    | false => exact unused_udp onT onI none_ (fun old => ⟨(before old).1, (before old).2.1⟩) udp

#print axioms UdpUnused.step

end StackAccept
