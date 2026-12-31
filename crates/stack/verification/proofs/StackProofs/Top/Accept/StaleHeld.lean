import StackProofs.Top.Accept.BootstrapOwner
import StackProofs.Top.Accept.BootstrapSent
import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Accept.StandsStep

/-! # `CallShows.stale` of the whole-stack statement for one call

The clause (Acceptance/WholeStack.lean): no datagram that a call sent is one whose permission to send
from 0.0.0.0 the program had withdrawn before the call. It holds from every state where the withdrawn
datagrams may not go (`StaleHeld.not_sent`). A made network is such a state (`StaleHeld.start`), and
every call leaves one (`StaleHeld.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- Each withdrawn number is that of a datagram accepted to go from 0.0.0.0, and it may not go: it left
its queue, or its check was revoked, or no row holds the permission on its port. What may go has its
holder in the row it was queued on, so that the next withdrawal stops it too. -/
structure StaleHeld (state : p.State) (m : PublicModel p) (stale : List Nat) : Prop where
  owns : PublicHolderOwns p state.sockets m.udp.entries
  never : ∀ n ∈ stale, ∃ entry, m.accepted[n]? = some entry ∧ entry.accepted.check = .Unspecified ∧
    ¬ UdpGoes p state.sockets m.accepted n

/-- A new network has queued nothing. -/
theorem StaleHeld.start {state : p.State} {start : PublicNetStart p state} {m : PublicModel p}
    (made : p.InitialModel start m) (reached : PublicReached p state m) : StaleHeld state m [] where
  owns t here := by
    obtain ⟨_, _, _, ordinals⟩ := reached.udp.aligned
    rw [mem_publicBootstraps, ← ordinals.sources, made.accepted] at here
    cases here
  never _ here := nomatch here

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program} {r : Records} {at_ : Step}

/-- **`CallShows.stale`** for one call. -/
theorem StaleHeld.not_sent (held : StaleHeld before m g.stale) (reached : PublicReached p before m)
    (valid : call.Valid p m next seen) (saw : call.Saw m next seen) :
    ∀ n wire, (n, .sent wire) ∈ (recordsSeen seen items).ended → n ∉ g.stale := by
  intro n wire here stale
  obtain ⟨⟨_, outcome⟩, sent, is_⟩ := List.mem_map.mp here
  obtain ⟨entry, read, check, never⟩ := held.never n stale
  cases outcome with
  | sent => cases is_; exact never (valid.sent_goes saw reached sent read check)
  | _ => cases is_

/-- Only a taken send accepts a datagram. -/
private theorem TellsUdp.none_sent {s : Settings} {addressing : iface.Addressing} {clock : Nat} {denied : Denied → Prop}
    {sends : List Datagram}
    {calls : List UdpCall} {call : ProgramCall} (tells : TellsUdp s r addressing clock denied sends calls g told call)
    (noSend : ∀ h data to_, call ≠ .udpSend h data to_ (.Ok ())) (noWritten : ∀ h, call ≠ .udpWritten h (.Ok ())) :
    sends = [] := by
  unfold TellsUdp at tells
  split at tells
  all_goals first
    | exact tells.1
    | exact (noSend _ _ _ rfl).elim
    | exact (noWritten _ rfl).elim

private theorem none_accepted {s : Settings} {denied : Denied → Prop} {calls : List UdpCall}
    (tells : TellsUdp s r at_.addressing (msOf at_.now) denied (acceptedIn items) calls g told (shownBy call))
    (read : UdpItemsOf (PublicObservation.udps seen) items) (no : call.queuesDatagram = false) :
    (PublicObservation.udps seen).sends = [] := by
  have none_ : acceptedIn items = [] := by
    refine tells.none_sent (fun h data to_ is_ => ?_) (fun h is_ => ?_)
    · cases call with
      | udpSendSlice _ _ _ _ answer _ _ => cases answer with
        | Ok _ => cases no
        | Err _ => cases is_
      | _ => cases is_
    · cases call with
      | udpSendWritten _ _ answer _ _ => cases answer with
        | Ok _ => cases no
        | Err _ => cases is_
      | _ => cases is_
  rw [read.accepted_eq] at none_
  exact List.map_eq_nil_iff.mp none_

/-- A datagram that waits on the slot with the permission is an accepted one, and its check says so. -/
private theorem accepted_of_waiting {log : PublicUdpLog} (read : UdpItemsOf log r.udpLog) {slot : Usize} {n : Nat}
    (here : n ∈ ((waiting r slot).filter (·.2.permitted)).map Prod.fst) :
    ∃ sent, log.sends[n]? = some sent ∧ sent.slot = slot ∧ sent.check = .Unspecified := by
  obtain ⟨⟨n, d⟩, kept, rfl⟩ := List.mem_map.mp here
  obtain ⟨waits, permitted⟩ := List.mem_filter.mp kept
  obtain ⟨listed, on⟩ := List.mem_filter.mp waits
  obtain ⟨⟨_, _⟩, indexed, is_⟩ := List.mem_map.mp listed
  cases is_
  have at_ := List.mk_mem_zipIdx_iff_getElem?.mp indexed
  rw [read.accepted_eq, List.getElem?_map] at at_
  obtain ⟨sent, found, rfl⟩ := Option.map_eq_some_iff.mp at_
  refine ⟨sent, found, (of_decide_eq_true on).1, ?_⟩
  revert permitted
  cases is_ : sent.check <;> simp [datagramOf, is_]

/-- **Every call leaves it**, at what the call told the program. -/
theorem StaleHeld.step {o : Offsets} {s : Settings} {n : Nat} (held : StaleHeld before m g.stale)
    (stands : StandsWith o s n before m g r) (valid : call.Valid p m next seen) (saw : call.Saw m next seen)
    (there : PublicReached p after next)
    (shown : StepOf call at_) (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : TellsOne o s r (recordsSeen seen items) g told at_) :
    StaleHeld after next told.stale := by
  have udp := tells.2.1
  have stale : told.stale = _ := congrArg Prod.snd tells.kept
  rw [shown.said] at udp stale
  have owns := valid.owns saw stands.reached there (none_accepted udp read) held.owns
  refine ⟨owns, fun k here => ?_⟩
  by_cases old : k ∈ g.stale
  · obtain ⟨entry, at_, check, never⟩ := held.never k old
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨_, _, made⟩ := valid.ipSteps
    obtain ⟨tail, whole⟩ := made.ends.accepted
    have kept : (next.accepted.map (·.accepted))[k]? = some entry.accepted := by
      rw [← whole, List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, at_]
      rfl
    rw [List.getElem?_map] at kept
    obtain ⟨entry', at', same_⟩ := Option.map_eq_some_iff.mp kept
    exact ⟨entry', at', by rwa [same_], fun goes => never (valid.goes_back saw stands.reached there inside goes)⟩
  rw [stale] at here
  cases call with
  | endBootstrap handle _ answer _ ran =>
    cases answer with
    | Err _ => exact (old here).elim
    | Ok _ =>
      have new : k ∈ (g.port handle).elim [] fun at_ =>
          ((waiting (r.and (recordsSeen seen items)) at_.1).filter (·.2.permitted)).map Prod.fst :=
        ((List.mem_append (a := k) (s := g.stale)).mp here).resolve_left old
      cases port : g.port handle with
      | none => rw [port] at new; cases new
      | some at_ =>
        rw [port] at new
        obtain ⟨sent, found, slot, check⟩ := accepted_of_waiting (stands.records.step valid read).udpLog new
        obtain ⟨_, _, _, ordinals⟩ := there.udp.aligned
        rw [← ordinals.sends, List.getElem?_map] at found
        obtain ⟨entry, at', rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨e, named⟩ := (stands.program.udps handle).mp udp.2.2.1
        exact ⟨entry, at', check, there.ended_not_goes ran owns at'
          (by rw [slot]; exact (stands.program.udp handle e named).slot _ _ port)⟩
  | permitBootstrap _ _ answer _ _ => cases answer <;> exact (old here).elim
  | _ => exact (old here).elim

#print axioms StaleHeld.start
#print axioms StaleHeld.not_sent
#print axioms StaleHeld.step

end StackAccept
