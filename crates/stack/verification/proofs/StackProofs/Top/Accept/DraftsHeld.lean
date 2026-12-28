import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.ReadsOptions
import StackProofs.Top.Accept.RunRecords
import StackProofs.Top.Accept.TellsNames
import StackProofs.Top.Accept.UdpWaiting
import StackProofs.Top.Glue.PollPublicUdpEffect

/-! # A datagram the program placed lies in its socket's send queue

`DraftsHeld state g r`: the room `send_room` gave still has the octets the program left in it, and the queue would
still put it there, or a datagram ended since the room was given. Every public call keeps it
(`DraftsHeld.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g told : Program}
  {r more : Records} {m next : PublicModel p} {n : Nat} {one : Step} {call : PublicCall p before after} {tcpNow : Nat}

def DraftsHeld (state : p.State) (g : Program) (r : Records) : Prop :=
  ∀ h data to_, g.draft h = some (data, to_) → h.tag ≠ 0#u64 ∧ ∃ slot row pending written,
    UdpRoomLive p.udp state.sockets.udp h slot row pending written ∧ written.val = data ∧
      (udpTxPlace (udpMemOf p.udp) row.tx pending.len ≠ ok (some pending.place) → g.drafted h < r.ended.length)

/-- Where fewer datagrams wait than did, one ended. -/
theorem waiting_ended {slot : Usize} (fewer : (waiting (r.and more) slot).length < (waiting r slot).length) :
    r.ended.length < (r.and more).ended.length := by
  by_contra same
  have same : more.ended = [] := by simpa [Records.and] using same
  revert fewer
  simp only [waiting, Records.and, acceptedIn, List.filterMap_append, List.zipIdx_append, List.map_append,
    List.filter_append, same, List.append_nil, List.length_append]
  omega

/-- What the call placed no datagram for had it before. -/
private theorem draft_was (tells : Tells o s r more g told one) {h : sockets.UdpHandle}
    {placed : List U8 × sockets.udp.UdpTo} (some_ : told.draft h = some placed)
    (no : ∀ len to_ octets, one.call ≠ .udpRoom h len to_ (.Ok octets)) :
    g.draft h = some placed ∧ told.drafted h = g.drafted h := by
  have other {k : sockets.UdpHandle} (some_ : put g.draft k none h = some placed) : g.draft h = some placed := by
    unfold put at some_
    split at some_ <;> [cases some_; exact some_]
  cases renamed : renames one.call with
  | true =>
    have udp := tells.2.1
    rcases renames_cases renamed with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨_, is⟩ <;> rw [is] at udp
    · obtain ⟨-, -, -, -, -, rfl⟩ := udp; exact ⟨other some_, rfl⟩
    · obtain ⟨-, -, -, _, _, -, -, -, -, -, rfl⟩ := udp; exact ⟨some_, rfl⟩
    · obtain ⟨-, -, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
  | false =>
    cases send : onUdpSend one.call with
    | false =>
      obtain ⟨draft, drafted⟩ := tells.sameDrafts renamed send
      exact ⟨draft ▸ some_, by rw [drafted]⟩
    | true =>
      have udp := tells.2.1
      generalize one.call = said at udp send no
      cases said with
      | udpSend _ _ _ answer =>
        cases answer with
        | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
        | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> [exact ⟨some_, rfl⟩; exact ⟨other some_, rfl⟩]
      | udpWritten _ answer =>
        cases answer with
        | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
        | Err _ => obtain ⟨-, -, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
      | udpRoomGivenUp _ answer =>
        cases answer with
        | Ok _ => obtain ⟨-, -, -, rfl⟩ := udp; exact ⟨other some_, rfl⟩
        | Err _ => obtain ⟨-, -, -, rfl⟩ := udp; exact ⟨some_, rfl⟩
      | udpRoom k len to_ answer =>
        cases answer with
        | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> [exact ⟨some_, rfl⟩; exact ⟨other some_, rfl⟩]
        | Ok written =>
          obtain ⟨-, -, -, -, rfl⟩ := udp
          have is : h ≠ k := by rintro rfl; exact no _ _ _ rfl
          exact ⟨by simpa [put, is] using some_, by simp [put, is]⟩
      | _ => cases send

/-- The room of a socket the call ended holds no datagram of the program any more. -/
private theorem draft_over {h : sockets.UdpHandle} (mine : h ∈ g.udps) (ends : call.EndsRoom h)
    (over : UdpRoomOver p.udp after.sockets.udp h) (shown : StepOf call one) (tells : Tells o s r more g told one)
    (placed : DraftAsPlaced after.sockets told one.call) : told.draft h = none := by
  have udp := tells.2.1
  rw [shown.said] at udp placed
  cases call with
  | closeUdp _ _ answer | removeUdp _ _ answer =>
    obtain rfl := ends
    cases answer with
    | Ok _ => obtain ⟨-, -, rfl, -⟩ := udp; simp [Program.withoutUdp, put]
    | Err _ => exact (udp.2.2.1 mine).elim
  | udpSendWritten _ _ answer =>
    obtain rfl := ends
    cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := udp; simp [put]
    | Err _ => obtain ⟨-, -, rfl, -⟩ := udp; simp [put]
  | giveUpUdpRoom _ _ answer =>
    obtain rfl := ends
    cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := udp; simp [put]
    | Err _ => exact (udp.2.2.1 mine).elim
  | udpSendSlice _ _ _ _ answer =>
    obtain rfl := ends
    cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := udp; simp [put]
    | Err _ =>
      by_contra some_
      obtain ⟨e, ⟨_, ⟨_, read, here⟩, tag⟩, held⟩ := placed.mp (Option.isSome_iff_ne_none.mpr some_)
      cases over with
      | refused lookup => exact udp_named_not_refused read here tag lookup
      | noRoom selected none_ =>
        obtain ⟨_, read', here'⟩ := selected.read
        cases Library.ok_inj (read.symm.trans read')
        rw [selected.row] at here'
        cases here.symm.trans here'
        exact held none_
  | _ => exact ends.elim

/-- **After every public call.** -/
theorem DraftsHeld.step (held : DraftsHeld before g r) (reached : PublicReached p before m)
    (recorded : RecordsOf n m r) (settled : before.sockets.udp.udp.send_error = none)
    (program : ProgramOf o s before g r) (there : PublicReached p after next)
    (unowed : after.sockets.udp.udp.send_error = none) (records : RecordsOf n next (r.and more))
    (shown : StepOf call one) (tells : Tells o s (r.and more) more g told one)
    (placed : DraftAsPlaced after.sockets told one.call) :
    DraftsHeld after (told.after o s one (r.and more) more tcpNow) (r.and more) := by
  intro h data to_ some_
  change told.draft h = _ at some_
  change _ ∧ ∃ _ _ _ _, _ ∧ _ ∧ (_ → told.drafted h < _)
  have storage := p.storage.udpLayer
  by_cases gives : ∃ octets, call.GivesRoom h octets
  · obtain ⟨written, gives⟩ := gives
    have udp := tells.2.1
    rw [shown.said] at udp
    cases call with
    | udpSendRoom _ minted len to_ _ back _ ran length =>
      rw [StackEffect.udp_view_send_room] at ran
      obtain ⟨rfl, rfl, lent, rfl⟩ := gives
      obtain ⟨-, -, -, -, rfl⟩ := udp
      simp only [put, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at some_
      obtain ⟨slot, row, pending, live, place⟩ := NativeUdpRoomCall.given storage p.storage.udpEntries
        (driver := p.driver) (tcp := p.tcp) (after := before.withUdp (back (loanReturned (.Ok lent) _)))
        (.splitSend (.room _ len to_ (.Ok lent) back _ ran length rfl rfl))
        (fun i row read => (udpQueuesRead_of_source_history storage reached.udp.carrier.rows i row read).2)
        ⟨rfl, rfl, _, rfl⟩
      exact ⟨minted, slot, row, pending, _, live, some_.1, fun moved => (moved place).elim⟩
    | _ => exact gives.elim
  · have no : ∀ len to_ octets, one.call ≠ .udpRoom h len to_ (.Ok octets) := by
      rw [shown.said]
      intro _ _ _ is
      cases call with
      | udpSendRoom _ _ _ _ answer => cases answer <;> cases is; exact gives ⟨_, rfl, rfl, _, rfl⟩
      | _ => cases is
    obtain ⟨was, drafted⟩ := draft_was tells some_ no
    obtain ⟨minted, slot, row, pending, written, live, octets, since⟩ := held h data to_ was
    obtain ⟨stays, over⟩ := (reached.udp_effect call).room storage reached.udp.carrier.table minted live
    obtain ⟨entry, ⟨_, row_, ⟨_, read, here⟩, tag⟩, -⟩ := live.stands.entry
    have mine := (program.udps h).mpr ⟨entry, minted, ⟨_, read, by rw [← row_]; exact here⟩, tag⟩
    have ends : ¬ call.EndsRoom h := fun ends =>
      nomatch some_.symm.trans (draft_over mine ends (over ends) shown tells placed)
    obtain ⟨next, aged, stands⟩ := stays ends gives
    have reads := (udpQueuesRead_of_source_history storage reached.udp.carrier.rows slot row live.stands.read).2
    refine ⟨minted, slot, next, pending, written, stands, octets, fun moved => ?_⟩
    rw [drafted]
    by_cases same : next.tx.len = row.tx.len
    · have place := aged.tx.place (.of_chain storage.metas) (.of_chain storage.payload) same reads pending.len
      exact (since fun is => moved (place.trans is)).trans_le (by simp [Records.and])
    · obtain ⟨_, _, _, view⟩ := reads
      obtain ⟨_, _, _, view'⟩ :=
        (udpQueuesRead_of_source_history storage there.udp.carrier.rows slot next stands.stands.read).2
      refine (program.drafted h).trans_lt (waiting_ended (slot := slot) ?_)
      rw [← waiting_length there records unowed stands.stands.read view',
        ← waiting_length reached recorded settled live.stands.read view]
      exact lt_of_le_of_ne aged.tx.fewer (same ∘ UScalar.eq_of_val_eq)

#print axioms DraftsHeld.step

end StackAccept
