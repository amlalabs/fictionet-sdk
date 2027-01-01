import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.UdpRowFound
import NetProofs.Lemmas.SliceIndex
import NetProofs.Top.Calls.BindUdpRow
import NetProofs.Top.OpenCalls
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.UdpFits
import StackProofs.Top.Accept.UdpFreeBare
import StackProofs.Top.Glue.PollNetTraceUdpRowWidth

/-! # What a refused `bind_udp` means and leaves

The clauses `bindRefuses` and `bindLeaves` of `OpensMeet`, and the one of `RefusalsMeet` on `bind_udp`, for the call that
runs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll NetCalls UdpLayerTop

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p} {T : Type} {into : core.convert.Into T LocalEnd} {at_ : T}
  {buffers : UdpBuffers} {options : UdpOptions} {e : BindError}

theorem bind_udp_refuses (reached : Reached n) (fromNew : MadeByNew options.ip_options)
    (ran : nativeOpens.bindUdp p into n at_ buffers options = ok (.Err e, left)) :
    e = .InvalidOption ↔ ¬ StackAccept.UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8 := by
  obtain ⟨dev, _⟩ := reached
  obtain ⟨_, _, calls, made⟩ := bind_udp (dev := dev) fromNew ran
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer BoundSocket BindError) = answer at made
  cases made with
  | invalid why => cases took; exact iff_of_true rfl why
  | noPort _ valid | full _ _ _ _ valid => cases took; exact iff_of_false nofun valid
  | refused _ _ _ _ _ _ _ _ why _ _ _ _ _ valid => cases why <;> cases took <;> exact iff_of_false nofun valid
  | taken => cases took

/-- Of a datagram that waits, UDP and the text of the network leave out the same thing. -/
private theorem as_sent (datagram : fictionet_layer_udp.Meta) : asSent datagram = uncheckedSource datagram := rfl

/-- A socket whose sources were checked again has all else. -/
private theorem kept_of_checked {old new : fictionet_layer_udp.Socket p.U p.P}
    (checked : SourcesChecked (udpMemOf p.udp) old new) : UdpSocketKept old new where
  same := checked.kept
  waiting read := by
    obtain ⟨_, now, places⟩ := checked.places read
    refine ⟨_, now, by simpa using congrArg List.length places, fun k _ => ?_⟩
    simpa only [List.getElem?_map, funext as_sent] using congrArg (·[(old.tx.start.val + k) % _]?) places

theorem bind_udp_leaves (reached : Reached n) (fromNew : MadeByNew options.ip_options)
    (ran : nativeOpens.bindUdp p into n at_ buffers options = ok (.Err e, left)) :
    UdpRowTried n left := by
  obtain ⟨dev, _, first, _⟩ := reached.live
  obtain ⟨_, _, _, made⟩ := bind_udp (dev := dev) fromNew ran
  have leaves := made.leaves first
  refine ⟨congrArg (fun core => { n.iface with core }) leaves.iface, leaves.onlyUdp, fun read here row used => ?_⟩
  have stays := leaves.beside _ ⟨_, _, _, read, here, row, used⟩
  obtain ⟨_, now, checked⟩ := stays.row row
  exact ⟨stays.entry read here, _, now, kept_of_checked checked⟩

private theorem freed_of_turned {h : sockets.UdpHandle} {entries final : Slice sockets.UdpEntry}
    {old new : sockets.UdpEntry} (turned : UdpRowTurned .Free n.sockets.udp left.sockets.udp h entries final old new) :
    UdpFreed n left := by
  refine ⟨entries, final, (UScalar.cast .Usize h.row : Usize).val, old, new, turned.read, turned.left,
    turned.inside, slice_getElem?_eq_val entries _ ▸ turned.was, (slice_getElem?_eq_val _ _).symm.trans turned.now,
    turned.unnamed, turned.state, turned.grown, fun i e here named => ?_⟩
  obtain ⟨j, rfl⟩ := index_of here
  by_cases same : j = UScalar.cast .Usize h.row
  · have was := turned.was
    rw [← same, slice_getElem?_eq_val, here] at was
    exact absurd (was ▸ named) turned.unnamed
  · have beside := turned.others j same
    rw [slice_getElem?_eq_val, here] at beside
    generalize final[j]? = e' at beside
    cases beside with
    | same => exact ⟨e, rfl, named, rfl⟩
    | left leaving => cases named.symm.trans leaving

/-- An add that answers `Full` for buffers a socket can have found no row that suits. Where rows take their queues at an
open none ever does, since a free one has none. -/
private theorem full_no_room {dev : p.D} {m : PublicModel p} {next : p.Sockets} (reached : PublicReached p (stateOf n dev) m)
    (bare : UdpFreeBare p.udp n.sockets.udp) (fit : StackAccept.UdpBuffersFit buffers)
    (added : sockets.SocketSet.add_udp p.tcp p.udp n.sockets buffers = ok (.Err (), next)) : ¬ UdpRoom n buffers := by
  rintro ⟨row, sizes, suits⟩
  obtain ⟨_, _, _, _, _, idle, ⟨i, rfl, has⟩, places, -⟩ := id suits
  obtain ⟨add, -⟩ := socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory
    (udp_table_of reached) added
  have no_queues (gives : p.udp.AT_OPEN = ok true) : False := by
    obtain ⟨_, e, read, here, _, idle, -⟩ := id suits
    obtain ⟨socket, there, holds⟩ := udpQueueSizes_iff.mp has
    have free := idle.resolve_right fun keeps => nomatch Library.ok_inj (gives.symm.trans keeps.1)
    cases Library.ok_inj (holds.symm.trans (bare gives _ read i e socket nofun ((slice_getElem?_eq_val _ _).trans here) free there))
    rw [fictionet_layer_udp.memory.QueueSizes.NONE] at places
    exact absurd fit.1 (Nat.not_lt.mpr places)
  generalize next.udp = after at add
  cases add with
  | misfit asked unfit =>
    cases Library.ok_inj asked
    exact unfit (StackAccept.udpBuffersFit_iff.mp fit)
  | full asked _ sweep _ _ why =>
    cases Library.ok_inj asked
    cases why with
    | kept keeps none_ => exact none_ i sizes ((udp_suits_iff reached sweep keeps).mp suits)
    | full gives | memory gives => exact no_queues gives

theorem bind_udp_gives_back {named : LocalEnd} (reached : Reached n) (fromNew : MadeByNew options.ip_options)
    (converted : into.into at_ = ok named)
    (ran : nativeOpens.bindUdp p into n at_ buffers options = ok (.Err e, left)) :
    (¬ StackAccept.UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8 ∨ named.port = .Number 0#u16 → left = n) ∧
      (¬ (¬ StackAccept.UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8 ∨ named.port = .Number 0#u16) → e ≠ .Full →
        UdpFreed n left) ∧
      (e = .Full → ¬ UdpRoom n buffers) := by
  have invalid := bind_udp_refuses reached fromNew ran
  obtain ⟨dev, _, ⟨start⟩, ⟨trace⟩⟩ := reached
  have bare := StackAccept.public_net_free_udp_rows_bare start trace
  obtain ⟨m, reached, -⟩ := public_net_udp_rows_fit start trace
  obtain ⟨_, again, calls, made⟩ := bind_udp (dev := dev) fromNew ran
  cases Library.ok_inj (again.symm.trans converted)
  rw [← or_assoc, ← forStack_none]
  refine ⟨?_, fun fine other => ?_, ?_⟩
  · have whole : stateOf left dev = stateOf n dev → left = n := stateOf_inj
    generalize stateOf left dev = last at calls made whole
    cases made with
    | invalid | noPort => exact fun _ => whole rfl
    | full _ _ _ asks valid | refused _ _ _ _ _ _ _ asks _ _ _ _ _ _ valid =>
      exact fun bad => (bad.elim valid fun none_ => nomatch none_.symm.trans asks).elim
  · obtain ⟨_, _, _, _, _, turned⟩ := (made.leaves reached).freed other (fun is => fine (.inl (invalid.mp is)))
      fun none_ => fine (.inr none_)
    exact freed_of_turned turned
  · rintro rfl
    generalize stateOf left dev = last at calls made
    generalize took : (.Err .Full : SocketAnswer BoundSocket BindError) = answer at made
    cases made with
    | full next added _ _ valid => exact full_no_room reached bare (not_not.mp fun misfit => valid (.inl misfit)) added
    | invalid | noPort | taken => cases took
    | refused _ _ _ _ _ _ _ _ why => cases why <;> cases took

end NetAccept
