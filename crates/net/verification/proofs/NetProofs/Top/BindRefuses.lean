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

/-- The options are refused for a hop limit of 0, and for nothing else. -/
private theorem _root_.NetCalls.BindUdpCalls.option {named : LocalEnd}
    {fromNew : MadeByNew options.ip_options} {before last : p.State} {m : PublicModel p}
    {calls : PublicTrace p before last} (reached : PublicReached p before m)
    (made : BindUdpCalls named buffers options fromNew before calls (.Err e)) :
    (e = .InvalidOption → options.hop_limit = some 0#u8) ∧ (options.hop_limit = some 0#u8 → e = .Full ∨ e = .InvalidOption) := by
  cases made with
  | full => exact ⟨nofun, fun _ => .inl rfl⟩
  | refusedOptions h minted next added why kept changed =>
    obtain ⟨_, _, _, _, held⟩ := udp_row_held (udp_table_of reached) added
    cases (udp_set_options_of_run p.storage.udpEntries (udp_view_set_options _ ▸ changed)).1 with
    | stale missed => cases Library.ok_inj (missed.symm.trans (held.names minted).found)
    | zeroHop _ _ zero => exact ⟨fun _ => zero, fun _ => .inr rfl⟩
  | noPort _ _ _ _ _ changed =>
    cases (udp_set_options_of_run p.storage.udpEntries (udp_view_set_options _ ▸ changed)).1 with
    | set _ _ _ hops => exact ⟨nofun, fun zero => absurd zero hops⟩
  | refused _ _ _ _ _ changed _ _ why =>
    cases (udp_set_options_of_run p.storage.udpEntries (udp_view_set_options _ ▸ changed)).1 with
    | set _ _ _ hops => cases why <;> exact ⟨nofun, fun zero => absurd zero hops⟩

theorem bind_udp_refuses (reached : Reached n) (fromNew : MadeByNew options.ip_options)
    (ran : nativeOpens.bindUdp p into n at_ buffers options = ok (.Err e, left)) :
    (e = .InvalidOption → options.hop_limit = some 0#u8 ∨ ¬ StackAccept.UdpBuffersFit buffers) ∧
      (options.hop_limit = some 0#u8 → e = .Full ∨ e = .InvalidOption) ∧
        (¬ StackAccept.UdpBuffersFit buffers → e = .InvalidOption) := by
  obtain ⟨dev, _, first, _⟩ := reached.live
  obtain ⟨_, _, made⟩ := bind_udp (dev := dev) fromNew ran
  split at made
  · next misfit =>
    cases made.1
    exact ⟨fun _ => .inr misfit, fun _ => .inr rfl, fun _ => rfl⟩
  · next fit =>
    obtain ⟨_, made⟩ := made
    obtain ⟨zero, refused⟩ := made.option first
    exact ⟨fun is => .inl (zero is), refused, fun misfit => absurd misfit fit⟩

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
  obtain ⟨_, _, made⟩ := bind_udp (dev := dev) fromNew ran
  obtain ⟨iface, onlyUdp, beside⟩ : left.iface = n.iface ∧ left.sockets = { n.sockets with udp := left.sockets.udp } ∧
      ∀ i, UdpSocketAt n.sockets.udp i → UdpSocketStays n.sockets.udp left.sockets.udp i := by
    split at made
    · obtain ⟨-, rfl⟩ := made
      exact ⟨rfl, rfl, fun _ _ => .refl _ _⟩
    · obtain ⟨_, made⟩ := made
      have leaves := made.leaves first
      exact ⟨congrArg (fun core => { n.iface with core }) leaves.iface, leaves.onlyUdp, leaves.beside⟩
  refine ⟨iface, onlyUdp, fun read here row used => ?_⟩
  have stays := beside _ ⟨_, _, _, read, here, row, used⟩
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

theorem bind_udp_gives_back (reached : Reached n) (fromNew : MadeByNew options.ip_options)
    (ran : nativeOpens.bindUdp p into n at_ buffers options = ok (.Err e, left)) :
    (¬ StackAccept.UdpBuffersFit buffers → left = n) ∧
      (StackAccept.UdpBuffersFit buffers → e ≠ .Full → UdpFreed n left) ∧ (e = .Full → ¬ UdpRoom n buffers) := by
  obtain ⟨dev, _, ⟨start⟩, ⟨trace⟩⟩ := reached
  have bare := StackAccept.public_net_free_udp_rows_bare start trace
  obtain ⟨m, reached, -⟩ := public_net_udp_rows_fit start trace
  obtain ⟨_, _, made⟩ := bind_udp (dev := dev) fromNew ran
  split at made
  · next misfit =>
    obtain ⟨is, rfl⟩ := made
    cases is
    exact ⟨fun _ => rfl, fun fit => absurd fit misfit, nofun⟩
  next fit =>
  obtain ⟨calls, made⟩ := made
  refine ⟨fun misfit => absurd misfit fit, fun _ other => ?_, fun full => ?_⟩
  · obtain ⟨_, _, _, _, _, turned⟩ := (made.leaves reached).freed other
    exact freed_of_turned turned
  · subst full
    generalize stateOf left dev = last at calls made
    generalize took : (.Err .Full : SocketAnswer BoundSocket BindError) = answer at made
    cases made with
    | full next added => exact full_no_room reached bare (not_not.mp fit) added
    | refusedOptions | noPort | taken => cases took
    | refused _ _ _ _ _ _ _ _ why => cases why <;> cases took

end NetAccept
