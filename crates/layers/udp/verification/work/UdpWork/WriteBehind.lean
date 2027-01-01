import DatagramsWork.RouteEnd
import FictionetLayerUdpCounted.Queue_options
import FictionetLayerUdpCounted.write_behind
import ProtoUdpWork.Datagram
import UdpLayer.Effect.MetaOptions

/-! # The work of writing a datagram behind its IP options

`write_behind` copies the options and the data, reads where a source route among the options ends, and sums the data once for
the checksum. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

/-- The two parts of a slice that is cut in two. -/
theorem split_at_mut_length {s front behind : Slice U8} {n : Usize} {back}
    (cut : core.slice.Slice.split_at_mut s n = ok ((front, behind), back)) :
    front.length = n.val ∧ front.length + behind.length = s.length := by
  unfold core.slice.Slice.split_at_mut at cut
  split at cut
  · obtain ⟨⟨rfl, rfl⟩, -⟩ := by simpa only [ok.injEq, Prod.mk.injEq] using cut
    simp [Slice.length]
    scalar_tac
  · simp at cut

/-- The options read in front of a datagram are as many as its entry says, or none. -/
theorem Queue.options_run_len {M P : Type _} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (m : Meta) :
    ∀ options c, (Queue.options refM mutM refP mutP q m).run = ok (options, c) → options.length ≤ (UdpQueue.optionsOf m).val := by
  intro options c run
  have ran := (Queue.options.erase refM mutM refP mutP q m options).2 ⟨c, run⟩
  unfold fictionet_layer_udp.Queue.options at ran
  rw [UdpQueue.options_eq, bind_ok] at ran
  split at ran
  · obtain rfl := Library.ok_inj ran
    exact Nat.zero_le _
  · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, stop, ran⟩ := Library.bind_ok_inv ran
    have := (Counted.len_index_range ran).1
    have := Counted.uscalar_add_ok stop
    dsimp only at *
    omega

theorem arrives_at.work (remote : fictionet_core.addresses.Address) (options : Slice U8) :
    Bounded (arrives_at remote options) (5 * options.length + 2) := by
  unfold arrives_at
  bound_done

theorem write_behind.work (options : Slice U8) («local» : fictionet_core.addresses.Address) (m : Meta) (port : U16)
    (data out : Slice U8) :
    Bounded (write_behind options «local» m port data out) (6 * options.length + 2 * data.length + 180) := by
  have cut := @split_at_mut_length
  have copied : ∀ s src r c, (Counted.copy_from_slice core.marker.CopyU8 s src).run = ok (r, c) → r.length = src.length := by
    intro s src r c run
    obtain ⟨new, old⟩ := Counted.len_copy_from_slice
      ((Erases.of (Up.copy_from_slice _ s src) (Down.copy_from_slice _ s src) r).2 ⟨c, run⟩)
    exact new.trans old.symm
  unfold write_behind
  bound_done_split

end fictionet_layer_udp.Counted
