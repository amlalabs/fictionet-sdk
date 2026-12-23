import LinkLayer.Top.Form.BareIp.Learn
import StackProofs.Top.Glue.PollBareIpArpTableCalls

/-! # The other calls the stack makes on a bare IP Link, whatever its ARP table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerBareIp

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll.BareTwins

variable {a b : ArrayLink}

theorem supports_family (twins : BareTwins a b) (address : addresses.Address) :
    Link.supports_family Mem b address = Link.supports_family Mem a address := by
  rw [twins.table]; rfl

theorem resolving_v6 {a' : ArrayLink} {request answer} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem a request = ok (answer, a')) :
    ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem b request = ok (answer, b') ∧
      BareTwins a' b' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 at ran ⊢
  cases hop : request.next_hop with
  | V4 _ =>
    rw [hop] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b, rfl, twins⟩
  | V6 octets =>
    rw [hop] at ran
    obtain ⟨peer, read, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨token, found, ran⟩ := Library.bind_ok_inv ran
    have same : Link.resolving6 Mem b peer = ok token := by rw [twins.table]; exact found
    dsimp only
    rw [read, Std.bind_ok, same, Std.bind_ok]
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b, rfl, twins⟩

theorem want_retry {a' : ArrayLink} {now : U64} {request answer} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem a now request = ok (answer, a')) :
    ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem b now request = ok (answer, b') ∧
      BareTwins a' b' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at ran ⊢
  obtain ⟨a1, wanted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨b1, again, next⟩ := twins.want wanted
  obtain ⟨wake, read, ran⟩ := Library.bind_ok_inv ran
  have clock : b1.now = a1.now := by rw [next.table]; rfl
  rw [again, Std.bind_ok, next.wake, read, Std.bind_ok, clock]
  split at ran <;> rename_i later
  · rw [ite_eq_left later]
    split at ran <;> rename_i timed
    · rw [ite_eq_left timed]
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨b1, rfl, next⟩
    · rw [ite_eq_right timed]
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨b1, rfl, next⟩
  · rw [ite_eq_right later]
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b1, rfl, next⟩

theorem wrap_resolved {a' : ArrayLink} {now : U64} {request mac} {before octets : Slice U8} (twins : BareTwins a b)
    (ran : Link.wrap_resolved Mem a now request mac before = ok (a', octets)) :
    ∃ b', Link.wrap_resolved Mem b now request mac before = ok (b', octets) ∧ BareTwins a' b' := by
  have bare := twins.bare
  have other : b.medium = .Ip := by rw [twins.table]; exact bare
  unfold Link.wrap_resolved at ran ⊢
  simp only [bare, other, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at ran ⊢
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  refine ⟨_, rfl, rfl, ?_, twins.idleA, twins.idleB⟩
  unfold SameButNeighbours
  conv_lhs => rw [twins.table]
  rfl

theorem set_receive_limit (twins : BareTwins a b) (limit : Usize) :
    ∃ a' b', Link.set_receive_limit Mem a limit = ok a' ∧ Link.set_receive_limit Mem b limit = ok b' ∧
      BareTwins a' b' :=
  ⟨_, _, rfl, rfl, twins.bare, by rw [twins.table]; rfl, twins.idleA, twins.idleB⟩

/-- A second taught row: each table has its own answer, which the stack drops. -/
theorem learn {a' b' : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {mergedA mergedB : Bool} (twins : BareTwins a b)
    (usedA : a.neighbours_used.val ≤ 8) (usedB : b.neighbours_used.val ≤ 8)
    (ranA : Link.learn Mem a address mac now insert announced = ok (mergedA, a'))
    (ranB : Link.learn Mem b address mac now insert announced = ok (mergedB, b')) : BareTwins a' b' := by
  have frameA := ((learn_effect Mem _ _ _ _ _ _ _ _).mp ranA).frame
  have frameB := ((learn_effect Mem _ _ _ _ _ _ _ _).mp ranB).frame
  refine ⟨by rw [frameA]; exact twins.bare, ?_, (idle_after_learn twins.idleA usedA ranA).1,
    (idle_after_learn twins.idleB usedB ranB).1⟩
  unfold SameButNeighbours
  rw [twins.table] at frameB
  rw [frameA]
  exact frameB

end StackGlue.Poll.BareTwins
