import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Effect.Discovery.AdmitSolicited

/-! # Link layer Neighbor Discovery receive path

This file: `solicited_full_refused`, `na_reply_nonzero_destination`, `assignedReply`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 5: `solicited_spec` helpers -/

/-- Admission reads the length after pruning a full owed ring. -/
theorem admit_solicited_after_prune {s s_p : lm.State} {now : U64}
    (full : s.owed_len.val = 8) (pruned : discovery.Link.prune_owed lm.mem s now = ok s_p) :
    discovery.Link.admit_solicited lm.mem s now = ok (decide (s_p.owed_len < 8#usize), s_p) := by
  have size (x : lm.State) : x.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice]
  have read := LinkEffect.AdmitSolicitedRun.run (mem := lm.mem)
    (slice0 := s.owed.to_slice) (slice1 := s_p.owed.to_slice) rfl
    (.pruned (by rw [size]; exact UScalar.eq_of_val_eq full) pruned) rfl
  rw [size] at read
  exact (LinkEffect.admit_solicited_effect lm.mem _ _ _ _).mpr read

/-- Refusing admission for a full ring leaves an assigned solicitation's
native station at the pruned state `s_p`. -/
theorem solicited_full_refused {s s_p : lm.State} (env : ndwire.Envelope) (target : U128)
    (read : ndwire.Read) (index : Usize) (own : nd.Own)
    (place : nd.Nd.own_place lm.mem s.nd target = ok index)
    (inside : index ≠ s.nd.own_len)
    (entry : s.nd.own.val[index.val]? = some own)
    (assigned : own.state = .Assigned)
    (full : s.owed_len.val = 8)
    (pruned : discovery.Link.prune_owed lm.mem s s.now = ok s_p)
    (full_p : s_p.owed_len.val = 8) :
    discovery.Link.solicited lm.mem s s.now env target read = ok s_p := by
  have hindex : Slice.index_usize s.nd.own.to_slice index = ok own := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, entry]
  have hadmit := admit_solicited_after_prune full pruned
  have hfull_p : s_p.owed_len = 8#usize := UScalar.eq_of_val_eq full_p
  have hlt8 : decide (8#usize < 8#usize) = false := by decide
  rw [hfull_p, hlt8] at hadmit
  simp only [discovery.Link.solicited, place, Std.bind_ok, inside, ↓reduceIte,
    link_places, hindex, assigned, uncurry_apply_pair, Bool.false_eq_true, hadmit]

theorem na_reply_nonzero_destination {address : Std.Array U8 6#usize}
    {source destination target : U128} {anycast : Bool} {reply : nd.Reply}
    (nonzero : source ≠ 0#u128)
    (run : nd.na_reply false address source destination target anycast false true = ok reply) :
    reply.destination = source := by
  obtain ⟨r, hr, pure⟩ := na_reply_ok false address source destination target anycast false true
  have same := Result.ok_injective (hr.symm.trans run)
  subst r
  have hdst := congrArg _root_.Link.Nd.Host.Reply.destination pure
  have sourceGiven : ip6Of source ≠ _root_.Link.Nd.unspecified :=
    fun h => nonzero (ip6Of_inj (h.trans ip6Of_zero.symm))
  apply ip6Of_inj
  simpa [_root_.Link.Nd.Host.naReply, _root_.Link.Nd.isUnspecified, beq_iff_eq, sourceGiven] using hdst

def assignedReply (s : lm.State) (now : U64) (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (anycast : Bool) : Result lm.State := do
  let reply ← nd.na_reply false s.address env.source env.destination target anycast false true
  let o1 ← discovery.Link.reply_link lm.mem s reply.destination slla
  match o1 with
  | none => ok s
  | some physical => do
    let option ← if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target
      else ok ndwire.LinkOption.Nothing
    if anycast then do
      let (_, queued) ← discovery.Link.owe_nd lm.mem s
        { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
          source := target, destination := reply.destination, «to» := physical, option := option,
          anycast_at := .At now }
      ok queued
    else do
      let (_, queued) ← discovery.Link.owe_nd lm.mem s
        { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
          source := target, destination := reply.destination, «to» := physical, option := option,
          anycast_at := .Never }
      ok queued

end LinkLayerNdRecv
