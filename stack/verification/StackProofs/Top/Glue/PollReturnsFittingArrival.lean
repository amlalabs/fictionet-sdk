import StackProofs.Top.Glue.PollReturnsLimitArp
import StackProofs.Top.Glue.PollReturnsLimitDiscovery
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollReturnsSteps

/-! # A frame within the receive limit is taken as without one

Link reads the limit once, before it decodes the frame. The relations of Link are over the
Link without a limit, so this is how a received frame returns on the Link the stack holds. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll

namespace ReceiveLimit

/-- `Link.client` with the receive limit zero in what it returns. -/
def clientN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (from_ : Array U8 6#usize) (kind : U16) (cast : fictionet_interface_packets.LinkCast)
    (data : Slice U8) : Result (layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device ×
    Link M A N O N6 R6 D6 Ow OU) :=
  Link.client mem self from_ kind cast data >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.client` does not read the receive limit and returns the one it got. -/
theorem client_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (from_ : Array U8 6#usize) (kind : U16) (cast : fictionet_interface_packets.LinkCast)
    (data : Slice U8) :
    Link.client mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) from_ kind cast data =
      (clientN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) from_ kind cast data >>=
        fun r => ok (limitSnd d r)) := by
  unfold clientN
  limit_free_lite [Link.client, arpFrame_limit, discovery_limit]

theorem client_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (from_ : Array U8 6#usize) (kind : U16) (cast : fictionet_interface_packets.LinkCast) (data : Slice U8) :
    KeptBy limitSnd (fun s => Link.client mem s from_ kind cast data) := by
  exact keptBy_of_free (call := fun s => Link.client mem s from_ kind cast data)
    (callN := fun s => clientN mem s from_ kind cast data)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact client_limit ..)

end ReceiveLimit

open ReceiveLimit LinkEffect LinkLayerState

private theorem arrive_short_at {before after : ArrayLink} {bytes : Slice U8} {answer} (limit : Usize)
    (run : Link.arrive_short Mem before bytes = ok (answer, after)) :
    Link.arrive_short Mem (withLimit limit before) bytes = ok (answer, withLimit limit after) := by
  unfold Link.arrive_short at run ⊢
  rw [show (withLimit limit before).address = before.address from rfl]
  obtain ⟨_, complete, run⟩ := Library.bind_ok_inv run
  rw [complete, Std.bind_ok]
  split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
  · iterate 6
      obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
      rw [read, Std.bind_ok]
    split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      rfl
    · iterate 15
        obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
        rw [read, Std.bind_ok]
      split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        rfl
      · obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
        rw [read, Std.bind_ok]
        exact (client_kept Mem _ _ _ _ run).1 limit
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    rfl

private theorem arrive_eth_at {link : ArrayLink} {frame : fictionet_interface_frames.Wire (Slice U8)} {answer out}
    (limit : Usize) (run : ArriveEth Mem link frame (answer, out)) :
    ArriveEth Mem (withLimit limit link) frame (answer, withLimit limit out) := by
  cases run with
  | decodeErr dec => exact .decodeErr dec
  | tagged dec tag => exact .tagged dec tag
  | otherUnicast dec untagged cast other => exact .otherUnicast dec untagged cast other
  | llc dec untagged cast different accepted payload => exact .llc dec untagged cast different accepted payload
  | client dec untagged cast different accepted payload read ran =>
    exact .client dec untagged cast different accepted payload read ((client_kept Mem _ _ _ _ ran).1 limit)

theorem fitting_arrival_returns : FittingArrivalReturns := by
  intro link out now frame answer fits run
  have fitsNow : ¬ Slice.len frame > link.receive_limit := Nat.not_lt_of_ge fits
  have fitsMax : ¬ Slice.len frame > (unboundedReceive link).receive_limit := slice_len_not_gt_max frame
  have advanced : ∀ {now after}, Link.advance Mem { unboundedReceive link with medium := .Ethernet } now = ok after →
      Link.advance Mem { link with medium := .Ethernet } now = ok (withLimit link.receive_limit after) := by
    intro now after run
    rw [advance_eq] at run ⊢
    rw [← Library.ok_inj run]
    rfl
  have native := (arrive_effect Mem (unboundedReceive link) now { bytes := frame } _).mp run
  suffices ∃ out', ArriveRun Mem link now { bytes := frame } (answer, out') by
    obtain ⟨out', ran⟩ := this
    exact ⟨out', (arrive_effect Mem link now { bytes := frame } _).mpr ran⟩
  cases native with
  | overLimitIp _ _ over => exact (fitsMax over).elim
  | overLimitEth _ _ _ over => exact (fitsMax over).elim
  | ip time medium _ ip => exact ⟨_, .ip time medium fitsNow ip⟩
  | fast4 time medium step _ fast read => exact ⟨_, .fast4 time medium (advanced step) fitsNow fast read⟩
  | short time medium step _ fast short ran =>
    exact ⟨_, .short time medium (advanced step) fitsNow fast short
      (arrive_short_at link.receive_limit ran)⟩
  | eth time medium step _ ran fast long =>
    exact ⟨_, .eth time medium (advanced step) fitsNow (arrive_eth_at link.receive_limit ran) fast long⟩

#print axioms fitting_arrival_returns

end StackGlue.Poll
