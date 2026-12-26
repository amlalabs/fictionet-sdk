import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimers
import LinkLayer.Effect.ReceiveLimit.TimersApply
import LinkLayer.Effect.ReceiveLimit.SolicitedCalls

/-! A Neighbor Solicitation is answered in the same way under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `discovery.Link.solicited` with the receive limit zero in what it returns. -/
def solicitedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (envelope : ndwire.Envelope) (target : U128) (read : ndwire.Read) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.solicited mem self now envelope target read >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.solicited` does not read the receive limit and returns the one it got. -/
theorem solicited_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (envelope : ndwire.Envelope) (target : U128) (read : ndwire.Read) :
    discovery.Link.solicited mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now envelope target read = (solicitedN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now envelope target read >>= fun r => ok (withLimit d r)) := by
  unfold solicitedN
  limit_free_lite [Bool.false_eq_true, discovery.Link.solicited, discovery.Link.reply_link,
    LinkReceiveLimit.foundDuplicate_limit, LinkReceiveLimit.admitSolicited_limit,
    LinkReceiveLimit.apply6_limit, LinkReceiveLimit.oweNd_limit]

theorem solicited_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (envelope : ndwire.Envelope) (target : U128) (read : ndwire.Read) :
    Kept (fun s => discovery.Link.solicited mem s now envelope target read) :=
  kept_of_free (call := fun s => discovery.Link.solicited mem s now envelope target read) (callN := fun s => solicitedN mem s now envelope target read)
    (by rintro ⟨⟩ limit; exact solicited_limit ..)

end ReceiveLimit

/-- The Link's work on a Neighbor Solicitation runs the same on the comparison
Link: the address test, the room made in a full queue, the neighbour learned
and the answer owed. The returned Link keeps the actual limit. -/
theorem unboundedReceive_solicited {before after : ArrayLink} {now : U64} {envelope : ndwire.Envelope} {target : U128} {read : ndwire.Read}
    (run : discovery.Link.solicited Mem before now envelope target read = ok after) :
    discovery.Link.solicited Mem (unboundedReceive before) now envelope target read =
      ok (unboundedReceive after) ∧ after.receive_limit = before.receive_limit :=
  (ReceiveLimit.solicited_kept Mem now envelope target read run).imp_left (· core.num.Usize.MAX)

#print axioms ReceiveLimit.solicited_limit
#print axioms ReceiveLimit.solicited_kept
#print axioms unboundedReceive_solicited

end StackGlue.Poll
