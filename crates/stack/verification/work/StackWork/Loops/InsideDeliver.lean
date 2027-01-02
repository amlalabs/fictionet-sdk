import FictionetStackCounted.tx_deliver_local_packet
import IpWork.InsideCalls
import IpWork.InsideHanded
import StackProofs.Effect.Stack.DrainNotice

/-! # Work of handing a packet to the host that sent it

The host takes it, the upper layer is told, and what the upper layer refuses is refused inside the host. A call of the upper layer
counts one step, as in every counted twin of the stack. -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip.Counted StackDifftest

set_option autoImplicit false

namespace fictionet_stack.Counted

variable {im : IpMemory} {U : Type _} (UpperInst : Upper U)

/-- What the upper layer refuses is no longer than what it was handed. -/
def RefusesNoMore : Prop :=
  ∀ {upper after : U} {now : U64} {handed why}, UpperInst.arrive upper now handed = ok (some why, after) →
    refusalInputLength why ≤ refusalInputLength (.Neither handed)

/-- One packet of at most `n` octets, for a host with the sizes of `host`. -/
noncomputable def tx.deliverInsideBound (host : StackHost im) (n : Nat) : Nat :=
  20 + Host.arriveLocalBound host n host.icmp.count.val + is_error.cost + Host.refusedLocalBound host n host.icmp.count.val +
    Host.pathTooBigLocalWork

variable {UpperInst} (refuses : RefusesNoMore UpperInst) (host : StackHost im) (upper : U) (now : U64) (packet : Slice U8)
include refuses

theorem tx.deliver_local_packet_work {n : Nat} (fits : packet.length ≤ n)
    (waits : icmp.Icmp.Waits (StackEffect.stackMem im) host.icmp) :
    Bounded (tx.deliver_local_packet UpperInst im.mem host upper now packet) (tx.deliverInsideBound host n) := by
  have arrive := Host.arrive_local_work now waits packet fits waits.fits
  have refuse {handed why} {told : U} {next : StackHost im} {cost : Nat}
      (arrived : (Host.arrive_local (StackEffect.stackMem im) host now packet).run = ok ((.Up handed, next), cost))
      (refused : UpperInst.arrive upper now handed = ok (some why, told)) :
      Bounded (Host.refused_local (StackEffect.stackMem im) next now why) (Host.refusedLocalBound host n host.icmp.count.val) :=
    have kept := Host.arrive_local_kept arrived
    have still := kept.waits waits
    kept.refusedLocalBound ▸ Host.refused_local_work now still why
      ((refuses refused).trans ((Host.arrive_local_length arrived).trans fits)) (kept.queue.count ▸ still.fits)
  unfold tx.deliver_local_packet tx.answer_local_refusal tx.error_taken_local tx.deliverInsideBound
  bound_done_split

omit refuses in
/-- It makes the host owe two more messages at most: an answer, or an error, for the packet and one for what the upper layer refuses. -/
theorem tx.deliver_local_packet_kept {after : StackHost im × U} {cost : Nat}
    (h : (tx.deliver_local_packet UpperInst im.mem host upper now packet).run = ok (after, cost)) : 
    HostKept (StackEffect.stackMem im) 2 host after.1 := by
  have answered {next last : StackHost im} {refusal cost}
      (run : (tx.answer_local_refusal im.mem next now refusal).run = ok (last, cost)) :
      HostKept (StackEffect.stackMem im) 1 next last := by
    unfold tx.answer_local_refusal at run
    run_walk run
    · rw [(Counted.run_pure_value_ok run).1]; exact .mono .refl (Nat.zero_le _)
    · exact Host.refused_local_kept run
  unfold tx.deliver_local_packet tx.error_taken_local at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_value_ok h).1]
    first
    | exact (Host.arrive_local_kept (by assumption)).mono (Nat.le_succ _)
    | exact (Host.arrive_local_kept (by assumption)).trans (answered (by assumption))
    | exact ((Host.arrive_local_kept (by assumption)).trans (answered (by assumption))).trans
        (Host.path_too_big_local_kept (by assumption))

end fictionet_stack.Counted
