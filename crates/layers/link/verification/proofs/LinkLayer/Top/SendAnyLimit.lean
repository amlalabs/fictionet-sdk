import LinkLayer.Effect.ReceiveLimit.EgressEmit
import LinkLayer.Effect.ReceiveLimit.EgressHeader
import LinkLayer.Effect.ReceiveLimit.EgressPrepare
import LinkLayer.Effect.ReceiveLimit.EgressRefused
import LinkLayer.Effect.ReceiveLimit.EgressResolving
import LinkLayer.Effect.ReceiveLimit.EgressWake
import LinkLayer.Effect.ReceiveLimit.EgressWantRetry
import LinkLayer.Effect.ReceiveLimit.EgressWrap
import LinkLayer.Effect.ReceiveLimit.EgressWrapCalls
import LinkLayer.Effect.ReceiveLimit.TakesKnown
import LinkLayer.Top.ReceiveLimit

/-! # The calls that send do not read the receive limit

With another limit set such a call answers the same, and leaves what setting that limit after it makes (`limited`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkReceiveLimit
open fictionet_layer_link.Link
open fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal
open fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple (refused)

set_option autoImplicit false

namespace LinkLayerTop

-- These proofs, inside Link, compare `limited` with the written-out link.
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory} (s : lm.State) (limit : Usize) (now : U64)
  (request : fictionet_interface_packets.Frame U32) (out : Slice U8)

/-- `call` runs `free` on a link with no limit, then puts its own limit back with `put`. -/
private theorem any_limit {β : Type} (put : Usize → β → β) (call free : lm.State → Result β)
    (over : ∀ d e answer, put d (put e answer) = put d answer)
    (own : ∀ s d, call (withLimit d s) = (free (withLimit 0#usize s) >>= fun answer => ok (put d answer))) :
    call (limited limit s) = (call s >>= fun answer => ok (put limit answer)) := by
  have here : call s = _ := own s s.receive_limit
  rw [here]
  refine (own s limit).trans ?_
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok, over]

theorem prepare_any_limit :
    prepare lm.mem (limited limit s) now = (prepare lm.mem s now >>= fun r => ok (r.1, limited limit r.2)) :=
  any_limit s limit limitSnd (fun s => prepare lm.mem s now) (fun s => prepareN lm.mem s now) (fun _ _ _ => rfl)
    fun s _ => by cases s; exact prepare_limit ..

theorem emit_any_limit :
    emit lm.mem (limited limit s) now out = (emit lm.mem s now out >>= fun r => ok (limited limit r.1, r.2)) :=
  any_limit s limit limitFst (fun s => emit lm.mem s now out) (fun s => emitN lm.mem s now out) (fun _ _ _ => rfl)
    fun s _ => by cases s; exact emit_limit ..

theorem header_any_limit :
    header lm.mem (limited limit s) request = (header lm.mem s request >>= fun r => ok (r.1, limited limit r.2)) :=
  any_limit s limit limitSnd (fun s => header lm.mem s request) (fun s => headerN lm.mem s request) (fun _ _ _ => rfl)
    fun s _ => by cases s; exact header_limit ..

theorem send_to_any_limit :
    send_to lm.mem (limited limit s) request = (send_to lm.mem s request >>= fun r => ok (r.1, limited limit r.2)) :=
  any_limit s limit limitSnd (fun s => send_to lm.mem s request) (fun s => sendToN lm.mem s request) (fun _ _ _ => rfl)
    fun s _ => by cases s; exact sendTo_limit ..

theorem wrap_any_limit :
    wrap lm.mem (limited limit s) now request out = (wrap lm.mem s now request out >>= fun r => ok (limited limit r.1, r.2)) :=
  any_limit s limit limitFst (fun s => wrap lm.mem s now request out) (fun s => wrapN lm.mem s now request out)
    (fun _ _ _ => rfl) fun s _ => by cases s; exact wrap_limit ..

theorem wrap_resolved_any_limit (mac : Std.Array U8 6#usize) :
    wrap_resolved lm.mem (limited limit s) now request mac out =
      (wrap_resolved lm.mem s now request mac out >>= fun r => ok (limited limit r.1, r.2)) :=
  any_limit s limit limitFst (fun s => wrap_resolved lm.mem s now request mac out)
    (fun s => wrapResolvedN lm.mem s now request mac out) (fun _ _ _ => rfl) fun s _ => by cases s; exact wrapResolved_limit ..

theorem want_any_limit :
    want lm.mem (limited limit s) now request = (want lm.mem s now request >>= fun r => ok (limited limit r)) :=
  any_limit s limit withLimit (fun s => want lm.mem s now request) (fun s => wantN lm.mem s now request) (fun _ _ _ => rfl)
    fun s _ => by cases s; exact want_limit ..

theorem want_retry_any_limit :
    want_retry lm.mem (limited limit s) now request =
      (want_retry lm.mem s now request >>= fun r => ok (r.1, limited limit r.2)) :=
  any_limit s limit limitSnd (fun s => want_retry lm.mem s now request) (fun s => wantRetryN lm.mem s now request)
    (fun _ _ _ => rfl) fun s _ => by cases s; exact wantRetry_limit ..

theorem resolving_v6_any_limit :
    resolving_v6 lm.mem (limited limit s) request = (resolving_v6 lm.mem s request >>= fun r => ok (r.1, limited limit r.2)) :=
  any_limit s limit limitSnd (fun s => resolving_v6 lm.mem s request) (fun s => resolvingV6N lm.mem s request)
    (fun _ _ _ => rfl) fun s _ => by cases s; exact resolvingV6_limit ..

theorem refused_any_limit (why : fictionet_interface_packets.Taken) :
    refused lm.mem (limited limit s) now why = (refused lm.mem s now why >>= fun r => ok (limited limit r)) :=
  any_limit s limit withLimit (fun s => refused lm.mem s now why) (fun s => refusedN lm.mem s now why) (fun _ _ _ => rfl)
    fun s _ => by cases s; exact refused_limit ..

theorem advance_any_limit :
    advance lm.mem (limited limit s) now = (advance lm.mem s now >>= fun r => ok (limited limit r)) := by
  rw [LinkEffect.advance_eq, LinkEffect.advance_eq, bind_tc_eq, Std.bind_ok]
  rfl

theorem wake_any_limit : wake lm.mem (limited limit s) = wake lm.mem s := wake_same lm.mem s limit

theorem takes_known_any_limit (hop : fictionet_core.addresses.Address) :
    takes_known lm.mem (limited limit s) hop = takes_known lm.mem s hop := takes_known_same lm.mem s limit hop

end LinkLayerTop
