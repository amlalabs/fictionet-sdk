import SshEngine.Effect.Keys

/-! # Incoming packets and a skipped guess -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

def incoming (first : Option (types.KexInit B)) : types.Msg B N → Option (types.KexInit B)
  | .Kexinit k => first.or (some k)
  | _ => first

theorem incoming_eq (m : types.Msg B N) :
    firstOffer (xs ++ [m]) = incoming (firstOffer xs) m := by
  cases eq : firstOffer xs with
  | none => rw [first_append eq]; cases m <;> rfl
  | some k =>
    rw [first_prefix (List.prefix_append _ _) eq]
    cases m <;> rfl

theorem Seen.skip (h : Seen read peer chosen first s outs) {x : engine.Exchange B N M}
    (cur : s.exchange = some x) (skip : x.skip_next = true) (m : types.Msg B N) :
    Seen read peer chosen (incoming first m) {s with exchange := some {x with skip_next := false}} outs := by
  obtain ⟨_, out, stage⟩ := h
  refine ⟨_, out.frame rfl rfl, ?_⟩
  have current : (view s).exchange = some x := cur
  cases stage with
  | cold _ _ _ _ _ idle | lists _ _ _ _ idle => simp [current] at idle
  | stopped closed safe => exact .stopped closed safe
  | free safe => exact .free safe
  | talking holds talk =>
    cases Option.some.inj (talk.current.symm.trans current)
    cases first with
    | none => exact absurd skip (by simp [(talk.pending rfl).2])
    | some k =>
      have eq : incoming (some k) m = some k := by cases m <;> rfl
      rw [eq]
      exact .talking holds {
        live := talk.live, identified := talk.identified, plain := talk.plain,
        current := rfl, same := talk.same, client := talk.client,
        pending := fun eq => (nomatch eq), strict := talk.strict, keys := talk.keys,
        flight := talk.flight.copy rfl rfl }

theorem frame_other (id : s.identification_sent = true) {m payload seq ext}
    (run : engine.Server.receive_other buf w a s m payload seq ext = ok next) : Frame s next := by
  rw [engine.Server.receive_other] at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_ok_inv run
  rw [engine.Server.queue_inbound] at run
  local_frame run
  exact ⟨by simp [view, id], rfl, rfl⟩

theorem frame_request (id : s.identification_sent = true) {req payload}
    (run : engine.Server.queue_request buf w a s req payload = ok next) : Frame s next := by
  rw [engine.Server.queue_request] at run
  local_frame run
  all_goals exact ⟨by simp [view, id], rfl, rfl⟩

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
  (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)

include hr copies in
theorem Seen.message (h : Seen read peer chosen first s outs) {m payload seq ext}
    (live : s.closed = false) (id : s.identification_sent = true)
    (possible : incoming first m = none ∨ incoming first m = some peer)
    (run : engine.Server.receive_message buf w a s m payload seq ext = ok next) :
    Seen read peer chosen (incoming first m) next outs := by
  cases m <;> rw [engine.Server.receive_message] at run
  case Kexinit k =>
    have matchPeer : incoming first (types.Msg.Kexinit (N := N) k) = some peer :=
      possible.resolve_left (by cases first <;> simp [incoming])
    rw [matchPeer]
    apply h.offer hr copies live id _ run
    intro before
    subst first
    exact Option.some.inj matchPeer
  case Newkeys => exact h.newkeys live run
  case KexdhInit => exact h.method live run
  case Disconnect => exact h.stop run
  case Debug =>
    local_frame run
    all_goals exact h.frame rfl rfl rfl
  case UserauthRequest => exact (frame_request id run).keep h
  all_goals first
    | cases Result.ok.injEq.mp run
      exact h
    | exact (frame_other id run).keep h

include hr copies in
theorem Seen.packet (h : Seen read peer chosen first s outs) {m payload}
    (live : s.closed = false) (id : s.identification_sent = true)
    (possible : incoming first m = none ∨ incoming first m = some peer)
    (run : engine.Server.receive_packet buf w a s m payload = ok next) :
    Seen read peer chosen (incoming first m) next outs := by
  rw [engine.Server.receive_packet] at run
  obtain ⟨i, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨bad, -, run⟩ := bind_ok_inv run
  cases bad with
  | true =>
    apply Seen.disconnect (first := first) _ _ run
    · exact h.frame rfl rfl rfl
    · exact live
  | false =>
    obtain ⟨ei, -, run⟩ := bind_ok_inv run
    have kept : Seen read peer chosen first {s with receive_sequence := i, ext_info := ei} outs :=
      h.frame rfl rfl rfl
    split at run
    · exact kept.message hr copies live id possible run
    · rename_i x cur
      split at run
      · rename_i skip
        cases Result.ok.injEq.mp run
        exact kept.skip cur skip m
      · exact kept.message hr copies live id possible run

end SshEngine.StrictRun
