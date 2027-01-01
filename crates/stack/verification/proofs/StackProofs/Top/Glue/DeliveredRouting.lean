import IpLayer.Top.LocalCall
import StackProofs.Effect.Stack.DrainNotice
import StackProofs.Effect.Tx.InsideRun

/-! # What the delivery of a packet of the host's own leaves of the routing, and of what paths take -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {U : Type} {above : Upper U} {upper upper' : U} {now : U64} {packet : Slice U8}
  {host last : StackDifftest.StackHost im}

/-- What is read of the host stays when the arrival keeps it, a refusal keeps it, and so does what a transport learns of a path.
Of a datagram none learns anything. -/
theorem delivered_keeps {α : Type} (read : StackDifftest.StackHost im → α)
    (run : tx.deliver_local_packet above im.mem host upper now packet = ok (last, upper'))
    (kept : ∀ {a taken}, fictionet_layer_ip.Host.arrive_local (StackEffect.Tx.ipMem im) host now packet = ok (a, taken) →
      read taken = read host ∧ ((a = .Done ∨ ∃ protocol d, a = .Up (.Upward (.Transport protocol d))) ∨
        ∀ {h next report}, fictionet_layer_ip.Host.path_too_big_local (StackEffect.Tx.ipMem im) h now report = ok next →
          read next = read h))
    (refused : ∀ {h next why}, fictionet_layer_ip.Host.refused_local (StackEffect.Tx.ipMem im) h now why = ok next →
      read next = read h) :
    read last = read host := by
  unfold tx.deliver_local_packet at run
  obtain ⟨⟨answer, _⟩, arrived, run⟩ := Library.bind_ok_inv run
  obtain ⟨kept, learns⟩ := kept arrived
  simp only [uncurry_apply_pair] at run
  cases answer with
  | Held | Refused | Done => cases Library.ok_inj run; exact kept
  | Up handed =>
    obtain ⟨error, is, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨why, _⟩, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨told, answered, run⟩ := Library.bind_ok_inv run
    replace kept : read told = read host := by
      unfold tx.answer_local_refusal at answered
      cases why with
      | none => cases Library.ok_inj answered; exact kept
      | some => exact (refused answered).trans kept
    cases error with
    | false => cases Library.ok_inj run; exact kept
    | true =>
      simp only [↓reduceIte] at run
      unfold tx.error_taken_local at run
      obtain ⟨⟨lesson, _⟩, -, run⟩ := Library.bind_ok_inv run
      cases lesson with
      | none => cases Library.ok_inj run; exact kept
      | some =>
        obtain ⟨_, learned, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        refine (learns.resolve_left ?_ learned).trans kept
        rintro (done | ⟨_, _, datagram⟩)
        · cases done
        cases datagram
        cases Library.ok_inj is

/-- Only the arrival itself may teach the host a Redirect. -/
theorem delivered_routing (run : tx.deliver_local_packet above im.mem host upper now packet = ok (last, upper'))
    (kept : ∀ {a taken}, fictionet_layer_ip.Host.arrive_local (StackEffect.Tx.ipMem im) host now packet = ok (a, taken) →
      routing taken = routing host) : routing last = routing host :=
  delivered_keeps routing run (fun ran => ⟨kept ran, .inr fun learns => (path_too_big_local_rests learns).routing.resolve_right id⟩)
    fun refused => (refused_local_rests refused).routing.resolve_right id

/-- No datagram for a transport, nor an IPv4 one that IP dropped, teaches what paths take. -/
theorem delivered_paths (run : tx.deliver_local_packet above im.mem host upper now packet = ok (last, upper'))
    (datagram : ∀ {a taken}, fictionet_layer_ip.Host.arrive_local (StackEffect.Tx.ipMem im) host now packet = ok (a, taken) →
      FictionetSpec.Ip.v4Version (IpLayerWire.wire packet.val) = 4 ∧ a = .Done ∨ ∃ protocol d, a = .Up (.Upward (.Transport protocol d))) :
    IpLayerFrontFitting.paths6 last = IpLayerFrontFitting.paths6 host :=
  delivered_keeps IpLayerFrontFitting.paths6 run (fun ran => by
    rcases datagram ran with ⟨four, done⟩ | ⟨protocol, d, up⟩
    · exact ⟨arrive_local_paths4 ran four, .inl (.inl done)⟩
    · exact ⟨arrive_local_paths ran (by rw [up]; nofun), .inl (.inr ⟨protocol, d, up⟩)⟩) refused_local_paths

#print axioms delivered_routing
#print axioms delivered_paths

end StackGlue.Poll
