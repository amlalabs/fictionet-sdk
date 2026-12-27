import DhcpEngine.Lemmas.Client.Stage.Choose.Code

/-! # Facts a choice step uses

The limited broadcast address read as a `U32`, and the retransmission
deadline of a step that leaves the waiting phase. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

/-- An address is the limited broadcast address exactly when it is
`BROADCAST`. -/
theorem beq_broadcast (x : U32) :
    (ofU32 x == Dhcp.limitedBroadcast) = decide (x = BROADCAST) := by
  by_cases hx : x = BROADCAST
  · subst hx
    have : ofU32 BROADCAST = Dhcp.limitedBroadcast := DhcpEngineSend.u32Of_broadcast
    simp [this]
  · have : ofU32 x ≠ Dhcp.limitedBroadcast :=
      fun h => hx ((DhcpEngineSend.u32Of_eq_limitedBroadcast x).1 h)
    simp [this, hx]

section Facts

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A step that leaves the waiting phase, sending a request or not, meets
`Dhcp.ClientRetryDeadlineMust`: it comes no later than the deadline the
invariant keeps. -/
theorem retry_leaves {config : ClientConfig} {vals : Slice U8} (entropy : E)
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))}
    (hI : Inv asRef inst EInst config vals entropy c g T) (hT : T ≠ [])
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (hrs : r.s = stateOf asRef inst c g) (hrt : r.e.time = c.now.val)
    (hre : r.e.isRetransmit = false) (hgu : ∀ t, r.e ≠ .giveUp t)
    (hph : r.s'.phase ≠ r.s.phase) :
    Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy (T ++ [(r, st)])) pol (T.map (·.1)) r := by
  unfold Dhcp.ClientRetryDeadlineMust
  cases hctx : Dhcp.clientRetryContext (T.map (·.1)) with
  | none => trivial
  | some v =>
    obtain ⟨start, count, sent⟩ := v
    dsimp only
    intro hw
    have hj := srcOf_jitter_ctx EInst entropy T [(r, st)] T.length le_rfl start count sent
      (by rw [List.take_of_length_le (by simp)]; exact hctx)
    rw [hj]
    obtain ⟨r0, hr0, hs0, -⟩ := last_step asRef inst EInst hI hT
    obtain ⟨-, -, h3⟩ := hI.due r0 (by rw [hr0]; rfl)
    have hnow := h3 (by rw [hs0, ← hrs]; exact hw) start count sent hctx
    rw [hrt]
    refine ⟨hnow, (fun h => by rw [hre] at h; cases h), (fun h => absurd h (hgu _)),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inl hph))))⟩

end Facts

end DhcpClientStart
