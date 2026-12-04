import DhcpEngine.Lemmas.Client.Stage.GiveUp.Code
import DhcpEngine.Lemmas.Client.Run.Top

/-! # Steps that send nothing

The run-level facts of a step that queues no message (only notices): no
datagram, the ghost fields kept, the last picked 'xid' kept, and the link to
the step before. For a step that ends an exchange at its retransmission
moment (a give-up), `Dhcp.ClientRetryDeadlineMust` from the invariant. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

/-- A step that sends nothing and starts nothing keeps the last 'xid'. -/
theorem lastXid_quiet (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (ho : r.out = []) (hs : r.e.isStart = false) :
    Dhcp.lastXid (pre ++ [r]) = Dhcp.lastXid pre := by
  rw [lastXid_append, ho, hs]; rfl

section Quiet

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A stage that queued a notice queued no message. -/
theorem sendsIn_notice (c c₁ : Client B M V D W S OFFERS OUT) (q) (n : Notice B)
    (hq : QueueProofs.Holds q (itemsOf c.outputs ++ [.Notice n])) (ho : c₁.outputs = q) :
    sendsIn c c₁ = [] := by
  unfold sendsIn
  rw [ho, itemsOf_of_holds q _ hq]
  simp

/-- A started client has a run. -/
theorem run_nonempty {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))}
    (hI : Inv asRef inst EInst config vals entropy c g T) (hp : c.phase ≠ .Stopped) : T ≠ [] :=
  fun h => hp (hI.start h).1

/-- The last step of the run so far ends where the client is. -/
theorem last_step {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))}
    (hI : Inv asRef inst EInst config vals entropy c g T) (hT : T ≠ []) :
    ∃ r0, (T.map (·.1)).getLast? = some r0 ∧ r0.s' = stateOf asRef inst c g ∧
      r0.e.time ≤ c.now.val := by
  cases hl : (T.map (·.1)).getLast? with
  | none =>
    exfalso
    rw [List.getLast?_eq_none_iff, List.map_eq_nil_iff] at hl
    exact hT hl
  | some r0 =>
    obtain ⟨h1, h2⟩ := hI.last_state r0 (by rw [hl]; rfl)
    exact ⟨r0, rfl, h1, h2⟩

/-- The link of a step from the client's state with no lease, at the
client's clock, to the step before. -/
theorem link_no_lease {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))}
    (hI : Inv asRef inst EInst config vals entropy c g T) (r : Dhcp.ClientRunStep)
    (hrs : r.s = stateOf asRef inst c g) (hrl : r.s.lease = none) (hrt : r.e.time = c.now.val) :
    ∀ j (hj : j < T.length), j + 1 = T.length →
      T[j].1.s' = r.s ∧ Dhcp.ClientDeadlineMust T[j].1.e.time r ∧ T[j].1.e.time ≤ r.e.time := by
  intro j hj hji
  have hlj : (T.map (·.1)).getLast? = some T[j].1 := by
    rw [List.getLast?_eq_getElem?, List.length_map]
    rw [show T.length - 1 = j by omega]
    simp [hj]
  obtain ⟨hs', hte⟩ := hI.last_state T[j].1 (by rw [hlj]; rfl)
  refine ⟨by rw [hs', hrs], (fun l hl' => by rw [hrl] at hl'; cases hl'), by rw [hrt]; exact hte⟩

/-- A step that ends an exchange at its retransmission moment meets
`Dhcp.ClientRetryDeadlineMust`: it comes at the deadline the invariant
keeps, and the client no longer waits. -/
theorem retry_at_moment {config : ClientConfig} {vals : Slice U8} (entropy : E)
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))}
    (hI : Inv asRef inst EInst config vals entropy c g T) (hT : T ≠ [])
    (hnext : ∃ x, c.next_at = some x ∧ x.val ≤ c.now.val)
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (hrs : r.s = stateOf asRef inst c g) (hre : r.e = .giveUp c.now.val)
    (hrs' : r.s'.retryWaiting = false) :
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
    obtain ⟨-, -, tn, ⟨htn, htnv⟩⟩ := hI.retry start count sent hctx
    obtain ⟨x, hx, hxle⟩ := hnext
    rw [hx, Option.some.injEq] at htn
    subst htn
    obtain ⟨r0, hr0, hs0, -⟩ := last_step asRef inst EInst hI hT
    obtain ⟨-, -, h3⟩ := hI.due r0 (by rw [hr0]; rfl)
    have hnow := h3 (by rw [hs0, ← hrs]; exact hw) start count sent hctx
    rw [hre]
    refine ⟨hnow, (fun h => by cases h), (fun _ => by rw [← htnv]; exact hxle),
      (fun _ => Or.inr (Or.inr (Or.inl hrs')))⟩

end Quiet

end DhcpClientStart
