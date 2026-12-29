import DhcpEngine.Lemmas.Client.Stage.Recv.Frame
import DhcpEngine.Effect.Client.OutputRoom
import DhcpEngine.Effect.Client.Room

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

theorem filterMap_notSend {B : Type} (ns : List (Output B)) (h : ∀ o ∈ ns, NotSend o) :
    ns.filterMap (fun o => match o with | .Send s => some s | _ => none) = [] := by
  induction ns with
  | nil => rfl
  | cons o ns ih =>
    have ho := h o (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases o with
    | Send s => exact absurd ho id
    | _ => simpa using ih'

section Step

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- Outputs that are not messages to send leave no send in the stage. -/
theorem queue_after (c c₁ : Client B M O Q V W S) (ns : List (Output B))
    (hq : Queued inst OUT c₁.outputs (itemsOf inst c.outputs ++ ns)) (hns : ∀ o ∈ ns, NotSend o) :
    sendsIn inst c c₁ = [] ∧ itemsOf inst c₁.outputs = itemsOf inst c.outputs ++ ns := by
  have hi := itemsOf_of_queued hq
  refine ⟨?_, hi⟩
  unfold sendsIn
  rw [hi, List.drop_left]
  exact filterMap_notSend ns hns

theorem unchecked_le (c : Client B M O Q V W S) : unchecked c ≤ 3 := by
  unfold unchecked
  split
  · omega
  · split <;> omega

/-- `Client.room`: room for six outputs, and in SELECTING for an offer. -/
theorem room_facts (law : DhcpEngineSend.OffersLawful inst) (c : Client B M O Q V W S)
    (hq : Queued inst OUT c.outputs (itemsOf inst c.outputs))
    (h : Client.room asRef cl inst c = ok true) :
    (itemsOf inst c.outputs).length + 6 ≤ OUT ∧ Client.output_room asRef cl inst c = ok true ∧
      (c.phase = .Selecting → c.offer_count.val < (rowsOf inst c.offers).length) := by
  have hb := DhcpEffect.room_true asRef cl inst h
  have hroom := DhcpEffect.output_room_room asRef cl inst hq hb
  refine ⟨hroom, hb, fun hp => ?_⟩
  obtain ⟨rows, -, view, -⟩ := law c.offers
  simpa [rowsOf, view] using DhcpEffect.room_offer asRef cl inst h hp view

/-- What every receive stage starts from: the invariant, a client that is
not stopped and whose pump settled with room for six outputs (so no timer
is due), and a message `Received::new` built. -/
structure Pre (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B) : Prop where
  inv : Inv asRef inst OUT EInst config vals entropy c g T
  stop : c.phase ≠ .Stopped
  lease : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
    (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false)
  cand : ∀ l, c.candidate = some l → rch c.now l.expires = false
  next : c.candidate = none → retryOf c ≠ none → rch c.now c.next_at = false
  room : (itemsOf inst c.outputs).length + 6 ≤ OUT
  built : Built asRef m

theorem Pre.nonempty {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))} {m : Received B}
    (h : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m) : T ≠ [] :=
  fun hT => h.stop (h.inv.start hT).1


end Step

end DhcpClientRecv
