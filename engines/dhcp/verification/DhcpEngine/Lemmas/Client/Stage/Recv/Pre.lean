import DhcpEngine.Lemmas.Client.Stage.Recv.Frame

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

theorem take_set_succ {α : Type} : ∀ (l : List α) (n : Nat) (x : α), n < l.length →
    (l.set n x).take (n + 1) = l.take n ++ [x]
  | _ :: _, 0, _, _ => rfl
  | a :: l, n + 1, x, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
    rw [take_set_succ l n x (by simp at h; omega)]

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

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- Outputs that are not messages to send leave no send in the stage. -/
theorem queue_after (c c₁ : Client B M V D W S OFFERS OUT) (ns : List (Output B))
    (hq : QueueProofs.Holds c₁.outputs (itemsOf c.outputs ++ ns)) (hns : ∀ o ∈ ns, NotSend o) :
    sendsIn c c₁ = [] ∧ itemsOf c₁.outputs = itemsOf c.outputs ++ ns := by
  have hi := items_of_holds c₁.outputs _ hq
  refine ⟨?_, hi⟩
  unfold sendsIn
  rw [hi, List.drop_left]
  exact filterMap_notSend ns hns

theorem unchecked_le (c : Client B M V D W S OFFERS OUT) : unchecked c ≤ 3 := by
  unfold unchecked
  split
  · omega
  · split <;> omega

/-- `Client.room`: room for six outputs, and in SELECTING for an offer. -/
theorem room_facts (c : Client B M V D W S OFFERS OUT) (hq : QueueProofs.Holds c.outputs (itemsOf c.outputs))
    (h : Client.room asRef cl inst c = ok true) :
    (itemsOf c.outputs).length + 6 ≤ OUT.val ∧ Client.output_room asRef cl inst c = ok true ∧
      (c.phase = .Selecting → c.offer_count.val < OFFERS.val) := by
  unfold Client.room at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    have hor := hb
    unfold Client.output_room at hb
    by_cases hge : OUT ≥ 6#usize
    · simp only [hge, ↓reduceIte] at hb
      obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec c.outputs _ hq
      rw [hn, bind_ok] at hb
      obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize) (by scalar_tac))
      rw [hr, bind_ok] at hb
      have hle : n ≤ r := by simpa using hb
      have hle' := (UScalar.le_equiv _ _).1 hle
      have h6 : (6#usize).val = 6 := rfl
      have hge' := (UScalar.le_equiv _ _).1 hge
      refine ⟨by omega, hor, fun hp => ?_⟩
      rw [hp] at h
      have := (UScalar.lt_equiv _ _).1 (by simpa using h)
      exact this
    · simp [hge] at hb

/-- What every receive stage starts from: the invariant, a client that is
not stopped and whose pump settled with room for six outputs (so no timer
is due), and a message `Received::new` built. -/
structure Pre (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B) : Prop where
  inv : Inv asRef inst EInst config vals entropy c g T
  stop : c.phase ≠ .Stopped
  lease : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
    (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false)
  cand : ∀ l, c.candidate = some l → rch c.now l.expires = false
  next : c.candidate = none → retryOf c ≠ none → rch c.now c.next_at = false
  room : (itemsOf c.outputs).length + 6 ≤ OUT.val
  built : Built asRef m

theorem Pre.nonempty {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))} {m : Received B}
    (h : Pre asRef inst EInst config vals entropy c g T m) : T ≠ [] :=
  fun hT => h.stop (h.inv.start hT).1


end Step

end DhcpClientRecv
