import DhcpEngine.Lemmas.Client.Stage.Recv.Conf

/-! # A DHCPACK or DHCPNAK: what the client does with it

The *_spec, from an `ok` result, of the steps `Client.input` takes on a
DHCPACK or DHCPNAK: `Client.push`, `Client.vendor_notices` (at most one
notice), `Client.hold_candidate`, `Client.bind_ack`, `Client.restart`,
`Client.expire`, `Client.nak`, `Client.inform_ack`, and the cases of
`Client.accept_ack` and `Client.answer`. Every output they queue is a
notice or an address check, never a message to send. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes ScratchLawful)

namespace DhcpClientRecv

open DhcpClientView

/-- Whether the client is in REBOOTING (`Client.rebooting`). -/
def isRebooting : Phase → Bool
  | .Rebooting => true
  | _ => false

/-- An output that is not a message to send. -/
def NotSend {B : Type} (o : Output B) : Prop :=
  match o with
  | .Send _ => False
  | _ => True

section Ack

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A sum that did not overflow. -/
theorem add_val {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

/-- `Client.push` with room: the output queued. -/
theorem push_frame {c c' : Client B M V D W S OFFERS OUT} {o : Output B}
    (hp : Client.push asRef cl inst c o = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, c' = { c with outputs := q } ∧ QueueProofs.Holds q (xs ++ [o]) := by
  obtain ⟨q, hp', hq'⟩ := DhcpEngineClient.push_spec asRef cl inst c xs hq o hroom
  exact ⟨q, ok_unique hp hp', hq'⟩

/-- `Client.notice` with room: the notice queued. -/
theorem notice_frame {c c' : Client B M V D W S OFFERS OUT} {n : Notice B}
    (hp : Client.notice asRef cl inst c n = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, c' = { c with outputs := q } ∧ QueueProofs.Holds q (xs ++ [.Notice n]) := by
  unfold Client.notice at hp
  exact push_frame asRef cl inst hp hq hroom

/-- Frame result for `Client.vendor_notices`: updates only scratch and queues at
most one non-send notice while preserving message indexing. -/
structure VendorNoticesFrame (c c' : Client B M V D W S OFFERS OUT) (m : Received B)
    (sl : Slice U8) (xs : List (Output B)) where
  scratch : S
  outputs : fictionet_core.queue.Queue (Output B) OUT
  added : List (Output B)
  client_eq : c' = { withScratch c scratch with outputs := outputs }
  queue_holds : QueueProofs.Holds outputs (xs ++ added)
  added_len : added.length ≤ 1
  not_send : ∀ o ∈ added, NotSend o
  indexed : Indexed asRef inst (withScratch c scratch) m sl

/-- `Client.vendor_notices`: at most one notice queued, only the scratch
arena changed besides. -/
theorem vendor_notices_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} (hv : Client.vendor_notices asRef cl inst c m = ok c') {sl : Slice U8}
    (h : Indexed asRef inst c m sl) {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    Nonempty (VendorNoticesFrame asRef inst c c' m sl xs) := by
  unfold Client.vendor_notices at hv
  split at hv
  · rw [Result.ok.injEq] at hv
    subst hv
    exact ⟨{
      scratch := c.arenas.scratch, outputs := c.outputs, added := []
      client_eq := rfl, queue_holds := by simpa using hq, added_len := by simp
      not_send := by simp, indexed := h
    }⟩
  · obtain ⟨⟨b, c1⟩, hp, hv⟩ := bind_eq_ok _ _ _ hv
    rw [uncurry_apply_pair] at hv
    obtain ⟨scr1, rfl, hix1⟩ := parameter_frame asRef cl inst hlaw h hp
    obtain ⟨⟨c2, ok1⟩, hb, hv⟩ := bind_eq_ok _ _ _ hv
    rw [uncurry_apply_pair] at hv
    have hc2 : ∃ scr, c2 = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
      cases b with
      | true =>
        simp only [↓reduceIte] at hb
        obtain ⟨⟨ok2, c3⟩, hr, hb⟩ := bind_eq_ok _ _ _ hb
        rw [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at hb
        obtain ⟨scr3, rfl, hix3⟩ := vendor_recognized_frame asRef cl inst hlaw hix1 hr
        exact ⟨scr3, hb.1.symm, hix3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hb
        exact ⟨scr1, hb.1.symm, hix1⟩
    obtain ⟨scr2, rfl, hix2⟩ := hc2
    cases ok1 with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at hv
      subst hv
      exact ⟨{
        scratch := scr2, outputs := c.outputs, added := []
        client_eq := rfl, queue_holds := by simpa using hq, added_len := by simp
        not_send := by simp, indexed := hix2
      }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hv hq hroom
      exact ⟨{
        scratch := scr2, outputs := q, added := [.Notice .VendorUnavailable]
        client_eq := rfl, queue_holds := hq', added_len := by simp
        not_send := by simp [NotSend], indexed := hix2
      }⟩

/-- `Client.hold_candidate`: the lease held for its address check, and the
check queued. -/
theorem hold_candidate_frame {c c' : Client B M V D W S OFFERS OUT} {l : Lease B}
    (hh : Client.hold_candidate asRef cl inst c l = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, c' = { c with next_at := none, candidate := some l, outputs := q } ∧
      QueueProofs.Holds q (xs ++ [.CheckAddress l.configuration.address]) := by
  unfold Client.hold_candidate at hh
  obtain ⟨q, rfl, hq'⟩ := push_frame asRef cl inst hh hq hroom
  exact ⟨q, rfl, hq'⟩

/-- `Client.bind_ack`: BOUND with the lease, and a notice queued. -/
theorem bind_ack_frame {c c' : Client B M V D W S OFFERS OUT} {l : Lease B}
    (hb : Client.bind_ack asRef cl inst c l = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q n, c' = { c with next_at := none, phase := .Bound, lease := some l, candidate := none, outputs := q } ∧ QueueProofs.Holds q (xs ++ [.Notice n]) := by
  unfold Client.bind_ack at hb
  obtain ⟨conf, -, hb⟩ := bind_eq_ok _ _ _ hb
  obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hb hq hroom
  exact ⟨q, _, rfl, hq'⟩

/-- `Client.restart`: INIT with no lease, offer, choice or check, waiting
to start again; one more draw. -/
theorem restart_frame {c c' : Client B M V D W S OFFERS OUT} {entropy : E} {delay : U64}
    (hr : Client.restart asRef cl inst EInst c entropy delay = ok c') :
    ∃ t e a, c' = { c with next_at := some t, choose_at := none, phase := .Init, entropy_index := e, tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize, lease := none, candidate := none, chosen := none, remembered := none, offers := a } ∧
      e.val = c.entropy_index.val + 1 := by
  unfold Client.restart at hr
  obtain ⟨j, -, hr⟩ := bind_eq_ok _ _ _ hr
  obtain ⟨i, -, hr⟩ := bind_eq_ok _ _ _ hr
  obtain ⟨i1, -, hr⟩ := bind_eq_ok _ _ _ hr
  obtain ⟨i2, -, hr⟩ := bind_eq_ok _ _ _ hr
  obtain ⟨i3, hi3, hr⟩ := bind_eq_ok _ _ _ hr
  have hkv := add_val hi3
  obtain ⟨c1, hcl, hr⟩ := bind_eq_ok _ _ _ hr
  obtain ⟨a, hcl'⟩ := DhcpEngineClient.clear_offers_spec asRef cl inst
    { c with next_at := some i2, phase := Phase.Init, entropy_index := i3, lease := none, candidate := none, chosen := none, remembered := none }
  have hc1 := ok_unique hcl hcl'
  subst hc1
  rw [Result.ok.injEq] at hr
  subst hr
  exact ⟨i2, i3, a, ⟨rfl, by simpa using hkv⟩⟩

/-- `Client.expire`: the address's stop notice queued, then a restart. -/
theorem expire_frame {c c' : Client B M V D W S OFFERS OUT} {entropy : E} {address : U32}
    (he : Client.expire asRef cl inst EInst c entropy address = ok c')
    {xs : List (Output B)} (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, QueueProofs.Holds q (xs ++ [.Notice (.StopAddress address)]) ∧
      Client.restart asRef cl inst EInst { c with previous_address := some address, outputs := q }
        entropy 0#u64 = ok c' := by
  unfold Client.expire at he
  obtain ⟨c1, hn, he⟩ := bind_eq_ok _ _ _ he
  obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hn hq hroom
  exact ⟨q, hq', he⟩

/-- `Client.nak`: in REBOOTING the remembered address is refused for good,
the address in use is stopped (a notice), then a restart. -/
theorem nak_frame {c c' : Client B M V D W S OFFERS OUT} {entropy : E}
    (hn : Client.nak asRef cl inst EInst c entropy = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q ns, QueueProofs.Holds q (xs ++ ns) ∧ ns.length ≤ 1 ∧ (∀ o ∈ ns, NotSend o) ∧
      Client.restart asRef cl inst EInst
        { c with reboot_rejected := (c.reboot_rejected || isRebooting c.phase), previous_address := c.lease.map (·.configuration.address), outputs := q }
        entropy 0#u64 = ok c' := by
  unfold Client.nak at hn
  obtain ⟨b, hb, hn⟩ := bind_eq_ok _ _ _ hn
  have hb' : b = isRebooting c.phase := by
    unfold Client.rebooting at hb
    cases hp : c.phase <;> rw [hp] at hb <;> exact (Eq.mp Result.ok.injEq hb).symm
  subst hb'
  obtain ⟨⟨o, address⟩, hl, hn⟩ := bind_eq_ok _ _ _ hn
  rw [uncurry_apply_pair] at hn
  cases hlease : c.lease with
  | none =>
    rw [hlease, Result.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨c1, hc1, hn⟩ := bind_eq_ok _ _ _ hn
    rw [Result.ok.injEq] at hc1
    subst hc1
    refine ⟨c.outputs, [], by simpa using hq, ⟨by simp, by simp, ?_⟩⟩
    exact hn
  | some l =>
    rw [hlease, Result.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨c1, hc1, hn⟩ := bind_eq_ok _ _ _ hn
    dsimp only at hc1
    obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hc1 hq hroom
    refine ⟨q, [.Notice (.StopAddress l.configuration.address)], hq', ⟨by simp, by simp [NotSend], ?_⟩⟩
    exact hn

/-- Frame result for `Client.inform_ack`: moves to `Informed`, queues at most
two non-send notices, and preserves message indexing. -/
structure InformAckFrame (c c' : Client B M V D W S OFFERS OUT) (m : Received B)
    (sl : Slice U8) (xs : List (Output B)) where
  scratch : S
  outputs : fictionet_core.queue.Queue (Output B) OUT
  added : List (Output B)
  client_eq : c' = { withScratch c scratch with next_at := none, phase := .Informed, outputs := outputs }
  queue_holds : QueueProofs.Holds outputs (xs ++ added)
  added_len : added.length ≤ 2
  not_send : ∀ o ∈ added, NotSend o
  indexed : Indexed asRef inst (withScratch c scratch) m sl

/-- `Client.inform_ack`: INFORMED, with at most one vendor notice and the
configuration notice queued. -/
theorem inform_ack_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} (hi : Client.inform_ack asRef cl inst c m = ok c') {sl : Slice U8}
    (h : Indexed asRef inst c m sl) {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length + 2 ≤ OUT.val) :
    Nonempty (InformAckFrame asRef inst c c' m sl xs) := by
  unfold Client.inform_ack at hi
  obtain ⟨c1, hv, hi⟩ := bind_eq_ok _ _ _ hi
  obtain ⟨rv⟩ :=
    vendor_notices_frame asRef cl inst hlaw hv (h.congr asRef inst rfl rfl) hq (by omega)
  have hc1 := rv.client_eq
  rw [hc1] at hi
  have hq1 := rv.queue_holds
  have hn1 := rv.added_len
  have hs1 := rv.not_send
  have hix1 := rv.indexed
  obtain ⟨⟨o, address⟩, ha, hi⟩ := bind_eq_ok _ _ _ hi
  rw [uncurry_apply_pair] at hi
  have ho : o = c.inform_address := by
    cases hia : c.inform_address with
    | none =>
      simp only [hia] at ha
      rw [Result.ok.injEq, Prod.mk.injEq] at ha
      exact ha.1.symm
    | some a =>
      simp only [hia] at ha
      rw [Result.ok.injEq, Prod.mk.injEq] at ha
      exact ha.1.symm
  subst ho
  obtain ⟨⟨conf, c2⟩, hcf, hi⟩ := bind_eq_ok _ _ _ hi
  rw [uncurry_apply_pair] at hi
  obtain ⟨-, scr2, rfl, hix2⟩ := configure_frame asRef cl inst hlaw hcf
    (hix1.congr asRef inst rfl rfl)
  obtain ⟨q2, rfl, hq2⟩ := notice_frame asRef cl inst hi hq1 (by simp at hn1 ⊢; omega)
  exact ⟨{
    scratch := scr2
    outputs := q2
    added := rv.added ++ [.Notice (.Initialized conf)]
    client_eq := rfl
    queue_holds := by simpa using hq2
    added_len := by simp; omega
    not_send := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hs1 x hx
      · trivial
    indexed := hix2.congr asRef inst rfl rfl
  }⟩

end Ack

end DhcpClientRecv
