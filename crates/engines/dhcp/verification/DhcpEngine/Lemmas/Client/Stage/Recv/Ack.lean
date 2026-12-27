import DhcpEngine.Lemmas.Client.Stage.Recv.Conf
import DhcpEngine.Effect.Client.Notice
import DhcpEngine.Effect.Client.Expire
import DhcpEngine.Effect.Client.VendorNotices
import DhcpEngine.Effect.Client.HoldCandidate
import DhcpEngine.Effect.Client.BindAck
import DhcpEngine.Effect.Client.Rebooting
import DhcpEngine.Effect.Client.Nak
import DhcpEngine.Effect.Client.InformAck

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
  rw [DhcpEffect.notice_eq] at hp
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
  cases (DhcpEffect.vendor_notices_effect asRef cl inst c c' m).mp hv with
  | no_class _ =>
    exact ⟨{
      scratch := c.arenas.scratch, outputs := c.outputs, added := []
      client_eq := rfl, queue_holds := by simpa using hq, added_len := by simp
      not_send := by simp, indexed := h
    }⟩
  | recognized _ hp hr =>
    obtain ⟨scr1, rfl, hix1⟩ := parameter_frame asRef cl inst hlaw h hp
    obtain ⟨scr2, rfl, hix2⟩ := vendor_recognized_frame asRef cl inst hlaw hix1 hr
    exact ⟨{
      scratch := scr2, outputs := c.outputs, added := []
      client_eq := rfl, queue_holds := by simpa using hq, added_len := by simp
      not_send := by simp, indexed := hix2
    }⟩
  | unrecognized _ hp hr hn =>
    obtain ⟨scr1, rfl, hix1⟩ := parameter_frame asRef cl inst hlaw h hp
    obtain ⟨scr2, rfl, hix2⟩ := vendor_recognized_frame asRef cl inst hlaw hix1 hr
    obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hn hq hroom
    exact ⟨{
      scratch := scr2, outputs := q, added := [.Notice .VendorUnavailable]
      client_eq := rfl, queue_holds := hq', added_len := by simp
      not_send := by simp [NotSend], indexed := hix2
    }⟩
  | absent _ hp hn =>
    obtain ⟨scr1, rfl, hix1⟩ := parameter_frame asRef cl inst hlaw h hp
    obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hn hq hroom
    exact ⟨{
      scratch := scr1, outputs := q, added := [.Notice .VendorUnavailable]
      client_eq := rfl, queue_holds := hq', added_len := by simp
      not_send := by simp [NotSend], indexed := hix1
    }⟩

/-- `Client.hold_candidate`: the lease held for its address check, and the
check queued. -/
theorem hold_candidate_frame {c c' : Client B M V D W S OFFERS OUT} {l : Lease B}
    (hh : Client.hold_candidate asRef cl inst c l = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, c' = { c with next_at := none, candidate := some l, outputs := q } ∧
      QueueProofs.Holds q (xs ++ [.CheckAddress l.configuration.address]) := by
  rw [DhcpEffect.hold_candidate_eq] at hh
  obtain ⟨q, rfl, hq'⟩ := push_frame asRef cl inst hh hq hroom
  exact ⟨q, rfl, hq'⟩

/-- `Client.bind_ack`: BOUND with the lease, and a notice queued. -/
theorem bind_ack_frame {c c' : Client B M V D W S OFFERS OUT} {l : Lease B}
    (hb : Client.bind_ack asRef cl inst c l = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q n, c' = { c with next_at := none, phase := .Bound, lease := some l, candidate := none, outputs := q } ∧ QueueProofs.Holds q (xs ++ [.Notice n]) := by
  cases (DhcpEffect.bind_ack_effect asRef cl inst c c' l).mp hb with
  | run _ hn =>
    obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hn hq hroom
    exact ⟨q, _, rfl, hq'⟩

/-- `Client.restart`: INIT with no lease, offer, choice or check, waiting
to start again; one more draw. -/
theorem restart_frame {c c' : Client B M V D W S OFFERS OUT} {entropy : E} {delay : U64}
    (hr : Client.restart asRef cl inst EInst c entropy delay = ok c') :
    ∃ t e a, c' = { c with next_at := some t, choose_at := none, phase := .Init, entropy_index := e, tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize, lease := none, candidate := none, chosen := none, remembered := none, offers := a } ∧
      e.val = c.entropy_index.val + 1 := by
  cases (DhcpEffect.restart_effect asRef cl inst EInst c entropy delay c').mp hr with
  | @run j at_ index cleared hj fits hat hidx hc =>
    have ha := DhcpEngineSend.clear_offers_eq asRef cl inst { c with
      next_at := some at_, phase := Phase.Init, entropy_index := index,
      lease := none, candidate := none, chosen := none, remembered := none }
    generalize Array.repeat OFFERS none = a at ha
    rw [ha] at hc
    obtain rfl := DhcpEffect.ok_inj hc
    exact ⟨at_, index, a, ⟨rfl, hidx⟩⟩

/-- `Client.expire`: the address's stop notice queued, then a restart. -/
theorem expire_frame {c c' : Client B M V D W S OFFERS OUT} {entropy : E} {address : U32}
    (he : Client.expire asRef cl inst EInst c entropy address = ok c')
    {xs : List (Output B)} (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, QueueProofs.Holds q (xs ++ [.Notice (.StopAddress address)]) ∧
      Client.restart asRef cl inst EInst { c with previous_address := some address, outputs := q }
        entropy 0#u64 = ok c' := by
  obtain ⟨c1, hn, he⟩ :=
    (DhcpEffect.expire_effect asRef cl inst EInst _ _ _ _).mp he
  obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hn hq hroom
  exact ⟨q, hq', he⟩

/-- `Client.nak`: in REBOOTING the remembered address is refused for good,
the address in use is stopped (a notice), then a restart with `nak_backoff_ms`
and updated `nak_backoff_ms`. -/
theorem nak_frame {c c' : Client B M V D W S OFFERS OUT} {entropy : E}
    (hn : Client.nak asRef cl inst EInst c entropy = ok c') {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q ns c₂ nb, QueueProofs.Holds q (xs ++ ns) ∧ ns.length ≤ 1 ∧ (∀ o ∈ ns, NotSend o) ∧
      Client.restart asRef cl inst EInst
        { c with reboot_rejected := (c.reboot_rejected || isRebooting c.phase),
                 previous_address := (c.lease.map (·.configuration.address)).or c.previous_address,
                 outputs := q }
        entropy c.nak_backoff_ms = ok c₂ ∧
      c' = { c₂ with nak_backoff_ms := nb } := by
  have hrun := (DhcpEffect.nak_effect asRef cl inst EInst c c' entropy).mp hn
  clear hn
  match hrun with
  | .quiet (rebooting := hb) (lease := _) (restart := hr) =>
    rw [DhcpEffect.rebooting_eq, Result.ok.injEq] at hb
    subst hb
    exact ⟨c.outputs, [], _, _, by simpa using hq, ⟨by simp, by simp, hr, rfl⟩⟩
  | .stopped (l := l) (rebooting := hb) (lease := _) (notice := hnot) (restart := hr) =>
    rw [DhcpEffect.rebooting_eq, Result.ok.injEq] at hb
    subst hb
    obtain ⟨q, rfl, hq'⟩ := notice_frame asRef cl inst hnot hq hroom
    exact ⟨q, [.Notice (.StopAddress l.configuration.address)], _, _, hq',
      ⟨by simp, by simp [NotSend], hr, rfl⟩⟩

/-- Frame result for `Client.inform_ack`: moves to `Informed`, resets
`nak_backoff_ms`, queues at most two non-send notices, and preserves message
indexing. -/
structure InformAckFrame (c c' : Client B M V D W S OFFERS OUT) (m : Received B)
    (sl : Slice U8) (xs : List (Output B)) where
  scratch : S
  outputs : fictionet_core.queue.Queue (Output B) OUT
  added : List (Output B)
  client_eq : c' = { withScratch c scratch with
    next_at := none, phase := .Informed, nak_backoff_ms := 0#u64, outputs := outputs }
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
  have hrun := (DhcpEffect.inform_ack_effect asRef cl inst c c' m).mp hi
  clear hi
  match hrun with
  | .run (conf := conf) (vendor := hv) (configure := hcf) (notice := hn) =>
    obtain ⟨rv⟩ :=
      vendor_notices_frame asRef cl inst hlaw hv (h.congr asRef inst rfl rfl) hq (by omega)
    rw [rv.client_eq] at hcf
    have hq1 := rv.queue_holds
    have hn1 := rv.added_len
    have hs1 := rv.not_send
    have hix1 := rv.indexed
    obtain ⟨-, scr2, rfl, hix2⟩ := configure_frame asRef cl inst hlaw hcf
      (hix1.congr asRef inst rfl rfl)
    obtain ⟨q2, rfl, hq2⟩ := notice_frame asRef cl inst hn hq1 (by simp at hn1 ⊢; omega)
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
