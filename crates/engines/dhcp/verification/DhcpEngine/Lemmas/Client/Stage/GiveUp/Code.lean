import DhcpEngine.Effect.Client.BroadcastTried
import DhcpEngine.Effect.Client.GiveUpInform
import DhcpEngine.Effect.Client.ConfigurationClone
import DhcpEngine.Effect.Client.LeaseClone
import DhcpEngine.Effect.Client.RememberedCopy
import DhcpEngine.Effect.Client.FallBack
import DhcpEngine.Effect.Client.MayFallBack
import DhcpEngine.Effect.Client.Fail
import DhcpEngine.Lemmas.Client.Stage.Start.Facts

/-! # `Client.give_up`, read as the client it leaves

`Client.give_up` (`crates/engines/dhcp/src/lib.rs`) ends an unanswered exchange:
an INFORM ends with the defaults (RFC 2131 §4.4.3); a REBOOTING client the
configuration allows to keep its unexpired remembered lease binds to it
(§3.2 step 3, `Client.fall_back`); every other exchange restarts
(`Client.fail`, `Client.restart`). The specs below give the client each
leaves, field by field. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section Code

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.broadcast_tried` is `triedOf`. -/
theorem broadcast_tried_eq (c : Client B M V D W S OFFERS OUT) :
    Client.broadcast_tried asRef cl inst c = ok (triedOf c) :=
  DhcpClientTimers.broadcast_tried_eq asRef cl inst c

/-- `Client.notice` answering `ok`: the notice is queued after `xs`. -/
theorem notice_ok (d c' : Client B M V D W S OFFERS OUT) (n : Notice B)
    (h : Client.notice asRef cl inst d n = ok c') (xs : List (Output B))
    (hq : QueueProofs.Holds d.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, QueueProofs.Holds q (xs ++ [.Notice n]) ∧ c' = { d with outputs := q } := by
  obtain ⟨q, hn, hq'⟩ := DhcpEngineClient.notice_spec asRef cl inst d xs hq n hroom
  rw [hn] at h
  exact ⟨q, hq', (ok_inj h).symm⟩

/-- `Client.restart` answering `ok`: INIT, the start delayed by `delay`
plus one to ten seconds from the draw at the client's index, nothing of
the exchange or the lease kept. -/
theorem restart_ok (entropy : E) (d c' : Client B M V D W S OFFERS OUT) (delay : U64)
    (h : Client.restart asRef cl inst EInst d entropy delay = ok c')
    (_hn : d.now.val ≤ 2 ^ 62) (_he : d.entropy_index.val < 2 ^ 63) (_hd : delay.val ≤ 10000) :
    ∃ (x t ei : U64) (a : Array (Option (Offer B)) OFFERS),
      EInst.bounded entropy d.entropy_index 9000#u64 = ok x ∧
      t.val = d.now.val + delay.val + 1000 + min x.val 9000 ∧
      ei.val = d.entropy_index.val + 1 ∧
      c' = { d with
        next_at := some t, phase := .Init, entropy_index := ei, lease := none,
        candidate := none, chosen := none, remembered := none, offer_count := 0#usize,
        offers := a, choose_at := none, tries := 0#u64, known_tried := false,
        inform_address := none } := by
  cases (DhcpEffect.restart_effect asRef cl inst EInst d entropy delay c').mp h with
  | @run j at_ index cleared hj fits hat hidx hc =>
    have ha := DhcpEngineSend.clear_offers_eq asRef cl inst { d with
      next_at := some at_, phase := Phase.Init, entropy_index := index,
      lease := none, candidate := none, chosen := none, remembered := none }
    generalize Array.repeat OFFERS none = a at ha
    rw [ha] at hc
    obtain rfl := DhcpEffect.ok_inj hc
    obtain ⟨x, hx, hjv⟩ := DhcpEffect.draw_ok hj
    have h9000 : (9000#u64).val = 9000 := rfl
    exact ⟨x, at_, index, ⟨a, hx, by omega, ⟨hidx, rfl⟩⟩⟩

/-- `Client.fail`: a notice that the client restarts, then `Client.restart`
with no extra delay. -/
theorem fail_ok (entropy : E) (d c' : Client B M V D W S OFFERS OUT)
    (h : Client.fail asRef cl inst EInst d entropy = ok c') (xs : List (Output B))
    (hq : QueueProofs.Holds d.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, QueueProofs.Holds q (xs ++ [.Notice .FailedAndRestarting]) ∧
      Client.restart asRef cl inst EInst { d with outputs := q } entropy 0#u64 = ok c' := by
  obtain ⟨d1, hd1, h⟩ := (DhcpEffect.fail_effect asRef cl inst EInst d entropy c').mp h
  obtain ⟨q, hq', rfl⟩ := notice_ok asRef cl inst d d1 _ hd1 xs hq hroom
  exact ⟨q, hq', h⟩

/-- `Client.give_up_inform`: INFORMED with the defaults noticed, nothing to
retransmit. -/
theorem give_up_inform_ok (d c' : Client B M V D W S OFFERS OUT)
    (h : Client.give_up_inform asRef cl inst d = ok c') (xs : List (Output B))
    (hq : QueueProofs.Holds d.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q n, QueueProofs.Holds q (xs ++ [.Notice n]) ∧
      c' = { d with next_at := none, phase := .Informed, outputs := q } := by
  cases (DhcpEffect.give_up_inform_effect asRef cl inst d c').mp h with
  | run _ _ notice =>
    obtain ⟨q, hq', rfl⟩ := notice_ok asRef cl inst _ c' _ notice xs hq hroom
    exact ⟨q, _, hq', rfl⟩

/-- `Client.may_fall_back` answering true: a remembered lease whose expiry
has not come. -/
theorem may_fall_back_true (d : Client B M V D W S OFFERS OUT)
    (h : Client.may_fall_back asRef cl inst d = ok true) :
    ∃ l, d.remembered = some l ∧ Dhcp.ltT (some d.now.val) (l.expires.map (·.val)) = true := by
  obtain ⟨l, hl⟩ := DhcpEffect.may_fall_back_true asRef cl inst d h
  have he := hl.unexpired
  rw [DhcpEngineClient.reached_iff_ltT] at he
  refine ⟨l, hl.remembered, ?_⟩
  revert he
  cases Dhcp.ltT (some d.now.val) (l.expires.map (·.val)) <;> simp

/-- Cloned lease equality on every RFC-visible field. -/
structure LeaseCloneOk (l l1 : Lease B) : Prop where
  lease_of : leaseOf l1 = leaseOf l
  server : l1.server = l.server
  t1 : l1.t1 = l.t1
  t2 : l1.t2 = l.t2
  expires : l1.expires = l.expires

/-- A cloned lease is the same lease to the RFC. -/
theorem lease_clone_ok (l l1 : Lease B)
    (h : Lease.Insts.CoreCloneClone.clone cl l = ok l1) :
    LeaseCloneOk l l1 := by
  obtain ⟨cfg, hcfg, rfl⟩ := (DhcpEffect.lease_clone_effect cl l l1).mp h
  have haddr : cfg.address = l.configuration.address :=
    DhcpEffect.ConfigurationCloneRun.address cl
      ((DhcpEffect.configuration_clone_effect cl _ _).mp hcfg)
  exact {
    lease_of := by simp only [leaseOf, haddr]
    server := rfl
    t1 := rfl
    t2 := rfl
    expires := rfl
  }

/-- Result of `Client.fall_back`: restores `Bound` with a clone of the
remembered lease and queues its notice. -/
structure FallBackResult (d c' : Client B M V D W S OFFERS OUT) (l : Lease B)
    (xs : List (Output B)) where
  outputs : fictionet_core.queue.Queue (Output B) OUT
  notice : Notice B
  lease' : Lease B
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Notice notice])
  lease_of : leaseOf lease' = leaseOf l
  server : lease'.server = l.server
  t1 : lease'.t1 = l.t1
  t2 : lease'.t2 = l.t2
  expires : lease'.expires = l.expires
  client_eq : c' = { d with next_at := none, phase := .Bound, outputs := outputs, lease := some lease' }

/-- `Client.fall_back` from a remembered lease `l`: BOUND with a copy of
`l` as the lease, nothing to retransmit, the configuration noticed. -/
theorem fall_back_ok (d c' : Client B M V D W S OFFERS OUT) (l : Lease B)
    (h : Client.fall_back asRef cl inst d = ok c') (hl : d.remembered = some l)
    (xs : List (Output B)) (hq : QueueProofs.Holds d.outputs xs) (hroom : xs.length < OUT.val) :
    Nonempty (FallBackResult d c' l xs) := by
  cases (DhcpEffect.fall_back_effect asRef cl inst d c').mp h with
  | none ho =>
    cases (DhcpEffect.remembered_copy_effect asRef cl inst d none).mp ho with
    | none hr => rw [hl] at hr; cases hr
  | @some l1 cfg d1 ho hcfg hd1 =>
    cases (DhcpEffect.remembered_copy_effect asRef cl inst d (some l1)).mp ho with
    | some hr hl1 =>
      rw [hl] at hr
      cases hr
      obtain ⟨q, hq', rfl⟩ := notice_ok asRef cl inst _ d1 _ hd1 xs hq hroom
      have hlc := lease_clone_ok cl l l1 hl1
      exact ⟨{
        outputs := q
        notice := _
        lease' := l1
        queue_holds := hq'
        lease_of := hlc.lease_of
        server := hlc.server
        t1 := hlc.t1
        t2 := hlc.t2
        expires := hlc.expires
        client_eq := rfl
      }⟩

end Code

end DhcpClientStart
