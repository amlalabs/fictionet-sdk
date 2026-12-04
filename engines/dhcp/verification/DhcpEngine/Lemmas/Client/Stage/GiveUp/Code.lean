import DhcpEngine.Lemmas.Client.Stage.Start.Facts

/-! # `Client.give_up`, read as the client it leaves

`Client.give_up` (`engines/dhcp/src/lib.rs`) ends an unanswered exchange:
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
    Client.broadcast_tried asRef cl inst c = ok (triedOf c) := by
  unfold Client.broadcast_tried triedOf
  cases hph : c.phase <;> cases hk : c.config.known_server <;> simp_all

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
    (hn : d.now.val ≤ 2 ^ 62) (he : d.entropy_index.val < 2 ^ 63) (hd : delay.val ≤ 10000) :
    ∃ (x t ei : U64) (a : Array (Option (Offer B)) OFFERS),
      EInst.bounded entropy d.entropy_index 9000#u64 = ok x ∧
      t.val = d.now.val + delay.val + 1000 + min x.val 9000 ∧
      ei.val = d.entropy_index.val + 1 ∧
      c' = { d with
        next_at := some t, phase := .Init, entropy_index := ei, lease := none,
        candidate := none, chosen := none, remembered := none, offer_count := 0#usize,
        offers := a, choose_at := none, tries := 0#u64, known_tried := false,
        inform_address := none } := by
  unfold Client.restart at h
  obtain ⟨j, hj, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨x, hx, hjv⟩ := draw_ok_spec EInst entropy d.entropy_index 9000#u64 j hj
  have h9000 : (9000#u64).val = 9000 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have hjle : j.val ≤ 9000 := by rw [hjv, h9000]; exact Nat.min_le_right _ _
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
    (U64.add_spec (x := d.now) (y := delay) (by scalar_tac))
  rw [hi, bind_ok] at h
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (U64.add_spec (x := i) (y := 1000#u64) (by scalar_tac))
  rw [hi1, bind_ok] at h
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (U64.add_spec (x := i1) (y := j) (by scalar_tac))
  rw [hi2, bind_ok] at h
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (U64.add_spec (x := d.entropy_index) (y := 1#u64) (by scalar_tac))
  rw [hi3, bind_ok] at h
  obtain ⟨a, ha⟩ := DhcpEngineClient.clear_offers_spec asRef cl inst { d with
    next_at := some i2, phase := Phase.Init, entropy_index := i3,
    lease := none, candidate := none, chosen := none, remembered := none }
  rw [ha, bind_ok] at h
  refine ⟨x, i2, i3, ⟨a, hx, ?_, ⟨by simpa using hi3v, (ok_inj h).symm⟩⟩⟩
  rw [hjv, h9000] at hi2v
  rw [hi2v, hi1v, hiv, h1000]

/-- `Client.fail`: a notice that the client restarts, then `Client.restart`
with no extra delay. -/
theorem fail_ok (entropy : E) (d c' : Client B M V D W S OFFERS OUT)
    (h : Client.fail asRef cl inst EInst d entropy = ok c') (xs : List (Output B))
    (hq : QueueProofs.Holds d.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q, QueueProofs.Holds q (xs ++ [.Notice .FailedAndRestarting]) ∧
      Client.restart asRef cl inst EInst { d with outputs := q } entropy 0#u64 = ok c' := by
  unfold Client.fail at h
  obtain ⟨d1, hd1, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨q, hq', rfl⟩ := notice_ok asRef cl inst d d1 _ hd1 xs hq hroom
  exact ⟨q, hq', h⟩

/-- `Client.give_up_inform`: INFORMED with the defaults noticed, nothing to
retransmit. -/
theorem give_up_inform_ok (d c' : Client B M V D W S OFFERS OUT)
    (h : Client.give_up_inform asRef cl inst d = ok c') (xs : List (Output B))
    (hq : QueueProofs.Holds d.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ q n, QueueProofs.Holds q (xs ++ [.Notice n]) ∧
      c' = { d with next_at := none, phase := .Informed, outputs := q } := by
  unfold Client.give_up_inform at h
  obtain ⟨a, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨cfg, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨q, hq', rfl⟩ := notice_ok asRef cl inst _ c' _ h xs hq hroom
  exact ⟨q, _, hq', rfl⟩

/-- `Client.may_fall_back` answering true: a remembered lease whose expiry
has not come. -/
theorem may_fall_back_true (d : Client B M V D W S OFFERS OUT)
    (h : Client.may_fall_back asRef cl inst d = ok true) :
    ∃ l, d.remembered = some l ∧ Dhcp.ltT (some d.now.val) (l.expires.map (·.val)) = true := by
  unfold Client.may_fall_back at h
  cases hr : d.remembered with
  | none => rw [hr] at h; simp at h
  | some l =>
    rw [hr] at h
    simp only [DhcpEngineClient.reached_iff_ltT, bind_ok] at h
    refine ⟨l, rfl, ?_⟩
    revert h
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
  unfold Lease.Insts.CoreCloneClone.clone at h
  obtain ⟨cfg, hcfg, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  have h1 := ok_inj h
  subst h1
  have haddr : cfg.address = l.configuration.address := by
    unfold Configuration.Insts.CoreCloneClone.clone at hcfg
    cases hs : l.configuration.source with
    | none => rw [hs] at hcfg; rw [← ok_inj hcfg]
    | some m =>
      rw [hs] at hcfg
      obtain ⟨r, -, hcfg⟩ := DhcpClientView.bind_eq_ok _ _ _ hcfg
      rw [← ok_inj hcfg]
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
  unfold Client.fall_back at h
  obtain ⟨o, ho, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  unfold Client.remembered_copy at ho
  rw [hl] at ho
  obtain ⟨l1, hl1, ho⟩ := DhcpClientView.bind_eq_ok _ _ _ ho
  have ho' := ok_inj ho
  subst ho'
  obtain ⟨cfg, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨d1, hd1, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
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
    client_eq := (ok_inj h).symm
  }⟩

end Code

end DhcpClientStart
