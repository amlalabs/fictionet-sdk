import DhcpEngine.Effect.Client.BeginRenewal
import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Effect.Client.ScheduleRenewal
import DhcpEngine.Effect.Client.NewTransaction
import DhcpEngine.Lemmas.Client.Stage.Renew.Timer

/-! # The client after a renewal starts

`Client.begin_renewal` from BOUND (at T1) and from RENEWING (at T2), read
back from its answer: the client it leaves is the one before with the new
phase, the new transaction (`Client.new_transaction`: a picked 'xid',
`tries` 1, the request time now), the DHCPREQUEST queued (`Client.emit`)
and a new retransmission moment (`Client.schedule_renewal`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section Code

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The 'xid' `Client.select_xid` picks from `c`: the next sequential one
after the last it picked, or the entropy word at its index. -/
def XidPick (entropy : E) (c : Client B M V D W S OFFERS OUT) (x : U32) : Prop :=
  match c.config.transaction_identifiers, c.last_xid with
  | .Sequential, some p => x = U32.wrapping_add p 1#u32
  | _, _ => EInst.word entropy c.entropy_index = ok x

/-- `Client.select_xid` read back from its answer. -/
theorem select_xid_inv (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (x : U32)
    (_he : c.entropy_index.val < 2 ^ 63)
    (h : Client.select_xid asRef cl inst EInst c entropy = ok (x, c')) :
    ∃ ei', c' = { c with last_xid := some x, entropy_index := ei' } ∧
      ei'.val = c.entropy_index.val + 1 ∧ XidPick EInst entropy c x := by
  obtain ⟨ei, e, hei, hx⟩ := DhcpEffect.select_xid_reads asRef cl inst EInst h
  refine ⟨ei, e, hei, ?_⟩
  unfold XidPick
  rcases hx with ⟨hn, hw⟩ | ⟨hs, prev, hp, rfl⟩
  · cases hpol : c.config.transaction_identifiers <;> cases hl : c.last_xid <;> simp_all
  · rw [hs, hp]

/-- `Client.new_transaction` read back from its answer. -/
theorem new_transaction_inv (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (he : c.entropy_index.val < 2 ^ 63)
    (h : Client.new_transaction asRef cl inst EInst c entropy = ok c') :
    ∃ x ei', c' = { c with
        xid := x, last_xid := some x, entropy_index := ei', tries := 1#u64,
        request_at := c.now } ∧
      ei'.val = c.entropy_index.val + 1 ∧ XidPick EInst entropy c x := by
  cases (DhcpEffect.new_transaction_effect asRef cl inst EInst c entropy c').mp h with
  | @run x c1 select =>
    obtain ⟨ei', rfl, hei, hx⟩ := select_xid_inv asRef cl inst EInst entropy c c1 x he select
    exact ⟨x, ei', rfl, ⟨hei, hx⟩⟩

/-- `Client.schedule_renewal` changes only the retransmission moment. -/
theorem schedule_renewal_inv (c c' : Client B M V D W S OFFERS OUT) (t : Option U64)
    (h : Client.schedule_renewal asRef cl inst c t = ok c') :
    ∃ n, c' = { c with next_at := n } := by
  obtain ⟨na, e, -⟩ := DhcpEffect.schedule_renewal_reads asRef cl inst h
  exact ⟨na, e⟩

/-- `Client.emit` of a message other than a DHCPDISCOVER read back from its
answer: the message queued, nothing else changed. -/
theorem emit_inv (c c' : Client B M V D W S OFFERS OUT) (kind : Kind) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (hk : kind ≠ .Discover)
    (h : Client.emit asRef cl inst c kind = ok c') :
    ∃ send q', Client.message asRef cl inst c kind = ok send ∧ c' = { c with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) := by
  obtain ⟨send, q', hm, ⟨he, hq'⟩⟩ := DhcpEngineClient.emit_spec asRef cl inst c kind xs hq hroom
  rw [he] at h
  refine ⟨send, q', hm, ⟨?_, hq'⟩⟩
  rw [← ok_inj h]
  cases kind with
  | Discover => exact absurd rfl hk
  | _ => rfl

/-- Result of `Client.begin_renewal` at T1 in `Bound` read back from its answer. -/
structure BeginRenewInv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (l : Lease B) (xs : List (Output B)) where
  xid : U32
  ei' : U64
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  next_at : Option U64
  client_eq : c₁ = { c with
    phase := .Renewing, started_at := c.now, lease := some l, xid := xid,
    last_xid := some xid, entropy_index := ei', tries := 1#u64, request_at := c.now,
    outputs := outputs, next_at := next_at }
  ei'_val : ei'.val = c.entropy_index.val + 1
  xid_pick : XidPick EInst entropy c xid
  message : Client.message asRef cl inst
    { c with
      phase := .Renewing, started_at := c.now, lease := some l, xid := xid,
      last_xid := some xid, entropy_index := ei', tries := 1#u64, request_at := c.now }
    (.Renew l.configuration.address l.server) = ok send
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Send send])

/-- `Client.begin_renewal` at T1 in BOUND read back from its answer. -/
theorem begin_renew_inv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (hl : c.lease = some l) (hp : c.phase = .Bound) (he : c.entropy_index.val < 2 ^ 63)
    (h : Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁) :
    Nonempty (BeginRenewInv asRef cl inst EInst entropy c c₁ l xs) := by
  have hs : DhcpEffect.renewStart c false = c.now := by simp [DhcpEffect.renewStart, hp]
  have hk : DhcpEffect.renewKind c false = .Renew l.configuration.address l.server := by
    simp [DhcpEffect.renewKind, hl]
  have ht : DhcpEffect.renewTarget c false = l.t2 := by simp [DhcpEffect.renewTarget, hl]
  rw [DhcpEffect.begin_renewal_eq, hs, hk, ht] at h
  obtain ⟨c1, h5, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨x, ei', rfl, ⟨hei, hx⟩⟩ := new_transaction_inv asRef cl inst EInst entropy
    { c with phase := .Renewing, started_at := c.now } c1 he h5
  obtain ⟨c2, h6, h7⟩ := bind_eq_ok _ _ _ h
  obtain ⟨send, q', hm, ⟨rfl, hq'⟩⟩ := emit_inv asRef cl inst
    { c with
      phase := .Renewing, started_at := c.now, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now }
    c2 (.Renew l.configuration.address l.server) xs hq hroom nofun h6
  obtain ⟨n, rfl⟩ := schedule_renewal_inv asRef cl inst
    { c with
      phase := .Renewing, started_at := c.now, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now,
      outputs := q' } _ l.t2 h7
  exact ⟨{
    xid := x, ei' := ei', send := send, outputs := q', next_at := n
    client_eq := by rw [← hl], ei'_val := hei, xid_pick := hx
    message := by rw [← hl]; exact hm, queue_holds := hq'
  }⟩

/-- Result of `Client.begin_renewal` at T2 in `Renewing` read back from its answer. -/
structure BeginRebindInv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (l : Lease B) (xs : List (Output B)) where
  xid : U32
  ei' : U64
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  next_at : Option U64
  client_eq : c₁ = { c with
    phase := .Rebinding, lease := some l, xid := xid,
    last_xid := some xid, entropy_index := ei', tries := 1#u64, request_at := c.now,
    outputs := outputs, next_at := next_at }
  ei'_val : ei'.val = c.entropy_index.val + 1
  xid_pick : XidPick EInst entropy c xid
  message : Client.message asRef cl inst
    { c with
      phase := .Rebinding, lease := some l, xid := xid,
      last_xid := some xid, entropy_index := ei', tries := 1#u64, request_at := c.now }
    (.Rebind l.configuration.address) = ok send
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Send send])

/-- `Client.begin_renewal` at T2 in RENEWING read back from its answer. -/
theorem begin_rebind_inv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (hl : c.lease = some l) (hp : c.phase = .Renewing) (he : c.entropy_index.val < 2 ^ 63)
    (h : Client.begin_renewal asRef cl inst EInst c entropy true = ok c₁) :
    Nonempty (BeginRebindInv asRef cl inst EInst entropy c c₁ l xs) := by
  have hs : DhcpEffect.renewStart c true = c.started_at := by simp [DhcpEffect.renewStart, hp]
  have hk : DhcpEffect.renewKind c true = .Rebind l.configuration.address := by
    simp [DhcpEffect.renewKind, hl]
  have ht : DhcpEffect.renewTarget c true = l.expires := by simp [DhcpEffect.renewTarget, hl]
  rw [DhcpEffect.begin_renewal_eq, hs, hk, ht] at h
  obtain ⟨c1, h5, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨x, ei', rfl, ⟨hei, hx⟩⟩ := new_transaction_inv asRef cl inst EInst entropy
    { c with phase := .Rebinding } c1 he h5
  obtain ⟨c2, h6, h7⟩ := bind_eq_ok _ _ _ h
  obtain ⟨send, q', hm, ⟨rfl, hq'⟩⟩ := emit_inv asRef cl inst
    { c with
      phase := .Rebinding, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now }
    c2 (.Rebind l.configuration.address) xs hq hroom nofun h6
  obtain ⟨n, rfl⟩ := schedule_renewal_inv asRef cl inst
    { c with
      phase := .Rebinding, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now,
      outputs := q' } _ l.expires h7
  exact ⟨{
    xid := x, ei' := ei', send := send, outputs := q', next_at := n
    client_eq := by rw [← hl], ei'_val := hei, xid_pick := hx
    message := by rw [← hl]; exact hm, queue_holds := hq'
  }⟩

end Code

end DhcpClientStageRenew
