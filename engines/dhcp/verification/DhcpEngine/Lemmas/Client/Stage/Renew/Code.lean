import DhcpEngine.Effect.Client.Fire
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
    (he : c.entropy_index.val < 2 ^ 63)
    (h : Client.select_xid asRef cl inst EInst c entropy = ok (x, c')) :
    ∃ ei', c' = { c with last_xid := some x, entropy_index := ei' } ∧
      ei'.val = c.entropy_index.val + 1 ∧ XidPick EInst entropy c x := by
  unfold Client.select_xid at h
  rw [DhcpEngineSend.transaction_sequence_spec, bind_ok] at h
  have hb : c.entropy_index.val + (1#u64).val ≤ U64.max := by scalar_tac
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U64.add_spec (x := c.entropy_index) (y := 1#u64) hb)
  have h1 : (1#u64).val = 1 := rfl
  cases hpol : c.config.transaction_identifiers with
  | Random | Reuse =>
    simp only [hpol] at h
    obtain ⟨⟨s1, xid⟩, h1, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨w, hw, h1⟩ := bind_eq_ok _ _ _ h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
    simp only [bind_ok, uncurry, hi1, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨i1, rfl, by omega, by simp only [XidPick, hpol]; exact hw⟩
  | Sequential =>
    cases hlast : c.last_xid with
    | none =>
      simp only [hpol, hlast] at h
      obtain ⟨⟨s1, xid⟩, h1, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨w, hw, h1⟩ := bind_eq_ok _ _ _ h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      simp only [bind_ok, uncurry, hi1, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨i1, rfl, by omega, by simp only [XidPick, hpol, hlast]; exact hw⟩
    | some prev =>
      have hlift : lift (core.num.U32.wrapping_add prev 1#u32) = ok (U32.wrapping_add prev 1#u32) :=
        rfl
      simp only [hpol, hlast, hlift, bind_ok, uncurry, hi1, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨i1, rfl, by omega, by simp only [XidPick, hpol, hlast]⟩

/-- `Client.new_transaction` read back from its answer. -/
theorem new_transaction_inv (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (he : c.entropy_index.val < 2 ^ 63)
    (h : Client.new_transaction asRef cl inst EInst c entropy = ok c') :
    ∃ x ei', c' = { c with
        xid := x, last_xid := some x, entropy_index := ei', tries := 1#u64,
        request_at := c.now } ∧
      ei'.val = c.entropy_index.val + 1 ∧ XidPick EInst entropy c x := by
  unfold Client.new_transaction at h
  obtain ⟨⟨x, c1⟩, h1, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨ei', rfl, hei, hx⟩ := select_xid_inv asRef cl inst EInst entropy c c1 x he h1
  simp only [uncurry_apply_pair, Result.ok.injEq] at h
  exact ⟨x, ei', h.symm, ⟨hei, hx⟩⟩

/-- `Client.schedule_renewal` changes only the retransmission moment. -/
theorem schedule_renewal_inv (c c' : Client B M V D W S OFFERS OUT) (t : Option U64)
    (h : Client.schedule_renewal asRef cl inst c t = ok c') :
    ∃ n, c' = { c with next_at := n } := by
  unfold Client.schedule_renewal at h
  cases t with
  | none => exact ⟨none, (ok_inj h).symm⟩
  | some t =>
    obtain ⟨half, -, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨wait, -, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨i, -, h⟩ := bind_eq_ok _ _ _ h
    exact ⟨some i, (ok_inj h).symm⟩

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
  unfold Client.begin_renewal at h
  obtain ⟨⟨o, address, server, ⟨t2, expires⟩⟩, h1, h⟩ := bind_eq_ok _ _ _ h
  rw [hl] at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩⟩ := h1
  simp only [uncurry_apply_pair] at h
  obtain ⟨ks, h2, h⟩ := bind_eq_ok _ _ _ h
  rw [hp] at h2
  obtain rfl := (ok_inj h2).symm
  obtain ⟨i, h3, h⟩ := bind_eq_ok _ _ _ h
  obtain rfl : c.now = i := ok_inj h3
  obtain ⟨p, h4, h⟩ := bind_eq_ok _ _ _ h
  obtain rfl : Phase.Renewing = p := ok_inj h4
  obtain ⟨c1, h5, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨x, ei', rfl, ⟨hei, hx⟩⟩ := new_transaction_inv asRef cl inst EInst entropy
    { c with phase := .Renewing, started_at := c.now, lease := some l } c1 he h5
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨c2, h6, h7⟩ := bind_eq_ok _ _ _ h
  obtain ⟨send, q', hm, ⟨rfl, hq'⟩⟩ := emit_inv asRef cl inst
    { c with
      phase := .Renewing, started_at := c.now, lease := some l, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now }
    c2 (.Renew l.configuration.address l.server) xs hq hroom nofun h6
  obtain ⟨n, rfl⟩ := schedule_renewal_inv asRef cl inst
    { c with
      phase := .Renewing, started_at := c.now, lease := some l, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now,
      outputs := q' } c₁ l.t2 h7
  exact ⟨{
    xid := x, ei' := ei', send := send, outputs := q', next_at := n
    client_eq := rfl, ei'_val := hei, xid_pick := hx, message := hm, queue_holds := hq'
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
  unfold Client.begin_renewal at h
  obtain ⟨⟨o, address, server, ⟨t2, expires⟩⟩, h1, h⟩ := bind_eq_ok _ _ _ h
  rw [hl] at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩⟩ := h1
  simp only [uncurry_apply_pair] at h
  obtain ⟨ks, h2, h⟩ := bind_eq_ok _ _ _ h
  rw [hp] at h2
  obtain rfl := (ok_inj h2).symm
  obtain ⟨i, h3, h⟩ := bind_eq_ok _ _ _ h
  obtain rfl : c.started_at = i := ok_inj h3
  obtain ⟨p, h4, h⟩ := bind_eq_ok _ _ _ h
  obtain rfl : Phase.Rebinding = p := ok_inj h4
  obtain ⟨c1, h5, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨x, ei', rfl, ⟨hei, hx⟩⟩ := new_transaction_inv asRef cl inst EInst entropy
    { c with phase := .Rebinding, lease := some l } c1 he h5
  simp only [↓reduceIte] at h
  obtain ⟨c2, h6, h7⟩ := bind_eq_ok _ _ _ h
  obtain ⟨send, q', hm, ⟨rfl, hq'⟩⟩ := emit_inv asRef cl inst
    { c with
      phase := .Rebinding, lease := some l, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now }
    c2 (.Rebind l.configuration.address) xs hq hroom nofun h6
  obtain ⟨n, rfl⟩ := schedule_renewal_inv asRef cl inst
    { c with
      phase := .Rebinding, lease := some l, xid := x,
      last_xid := some x, entropy_index := ei', tries := 1#u64, request_at := c.now,
      outputs := q' } c₁ l.expires h7
  exact ⟨{
    xid := x, ei' := ei', send := send, outputs := q', next_at := n
    client_eq := rfl, ei'_val := hei, xid_pick := hx, message := hm, queue_holds := hq'
  }⟩

end Code

end DhcpClientStageRenew
