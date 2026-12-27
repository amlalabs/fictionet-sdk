import DhcpEngine.Effect.Client.Release
import DhcpEngine.Effect.Client.StartInform
import DhcpEngine.Effect.Client.BeginRenewal
import DhcpEngine.Lemmas.Client.Cmd.Apply
import DhcpEngine.Effect.Client.ScheduleRenewal
import DhcpEngine.Effect.Client.NewTransaction

/-! # The commands that send

Per-function specs, read from a call that returned `ok`, of the code the
commands that send a message run: `new_transaction`, `emit`,
`start_inform` (a DHCPINFORM), `begin_renewal` from BOUND (a DHCPREQUEST
to the leasing server) and `release` (a DHCPRELEASE). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientTimers (add_ok sub_ok bind_ok_inv)

namespace DhcpClientView

section Send

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.new_transaction` that returned `ok`. -/
theorem new_transaction_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.new_transaction asRef cl inst EInst c entropy = ok c₁) :
    ∃ x ei, c₁ = { c with
        xid := x, last_xid := some x, entropy_index := ei, tries := 1#u64,
        request_at := c.now } ∧
      ei.val = c.entropy_index.val + 1 ∧
      (EInst.word entropy c.entropy_index = ok x ∨
        (c.config.transaction_identifiers = .Sequential ∧
          ∃ prev, c.last_xid = some prev ∧ x = U32.wrapping_add prev 1#u32)) := by
  cases (DhcpEffect.new_transaction_effect asRef cl inst EInst c entropy c₁).mp h with
  | @run x c' select =>
    obtain ⟨ei, rfl, hei, hx⟩ := select_xid_of_ok asRef cl inst EInst entropy c c' x he select
    exact ⟨x, ei, rfl, ⟨hei, hx⟩⟩

/-- `Client.emit` that returned `ok`, with room in the queue. -/
theorem emit_of_ok (c c₁ : Client B M V D W S OFFERS OUT) (kind : Kind) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (h : Client.emit asRef cl inst c kind = ok c₁) :
    ∃ send q, Client.message asRef cl inst c kind = ok send ∧
      c₁ = { c with
        discover_sent := match kind with | .Discover => true | _ => c.discover_sent,
        outputs := q } ∧
      QueueProofs.Holds q (xs ++ [.Send send]) := by
  obtain ⟨send, q, hm, ⟨he, hq'⟩⟩ := DhcpEngineClient.emit_spec asRef cl inst c kind xs hq hroom
  rw [he, Result.ok.injEq] at h
  exact ⟨send, q, hm, ⟨h.symm, hq'⟩⟩

/-- Result of `Client.start_inform`: picked xid, emitted message, updated queue,
retransmit timer, and entropy draws. -/
structure StartInformResult (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (addr : U32)
    (xs : List (Output B)) where
  xid : U32
  ei : U64
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  next_at : U64
  ei2 : U64
  draw : U64
  message : Client.message asRef cl inst { c with
      phase := Phase.Informing, last_xid := some xid, started_at := c.now, known_tried := false,
      inform_address := some addr, xid := xid, entropy_index := ei, tries := 1#u64,
      request_at := c.now } (.Inform addr) = ok send
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Send send])
  client_eq : c₁ = { c with
      phase := Phase.Informing, last_xid := some xid, started_at := c.now, known_tried := false,
      inform_address := some addr, xid := xid, entropy_index := ei2, tries := 1#u64,
      request_at := c.now, outputs := outputs, next_at := some next_at }
  ei_val : ei.val = c.entropy_index.val + 1
  ei2_val : ei2.val = c.entropy_index.val + 2
  word_ok : EInst.word entropy c.entropy_index = ok xid
  bounded_ok : EInst.bounded entropy ei 2000#u64 = ok draw
  next_at_val : next_at.val = c.now.val + 3000 + min draw.val 2000

/-- `Client.start_inform` that returned `ok` from a client with room: an
INFORM exchange of `addr` starts now with a picked 'xid', its DHCPINFORM is
queued, and the first retransmission is timed by the backoff. -/
theorem start_inform_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (addr : U32)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.start_inform asRef cl inst EInst c entropy addr = ok c₁) :
    Nonempty (StartInformResult asRef cl inst EInst entropy c c₁ addr xs) := by
  cases (DhcpEffect.start_inform_effect asRef cl inst EInst c entropy addr c₁).mp h with
  | run hc₂ hc₃ h =>
  obtain ⟨x, ei, rfl, ⟨hei, hx⟩⟩ := new_transaction_of_ok asRef cl inst EInst entropy _ _
    (by exact he) hc₂
  obtain ⟨send, q, hm, ⟨rfl, hq'⟩⟩ :=
    emit_of_ok asRef cl inst _ _ (.Inform addr) xs (by exact hq) hroom hc₃
  obtain ⟨t, ei2, j, ⟨rfl, hei2, hj, ht⟩⟩ := schedule_retry_of_ok asRef cl inst EInst entropy _ _ h
  have hxw : EInst.word entropy c.entropy_index = ok x := by
    rcases hx with hx | ⟨-, prev, hl, -⟩
    · exact hx
    · cases hl
  exact ⟨{
    xid := x, ei := ei, send := send, outputs := q, next_at := t, ei2 := ei2, draw := j
    message := hm, queue_holds := hq', client_eq := rfl, ei_val := hei
    ei2_val := by
      show ei2.val = c.entropy_index.val + 2
      rw [hei2]
      show ei.val + 1 = c.entropy_index.val + 2
      rw [hei]
    word_ok := hxw, bounded_ok := hj
    next_at_val := by
      rw [ht]
      dsimp only
      have h1 : (1#u64).val = 1 := rfl
      have hc : retryCenter (1 - 1) = 4000 := by decide
      rw [h1, hc]
      omega
  }⟩

/-- `Client.schedule_renewal` that returned `ok` sets only the
retransmission moment. -/
theorem schedule_renewal_of_ok (c c₁ : Client B M V D W S OFFERS OUT) (tg : Option U64)
    (h : Client.schedule_renewal asRef cl inst c tg = ok c₁) :
    ∃ nt, c₁ = { c with next_at := nt } := by
  obtain ⟨na, e, -⟩ := DhcpEffect.schedule_renewal_reads asRef cl inst h
  exact ⟨na, e⟩

/-- Result of `Client.begin_renewal` from BOUND: picked xid, emitted message,
updated queue, next timer, and xid rule. -/
structure RenewResult (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (xs : List (Output B)) where
  xid : U32
  ei : U64
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  next_at : Option U64
  message : Client.message asRef cl inst { c with
      phase := Phase.Renewing, started_at := c.now, lease := some l, xid := xid, last_xid := some xid,
      entropy_index := ei, tries := 1#u64, request_at := c.now }
      (.Renew l.configuration.address l.server) = ok send
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Send send])
  client_eq : c₁ = { c with
      phase := Phase.Renewing, started_at := c.now, lease := some l, xid := xid, last_xid := some xid,
      entropy_index := ei, tries := 1#u64, request_at := c.now, outputs := outputs, next_at := next_at }
  ei_val : ei.val = c.entropy_index.val + 1
  xid_rule : EInst.word entropy c.entropy_index = ok xid ∨
    (c.config.transaction_identifiers = .Sequential ∧
      ∃ prev, c.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)

/-- `Client.begin_renewal` from BOUND that returned `ok`, with room: RENEWING
starts now with a picked 'xid' and the DHCPREQUEST to the leasing server is
queued. -/
theorem renew_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Bound) (hl : c.lease = some l)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁) :
    Nonempty (RenewResult asRef cl inst EInst entropy c c₁ l xs) := by
  have hs : DhcpEffect.renewStart c false = c.now := by simp [DhcpEffect.renewStart, hp]
  have hk : DhcpEffect.renewKind c false = .Renew l.configuration.address l.server := by
    simp [DhcpEffect.renewKind, hl]
  rw [DhcpEffect.begin_renewal_eq, hs, hk] at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨x, ei, rfl, ⟨hei, hx⟩⟩ := new_transaction_of_ok asRef cl inst EInst entropy _ c₂
    (by exact he) hc₂
  obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨send, q, hm, ⟨rfl, hq'⟩⟩ := emit_of_ok asRef cl inst _ c₃ _ xs (by exact hq) hroom hc₃
  obtain ⟨nt, rfl⟩ := schedule_renewal_of_ok asRef cl inst _ c₁ _ h
  exact ⟨{
    xid := x, ei := ei, send := send, outputs := q, next_at := nt
    message := by rw [← hl]; exact hm, queue_holds := hq', client_eq := by rw [← hl]; rfl
    ei_val := hei, xid_rule := hx
  }⟩

/-- Result of `Client.release`: picked xid, emitted message, updated queue,
release-ahead count, and xid rule. -/
structure ReleaseResult (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (xs : List (Output B)) where
  xid : U32
  ei : U64
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  release_ahead : Usize
  message : Client.message asRef cl inst
      { c with lease := none, last_xid := some xid, entropy_index := ei }
      (.Release l.configuration.address l.server) = ok send
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Send { send with xid := xid },
    .Notice (.StopAddress l.configuration.address)])
  client_eq : c₁ = { c with
      lease := none, last_xid := some xid, entropy_index := ei,
      outputs := outputs, next_at := none, phase := Phase.Stopped, candidate := none,
      remembered := none, releasing := some l, release_ahead := release_ahead }
  ei_val : ei.val = c.entropy_index.val + 1
  xid_rule : EInst.word entropy c.entropy_index = ok xid ∨
    (c.config.transaction_identifiers = .Sequential ∧
      ∃ prev, c.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)

/-- `Client.release` that returned `ok` on a client with a lease, with
room: the DHCPRELEASE of the lease's address to its server, with an 'xid'
the client picks, then the notice that the address is no longer used; the
client stops. -/
theorem release_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hl : c.lease = some l)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length + 2 ≤ OUT.val)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.release asRef cl inst EInst c entropy = ok c₁) :
    Nonempty (ReleaseResult asRef cl inst EInst entropy c c₁ l xs) := by
  cases (DhcpEffect.release_effect asRef cl inst EInst c entropy c₁).mp h with
  | none hl' => rw [hl] at hl'; cases hl'
  | @some l' x n c₂ c₃ c₄ hl' hs he' hn' h =>
  rw [hl] at hl'; cases hl'
  obtain ⟨ei, rfl, hei, hx⟩ := select_xid_of_ok asRef cl inst EInst entropy _ _ x
    (by exact he) hs
  obtain ⟨send, q1, hm, ⟨hemit, hq1⟩⟩ := DhcpEngineClient.emit_selected_spec asRef cl inst
    { c with lease := none, last_xid := some x, entropy_index := ei }
    (.Release l.configuration.address l.server) x xs hq (by omega)
  rw [hemit] at he'
  cases DhcpEffect.ok_inj he'
  obtain ⟨n', hn, hnv⟩ := QueueProofs.len_spec q1 _ hq1
  rw [hn] at hn'
  cases DhcpEffect.ok_inj hn'
  obtain ⟨q2, rfl, hq2⟩ := notice_of_ok asRef cl inst _ _ _ _ hq1 (by simp; omega) h
  exact ⟨{
    xid := x, ei := ei, send := send, outputs := q2, release_ahead := n
    message := hm, queue_holds := by simpa [List.append_assoc] using hq2
    client_eq := rfl, ei_val := hei, xid_rule := by simpa using hx
  }⟩

end Send

end DhcpClientView
