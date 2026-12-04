import DhcpEngine.Lemmas.Client.Cmd.Apply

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
  unfold Client.new_transaction at h
  obtain ⟨⟨x, c'⟩, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ei, rfl, hei, hx⟩ := select_xid_of_ok asRef cl inst EInst entropy c c' x he hs
  simp only [uncurry_apply_pair, Result.ok.injEq] at h
  exact ⟨x, ei, h.symm, hei, hx⟩

/-- `Client.emit` that returned `ok`, with room in the queue. -/
theorem emit_of_ok (c c₁ : Client B M V D W S OFFERS OUT) (kind : Kind) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (h : Client.emit asRef cl inst c kind = ok c₁) :
    ∃ send q, Client.message asRef cl inst c kind = ok send ∧
      c₁ = { c with
        discover_sent := match kind with | .Discover => true | _ => c.discover_sent,
        outputs := q } ∧
      QueueProofs.Holds q (xs ++ [.Send send]) := by
  obtain ⟨send, q, hm, he, hq'⟩ := DhcpEngineClient.emit_spec asRef cl inst c kind xs hq hroom
  rw [he, Result.ok.injEq] at h
  exact ⟨send, q, hm, h.symm, hq'⟩

/-- `Client.start_inform` that returned `ok` from a client with room: an
INFORM exchange of `addr` starts now with a picked 'xid', its DHCPINFORM is
queued, and the first retransmission is timed by the backoff. -/
theorem start_inform_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (addr : U32)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.start_inform asRef cl inst EInst c entropy addr = ok c₁) :
    ∃ x ei send q t ei2 j,
      let cM : Client B M V D W S OFFERS OUT := { c with
        phase := Phase.Informing, last_xid := some x, started_at := c.now, known_tried := false,
        inform_address := some addr, xid := x, entropy_index := ei, tries := 1#u64,
        request_at := c.now }
      Client.message asRef cl inst cM (.Inform addr) = ok send ∧
      QueueProofs.Holds q (xs ++ [.Send send]) ∧
      c₁ = { cM with outputs := q, next_at := some t, entropy_index := ei2 } ∧
      ei.val = c.entropy_index.val + 1 ∧ ei2.val = c.entropy_index.val + 2 ∧
      EInst.word entropy c.entropy_index = ok x ∧
      EInst.bounded entropy ei 2000#u64 = ok j ∧
      t.val = c.now.val + 3000 + min j.val 2000 := by
  unfold Client.start_inform at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨x, ei, rfl, hei, hx⟩ := new_transaction_of_ok asRef cl inst EInst entropy _ c₂
    (by exact he) hc₂
  obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨send, q, hm, rfl, hq'⟩ :=
    emit_of_ok asRef cl inst _ c₃ (.Inform addr) xs (by exact hq) hroom hc₃
  obtain ⟨t, ei2, j, rfl, hei2, hj, ht⟩ := schedule_retry_of_ok asRef cl inst EInst entropy _ c₁ h
  have hxw : EInst.word entropy c.entropy_index = ok x := by
    rcases hx with hx | ⟨-, prev, hl, -⟩
    · exact hx
    · cases hl
  refine ⟨x, ei, send, q, t, ei2, j, hm, hq', rfl, hei, ?_, hxw, hj, ?_⟩
  · show ei2.val = c.entropy_index.val + 2
    rw [hei2]
    show ei.val + 1 = c.entropy_index.val + 2
    rw [hei]
  · rw [ht]
    dsimp only
    have h1 : (1#u64).val = 1 := rfl
    have hc : retryCenter (1 - 1) = 4000 := by decide
    rw [h1, hc]
    omega

/-- `Client.schedule_renewal` that returned `ok` sets only the
retransmission moment. -/
theorem schedule_renewal_of_ok (c c₁ : Client B M V D W S OFFERS OUT) (tg : Option U64)
    (h : Client.schedule_renewal asRef cl inst c tg = ok c₁) :
    ∃ nt, c₁ = { c with next_at := nt } := by
  unfold Client.schedule_renewal at h
  cases tg with
  | none =>
    simp only [Result.ok.injEq] at h
    exact ⟨none, h.symm⟩
  | some t =>
    simp only at h
    obtain ⟨half, -, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨w, -, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i, -, h⟩ := bind_ok_inv _ _ _ h
    simp only [Result.ok.injEq] at h
    exact ⟨some i, h.symm⟩

/-- `Client.begin_renewal` from BOUND that returned `ok`, with room: RENEWING
starts now with a picked 'xid' and the DHCPREQUEST to the leasing server is
queued. -/
theorem renew_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Bound) (hl : c.lease = some l)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁) :
    ∃ x ei send q nt,
      let cM : Client B M V D W S OFFERS OUT := { c with
        phase := Phase.Renewing, started_at := c.now, lease := some l, xid := x, last_xid := some x,
        entropy_index := ei, tries := 1#u64, request_at := c.now }
      Client.message asRef cl inst cM (.Renew l.configuration.address l.server) = ok send ∧
      QueueProofs.Holds q (xs ++ [.Send send]) ∧
      c₁ = { cM with outputs := q, next_at := nt } ∧
      ei.val = c.entropy_index.val + 1 ∧
      (EInst.word entropy c.entropy_index = ok x ∨
        (c.config.transaction_identifiers = .Sequential ∧
          ∃ prev, c.last_xid = some prev ∧ x = U32.wrapping_add prev 1#u32)) := by
  unfold Client.begin_renewal at h
  simp only [hl, hp, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨x, ei, rfl, hei, hx⟩ := new_transaction_of_ok asRef cl inst EInst entropy _ c₂
    (by exact he) hc₂
  obtain ⟨c₃, hc₃, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨send, q, hm, rfl, hq'⟩ := emit_of_ok asRef cl inst _ c₃ _ xs (by exact hq) hroom hc₃
  obtain ⟨nt, rfl⟩ := schedule_renewal_of_ok asRef cl inst _ c₁ _ h
  exact ⟨x, ei, send, q, nt, hm, hq', rfl, hei, hx⟩

/-- `Client.release` that returned `ok` on a client with a lease, with
room: the DHCPRELEASE of the lease's address to its server, with an 'xid'
the client picks, then the notice that the address is no longer used; the
client stops. -/
theorem release_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hl : c.lease = some l)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length + 2 ≤ OUT.val)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.release asRef cl inst EInst c entropy = ok c₁) :
    ∃ x ei send q i,
      let cM : Client B M V D W S OFFERS OUT :=
        { c with lease := none, last_xid := some x, entropy_index := ei }
      Client.message asRef cl inst cM (.Release l.configuration.address l.server) = ok send ∧
      QueueProofs.Holds q (xs ++ [.Send { send with xid := x },
        .Notice (.StopAddress l.configuration.address)]) ∧
      c₁ = { cM with
        outputs := q, next_at := none, phase := Phase.Stopped, candidate := none,
        remembered := none, releasing := some l, release_ahead := i } ∧
      ei.val = c.entropy_index.val + 1 ∧
      (EInst.word entropy c.entropy_index = ok x ∨
        (c.config.transaction_identifiers = .Sequential ∧
          ∃ prev, c.last_xid = some prev ∧ x = U32.wrapping_add prev 1#u32)) := by
  unfold Client.release at h
  simp only [core.option.Option.take, hl, uncurry_apply_pair] at h
  obtain ⟨⟨x, c₂⟩, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ei, rfl, hei, hx⟩ := select_xid_of_ok asRef cl inst EInst entropy _ c₂ x
    (by exact he) hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨send, q1, hm, hemit, hq1⟩ := DhcpEngineClient.emit_selected_spec asRef cl inst
    { c with lease := none, last_xid := some x, entropy_index := ei }
    (.Release l.configuration.address l.server) x xs hq (by omega)
  rw [hemit, bind_ok] at h
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec q1 _ hq1
  rw [hn, bind_ok] at h
  obtain ⟨q2, rfl, hq2⟩ := notice_of_ok asRef cl inst _ c₁ _ _ hq1 (by simp; omega) h
  exact ⟨x, ei, send, q2, n, hm, by simpa [List.append_assoc] using hq2, rfl, hei,
    by simpa using hx⟩

end Send

end DhcpClientView
