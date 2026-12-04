import DhcpEngine.Effect.Client.Fire
import DhcpEngine.Lemmas.Client.Stage.OneStep

/-! # What the probe and command code leaves

Per-function specs of the code the probe results and the commands run
(`engines/dhcp/src/lib.rs`), each read from a call that returned `ok`: the
client after it, field by field. A call that draws a random word returns
`ok` only when the draw did, so these specs take the call's result, not the
draws', as their hypothesis. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

section Code

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `x + 1` on a counter at most `2^62`. -/
theorem add_one_of_ok (x i : U64) (hx : x.val ≤ 2 ^ 62) (h : x + 1#u64 = ok i) :
    i.val = x.val + 1 := by
  obtain ⟨i', hi', hv⟩ := Library.ok_of_spec (U64.add_spec (x := x) (y := 1#u64) (by scalar_tac))
  rw [hi', Result.ok.injEq] at h
  subst h
  rw [hv]
  rfl

/-- `Client.select_xid` that returned `ok`: the identifier is the entropy
word at the client's index, or, with sequential identifiers, the one after
the last it picked; the client records it and moves past one word. -/
theorem select_xid_of_ok (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (xid : U32)
    (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.select_xid asRef cl inst EInst c entropy = ok (xid, c')) :
    ∃ ei', c' = { c with last_xid := some xid, entropy_index := ei' } ∧
      ei'.val = c.entropy_index.val + 1 ∧
      (EInst.word entropy c.entropy_index = ok xid ∨
        (c.config.transaction_identifiers = .Sequential ∧
          ∃ prev, c.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)) := by
  unfold Client.select_xid at h
  rw [DhcpEngineSend.transaction_sequence_spec, bind_ok] at h
  obtain ⟨⟨s1, x1⟩, hm, h⟩ := bind_eq_ok _ _ _ h
  simp only [uncurry_apply_pair] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok _ _ _ h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hcase : s1 = c ∧ (EInst.word entropy c.entropy_index = ok x1 ∨
      (c.config.transaction_identifiers = .Sequential ∧
        ∃ prev, c.last_xid = some prev ∧ x1 = U32.wrapping_add prev 1#u32)) := by
    cases hp : c.config.transaction_identifiers with
    | Random | Reuse =>
      simp only [hp] at hm
      obtain ⟨w, hw, hm⟩ := bind_eq_ok _ _ _ hm
      simp only [Result.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, Or.inl hw⟩
    | Sequential =>
      simp only [hp] at hm
      cases hl : c.last_xid with
      | none =>
        simp only [hl] at hm
        obtain ⟨w, hw, hm⟩ := bind_eq_ok _ _ _ hm
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨rfl, Or.inl hw⟩
      | some prev =>
        simp only [hl] at hm
        obtain ⟨w, hw, hm⟩ := bind_eq_ok _ _ _ hm
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hlift : lift (core.num.U32.wrapping_add prev 1#u32) =
            ok (U32.wrapping_add prev 1#u32) := rfl
        rw [hlift, Result.ok.injEq] at hw
        exact ⟨rfl, Or.inr ⟨rfl, prev, rfl, hw.symm⟩⟩
  obtain ⟨rfl, hx⟩ := hcase
  exact ⟨i, rfl, add_one_of_ok _ _ he hi, hx⟩

/-- `Client.restart` that returned `ok`: INIT, everything of the exchange
dropped, the next start after the delay plus one to ten seconds. The index
may be a few words past `2^62` (a restart after the draws of its stage). -/
theorem restart_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (delay : U64)
    (hn : c.now.val ≤ 2 ^ 62) (he : c.entropy_index.val ≤ 2 ^ 62 + 16) (hd : delay.val ≤ 10000)
    (h : Client.restart asRef cl inst EInst c entropy delay = ok c₁) :
    ∃ t ei' a, c₁ = { c with
        next_at := some t,
        choose_at := none,
        phase := Phase.Init,
        entropy_index := ei',
        tries := 0#u64,
        known_tried := false,
        inform_address := none,
        offer_count := 0#usize,
        lease := none,
        candidate := none,
        chosen := none,
        remembered := none,
        offers := a } ∧
      ei'.val = c.entropy_index.val + 1 ∧
      c.now.val + delay.val + 1000 ≤ t.val ∧
      t.val ≤ c.now.val + delay.val + 10000 := by
  unfold Client.restart at h
  obtain ⟨j, hj, h⟩ := bind_eq_ok _ _ _ h
  have hjv : j.val ≤ 9000 := by
    unfold draw at hj
    obtain ⟨x, hx, hj⟩ := bind_eq_ok _ _ _ hj
    obtain ⟨y, hy, hyv⟩ := DhcpEngineClient.draw_spec EInst entropy c.entropy_index 9000#u64 x hx
    unfold draw at hy
    rw [hx, bind_ok] at hy
    rw [hy, Result.ok.injEq] at hj
    subst hj
    exact hyv
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (U64.add_spec (x := c.now) (y := delay) (by scalar_tac))
  rw [hi, bind_ok] at h
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U64.add_spec (x := i) (y := 1000#u64) (by scalar_tac))
  rw [hi1, bind_ok] at h
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U64.add_spec (x := i1) (y := j) (by scalar_tac))
  rw [hi2, bind_ok] at h
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (U64.add_spec (x := c.entropy_index) (y := 1#u64) (by scalar_tac))
  rw [hi3, bind_ok] at h
  obtain ⟨a, ha⟩ := DhcpEngineClient.clear_offers_spec asRef cl inst { c with
    next_at := some i2, phase := Phase.Init, entropy_index := i3,
    lease := none, candidate := none, chosen := none, remembered := none }
  rw [ha, bind_ok, Result.ok.injEq] at h
  have h1000 : (1000#u64).val = 1000 := rfl
  have h1 : (1#u64).val = 1 := rfl
  have e1 : i3.val = c.entropy_index.val + 1 := by rw [hi3v, h1]
  have e2 : c.now.val + delay.val + 1000 ≤ i2.val := by rw [hi2v, hi1v, hiv, h1000]; omega
  have e3 : i2.val ≤ c.now.val + delay.val + 10000 := by rw [hi2v, hi1v, hiv, h1000]; omega
  exact ⟨i2, i3, a, ⟨h.symm, e1, e2, e3⟩⟩

/-- `Client.notice` that returned `ok`, with room in the queue. -/
theorem notice_of_ok (c c₁ : Client B M V D W S OFFERS OUT) (n : Notice B) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (hr : xs.length < OUT.val)
    (h : Client.notice asRef cl inst c n = ok c₁) :
    ∃ q, c₁ = { c with outputs := q } ∧ QueueProofs.Holds q (xs ++ [.Notice n]) := by
  obtain ⟨q, hn, hq'⟩ := DhcpEngineClient.notice_spec asRef cl inst c xs hq n hr
  rw [hn, Result.ok.injEq] at h
  exact ⟨q, h.symm, hq'⟩

/-- A client with its own candidate field set again is itself. -/
theorem with_candidate_self (c : Client B M V D W S OFFERS OUT) (o : Option (Lease B))
    (h : o = c.candidate) : { c with candidate := o } = c := by
  subst h; rfl

/-- Result of `Client.decline` on a candidate lease: queues `DHCPDECLINE` with
a selected `xid` and restarts after at least ten seconds. -/
structure DeclineResult (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (l : Lease B) (xs : List (Output B)) where
  xid : U32
  ei1 : U64
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  next_at : U64
  ei' : U64
  offers : Array (Option (Offer B)) OFFERS
  ei1_val : ei1.val = c.entropy_index.val + 1
  message : Client.message asRef cl inst { c with last_xid := some xid, entropy_index := ei1 }
    (.Decline l.configuration.address l.server) = ok send
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Send { send with xid := xid }])
  client_eq : c₁ = { ({ ({ c with last_xid := some xid, entropy_index := ei1 } :
          Client B M V D W S OFFERS OUT) with outputs := outputs } : Client B M V D W S OFFERS OUT) with
    next_at := some next_at,
    choose_at := none,
    phase := Phase.Init,
    entropy_index := ei',
    tries := 0#u64,
    known_tried := false,
    inform_address := none,
    offer_count := 0#usize,
    lease := none,
    candidate := none,
    chosen := none,
    remembered := none,
    offers := offers }
  ei'_val : ei'.val = c.entropy_index.val + 2
  delay_lo : c.now.val + 11000 ≤ next_at.val
  delay_hi : next_at.val ≤ c.now.val + 20000
  xid_rule : EInst.word entropy c.entropy_index = ok xid ∨
    (c.config.transaction_identifiers = .Sequential ∧
      ∃ prev, c.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)

/-- `Client.decline` on the lease under check: the DHCPDECLINE of its
address to its server, with an identifier the client selects, queued after
`xs`, then a restart after ten seconds. -/
theorem decline_of_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hc : c.candidate = some l) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (hn : c.now.val ≤ 2 ^ 62) (he : c.entropy_index.val ≤ 2 ^ 62)
    (h : Client.decline asRef cl inst EInst c entropy = ok c₁) :
    Nonempty (DeclineResult asRef cl inst EInst entropy c c₁ l xs) := by
  unfold Client.decline at h
  simp only [hc, bind_ok, uncurry_apply_pair] at h
  rw [with_candidate_self c (some l) hc.symm] at h
  obtain ⟨⟨xid, c'⟩, hsel, h⟩ := bind_eq_ok _ _ _ h
  simp only [uncurry_apply_pair] at h
  obtain ⟨ei1, rfl, hei1, hx⟩ := select_xid_of_ok asRef cl inst EInst entropy c c' xid (by omega) hsel
  obtain ⟨send, q', hmsg, ⟨hemit, hq'⟩⟩ :=
    DhcpEngineClient.emit_selected_spec asRef cl inst
      { c with last_xid := some xid, entropy_index := ei1 }
      (.Decline l.configuration.address l.server) xid xs hq hroom
  rw [hemit, bind_ok] at h
  obtain ⟨t, ei', a, ⟨rfl, hei', ht1, ht2⟩⟩ := restart_of_ok asRef cl inst EInst entropy _ c₁ 10000#u64
    (by exact hn) (by rw [hei1]; omega) (le_of_eq rfl) h
  have h10 : (10000#u64).val = 10000 := rfl
  dsimp only at ht1 ht2 hei'
  rw [h10] at ht1 ht2
  have hA : c.now.val + 11000 ≤ t.val := by
    have e : c.now.val + 10000 + 1000 = c.now.val + 11000 := Nat.add_assoc _ _ _
    exact e ▸ ht1
  have hB : t.val ≤ c.now.val + 20000 := by
    have e : c.now.val + 10000 + 10000 = c.now.val + 20000 := Nat.add_assoc _ _ _
    exact e ▸ ht2
  exact ⟨{
    xid := xid
    ei1 := ei1
    send := send
    outputs := q'
    next_at := t
    ei' := ei'
    offers := a
    ei1_val := hei1
    message := hmsg
    queue_holds := hq'
    client_eq := rfl
    ei'_val := by rw [hei', hei1]
    delay_lo := hA
    delay_hi := hB
    xid_rule := hx
  }⟩

/-- `Client.bind` on the lease under check: BOUND with that lease, nothing
retransmitted, the exchange's offers dropped; it queues after `xs` at most
three outputs, none a send. -/
theorem bind_of_ok (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hc : c.candidate = some l) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length + 3 ≤ OUT.val)
    (h : Client.bind asRef cl inst c = ok c₁) :
    ∃ a q' new, c₁ = { c with
        next_at := none, phase := Phase.Bound, lease := some l, candidate := none,
        chosen := none, remembered := none, choose_at := none, offer_count := 0#usize,
        offers := a, outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ new) ∧ new.length ≤ 3 ∧ ∀ o ∈ new, ∀ s, o ≠ .Send s := by
  unfold Client.bind at h
  simp only [core.option.Option.take, uncurry_apply_pair, hc] at h
  obtain ⟨conf, -, h⟩ := bind_eq_ok _ _ _ h
  let c1 : Client B M V D W S OFFERS OUT := { c with
    next_at := none, phase := Phase.Bound, lease := some l, candidate := none,
    chosen := none, remembered := none }
  obtain ⟨a, hclr⟩ := DhcpEngineClient.clear_offers_spec asRef cl inst c1
  rw [hclr, bind_ok] at h
  let c2 : Client B M V D W S OFFERS OUT := { c1 with
    choose_at := none, offer_count := 0#usize, offers := a }
  obtain ⟨q1, hn1, hq1⟩ :=
    DhcpEngineClient.notice_spec asRef cl inst c2 xs hq (.Initialized conf) (by omega)
  rw [hn1, bind_ok] at h
  let c3 : Client B M V D W S OFFERS OUT := { c2 with outputs := q1 }
  obtain ⟨q2, hp2, hq2⟩ := DhcpEngineClient.push_spec asRef cl inst c3
    (xs ++ [.Notice (.Initialized conf)]) hq1 (.AnnounceAddress l.configuration.address)
    (by simp; omega)
  rw [hp2, bind_ok] at h
  have hnew2 : ∀ o ∈ [Output.Notice (.Initialized conf), .AnnounceAddress l.configuration.address],
      ∀ s, o ≠ .Send s := by
    intro o ho s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp
  cases hprev : c.previous_address with
  | none =>
    simp only [c3, c2, c1, hprev, Result.ok.injEq] at h
    subst h
    exact ⟨a, q2, _, ⟨rfl, by simpa [List.append_assoc] using hq2, by simp, hnew2⟩⟩
  | some old =>
    simp only [c3, c2, c1, hprev] at h
    by_cases hne : old = l.configuration.address
    · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      subst h
      refine ⟨a, q2, _, ⟨?_, by simpa [List.append_assoc] using hq2, by simp, hnew2⟩⟩
      rw [hne]
    · have hb : (old != l.configuration.address) = true := by simp [hne]
      simp only [hb, ↓reduceIte] at h
      obtain ⟨q3, rfl, hq3⟩ := notice_of_ok asRef cl inst _ c₁ _
        (xs ++ [.Notice (.Initialized conf)] ++ [.AnnounceAddress l.configuration.address]) hq2
        (by simp; omega) h
      refine ⟨a, q3, [.Notice (.Initialized conf), .AnnounceAddress l.configuration.address,
        .Notice (.AddressChanged old l.configuration.address)], ⟨rfl,
        by simpa [List.append_assoc] using hq3, by simp, ?_⟩⟩
      intro o ho s
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> simp

end Code

end DhcpClientView
