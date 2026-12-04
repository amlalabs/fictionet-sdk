import DhcpEngine.Lemmas.Client.Stage.Quiet

/-! # `Client.choose`, read as the client it leaves

At the end of the collection window `Client.fire_ordinary` takes the first
acceptable offer (`Client.first_acceptable`) and, when there is one,
`Client.choose` keeps a clone of it, moves to REQUESTING with its 'xid',
sends the DHCPREQUEST that selects it and times the first retransmission
(RFC 2131 §3.1 step 3, §4.4.1). A clone of a payload holds the same octets
(`CloneLaw`), so the RFC reads the clone as the offer it copies. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section Code

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Array.index_usize` answering `ok` read the element at the index. -/
theorem index_ok {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize) (o : T)
    (h : Std.Array.index_usize a i = ok o) : a.val[i.val]? = some o := by
  unfold Std.Array.index_usize at h
  split at h
  · simp at h
  · rename_i x hx
    rw [ok_inj h] at hx
    exact hx

/-- `Client.first_acceptable_loop` answers `found` or the row of an offer
before `count`. -/
theorem first_acceptable_loop_spec (a : Std.Array (Option (Offer B)) OFFERS) (count : Usize) :
    ∀ k (found i r : Usize), count.val - i.val = k →
      Client.first_acceptable_loop a count found i = ok r →
      r = found ∨ (r.val < count.val ∧ ∃ o, a.val[r.val]? = some (some o)) := by
  intro k
  induction k with
  | zero =>
    intro found i r hk h
    rw [Client.first_acceptable_loop] at h
    have hn : ¬ (i < count) := fun hlt => by have := (UScalar.lt_equiv _ _).1 hlt; omega
    rw [ite_eq_right hn] at h
    exact Or.inl (ok_inj h).symm
  | succ k ih =>
    intro found i r hk h
    rw [Client.first_acceptable_loop] at h
    have hlt : i < count := (UScalar.lt_equiv _ _).2 (by omega)
    rw [ite_eq_left hlt] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok _ _ _ h
    have hidx := index_ok a i o ho
    obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
    cases b with
    | true =>
      rw [ite_eq_left rfl, Client.first_acceptable_loop] at h
      have hn : ¬ (count < count) := fun hc => by have := (UScalar.lt_equiv _ _).1 hc; omega
      rw [ite_eq_right hn] at h
      have hr := ok_inj h
      subst hr
      right
      refine ⟨(UScalar.lt_equiv _ _).1 hlt, ?_⟩
      cases o with
      | none => simp at hb
      | some o1 => exact ⟨o1, hidx⟩
    | false =>
      rw [ite_eq_right (by simp)] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨i1', hi1', hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hi1'] at hi1
      have hi1e := ok_inj hi1
      subst hi1e
      have h1 : (1#usize).val = 1 := rfl
      exact ih found i1' r (by omega) h

/-- `Client.first_acceptable`: `OFFERS` (none acceptable) or the row of a
held offer. -/
theorem first_acceptable_spec (c : Client B M V D W S OFFERS OUT) (r : Usize)
    (h : Client.first_acceptable asRef cl inst c = ok r) :
    r = OFFERS ∨ (r.val < c.offer_count.val ∧ ∃ o, c.offers.val[r.val]? = some (some o)) := by
  unfold Client.first_acceptable at h
  exact first_acceptable_loop_spec c.offers c.offer_count _ OFFERS 0#usize r rfl h

/-- A message built from a payload is built from any payload holding the
same octets. -/
theorem built_copy (m : Received B) (b' : B) (hB : Built asRef m)
    (hl : asRef.as_ref b' = asRef.as_ref m.payload) :
    Built asRef { payload := b', reading := m.reading } := by
  obtain ⟨p, hp⟩ := hB
  refine ⟨b', ?_⟩
  unfold Received.new at hp ⊢
  obtain ⟨s, hs, hp⟩ := bind_eq_ok _ _ _ hp
  obtain ⟨r, hr, hp⟩ := bind_eq_ok _ _ _ hp
  cases r with
  | Ok mm =>
    obtain ⟨b, hb, hp⟩ := bind_eq_ok _ _ _ hp
    cases b with
    | false => simp at hp
    | true =>
      simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hp
      subst hp
      have hl' : asRef.as_ref b' = asRef.as_ref p := hl
      rw [hl', hs, bind_ok, hr, bind_ok]
      simp only [hb, bind_ok, ↓reduceIte]
  | Err _ => simp at hp

/-- The RFC reads a message from its payload's octets. -/
theorem msgOf_copy (m : Received B) (b' : B) (hl : asRef.as_ref b' = asRef.as_ref m.payload) :
    msgOf asRef { payload := b', reading := m.reading } = msgOf asRef m := by
  unfold msgOf
  rw [show asRef.as_ref ({ payload := b', reading := m.reading } : Received B).payload =
    asRef.as_ref m.payload from hl]

/-- A clone of a held offer (`CloneLaw`) is the same offer to the RFC and to
the code. -/
theorem offer_clone_ok (hlaw : CloneLaw asRef cl) (o o' : Offer B)
    (h : Offer.Insts.CoreCloneClone.clone cl o = ok o') :
    o'.server = o.server ∧ o'.message.reading = o.message.reading ∧
      msgOf asRef o'.message = msgOf asRef o.message ∧
      (Built asRef o.message → Built asRef o'.message) := by
  unfold Offer.Insts.CoreCloneClone.clone at h
  obtain ⟨rm, hrm, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨i, hi, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
  have he := ok_inj h
  subst he
  unfold Received.Insts.CoreCloneClone.clone at hrm
  obtain ⟨t, ht, hrm⟩ := bind_eq_ok _ _ _ hrm
  obtain ⟨m, hm, hrm⟩ := bind_eq_ok _ _ _ hrm
  have hme := ok_inj hrm
  subst hme
  rw [DhcpDerived.message_clone] at hm
  have hmm := ok_inj hm
  subst hmm
  have hl := hlaw _ _ ht
  have hi' : i = o.server := (ok_inj hi).symm
  subst hi'
  exact ⟨rfl, rfl, msgOf_copy asRef o.message t hl, fun hB => built_copy asRef o.message t hB hl⟩

/-- The client `Client.choose` sends its DHCPREQUEST from: REQUESTING with the
chosen offer `o'` and its 'xid', one try, the lease timed from now (the
DHCPREQUEST), the collection window closed. -/
def chooseFrom (c : Client B M V D W S OFFERS OUT) (o' : Offer B) :
    Client B M V D W S OFFERS OUT :=
  { c with
    choose_at := none, phase := .Requesting, xid := o'.message.reading.header.xid,
    tries := 1#u64, request_at := c.now, chosen := some o' }

/-- Result of `Client.choose` on a held offer: clones the offer, queues the
selecting `DHCPREQUEST`, and schedules the first retry. -/
structure ChooseResult (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (o : Offer B) (xs : List (Output B)) where
  offer' : Offer B
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  draw : U64
  next_at : U64
  entropy_index : U64
  clone_ok : Offer.Insts.CoreCloneClone.clone cl o = ok offer'
  message : Client.message asRef cl inst (chooseFrom c offer')
    (.Select offer'.message.reading.header.xid offer'.server
      offer'.message.reading.header.yiaddr) = ok send
  queue_holds : QueueProofs.Holds outputs (xs ++ [.Send send])
  bounded_ok : EInst.bounded entropy c.entropy_index 2000#u64 = ok draw
  next_at_val : next_at.val = c.now.val + 3000 + min draw.val 2000
  entropy_index_val : entropy_index.val = c.entropy_index.val + 1
  client_eq : c₁ = { chooseFrom c offer' with
    outputs := outputs, next_at := some next_at, entropy_index := entropy_index }

/-- `Client.choose` on the held offer `o` in row `row`: a clone `o'` of it is
chosen, the DHCPREQUEST selecting it is queued after `xs`, and the first
retransmission is timed by the draw at the client's index. -/
theorem choose_ok (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (row : Usize) (o : Offer B)
    (h : Client.choose asRef cl inst EInst c entropy row = ok c₁)
    (hrow : c.offers.val[row.val]? = some (some o))
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (hn : c.now.val ≤ 2 ^ 62) (he : c.entropy_index.val ≤ 2 ^ 62 + 12) :
    Nonempty (ChooseResult asRef cl inst EInst entropy c c₁ o xs) := by
  unfold Client.choose at h
  obtain ⟨o0, ho0, h⟩ := bind_eq_ok _ _ _ h
  rw [index_ok c.offers row o0 ho0, Option.some.injEq] at hrow
  subst hrow
  obtain ⟨offer, hoff, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨o', hcl, hoff⟩ := bind_eq_ok _ _ _ hoff
  have hoe := ok_inj hoff
  subst hoe
  obtain ⟨⟨offer1, X, Sv, A⟩, h4, h⟩ := bind_eq_ok _ _ _ h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
  simp only [uncurry_apply_pair] at h
  obtain ⟨c3, hem, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨send, q, hmsg, ⟨hq', rfl⟩⟩ := emit_ok_spec asRef cl inst _ c3 _ hem xs hq hroom
  obtain ⟨x, t, ei, ⟨hx, ht, hei, rfl⟩⟩ := schedule_retry_first_spec asRef cl inst EInst entropy
    _ c₁ h (show c.now.val ≤ 2 ^ 62 from hn)
    (show c.entropy_index.val < 2 ^ 63 by omega) rfl
  exact ⟨{
    offer' := o'
    send := send
    outputs := q
    draw := x
    next_at := t
    entropy_index := ei
    clone_ok := hcl
    message := hmsg
    queue_holds := hq'
    bounded_ok := hx
    next_at_val := ht
    entropy_index_val := hei
    client_eq := rfl
  }⟩

end Code

end DhcpClientStart
