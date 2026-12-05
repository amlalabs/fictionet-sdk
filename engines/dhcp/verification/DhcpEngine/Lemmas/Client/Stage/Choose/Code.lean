import DhcpEngine.Effect.Client.Choose
import DhcpEngine.Lemmas.Client.Stage.Quiet
import DhcpEngine.Effect.Received.New
import DhcpEngine.Effect.Received.Clone
import DhcpEngine.Effect.Client.OfferClone
import DhcpEngine.Effect.Client.FirstAcceptable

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

/-- A scan of the offer rows answers `found` or the row of an offer before
`count`. -/
theorem firstAcceptableRun_spec {a : Std.Array (Option (Offer B)) OFFERS} {count found i r : Usize}
    (run : DhcpEffect.FirstAcceptableRun a count found i r) :
    r = found ∨ (r.val < count.val ∧ ∃ o, a.val[r.val]? = some (some o)) := by
  induction run with
  | done _ => exact Or.inl rfl
  | @taken found i r o hm ho _ rest _ =>
    cases rest with
    | done _ =>
      right
      exact ⟨(UScalar.lt_equiv _ _).1 hm, o, index_ok a i _ ho⟩
    | taken hc _ _ _ => exact absurd hc (fun h => by have := (UScalar.lt_equiv _ _).1 h; omega)
    | empty hc _ _ _ => exact absurd hc (fun h => by have := (UScalar.lt_equiv _ _).1 h; omega)
    | refused hc _ _ _ _ => exact absurd hc (fun h => by have := (UScalar.lt_equiv _ _).1 h; omega)
  | empty _ _ _ _ ih => exact ih
  | refused _ _ _ _ _ ih => exact ih

/-- `Client.first_acceptable`: `OFFERS` (none acceptable) or the row of a
held offer. -/
theorem first_acceptable_spec (c : Client B M V D W S OFFERS OUT) (r : Usize)
    (h : Client.first_acceptable asRef cl inst c = ok r) :
    r = OFFERS ∨ (r.val < c.offer_count.val ∧ ∃ o, c.offers.val[r.val]? = some (some o)) :=
  firstAcceptableRun_spec ((DhcpEffect.first_acceptable_effect asRef cl inst c r).mp h)

/-- A message built from a payload is built from any payload holding the
same octets. -/
theorem built_copy (m : Received B) (b' : B) (hB : Built asRef m)
    (hl : asRef.as_ref b' = asRef.as_ref m.payload) :
    Built asRef { m with payload := b' } := by
  obtain ⟨p, hp⟩ := hB
  refine ⟨b', ?_⟩
  generalize hom : some m = om at hp
  cases (DhcpEffect.received_new_effect asRef p om).mp hp with
  | undecoded _ _ => cases hom
  | wrong_way _ _ _ => cases hom
  | built hs hd hb =>
    obtain rfl := Option.some.inj hom
    have hl' : asRef.as_ref b' = asRef.as_ref p := hl
    exact (DhcpEffect.received_new_effect asRef b' _).mpr (.built (hl'.trans hs) hd hb)

/-- The RFC reads a message from its payload's octets. -/
theorem msgOf_copy (m : Received B) (b' : B) (hl : asRef.as_ref b' = asRef.as_ref m.payload) :
    msgOf asRef { m with payload := b' } = msgOf asRef m := by
  unfold msgOf
  rw [show asRef.as_ref ({ m with payload := b' } : Received B).payload =
    asRef.as_ref m.payload from hl]

/-- A clone of a held offer (`CloneLaw`) is the same offer to the RFC and to
the code. -/
theorem offer_clone_ok (hlaw : CloneLaw asRef cl) (o o' : Offer B)
    (h : Offer.Insts.CoreCloneClone.clone cl o = ok o') :
    o'.server = o.server ∧ o'.message.reading = o.message.reading ∧
      msgOf asRef o'.message = msgOf asRef o.message ∧
      (Built asRef o.message → Built asRef o'.message) := by
  cases (DhcpEffect.offer_clone_effect cl o o').mp h with
  | run hrm =>
    cases (DhcpEffect.received_clone_effect cl o.message _).mp hrm with
    | @run t rd ht hm =>
      rw [DhcpDerived.message_clone] at hm
      obtain rfl := ok_inj hm
      have hl := hlaw _ _ ht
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
  cases (DhcpEffect.choose_effect asRef cl inst EInst c entropy row c₁).mp h with
  | @run o0 offer c3 c4 ho0 hc hem h =>
  rw [index_ok c.offers row o0 ho0, Option.some.injEq] at hrow
  subst hrow
  cases hc with
  | @some _ o' hcl =>
  obtain ⟨send, q, hmsg, ⟨hq', rfl⟩⟩ := emit_ok_spec asRef cl inst _ _ _ hem xs hq hroom
  obtain ⟨x, t, ei, ⟨hx, ht, hei, rfl⟩⟩ := schedule_retry_first_spec asRef cl inst EInst entropy
    _ _ h (show c.now.val ≤ 2 ^ 62 from hn)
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
