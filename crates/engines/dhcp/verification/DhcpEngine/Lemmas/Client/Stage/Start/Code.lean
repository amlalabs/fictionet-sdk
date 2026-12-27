import DhcpEngine.Effect.Client.Start
import DhcpEngine.Effect.Client.RebootAddress
import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Effect.Client.NewTransaction
import DhcpEngine.Lemmas.Client.Stage.Timer
import DhcpEngine.Effect.Client.KnownOrBroadcast

/-! # `Client.start`, read as the client it leaves

`Client.start` (`crates/engines/dhcp/src/lib.rs`) begins an exchange from INIT or
INIT-REBOOT: it records the start, empties the offer table, draws a new
'xid' (the entropy source's word at the client's index: a start forgets the
last 'xid', RFC 2131 §4.1), sends a DHCPDISCOVER or, from INIT-REBOOT with
a remembered lease, a DHCPREQUEST for the remembered address, and times the
first retransmission (`Client.schedule_retry`). The specs below give the
client it leaves, field by field, and the message it queued. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientView (bind_eq_ok)

namespace DhcpClientStart

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  rw [Result.ok.injEq] at h; exact h

section Code

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.select_xid` from a client that has picked no 'xid' since it
started: the entropy source's word at the client's index, and one word
drawn. -/
theorem select_xid_fresh_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (x : U32)
    (h : Client.select_xid asRef cl inst EInst c entropy = ok (x, c'))
    (hl : c.last_xid = none) (_he : c.entropy_index.val < 2 ^ 63) :
    ∃ ei : U64, EInst.word entropy c.entropy_index = ok x ∧
      ei.val = c.entropy_index.val + 1 ∧
      c' = { c with last_xid := some x, entropy_index := ei } := by
  obtain ⟨ei, e, hei, hx⟩ := DhcpEffect.select_xid_reads asRef cl inst EInst h
  rcases hx with ⟨-, hw⟩ | ⟨-, prev, hp, -⟩
  · exact ⟨ei, hw, hei, e⟩
  · rw [hl] at hp; cases hp

/-- `Client.new_transaction` from a client that has picked no 'xid' since
it started: the word at the client's index is the new 'xid', the request
counts from now, one try. -/
theorem new_transaction_fresh_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (h : Client.new_transaction asRef cl inst EInst c entropy = ok c')
    (hl : c.last_xid = none) (he : c.entropy_index.val < 2 ^ 63) :
    ∃ (w : U32) (ei : U64), EInst.word entropy c.entropy_index = ok w ∧
      ei.val = c.entropy_index.val + 1 ∧
      c' = { c with
        xid := w, last_xid := some w, entropy_index := ei, tries := 1#u64,
        request_at := c.now } := by
  cases (DhcpEffect.new_transaction_effect asRef cl inst EInst c entropy c').mp h with
  | @run x c2 hs =>
    obtain ⟨ei, hw, hei, rfl⟩ := select_xid_fresh_spec asRef cl inst EInst entropy c c2 x hs hl he
    exact ⟨x, ei, hw, ⟨hei, rfl⟩⟩

/-- `draw` answering `ok` read a bounded word, clamped to the bound. -/
theorem draw_ok_spec (entropy : E) (index upper j : U64)
    (h : draw EInst entropy index upper = ok j) :
    ∃ x, EInst.bounded entropy index upper = ok x ∧ j.val = min x.val upper.val := by
  exact DhcpEffect.draw_ok h

/-- `Client.schedule_retry` before the first retransmission (one try): the
retransmission moment is 4 s less 1 s plus the draw at the client's index
from now (RFC 2131 §4.1), and one more word is drawn. -/
theorem schedule_retry_first_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (h : Client.schedule_retry asRef cl inst EInst c entropy = ok c')
    (hn : c.now.val ≤ 2 ^ 62) (_he : c.entropy_index.val < 2 ^ 63) (htries : c.tries = 1#u64) :
    ∃ (x t ei : U64), EInst.bounded entropy c.entropy_index 2000#u64 = ok x ∧
      t.val = c.now.val + 3000 + min x.val 2000 ∧ ei.val = c.entropy_index.val + 1 ∧
      c' = { c with next_at := some t, entropy_index := ei } := by
  obtain ⟨t, ei, x, ⟨e, hei, hx, ht⟩⟩ := DhcpEffect.schedule_retry_reads asRef cl inst EInst h
  have hrc : DhcpClientView.retryCenter (c.tries.val - 1) = 4000 := by rw [htries]; decide
  exact ⟨x, t, ei, ⟨hx, by omega, hei, e⟩⟩

/-- The client `Client.start` sends a DHCPDISCOVER from (`Client.message`
and `Client.emit` read it): the start recorded, offers emptied, a fresh
'xid', SELECTING, no remembered lease, the destination the known server or
the limited broadcast address. -/
def discoverFrom (c : Client B M V D W S OFFERS OUT) (a : Array (Option (Offer B)) OFFERS)
    (w : U32) (ei : U64) : Client B M V D W S OFFERS OUT :=
  { c with
    started_at := c.now, offer_count := 0#usize, offers := a, choose_at := none,
    xid := w, last_xid := some w, entropy_index := ei, tries := 1#u64, request_at := c.now,
    phase := .Selecting, discover_secs := 0#u16,
    discover_destination := DhcpEngineSend.knownDest false c.config.known_server,
    remembered := none }

/-- The client `Client.start` sends a DHCPREQUEST for the remembered address
from: the start recorded, offers emptied, a fresh 'xid', REBOOTING. -/
def rebootFrom (c : Client B M V D W S OFFERS OUT) (a : Array (Option (Offer B)) OFFERS)
    (w : U32) (ei : U64) : Client B M V D W S OFFERS OUT :=
  { c with
    started_at := c.now, offer_count := 0#usize, offers := a, choose_at := none,
    xid := w, last_xid := some w, entropy_index := ei, tries := 1#u64, request_at := c.now,
    phase := .Rebooting }

/-- What `Client.start` leaves, from the client `cm` it sends from: the
words it drew (the 'xid' at the client's index, then the draw that times
the first retransmission), the message queued after `xs`, and the
retransmission moment. -/
structure StartDone (entropy : E) (c c₁ cm : Client B M V D W S OFFERS OUT)
    (xs : List (Output B)) (kind : Kind) (send : Send) (w : U32) : Prop where
  word : EInst.word entropy c.entropy_index = ok w
  ei1 : cm.entropy_index.val = c.entropy_index.val + 1
  message : Client.message asRef cl inst cm kind = ok send
  draw : ∃ x t ei, EInst.bounded entropy cm.entropy_index 2000#u64 = ok x ∧
    t.val = c.now.val + 3000 + min x.val 2000 ∧ ei.val = c.entropy_index.val + 2 ∧
    ∃ q, QueueProofs.Holds q (xs ++ [.Send send]) ∧
      c₁ = { cm with
        discover_sent := (match kind with | .Discover => true | _ => cm.discover_sent),
        outputs := q, next_at := some t, entropy_index := ei }

/-- `Client.emit` answering `ok`: the message `Client.message` builds is
queued. -/
theorem emit_ok_spec (d c3 : Client B M V D W S OFFERS OUT) (k : Kind)
    (h : Client.emit asRef cl inst d k = ok c3) (xs : List (Output B))
    (hq : QueueProofs.Holds d.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ send q, Client.message asRef cl inst d k = ok send ∧
      QueueProofs.Holds q (xs ++ [.Send send]) ∧
      c3 = { d with
        discover_sent := (match k with | .Discover => true | _ => d.discover_sent),
        outputs := q } := by
  obtain ⟨send, q, hmsg, ⟨hem, hq'⟩⟩ := DhcpEngineClient.emit_spec asRef cl inst d k xs hq hroom
  rw [hem, Result.ok.injEq] at h
  exact ⟨send, q, hmsg, ⟨hq', h.symm⟩⟩

/-- `Client.reboot_address` outside INIT-REBOOT, or with no remembered
lease. -/
theorem reboot_address_none (d : Client B M V D W S OFFERS OUT) (o : Option U32)
    (ho : Client.reboot_address asRef cl inst d = ok o)
    (h : d.phase = .InitReboot → d.remembered = none) : o = none := by
  rw [DhcpEffect.reboot_address_eq, Result.ok.injEq] at ho
  subst ho
  unfold DhcpEffect.rebootOf
  cases hp : d.phase <;> try rfl
  rw [h hp]; rfl

/-- `Client.reboot_address` in INIT-REBOOT with a remembered lease. -/
theorem reboot_address_some (d : Client B M V D W S OFFERS OUT) (o : Option U32) (l : Lease B)
    (ho : Client.reboot_address asRef cl inst d = ok o)
    (hp : d.phase = .InitReboot) (hl : d.remembered = some l) :
    o = some l.configuration.address := by
  rw [DhcpEffect.reboot_address_eq, Result.ok.injEq] at ho
  subst ho
  unfold DhcpEffect.rebootOf
  rw [hp, hl]; rfl

/-- `Client.start` with no remembered lease to reboot sends a DHCPDISCOVER. -/
theorem start_discover_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.start asRef cl inst EInst c entropy = ok c₁)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (hn : c.now.val ≤ 2 ^ 62) (he : c.entropy_index.val ≤ 2 ^ 62 + 12)
    (hr : c.phase = .InitReboot → c.remembered = none) :
    ∃ a w ei send, StartDone asRef cl inst EInst entropy c c₁ (discoverFrom c a w ei) xs
      .Discover send w := by
  have ha := DhcpEngineSend.clear_offers_eq asRef cl inst { c with started_at := c.now }
  generalize Array.repeat OFFERS none = a at ha
  cases (DhcpEffect.start_effect asRef cl inst EInst c entropy c₁).mp h with
  | reboot h1 hnt ho hem h =>
    cases DhcpEffect.ok_inj (ha.symm.trans h1)
    obtain ⟨w, ei, hw, ⟨hei, rfl⟩⟩ := new_transaction_fresh_spec asRef cl inst EInst entropy _ _
      hnt rfl (show c.entropy_index.val < 2 ^ 63 by omega)
    cases reboot_address_none asRef cl inst _ _ ho hr
  | discover h1 hnt ho hi hem h =>
  cases DhcpEffect.ok_inj (ha.symm.trans h1)
  obtain ⟨w, ei, hw, ⟨hei, rfl⟩⟩ := new_transaction_fresh_spec asRef cl inst EInst entropy _ _
    hnt rfl (show c.entropy_index.val < 2 ^ 63 by omega)
  have hei' : ei.val = c.entropy_index.val + 1 := hei
  rw [DhcpEngineSend.known_or_broadcast_eq] at hi
  have hi' := ok_inj hi
  subst hi'
  obtain ⟨send, q, hmsg, ⟨hq', rfl⟩⟩ := emit_ok_spec asRef cl inst _ _ _ hem xs hq hroom
  obtain ⟨x, t, ei2, ⟨hx, ht, hei2, rfl⟩⟩ := schedule_retry_first_spec asRef cl inst EInst entropy
    _ _ h (show c.now.val ≤ 2 ^ 62 from hn) (show ei.val < 2 ^ 63 by omega) rfl
  have hei2' : ei2.val = ei.val + 1 := hei2
  exact ⟨a, w, ei, ⟨send, ⟨hw, hei, hmsg, ⟨x, t, ei2, ⟨hx, ht, by rw [hei2', hei', Nat.add_assoc], ⟨q, hq', rfl⟩⟩⟩⟩⟩⟩

/-- `Client.start` from INIT-REBOOT with a remembered lease `l` sends a
DHCPREQUEST for its address. -/
theorem start_reboot_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (l : Lease B)
    (h : Client.start asRef cl inst EInst c entropy = ok c₁)
    (xs : List (Output B)) (hq : QueueProofs.Holds c.outputs xs) (hroom : xs.length < OUT.val)
    (hn : c.now.val ≤ 2 ^ 62) (he : c.entropy_index.val ≤ 2 ^ 62 + 12)
    (hp : c.phase = .InitReboot) (hl : c.remembered = some l) :
    ∃ a w ei send, StartDone asRef cl inst EInst entropy c c₁ (rebootFrom c a w ei) xs
      (.Reboot l.configuration.address) send w := by
  have ha := DhcpEngineSend.clear_offers_eq asRef cl inst { c with started_at := c.now }
  generalize Array.repeat OFFERS none = a at ha
  cases (DhcpEffect.start_effect asRef cl inst EInst c entropy c₁).mp h with
  | discover h1 hnt ho hi hem h =>
    cases DhcpEffect.ok_inj (ha.symm.trans h1)
    obtain ⟨w, ei, hw, ⟨hei, rfl⟩⟩ := new_transaction_fresh_spec asRef cl inst EInst entropy _ _
      hnt rfl (show c.entropy_index.val < 2 ^ 63 by omega)
    cases reboot_address_some asRef cl inst _ _ l ho hp hl
  | reboot h1 hnt ho hem h =>
  cases DhcpEffect.ok_inj (ha.symm.trans h1)
  obtain ⟨w, ei, hw, ⟨hei, rfl⟩⟩ := new_transaction_fresh_spec asRef cl inst EInst entropy _ _
    hnt rfl (show c.entropy_index.val < 2 ^ 63 by omega)
  have hei' : ei.val = c.entropy_index.val + 1 := hei
  have hon := reboot_address_some asRef cl inst _ _ l ho hp hl
  cases hon
  obtain ⟨send, q, hmsg, ⟨hq', rfl⟩⟩ := emit_ok_spec asRef cl inst _ _ _ hem xs hq hroom
  obtain ⟨x, t, ei2, ⟨hx, ht, hei2, rfl⟩⟩ := schedule_retry_first_spec asRef cl inst EInst entropy
    _ _ h (show c.now.val ≤ 2 ^ 62 from hn) (show ei.val < 2 ^ 63 by omega) rfl
  have hei2' : ei2.val = ei.val + 1 := hei2
  exact ⟨a, w, ei, ⟨send, ⟨hw, hei, hmsg, ⟨x, t, ei2, ⟨hx, ht, by rw [hei2', hei', Nat.add_assoc], ⟨q, hq', rfl⟩⟩⟩⟩⟩⟩

end Code

end DhcpClientStart
