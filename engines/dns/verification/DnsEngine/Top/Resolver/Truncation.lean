import DnsEngine.Top.Resolver.Limits
import DnsEngine.Effect.TakeReply.Header
import DnsEngine.Effect.TakeReply.Retry
import DnsEngine.Effect.Tick.ClearQueries
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Effect.Reply.TakeReply
import DnsEngine.Effect.Reply.AgainOverTcp

/-! # Truncated replies over every run

RFC 2181 9: "When a DNS client receives a reply with TC set, it should
ignore that response, and query again, using a mechanism, such as a TCP
connection, that will permit larger replies." RFC 2181 3 makes that a
requirement.

`truncated_replies_handled`: in every run of the translated engine (from any
state, so in particular from `Dns::new`), whenever a reply with TC set is handed in the way the stack hands
one in (`Call.reply`) and `reply_lookup` names a lookup, the resolver does
not use it (`take_reply` never returns `Answer`). A truncated reply over TCP
ends the lookup (`Failure::Truncated`: no larger channel is left). Over UDP,
either the lookup ends, or it stays with its request, now on TCP (`tcp` set,
which makes every query `service_one` sends for it go over a TCP
connection), with no transmissions outstanding and due at once. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

variable {B : Type} {L S A C Q P X R : Usize}

local macro "wire(" l:term ")" : term => `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $l)

theorem clear_queries_rows (s : Dns L S A C Q P X) (slot : Usize) :
    Ok (tick.Dns.clear_queries s slot) (fun s' => s'.lookups = s.lookups ∧ s'.now = s.now) := by
  intro s' h
  cases (DnsEffect.Tick.clear_queries_effect s s' slot).mp h with
  | none => exact ⟨rfl, rfl⟩
  | dropped => exact ⟨rfl, rfl⟩

theorem restart_rows (s : Dns L S A C Q P X) (slot : Usize) :
    Ok (retry.Dns.restart s slot) (fun s' => s'.now = s.now ∧
      s'.lookups.count = s.lookups.count ∧ ∀ p, s.lookups.rows.val[slot.val]? = some p →
        s'.lookups.rows.val[slot.val]? = some { p with attempt_count := 0#usize, next := s.now }) := by
  intro s' h
  match (DnsEffect.Retry.restart_effect s s' slot).mp h with
  | .run (s1 := s1) (row := row) (clear := clear) (read := read) =>
    obtain ⟨hl, hn⟩ := clear_queries_rows s slot s1 clear
    obtain ⟨hsl, hrow⟩ := arr_index _ _ _ read
    refine ⟨hn, by rw [DnsEffect.Lib.withRow_count, hl], fun p hp => ?_⟩
    have hp1 : s1.lookups.rows.val[slot.val]? = some p := by rw [hl]; exact hp
    have hrp : row = p := by
      rw [hrow]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp1)
    subst hrp
    rw [DnsEffect.Lib.withRow_rows, hn]
    exact DnsEngineTakeReplyRetry.set_get _ slot _ _ hp1

theorem spend_rows (s : Dns L S A C Q P X) (slot : Usize) :
    Ok (retry.Dns.spend s slot) (fun s' => s'.now = s.now ∧
      s'.lookups.count = s.lookups.count ∧ ∀ p, s.lookups.rows.val[slot.val]? = some p →
        ∃ rem, s'.lookups.rows.val[slot.val]? = some { p with remaining := rem }) := by
  intro s' h
  match (DnsEffect.Retry.spend_effect s s' slot).mp h with
  | .spent (row := row) (rem := rem) (read := read) .. =>
    obtain ⟨hsl, hrow⟩ := arr_index _ _ _ read
    refine ⟨rfl, rfl, fun p hp => ⟨rem, ?_⟩⟩
    have hrp : row = p := by
      rw [hrow]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp)
    subst hrp
    exact DnsEngineTakeReplyRetry.set_get _ slot _ _ hp
  | .idle .. => exact ⟨rfl, rfl, fun p hp => ⟨p.remaining, hp⟩⟩

/-- The row `p'` is `p` asked again over TCP at `now`: its request, `tcp`
set, no transmissions outstanding, due at `now`. -/
structure TcpRetried (p p' : Pending S A) (now : U64) : Prop where
  request : p'.request = p.request
  tcp : p'.tcp = true
  restarted : p'.attempt_count.val = 0
  due : p'.next = now

/-- A lookup at list position `at_` of `s`, in slot `slot` with row `p`,
that `s'` holds as `p'`, asked again over TCP. -/
structure RetriedOverTcp (s s' : Dns L S A C Q P X) (at_ slot : Usize) (p p' : Pending S A) :
    Prop where
  slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot
  row : s.lookups.rows.val[slot.val]? = some p
  row' : s'.lookups.rows.val[slot.val]? = some p'
  retried : TcpRetried p p' s.now

/-- `RetriedOverTcp` as `truncated_replies_handled` states it. -/
theorem RetriedOverTcp.holds {s s' : Dns L S A C Q P X} {at_ slot : Usize} {p p' : Pending S A}
    (h : RetriedOverTcp s s' at_ slot p p') :
    ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot ∧
      s.lookups.rows.val[slot.val]? = some p ∧
      ∃ p', s'.lookups.rows.val[slot.val]? = some p' ∧ p'.request = p.request ∧
        p'.tcp = true ∧ p'.attempt_count.val = 0 ∧ p'.next = s.now := by
  have := h.slot_eq; have := h.row; have := h.row'; have := h.retried.request
  have := h.retried.tcp; have := h.retried.restarted; have := h.retried.due
  exact ⟨slot, p, by and_intros <;> first | assumption | exact ⟨p', by and_intros <;> assumption⟩⟩

/-- `retry_tcp`: the row goes over TCP, with no transmissions outstanding,
due now, with its request. -/
theorem retry_tcp_rows (s : Dns L S A C Q P X) (slot server : Usize) :
    Ok (retry.Dns.retry_tcp s slot server) (fun s' => s'.lookups.count = s.lookups.count ∧
      ∀ p, s.lookups.rows.val[slot.val]? = some p →
        ∃ p', s'.lookups.rows.val[slot.val]? = some p' ∧ TcpRetried p p' s.now) := by
  intro s' h
  match (DnsEffect.Retry.retry_tcp_effect s s' slot server).mp h with
  | .run (s1 := s1) (row := row) (restart := restart) (read := read) (spend := spend) .. =>
    obtain ⟨hn1, hc1, hr1⟩ := restart_rows s slot s1 restart
    obtain ⟨-, hc2, hr2⟩ := spend_rows _ slot s' spend
    refine ⟨by rw [hc2, DnsEffect.Lib.withRow_count, hc1], fun p hp => ?_⟩
    have hp1 := hr1 p hp
    obtain ⟨hsl, hrow⟩ := arr_index _ _ _ read
    have hrp : row = { p with attempt_count := 0#usize, next := s.now } := by
      rw [hrow]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp1)
    subst hrp
    obtain ⟨rem, hrem⟩ := hr2 _ (DnsEngineTakeReplyRetry.set_get _ slot _ _ hp1)
    exact ⟨_, hrem, { request := rfl, tcp := rfl, restarted := rfl, due := rfl }⟩

/-- RFC 2181 9 over every run: see the module comment. `bytes` are the
reply's octets as the engine's message view reads them and `r` its decoding,
whose additional section the view's rows locate (as
`DnsEngineTakeReplyHeader.classify_header_spec` reads them). -/
theorem truncated_replies_handled
    (inst : message.Octets B)
    (n : Nat) (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)))
    (i : Nat) (hi : i < n) (route : Route) (msg : message.Message B R)
    (at_ : Usize) (t : Option reply.Taken)
    (hc : call i = .reply route msg) (ha : ans i = .replied at_ t)
    (hat : at_.val < (st i).lookups.count.val)
    (bytes : Slice U8) (r : Dns.Message)
    (hoct : inst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val))
    (htc : r.header.tc = true) :
    t ≠ some .Answer ∧
    (∀ key, route = .Tcp key → t = some .Ended) ∧
    (∀ loc rem, route = .Udp loc rem → t = some .Ended ∨
      (t = some .Again ∧ ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A)
          (st i).lookups at_ = ok slot ∧ (st i).lookups.rows.val[slot.val]? = some p ∧
        ∃ p', (st (i + 1)).lookups.rows.val[slot.val]? = some p' ∧ p'.request = p.request ∧
          p'.tcp = true ∧ p'.attempt_count.val = 0 ∧ p'.next = (st i).now)) := by
  have hcall := hcalls i hi
  rw [hc, ha] at hcall
  obtain ⟨-, htake, -⟩ := hcall
  obtain ⟨t', rfl, htr⟩ := htake hat
  have hact : ∀ {slot server : Usize} {row : Pending S A} {act : reply.HeaderAction},
      DnsEffect.Reply.TakeReplyPick inst (st i) at_ route msg slot server row act →
      (∀ key, route = .Tcp key → act = .Truncated) ∧
      (∀ loc rem, route = .Udp loc rem → act = .Tcp) := by
    intro slot server row act pick
    obtain ⟨act0, hch⟩ := DnsEngineTakeReplyHeader.classify_header_spec inst row route msg
      bytes r hoct hlen hdec hfit hadds hrows
    have he := pick.header
    rw [hch.ok_eq, ok_eq_ok] at he
    have h1 := hch.on_tc htc
    subst he
    constructor
    · rintro key rfl; exact h1
    · rintro loc rem rfl; exact h1
  generalize st (i + 1) = s1 at htr ⊢
  match (DnsEffect.Reply.take_reply_effect inst (st i) at_ route msg t' s1).mp htr with
  | .unlisted (big := big) => exact absurd hat (by scalar_tac)
  | .unslotted .. => exact ⟨by simp, fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩
  | .truncated .. => exact ⟨by simp, fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩
  | .classic (pick := pick) .. =>
    obtain ⟨h1, h2⟩ := hact pick
    cases route with
    | Tcp key => cases h1 key rfl
    | Udp loc rem => cases h2 loc rem rfl
  | .fault_kept (pick := pick) .. =>
    obtain ⟨h1, h2⟩ := hact pick
    cases route with
    | Tcp key => cases h1 key rfl
    | Udp loc rem => cases h2 loc rem rfl
  | .fault_ended (pick := pick) .. =>
    obtain ⟨h1, h2⟩ := hact pick
    cases route with
    | Tcp key => cases h1 key rfl
    | Udp loc rem => cases h2 loc rem rfl
  | .answer (pick := pick) .. =>
    obtain ⟨h1, h2⟩ := hact pick
    cases route with
    | Tcp key => cases h1 key rfl
    | Udp loc rem => cases h2 loc rem rfl
  | .over_tcp (slot := slot) (server := server) (row := row) (pick := pick) (again := again) =>
    obtain ⟨h1, -⟩ := hact pick
    cases route with
    | Tcp key => cases h1 key rfl
    | Udp loc rem =>
      match (DnsEffect.Reply.again_over_tcp_effect _ _ _ _ _ _).mp again with
      | .ended .. => exact ⟨by simp, (fun _ h => by cases h), fun _ _ _ => Or.inl rfl⟩
      | .again (tcp := tcp) .. =>
        obtain ⟨hsl, hpe⟩ := arr_index _ _ _ pick.read
        have hrowp : (st i).lookups.rows.val[slot.val]? = some row := by
          rw [hpe]; exact List.getElem?_eq_getElem _
        obtain ⟨-, hrt⟩ := retry_tcp_rows (st i) slot server _ tcp
        obtain ⟨p', hp', hret⟩ := hrt row hrowp
        exact ⟨by simp, (fun _ h => by cases h), fun _ _ _ => Or.inr ⟨rfl,
          RetriedOverTcp.holds { slot_eq := pick.slot_eq, row := hrowp, row' := hp', retried := hret }⟩⟩

#print axioms truncated_replies_handled

end DnsResolverInv
