import FictionetEngineDns
import DnsEngine.Effect.Config
import Dns.Facts.ProtoSpec
import Queue
import DnsEngine.Effect.TakeReply.Retry
import DnsEngine.Effect.TakeReply.Fault

/-! # Which server a reply came from, and the reply step's three rewrites

* `endpoint_same_iff`: `Endpoint::same` is equality of the endpoints `rfc/dns`
  reads (address octets of the family, port);
* `server_at_spec`, `connection_remote_loop_spec`, `route_server_spec`: the
  server of the lookup a reply on a route came from: the first configured
  server equal to the UDP route's remote end, or to the remote end of the
  connection a TCP route names;
* `take_reply_unfold`: the dispatch of `take_reply` on the header's decision;
* `again_over_tcp_spec`, `again_classic_spec`, `server_fault_spec`: the reply
  step's callers of `retryTcp`, `retryClassic`, `removeServer` and
  `consumeAttempt`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReplyServer

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Std.Usize}

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

theorem endpoint_same_iff (x y : Endpoint) :
    ∃ r, Endpoint.same x y = ok r ∧ (r = true ↔ epOf(x) = epOf(y)) := by
  obtain ⟨ra, hra, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc x y
  by_cases hp : x.port = y.port
  · refine ⟨ra, ?_, ?_⟩
    · unfold Endpoint.same; simp [hp, hra]
    · rw [hiff]
      constructor
      · intro ha
        have hfin : (Fin.mk x.port.bv.toNat x.port.bv.isLt : Fin (2 ^ 16)) =
            Fin.mk y.port.bv.toNat y.port.bv.isLt := by
          apply Fin.ext; exact congrArg UScalar.val hp
        exact congrArg₂ Dns.Endpoint.mk ha hfin
      · intro heq; exact congrArg Dns.Endpoint.addr heq
  · refine ⟨false, ?_, ?_⟩
    · unfold Endpoint.same; simp [bne_iff_ne, hp]
    · constructor
      · intro hf; cases hf
      · intro heq
        have hport := congrArg (fun e : Dns.Endpoint => e.port.val) heq
        exact absurd (UScalar.eq_of_val_eq hport) hp

/-- The server count a lookup uses. -/
theorem server_count_spec (l : Lookup S) :
    lookup.server_count l = ok (if l.server_count < S then l.server_count else S) := by
  unfold lookup.server_count; split <;> rfl

/-- `server_at_loop` from `server` on: the first index from there whose
server equals `remote`, once none was found before. -/
structure ServerAtLoopSpec (l : Lookup S) (remote : Endpoint) (count server k : Std.Usize) : Prop where
  ok_eq : reply.server_at_loop l remote count count server = ok k
  bound : k = count ∨ (server.val ≤ k.val ∧ k.val < count.val)
  ne_before : ∀ j (hj : j < S.val), server.val ≤ j → j < k.val →
    epOf(l.servers.val[j]'(by rw [l.servers.property]; exact hj)) ≠ epOf(remote)
  eq_found : ∀ (hk : k.val < S.val), k.val < count.val →
    epOf(l.servers.val[k.val]'(by rw [l.servers.property]; exact hk)) = epOf(remote)
  ne_all : k = count → ∀ j (hj : j < S.val), server.val ≤ j → j < count.val →
    epOf(l.servers.val[j]'(by rw [l.servers.property]; exact hj)) ≠ epOf(remote)

theorem server_at_loop_spec (l : Lookup S) (remote : Endpoint)
    (count : Std.Usize) (hc : count.val ≤ S.val) :
    ∀ (n : Nat) (server : Std.Usize), count.val - server.val = n →
      ∃ k, ServerAtLoopSpec l remote count server k := by
  intro n
  induction n with
  | zero =>
    intro server hn
    have hge : ¬ (server < count) := by scalar_tac
    refine ⟨count, {
      ok_eq := by unfold reply.server_at_loop; simp [hge],
      bound := Or.inl rfl, ne_before := fun j _ h1 h2 => by omega,
      eq_found := fun _ h => by omega, ne_all := fun _ j _ h1 h2 => by omega }⟩
  | succ n ih =>
    intro server hn
    have hlt : server < count := by scalar_tac
    have hS : server < S := by scalar_tac
    have hsl : server.val < l.servers.val.length := by rw [l.servers.property]; scalar_tac
    have hidx : Array.index_usize l.servers server = ok (l.servers.val[server.val]'hsl) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hsl]
    obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok server 1#usize (by scalar_tac)
    obtain ⟨b, hb, hbiff⟩ := endpoint_same_iff (l.servers.val[server.val]'hsl) remote
    cases b with
    | true =>
      -- found here: the loop goes on with `found = server`, which is never `count` again
      have hrest : ∀ (m : Nat) (sv : Std.Usize), count.val - sv.val = m →
          reply.server_at_loop l remote count server sv = ok server := by
        intro m
        induction m with
        | zero =>
          intro sv hm
          have hge : ¬ (sv < count) := by scalar_tac
          unfold reply.server_at_loop; simp [hge]
        | succ m ihm =>
          intro sv hm
          have hlt' : sv < count := by scalar_tac
          have hne : ¬ (server = count) := by intro h; rw [h] at hlt; exact absurd hlt (by scalar_tac)
          obtain ⟨s2, hs2, hs2v⟩ := usize_add_ok sv 1#usize (by scalar_tac)
          unfold reply.server_at_loop
          simp [hlt', hne, hs2, ihm s2 (by simp at hs2v; omega)]
      refine ⟨server, {
        ok_eq := ?_, bound := Or.inr ⟨le_refl _, by scalar_tac⟩,
        ne_before := fun j _ h1 h2 => by omega, eq_found := fun hk _ => hbiff.mp rfl,
        ne_all := fun h => absurd h (by intro he; rw [he] at hlt; scalar_tac) }⟩
      unfold reply.server_at_loop
      simp [hlt, hS, hidx, hb, hs1, hrest _ s1 rfl]
    | false =>
      obtain ⟨k, _hsat⟩ := ih s1 (by simp at hs1v; omega)
      have hk := _hsat.ok_eq; have hkr := _hsat.bound; have hbefore := _hsat.ne_before
      have hat := _hsat.eq_found; have hnone := _hsat.ne_all
      have hsv : s1.val = server.val + 1 := by simpa using hs1v
      refine ⟨k, {
        ok_eq := ?_, bound := ?_, ne_before := ?_, eq_found := hat, ne_all := ?_ }⟩
      · unfold reply.server_at_loop
        simp [hlt, hS, hidx, hb, hs1, hk]
      · rcases hkr with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩
      · intro j hj h1 h2
        by_cases hjs : j = server.val
        · subst hjs
          intro heq; exact absurd (hbiff.mpr heq) (by simp)
        · exact hbefore j hj (by omega) h2
      · intro hkc j hj h1 h2
        by_cases hjs : j = server.val
        · subst hjs
          intro heq; exact absurd (hbiff.mpr heq) (by simp)
        · exact hnone hkc j hj (by omega) h2

/-- `server_at`: the first of the lookup's servers equal to `remote`, or the
server count when none is. -/
theorem server_at_spec (p : Pending S A) (remote : Endpoint) :
    ∃ k, reply.server_at p remote = ok k ∧
      (k = (if p.request.server_count < S then p.request.server_count else S) ∨
        k.val < (if p.request.server_count < S then p.request.server_count else S).val) ∧
      (∀ j (hj : j < S.val), j < k.val →
        epOf(p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj)) ≠
          epOf(remote)) ∧
      (∀ (hk : k.val < S.val),
        k.val < (if p.request.server_count < S then p.request.server_count else S).val →
        epOf(p.request.servers.val[k.val]'(by rw [p.request.servers.property]; exact hk)) =
          epOf(remote)) := by
  have hc : (if p.request.server_count < S then p.request.server_count else S).val ≤ S.val := by
    split <;> scalar_tac
  obtain ⟨k, _hsat⟩ := server_at_loop_spec p.request remote
    (if p.request.server_count < S then p.request.server_count else S) hc _ 0#usize rfl
  have hk := _hsat.ok_eq; have hkr := _hsat.bound; have hbefore := _hsat.ne_before; have hat := _hsat.eq_found
  refine ⟨k, ?_, ?_, ⟨fun j hj h2 => hbefore j hj (by simp) h2, hat⟩⟩
  · unfold reply.server_at
    simp only [server_count_spec, bind_ok, bind_tc_ok, hk]
  · rcases hkr with h | h
    · exact Or.inl h
    · exact Or.inr h.2

/-- `connection_remote`: the remote end of a live connection with `key` (the
last one, if several have it), or none when no live connection has it. -/
theorem connection_remote_loop_spec (conns : Array Connection C)
    (count : Std.Usize) (key : Std.U64) :
    ∀ (n : Nat) (found : Option Endpoint) (at_ : Std.Usize), count.val - at_.val = n →
      ∃ o, reply.connection_remote_loop conns count key found at_ = ok o ∧
        (∀ e, o = some e → (found = some e ∨ ∃ i, ∃ (hi : i < C.val), at_.val ≤ i ∧ i < count.val ∧
          (conns.val[i]'(by rw [conns.property]; exact hi)).key = key ∧
          (conns.val[i]'(by rw [conns.property]; exact hi)).remote = e)) ∧
        (o = none → found = none) := by
  intro n
  induction n with
  | zero =>
    intro found at_ hn
    have hge : ¬ (at_ < count) := by scalar_tac
    exact ⟨found, by unfold reply.connection_remote_loop; simp only [hge, ↓reduceIte],
      fun e he => Or.inl he, fun h => h⟩
  | succ n ih =>
    intro found at_ hn
    have hlt : at_ < count := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    have ha1' : a1.val = at_.val + 1 := by simpa using ha1v
    by_cases hC : at_ < C
    · have hl : at_.val < conns.val.length := by rw [conns.property]; scalar_tac
      have hidx : Array.index_usize conns at_ = ok (conns.val[at_.val]'hl) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
      by_cases hkey : (conns.val[at_.val]'hl).key = key
      · obtain ⟨o, ho, h1, h2⟩ := ih (some (conns.val[at_.val]'hl).remote) a1 (by omega)
        refine ⟨o, ?_, ?_, fun h => by cases h2 h⟩
        · unfold reply.connection_remote_loop
          simp only [hlt, hC, ↓reduceIte, hidx, hkey, bind_ok, bind_tc_ok, ha1, ho]
        · intro e he
          rcases h1 e he with h | ⟨i, hi, hi1, ⟨hi2, hi3, hi4⟩⟩
          · cases h
            exact Or.inr ⟨at_.val, by scalar_tac, le_refl _, ⟨by scalar_tac, hkey, rfl⟩⟩
          · exact Or.inr ⟨i, hi, by omega, ⟨hi2, hi3, hi4⟩⟩
      · obtain ⟨o, ho, h1, h2⟩ := ih found a1 (by omega)
        refine ⟨o, ?_, ?_, h2⟩
        · unfold reply.connection_remote_loop
          simp only [hlt, hC, ↓reduceIte, hidx, hkey, bind_ok, bind_tc_ok, ha1, ho]
        · intro e he
          rcases h1 e he with h | ⟨i, hi, hi1, ⟨hi2, hi3, hi4⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, hi, by omega, ⟨hi2, hi3, hi4⟩⟩
    · obtain ⟨o, ho, h1, h2⟩ := ih found a1 (by omega)
      refine ⟨o, ?_, ?_, h2⟩
      · unfold reply.connection_remote_loop
        simp only [hlt, hC, ↓reduceIte, bind_ok, bind_tc_ok, ha1, ho]
      · intro e he
        rcases h1 e he with h | ⟨i, hi, hi1, ⟨hi2, hi3, hi4⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, hi, by omega, ⟨hi2, hi3, hi4⟩⟩

/-- The server of the lookup in slot `slot` a reply on `route` came from:
over UDP the first server equal to the remote end; over TCP the first server
equal to the remote end of a live connection with the route's key. When
`peer` is that remote end (every live connection with the key has it), the
server is the first configured server equal to `peer`. -/
theorem route_server_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (route : Route) (p : Pending S A) (peer : Endpoint)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hpeer : match route with
      | .Udp _ rem => rem = peer
      | .Tcp key => (∃ i, ∃ (hi : i < C.val), i < self.connection_count.val ∧
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).key = key) ∧
          ∀ i (hi : i < C.val), i < self.connection_count.val →
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).key = key →
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).remote = peer) :
    ∃ k, reply.Dns.route_server self slot route = ok k ∧ reply.server_at p peer = ok k := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  obtain ⟨k, hk, -⟩ := server_at_spec p peer
  refine ⟨k, ?_, hk⟩
  unfold reply.Dns.route_server
  cases route with
  | Udp loc rem =>
    have hrp : rem = peer := hpeer
    subst hrp
    simp only [hidx, bind_ok, bind_tc_ok, hk]
  | Tcp key =>
    obtain ⟨⟨i, hi, hic, hik⟩, hall⟩ := hpeer
    obtain ⟨o, ho, h1, h2⟩ := connection_remote_loop_spec self.connections
      self.connection_count key _ none 0#usize rfl
    cases o with
    | none =>
      exfalso
      -- a live connection has the key, so the walk found one
      have : ∀ (n : Nat) (found : Option Endpoint) (at_ : Std.Usize),
          self.connection_count.val - at_.val = n → at_.val ≤ i → ∀ o,
          reply.connection_remote_loop self.connections self.connection_count key found at_ = ok o →
          o ≠ none := by
        intro n
        induction n with
        | zero => intro found at_ hn hat; omega
        | succ n ih =>
          intro found at_ hn hat o ho'
          have hlt : at_ < self.connection_count := by scalar_tac
          obtain ⟨a1, ha1, ha1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
          have ha1' : a1.val = at_.val + 1 := by simpa using ha1v
          by_cases hai : at_.val = i
          · have hC : at_ < C := by scalar_tac
            have hl : at_.val < self.connections.val.length := by
              rw [self.connections.property]; scalar_tac
            have hidx2 : Array.index_usize self.connections at_ =
                ok (self.connections.val[at_.val]'hl) := by
              simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
            have hkey : (self.connections.val[at_.val]'hl).key = key := by
              subst hai; exact hik
            obtain ⟨o2, ho2, -, h22⟩ := connection_remote_loop_spec self.connections
              self.connection_count key _ (some (self.connections.val[at_.val]'hl).remote) a1 rfl
            unfold reply.connection_remote_loop at ho'
            simp only [hlt, hC, ↓reduceIte, hidx2, hkey, bind_ok, bind_tc_ok, ha1, ho2,
              ok.injEq] at ho'
            subst ho'
            intro hn'; cases h22 hn'
          · unfold reply.connection_remote_loop at ho'
            by_cases hC : at_ < C
            · have hl : at_.val < self.connections.val.length := by
                rw [self.connections.property]; scalar_tac
              have hidx2 : Array.index_usize self.connections at_ =
                  ok (self.connections.val[at_.val]'hl) := by
                simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
              by_cases hkey : (self.connections.val[at_.val]'hl).key = key
              · simp only [hlt, hC, ↓reduceIte, hidx2, hkey, bind_ok, bind_tc_ok, ha1] at ho'
                exact ih _ a1 (by omega) (by omega) o ho'
              · simp only [hlt, hC, ↓reduceIte, hidx2, hkey, bind_ok, bind_tc_ok, ha1] at ho'
                exact ih _ a1 (by omega) (by omega) o ho'
            · simp only [hlt, hC, ↓reduceIte, bind_ok, bind_tc_ok, ha1] at ho'
              exact ih _ a1 (by omega) (by omega) o ho'
      exact this _ none 0#usize rfl (by simp) none ho rfl
    | some e =>
      have he : e = peer := by
        rcases h1 e rfl with h | ⟨j, hj, -, ⟨hj2, hj3, hj4⟩⟩
        · cases h
        · rw [← hj4]; exact hall j hj hj2 hj3
      subst he
      simp only [hidx, bind_ok, bind_tc_ok, reply.connection_remote, ho, hk]

/-- The dispatch of `take_reply` on the lookup at position `at_` in slot
`slot`, the reply's server `k` and the header's decision `act`. -/
theorem take_reply_unfold
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (at_ slot k : Std.Usize)
    (route : Route) (msg : message.Message B R) (p : Pending S A) (act : reply.HeaderAction)
    (hat : at_.val < self.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hrs : reply.Dns.route_server self slot route = ok k)
    (hcls : reply.classify_header octInst p route msg = ok act) :
    reply.Dns.take_reply octInst self at_ route msg = (match act with
      | .Truncated => do
          let s ← tick.Dns.finish self at_ Failure.Truncated
          ok (reply.Taken.Ended, s)
      | .Tcp => reply.Dns.again_over_tcp self at_ slot k
      | .EdnsFailure => reply.Dns.again_classic self at_ slot k
      | .ServerFault => do
          let i ← message.Message.id octInst msg
          let s ← retry.Dns.server_fault self at_ slot k route i
          if s.lookups.count = self.lookups.count then ok (reply.Taken.Again, s)
          else ok (reply.Taken.Ended, s)
      | .Answer => do
          let s ← rtt.Dns.record_rtt self slot route
          ok (reply.Taken.Answer, s)) := by
  obtain ⟨hsl, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have hge : ¬ (at_ >= self.lookups.count) := by scalar_tac
  have hgeL : ¬ (slot >= L) := by scalar_tac
  unfold reply.Dns.take_reply
  simp only [hge, ↓reduceIte, hslot, hgeL, hrs, hidx, hcls, bind_ok, bind_tc_ok]
  cases act <;> rfl

/-- `again_over_tcp` at a server of the lookup: `retryTcp` there. -/
theorem again_over_tcp_spec (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hk : k.val < (if p.request.server_count < S then p.request.server_count else S).val) :
    reply.Dns.again_over_tcp self at_ slot k =
      (do let s ← retry.Dns.retry_tcp self slot k; ok (reply.Taken.Again, s)) := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have hn : ¬ (k >= (if p.request.server_count < S then p.request.server_count else S)) := by
    scalar_tac
  unfold reply.Dns.again_over_tcp
  simp only [hidx, bind_ok, bind_tc_ok, DnsEngineTakeReplyServer.server_count_spec, hn,
    ↓reduceIte]

/-- Writing a row back as it is leaves the rows as they are. -/
theorem set_same (rows : Aeneas.Std.Array (Pending S A) L) (slot : Std.Usize)
    (p : Pending S A) (hrow : rows.val[slot.val]? = some p) :
    Aeneas.Std.Array.set rows slot p = rows := by
  apply Aeneas.Std.Array.ext
  have hlt := (List.getElem?_eq_some_iff.mp hrow).1
  have hp := (List.getElem?_eq_some_iff.mp hrow).2
  simp only [Aeneas.Std.Array.set_val_eq]
  rw [← hp]
  exact List.set_getElem_self hlt

/-- `replied` for server `k` of the row `p` in slot `slot`: the row's
`server_next` at `k` becomes the clock when `k` is below `S`, and nothing
else changes. -/
theorem replied_spec (self : Dns L S A C Q P X)
    (slot k : Std.Usize) (p : Pending S A) (hrow : self.lookups.rows.val[slot.val]? = some p) :
    ∃ sn, reply.Dns.replied self slot k = ok { self with
        lookups := { self.lookups with
          rows := Aeneas.Std.Array.set self.lookups.rows slot { p with server_next := sn } } } ∧
      (k.val < S.val → sn.val = p.server_next.val.set k.val self.now) ∧
      (¬ k.val < S.val → sn = p.server_next) := by
  unfold reply.Dns.replied
  by_cases hk : k < S
  · have hkv : k.val < S.val := by scalar_tac
    obtain ⟨hsl, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
    have hmut : Array.index_mut_usize self.lookups.rows slot =
        ok (p, Aeneas.Std.Array.set self.lookups.rows slot) := by
      unfold Array.index_mut_usize
      simp only [hidx, bind_ok, bind_tc_ok]
    obtain ⟨sn, hsn, hsnv⟩ := ok_of_spec
      (Array.update_spec p.server_next k self.now (by scalar_tac))
    refine ⟨sn, ?_, fun _ => by rw [hsnv]; simp [Aeneas.Std.Array.set], fun h => absurd hkv h⟩
    simp only [hk, ↓reduceIte, hmut, hsn, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  · refine ⟨p.server_next, ?_, fun h => absurd h (by scalar_tac), fun _ => rfl⟩
    simp only [hk, ↓reduceIte]
    have : ({ p with server_next := p.server_next } : Pending S A) = p := rfl
    rw [this, set_same _ slot p hrow]

/-- `again_classic`: `retryClassic` when the lookup sent OPT and may go on
without it, and the server `k` that replied may be asked at once
(`replied`); otherwise the lookup ends (`EdnsUnavailable`). -/
theorem again_classic_spec (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) :
    (p.edns = true → p.request.edns = .Optional →
      reply.Dns.again_classic self at_ slot k =
        (do let s ← retry.Dns.retry_classic self slot
            let s2 ← reply.Dns.replied s slot k
            ok (reply.Taken.Again, s2))) ∧
    (¬ (p.edns = true ∧ p.request.edns = .Optional) →
      reply.Dns.again_classic self at_ slot k =
        (do let s ← tick.Dns.finish self at_ Failure.EdnsUnavailable; ok (reply.Taken.Ended, s))) := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  unfold reply.Dns.again_classic
  simp only [hidx, bind_ok, bind_tc_ok]
  cases hm : p.request.edns <;> cases he : p.edns <;> simp

/-- `server_fault` for server `k`: with another live server, the server is
removed and the answered transmission leaves the row, the lookup stays in
the list; with none, the lookup ends with `NoServers`. -/
theorem server_fault_spec (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (route : Route) (id : Std.U16) (p : Pending S A)
    (xs : List Queued)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hat : at_.val < self.lookups.count.val) (hcnt : self.lookups.count.val ≤ L.val)
    (hk : k.val < 64) (hrc : p.round_count.val ≤ S.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 2 * p.remaining.val + 1 ≤ self.client_credits.val) :
    ((∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      ∃ mask round rc rem cred arr cnt, retry.Dns.server_fault self at_ slot k route id =
        ok { self with
              client_credits := cred,
              lookups := { self.lookups with
                rows := Aeneas.Std.Array.set self.lookups.rows slot
                  { p with
                    removed := mask, round := round, round_count := rc, next := self.now,
                    preferred := none, remaining := rem, attempts := arr,
                    attempt_count := cnt } } } ∧
        mask.val = p.removed.val ||| 2 ^ k.val) ∧
    ((¬ ∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      ∃ self', retry.Dns.server_fault self at_ slot k route id = ok self' ∧
        self'.lookups.count.val = self.lookups.count.val - 1) := by
  obtain ⟨hlive, hnone⟩ := DnsEngineTakeReplyFault.remove_server_spec self at_ slot k p hrow hk hrc
    (fun h => by omega)
  refine ⟨fun hex => ?_, fun hnot => ?_⟩
  · obtain ⟨mask, round, rc, _hr1⟩ := hlive hex; obtain ⟨rem, cred, hrm, _hr2⟩ := _hr1
    obtain ⟨hmask, -, -⟩ := _hr2
    let p1 : Pending S A := { p with
      removed := mask, round := round, round_count := rc, next := self.now,
      preferred := none, remaining := rem }
    have hrow1 := DnsEngineTakeReplyRetry.set_get self.lookups.rows slot p p1 hrow
    let s1 : Dns L S A C Q P X := { self with
      client_credits := cred,
      lookups := { self.lookups with rows := Aeneas.Std.Array.set self.lookups.rows slot p1 } }
    obtain ⟨cnt, arr, hca⟩ := DnsEngineTakeReplyFault.consume_attempt_spec s1 slot route id p1 hrow1
    refine ⟨mask, round, rc, ⟨rem, cred, arr, ⟨cnt, ?_, hmask⟩⟩⟩
    unfold retry.Dns.server_fault
    have hrm' : retry.Dns.remove_server self at_ slot k = ok s1 := hrm
    have hc : s1.lookups.count = self.lookups.count := rfl
    simp only [hrm', bind_ok, bind_tc_ok, hc, ↓reduceIte, hca, s1, p1,
      DnsEngineTakeReplyRetry.set_set]
  · obtain ⟨self', _hfin⟩ := DnsEngineTakeReplyRetry.finish_spec self at_
      slot Failure.NoServers p xs hslot hrow hat hcnt hout hcred
    have hfin := _hfin.ok_eq; have hc' := _hfin.count_pred
    refine ⟨self', ?_, hc'⟩
    have hne : ¬ (self'.lookups.count = self.lookups.count) := by
      intro h; have := congrArg UScalar.val h; omega
    unfold retry.Dns.server_fault
    simp only [hnone hnot, hfin, bind_ok, bind_tc_ok, hne, ↓reduceIte]

end DnsEngineTakeReplyServer
