import FictionetEngineDns
import Queue
import DnsEngine.Inv.Resolver.Run
import DnsEngine.Effect.Retry.Route

/-! # The resolver's run invariant

What every state of a run of the translated engine (`engines/dns/src`) from
`Dns::new` keeps (`Inv cfg draws s`):

* the configuration is the one `Dns::new` accepted, and it meets what `new`
  checked (`CfgOk`: a UDP offer of at least 512 octets, table counts that
  fit, every source on one of the host's unicast addresses);
* every queued output is one `RunOk` allows (`QueuedOk`): a query asks a
  question with a valid name and no zone-transfer QTYPE, offers no more than
  `udp_receive`, carries an ID (and over UDP a source port) of an entropy
  draw in `draws`, and over UDP goes from a usable, non-excluded port on one
  of the host's addresses of the server's family; a failure is never an
  absence;
* every row of the lookup table, used or free, asks such a question with
  such an offer (`RowOk`);
* the one draw not yet used is in `draws`.

Partial correctness throughout: `Ok x P` says every `ok` result of `x` meets
`P`; a call that fails or does not return is not a step of a run. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-! ## Results -/

theorem bind_eq_ok {α β : Type _} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

theorem bind_tc_eq_ok {α β : Type _} {x : Result α} {f : α → Result β} {r : β} :
    (x >>= f) = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := bind_eq_ok

unseal Result in
theorem itree_bind_eq_ok {α β : Type _} {x : Aeneas.Data.Coinductive.ITree RustEffect α}
    {f : α → Aeneas.Data.Coinductive.ITree RustEffect β} {r : β} :
    Aeneas.Data.Coinductive.ITree.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r :=
  bind_eq_ok (x := x) (f := f)

theorem ok_eq_ok {α : Type _} {a b : α} : (ok a : Result α) = ok b ↔ a = b :=
  ⟨fun h => Result.ok_injective h, fun h => h ▸ rfl⟩

/-- The simp set that turns `call = ok r` into the calls it made. -/
macro "ok_simp" h:ident : tactic =>
  `(tactic| ((try dsimp only at $h:ident); simp only [bind_tc_eq_ok, bind_eq_ok, itree_bind_eq_ok,
    Prod.exists, Aeneas.Std.uncurry_apply_pair, ok_eq_ok] at $h:ident))

/-- Every `ok` result of `x` meets `P`. -/
def Ok {α : Type _} (x : Result α) (P : α → Prop) : Prop := ∀ a, x = ok a → P a

section
unseal Result

theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

theorem Ok.admissible {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun call : Result α => Ok call P) := by
  apply Lean.Order.admissible_pi
  intro a
  exact returns_admissible a (P a)

theorem Ok.admissible1 {α : Sort _} {γ : Type} (P : α → γ → Prop) :
    Lean.Order.admissible (fun f : α → Result γ => ∀ a, Ok (f a) (P a)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (call : Result γ) => Ok call (P a)) a
    (Ok.admissible (P a))

theorem Ok.admissible2 {α β : Sort _} {γ : Type} (P : α → β → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → Result γ => ∀ a b, Ok (f a b) (P a b)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → Result γ) => ∀ b, Ok (g b) (P a b)) a
    (Ok.admissible1 (P a))

theorem Ok.admissible3 {α β δ : Sort _} {γ : Type} (P : α → β → δ → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → δ → Result γ => ∀ a b d, Ok (f a b d) (P a b d)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → δ → Result γ) => ∀ b d, Ok (g b d) (P a b d))
    a (Ok.admissible2 (P a))

theorem Ok.admissible4 {α β δ ε : Sort _} {γ : Type} (P : α → β → δ → ε → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → Result γ => ∀ a b d e, Ok (f a b d e) (P a b d e)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → Result γ) => ∀ b d e, Ok (g b d e) (P a b d e)) a
    (Ok.admissible3 (P a))

/-! ## Views of the engine's values in the spec's terms -/

/-- A sixteen-bit port as the spec's field. -/
def portFin (p : U16) : Fin (2 ^ 16) := ⟨p.bv.toNat, p.bv.isLt⟩

/-- An endpoint as the spec's: its four or sixteen octets and its port. -/
def epOf (e : Endpoint) : Dns.Endpoint :=
  ⟨(e.addr.val.take (if e.wide then 16 else 4)).map (fun b : U8 => UInt8.ofBitVec b.bv),
    portFin e.port⟩

/-- An address's octets. -/
def addrOf (a : Address) : Dns.Bytes :=
  (a.addr.val.take (if a.wide then 16 else 4)).map (fun b : U8 => UInt8.ofBitVec b.bv)

/-- The ports the configuration excludes. -/
def excludedOf (cfg : Config P X) : List (Fin (2 ^ 16)) :=
  (cfg.excluded.val.take cfg.excluded_count.val).map portFin

/-- The host's unicast addresses the configuration lists. -/
def unicastOf (cfg : Config P X) : List Dns.Bytes :=
  (cfg.unicast.val.take cfg.unicast_count.val).map addrOf

/-- The host `RunOk` is stated for. -/
def hostOf (cfg : Config P X) : DnsResolverRun.Host :=
  ⟨excludedOf cfg, unicastOf cfg, cfg.udp_receive.val⟩

/-- A name with the octets of a valid domain name. -/
def NameOk (nm : names.Name) : Prop :=
  ∃ n, Dns.Name.Valid n ∧ DnsQueryWire.nameOf ⟨nm, 0#u16, 0#u16⟩ = Dns.Name.flat n

/-! ## The invariant -/

/-- What `Dns::new` checked of the configuration that the run relies on. -/
structure CfgOk (cfg : Config P X) : Prop where
  receive : 512 ≤ cfg.udp_receive.val
  excluded : cfg.excluded_count.val ≤ X.val
  sources : cfg.source_count.val ≤ P.val
  unicast : cfg.unicast_count.val ≤ P.val
  own : ∀ i (hi : i < P.val), i < cfg.source_count.val →
    (epOf (cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hi))).addr ∈ unicastOf cfg

/-- A lookup's own record of its transmissions since it began: the server
index and transport of each, in order (`Pending.sent`, which
`lookup::record` extends on every `send`). -/
def recordOf (p : Pending S A) : List Sent := p.sent.val.take p.sent_count.val

/-- How many entries of a record went to server `j` over TCP (`tcp`) or UDP. -/
def sendsIn (es : List Sent) (j : Nat) (tcp : Bool) : Nat :=
  (es.filter fun e => e.server.val == j && e.tcp == tcp).length

/- RFC text (verbatim):
RFC 1035 7.1:
  While
  local limits on the number of times a resolver will retransmit
  a particular query to a particular name server address are
  essential, the resolver should have a global per-request
  counter to limit work on a single request.

RFC 1123 6.1.3.3:
  (1)  The resolver MUST implement retransmission controls to
       insure that it does not waste communication bandwidth,
       and MUST impose finite bounds on the resources consumed
       to respond to a single request.
-/
/-- RFC 1035 7.1 and RFC 1123 6.1.3.3 (1) on a lookup's record: its
transmissions and the work it has left together are within `work_limit`
(each transmission uses one unit of work), at most `retry_limit` of them went
to any one server over one transport, and the per-server counters
(`udp_sends`, `tcp_sends`) the engine checks before each send count exactly
the record's entries. -/
def CountOk (cfg : Config P X) (p : Pending S A) : Prop :=
  p.sent_count.val + p.remaining.val ≤ cfg.work_limit.val ∧
  ∀ j, (sendsIn (recordOf p) j false ≤ cfg.retry_limit.val ∧
      sendsIn (recordOf p) j true ≤ cfg.retry_limit.val) ∧
    ∀ hj : j < S.val,
      sendsIn (recordOf p) j false = (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ∧
      sendsIn (recordOf p) j true = (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val

/-- A row of the lookup table: its current question is its request's, with
a valid name and no zone-transfer QTYPE, its UDP offer is at most
`udp_receive`, and its record of transmissions keeps `CountOk`. -/
structure RowOk (cfg : Config P X) (p : Pending S A) : Prop where
  current : p.current = p.request.question.name
  name_ok : NameOk p.request.question.name
  not_axfr : p.request.question.qtype.val ≠ 252
  udp_size_le : p.udp_size.val ≤ cfg.udp_receive.val
  count_ok : CountOk cfg p

/-- A query `RunOk` allows, given the entropy draws so far. -/
structure QueryOk (cfg : Config P X) (draws : List (U16 × U16)) (route : Route)
    (id : U16) (question : Question) (opt : Option U16) : Prop where
  name_ok : NameOk question.name
  not_axfr : question.qtype.val ≠ 252
  opt_le : ∀ sz, opt = some sz → sz.val ≤ cfg.udp_receive.val
  drawn : ∃ port, (id, port) ∈ draws ∧ ∀ loc rem, route = .Udp loc rem → loc.port = port
  udp_route : ∀ loc rem, route = .Udp loc rem →
    Dns.QueryPortRange (portFin loc.port) ∧ portFin loc.port ∉ excludedOf cfg ∧
      Dns.Endpoint.SameFamily (epOf loc) (epOf rem) ∧ (epOf loc).addr ∈ unicastOf cfg

/-- A queued output `RunOk` allows. -/
def QueuedOk (cfg : Config P X) (draws : List (U16 × U16)) : Queued → Prop
  | .Query _ route id question opt => QueryOk cfg draws route id question opt
  | .Failed _ why => why ≠ .NoData ∧ why ≠ .NameError
  | .Connect _ _ => True
  | .Close _ => True

/-- Every queued output is one `RunOk` allows. -/
def QGood (cfg : Config P X) (draws : List (U16 × U16))
    (q : fictionet_core.queue.Queue Queued Q) : Prop :=
  ∃ xs, QueueProofs.Holds q xs ∧ ∀ x ∈ xs, QueuedOk cfg draws x

/-- Every row of the table keeps `RowOk`. -/
def RowsOk (cfg : Config P X) (rows : Array (Pending S A) L) : Prop :=
  ∀ i (hi : i < L.val), RowOk cfg (rows.val[i]'(by rw [rows.property]; exact hi))

/-- The run invariant. -/
structure Inv (cfg : Config P X) (draws : List (U16 × U16))
    (s : Dns L S A C Q P X) : Prop where
  config : s.config = cfg
  cfgOk : CfgOk cfg
  queue : QGood cfg draws s.output
  rows : RowsOk cfg s.lookups.rows
  draw : ∀ id port, s.draw = some (id, port) → (id, port) ∈ draws
  /-- What `Dns::new` checked of the table sizes: at most 64 servers, and
  room for every transmission's record. -/
  dims : S.val ≤ 64 ∧ cfg.work_limit.val ≤ A.val

/-! ## Monotone in the draws -/

theorem queuedOk_mono {cfg : Config P X} {d d' : List (U16 × U16)}
    (h : ∀ x ∈ d, x ∈ d') : ∀ q, QueuedOk cfg d q → QueuedOk cfg d' q := by
  intro q hq
  cases q with
  | Query _ route id question opt =>
    have _hs7 := hq; have h1 := _hs7.name_ok; have h2 := _hs7.not_axfr; have h3 := _hs7.opt_le
    obtain ⟨port, hp, hl⟩ := _hs7.drawn; have h5 := _hs7.udp_route
    exact { name_ok := h1, not_axfr := h2, opt_le := h3, drawn := ⟨port, h _ hp, hl⟩, udp_route := h5 }
  | Failed _ _ => exact hq
  | Connect _ _ => trivial
  | Close _ => trivial

theorem inv_mono {cfg : Config P X} {d d' : List (U16 × U16)}
    {s : Dns L S A C Q P X} (h : ∀ x ∈ d, x ∈ d') (hi : Inv cfg d s) : Inv cfg d' s := by
  have _hs6 := hi; have hc := _hs6.config; have hok := _hs6.cfgOk; obtain ⟨xs, hxs, hall⟩ := _hs6.queue
  have hrows := _hs6.rows; have hdraw := _hs6.draw; have hdims := _hs6.dims
  exact {
    config := hc,
    cfgOk := hok,
    queue := ⟨xs, hxs, fun x hx => queuedOk_mono h x (hall x hx)⟩,
    rows := hrows,
    draw := (fun id port hd => h _ (hdraw id port hd)),
    dims := hdims }

/-! ## The queue -/

theorem qgood_pop {cfg : Config P X} {d : List (U16 × U16)}
    {q : fictionet_core.queue.Queue Queued Q} (h : QGood cfg d q) :
    Ok (fictionet_core.queue.Queue.pop q) fun r =>
      QGood cfg d r.2 ∧ ∀ x, r.1 = some x → QueuedOk cfg d x := by
  obtain ⟨xs, hxs, hall⟩ := h
  intro r hr
  obtain ⟨q', hpop, hh⟩ := QueueProofs.pop_spec q xs hxs
  rw [hpop, ok_eq_ok] at hr
  subst hr
  refine ⟨⟨xs.tail, hh, fun x hx => hall x (List.mem_of_mem_tail hx)⟩, fun x hx => ?_⟩
  exact hall x (List.mem_of_mem_head? hx)

theorem qgood_push {cfg : Config P X} {d : List (U16 × U16)}
    {q : fictionet_core.queue.Queue Queued Q} (h : QGood cfg d q) {x : Queued}
    (hx : QueuedOk cfg d x) :
    Ok (fictionet_core.queue.Queue.push q x) fun r => QGood cfg d r.2 := by
  obtain ⟨xs, hxs, hall⟩ := h
  intro r hr
  obtain ⟨b, q', hpush, hcase⟩ := QueueProofs.push_spec q xs hxs x
  rw [hpush, ok_eq_ok] at hr
  subst hr
  rcases hcase with ⟨-, -, h'⟩ | ⟨-, -, h'⟩
  · refine ⟨xs ++ [x], h', fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hall y hy
    · rw [List.mem_singleton] at hy; subst hy; exact hx
  · subst h'; exact ⟨xs, hxs, hall⟩

/-- `drop_where_loop` keeps only items it popped. -/
theorem drop_where_loop_good {K : Type} {cfg : Config P X}
    {d : List (U16 × U16)} (inst : table.Test K Queued) (test : K) :
    ∀ (q : fictionet_core.queue.Queue Queued Q) (left : Usize),
      Ok (table.drop_where_loop inst q test left) (fun r => QGood cfg d q → QGood cfg d r) := by
  apply table.drop_where_loop.fixpoint_induct inst test
    (motive := fun f => ∀ q left, Ok (f q left) (fun r => QGood cfg d q → QGood cfg d r))
  · exact Ok.admissible2 (fun q _ r => QGood cfg d q → QGood cfg d r)
  · intro f ih q left r h hq
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨o, q1, hpop, _hr4⟩ := h; obtain ⟨q2, h1, left1, _hr5⟩ := _hr4; obtain ⟨-, h⟩ := _hr5
      obtain ⟨hq1, ho⟩ := qgood_pop hq _ hpop
      refine ih _ _ r h ?_
      split at h1
      · rw [ok_eq_ok] at h1; subst h1; exact hq1
      · ok_simp h1
        obtain ⟨b, -, h1⟩ := h1
        split at h1
        · rw [ok_eq_ok] at h1; subst h1; exact hq1
        · ok_simp h1
          obtain ⟨res, q3, hpush, rfl⟩ := h1
          exact qgood_push hq1 (ho _ rfl) _ hpush
    · rw [ok_eq_ok] at h; subst h; exact hq

theorem drop_where_good {K : Type} {cfg : Config P X} {d : List (U16 × U16)}
    (inst : table.Test K Queued) (q : fictionet_core.queue.Queue Queued Q) (test : K)
    (hq : QGood cfg d q) : Ok (table.drop_where inst q test) (QGood cfg d) := by
  intro r h
  unfold table.drop_where at h
  ok_simp h
  obtain ⟨left, -, h⟩ := h
  exact drop_where_loop_good inst test q left r h hq

/-- `queue_any_loop` puts back only items it popped. -/
theorem queue_any_loop_good {K : Type} {cfg : Config P X}
    {d : List (U16 × U16)} (inst : table.Test K Queued) (test : K) :
    ∀ (q : fictionet_core.queue.Queue Queued Q) (found : Bool) (left : Usize),
      Ok (table.queue_any_loop inst q test found left)
        (fun r => QGood cfg d q → QGood cfg d r.2) := by
  apply table.queue_any_loop.fixpoint_induct inst test
    (motive := fun f => ∀ q found left, Ok (f q found left)
      (fun r => QGood cfg d q → QGood cfg d r.2))
  · exact Ok.admissible3 (γ := Bool × fictionet_core.queue.Queue Queued Q)
      (fun q _ _ r => QGood cfg d q → QGood cfg d r.2)
  · intro f ih q found left r h hq
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨o, q1, hpop, _hr2⟩ := h; obtain ⟨q2, found1, h1, _hr3⟩ := _hr2
      obtain ⟨left1, -, h⟩ := _hr3
      obtain ⟨hq1, ho⟩ := qgood_pop hq _ hpop
      refine ih _ _ _ r h ?_
      split at h1
      · rw [ok_eq_ok, Prod.mk.injEq] at h1; obtain ⟨rfl, -⟩ := h1; exact hq1
      · ok_simp h1
        obtain ⟨b, _, res, _hr1⟩ := h1; obtain ⟨q3, hpush, rfl, -⟩ := _hr1
        exact qgood_push hq1 (ho _ rfl) _ hpush
    · rw [ok_eq_ok] at h; subst h; exact hq

theorem queue_any_good {K : Type} {cfg : Config P X} {d : List (U16 × U16)}
    (inst : table.Test K Queued) (q : fictionet_core.queue.Queue Queued Q) (test : K)
    (hq : QGood cfg d q) : Ok (table.queue_any inst q test) (fun r => QGood cfg d r.2) := by
  intro r h
  unfold table.queue_any at h
  ok_simp h
  obtain ⟨left, -, h⟩ := h
  exact queue_any_loop_good inst test q false left r h hq

/-! ## The invariant across record updates -/

/-- A state that keeps the configuration, the queue, the rows and the draw
keeps the invariant. -/
theorem Inv.same {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (hc : s'.config = s.config)
    (ho : s'.output = s.output) (hr : s'.lookups.rows = s.lookups.rows)
    (hd : s'.draw = s.draw) : Inv cfg d s' :=
  {
    config := hc.trans h.config,
    cfgOk := h.cfgOk,
    queue := ho ▸ h.queue,
    rows := hr ▸ h.rows,
    draw := hd ▸ h.draw,
    dims := h.dims }

/-- A new queue that keeps `QGood`. -/
theorem Inv.output {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (hc : s'.config = s.config)
    (ho : QGood cfg d s'.output) (hr : s'.lookups.rows = s.lookups.rows)
    (hd : s'.draw = s.draw) : Inv cfg d s' :=
  {
    config := hc.trans h.config,
    cfgOk := h.cfgOk,
    queue := ho,
    rows := hr ▸ h.rows,
    draw := hd ▸ h.draw,
    dims := h.dims }

/-- Rows that keep `RowsOk`. -/
theorem Inv.rows' {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (hc : s'.config = s.config)
    (ho : s'.output = s.output) (hr : RowsOk cfg s'.lookups.rows)
    (hd : s'.draw = s.draw) : Inv cfg d s' :=
  {
    config := hc.trans h.config,
    cfgOk := h.cfgOk,
    queue := ho ▸ h.queue,
    rows := hr,
    draw := hd ▸ h.draw,
    dims := h.dims }

/-- `enqueue` of an output `RunOk` allows keeps the invariant. -/
theorem enqueue_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (x : Queued) (h : Inv cfg d s) (hx : QueuedOk cfg d x) :
    Ok (Dns.enqueue s x) (Inv cfg d) := by
  intro s' h'
  unfold Dns.enqueue at h'
  ok_simp h'
  obtain ⟨res, q, hpush, rfl⟩ := h'
  exact h.output rfl (qgood_push h.queue hx _ hpush) rfl rfl

/-- The row in slot `slot` replaced by one that keeps `RowOk`. -/
theorem rowsOk_set {cfg : Config P X} {rows : Array (Pending S A) L}
    (h : RowsOk cfg rows) (slot : Usize) {p : Pending S A} (hp : RowOk cfg p) :
    RowsOk cfg (rows.set slot p) := by
  intro i hi
  have hlen : i < (rows.val.set slot.val p).length := by
    rw [List.length_set, rows.property]; exact hi
  simp only [Array.set_val_eq]
  rw [List.getElem_set]
  split
  · exact hp
  · exact h i hi

/-- A row's question, its name and its offer: what `RowOk` reads. -/
def SameKey (p p' : Pending S A) : Prop :=
  p'.request.question = p.request.question ∧ p'.current = p.current ∧ p'.udp_size = p.udp_size

/-- A row's record of transmissions and its counters, unchanged, with no more
work left than before: what `CountOk` reads. -/
structure SameCount (p p' : Pending S A) : Prop where
  sent : p'.sent = p.sent
  sent_count : p'.sent_count = p.sent_count
  udp_sends : p'.udp_sends = p.udp_sends
  tcp_sends : p'.tcp_sends = p.tcp_sends
  remaining_le : p'.remaining.val ≤ p.remaining.val

theorem SameCount.refl' {p p' : Pending S A} (h1 : p'.sent = p.sent)
    (h2 : p'.sent_count = p.sent_count) (h3 : p'.udp_sends = p.udp_sends)
    (h4 : p'.tcp_sends = p.tcp_sends) (h5 : p'.remaining = p.remaining) : SameCount p p' :=
  { sent := h1, sent_count := h2, udp_sends := h3, tcp_sends := h4, remaining_le := by rw [h5] }

theorem SameCount.trans {p q r : Pending S A} (h1 : SameCount p q)
    (h2 : SameCount q r) : SameCount p r :=
  { sent := h2.sent.trans h1.sent
    sent_count := h2.sent_count.trans h1.sent_count
    udp_sends := h2.udp_sends.trans h1.udp_sends
    tcp_sends := h2.tcp_sends.trans h1.tcp_sends
    remaining_le := Nat.le_trans h2.remaining_le h1.remaining_le }

theorem countOk_of_same {cfg : Config P X} {p p' : Pending S A}
    (h : CountOk cfg p) (hc : SameCount p p') : CountOk cfg p' := by
  have hr : recordOf p' = recordOf p := by unfold recordOf; rw [hc.sent, hc.sent_count]
  obtain ⟨hw, hj⟩ := h
  refine ⟨by rw [hc.sent_count]; have := hc.remaining_le; omega, fun j => ?_⟩
  rw [hr]
  refine ⟨(hj j).1, fun hjS => ?_⟩
  simp only [hc.udp_sends, hc.tcp_sends]
  exact (hj j).2 hjS

theorem rowOk_of_same {cfg : Config P X} {p p' : Pending S A}
    (h : RowOk cfg p) (hs : SameKey p p') (hc : SameCount p p') : RowOk cfg p' := by
  obtain ⟨hq, hcur, hu⟩ := hs
  exact {
    current := by rw [hcur, hq, h.current]
    name_ok := by rw [hq]; exact h.name_ok
    not_axfr := by rw [hq]; exact h.not_axfr
    udp_size_le := by rw [hu]; exact h.udp_size_le
    count_ok := countOk_of_same h.count_ok hc
  }

/-- The row in slot `slot` of the table (or any row, past the table). -/
theorem rowsOk_get {cfg : Config P X} {rows : Array (Pending S A) L}
    (h : RowsOk cfg rows) (slot : Usize) (hs : slot.val < L.val) :
    RowOk cfg (rows.val[slot.val]'(by rw [rows.property]; exact hs)) := h _ hs

/-- `index_usize` on the rows, in bounds. -/
theorem rows_index (rows : Array (Pending S A) L) (slot : Usize) (p : Pending S A)
    (h : Array.index_usize rows slot = ok p) :
    ∃ hs : slot.val < L.val, p = rows.val[slot.val]'(by rw [rows.property]; exact hs) := by
  by_cases hs : slot.val < L.val
  · have hl : slot.val < rows.val.length := by rw [rows.property]; exact hs
    have hidx : Array.index_usize rows slot = ok (rows.val[slot.val]'hl) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
    rw [hidx, ok_eq_ok] at h
    exact ⟨hs, h.symm⟩
  · have hl : ¬ slot.val < rows.val.length := by rw [rows.property]; exact hs
    have hidx : Array.index_usize rows slot = fail .arrayOutOfBounds := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_none (by omega : rows.val.length ≤ slot.val)]
    rw [hidx] at h
    exact absurd h fail_not_ok

/-- `index_mut_usize` on the rows, in bounds: the row and the setter. -/
theorem rows_index_mut (rows : Array (Pending S A) L) (slot : Usize)
    (p : Pending S A) (back : Pending S A → Array (Pending S A) L)
    (h : Array.index_mut_usize rows slot = ok (p, back)) :
    ∃ hs : slot.val < L.val, p = rows.val[slot.val]'(by rw [rows.property]; exact hs) ∧
      back = rows.set slot := by
  unfold Array.index_mut_usize at h
  ok_simp h
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨hs, rfl⟩ := rows_index rows slot x hx
  simp only [Prod.mk.injEq] at h
  exact ⟨hs, h.1.symm, h.2.symm⟩

/-- A row write through `index_mut_usize` that keeps `RowOk`. -/
theorem Inv.row {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (slot : Usize) (p : Pending S A)
    (hp : RowOk cfg p) (hc : s'.config = s.config) (ho : s'.output = s.output)
    (hr : s'.lookups.rows = s.lookups.rows.set slot p) (hd : s'.draw = s.draw) :
    Inv cfg d s' :=
  h.rows' hc ho (hr ▸ rowsOk_set h.rows slot hp) hd

end DnsResolverInv
