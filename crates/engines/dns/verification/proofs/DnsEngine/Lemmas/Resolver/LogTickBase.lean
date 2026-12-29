import DnsEngine.Lemmas.Resolver.LogReplyBase
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Tick.SourceTo
import DnsEngine.Effect.Reply.ConnectionRemote
import DnsEngine.Effect.Table.Remove
import DnsEngine.Effect.Table.KeyIs
import DnsEngine.Effect.Table.Uses
import DnsEngine.Effect.Queued.Uses
import DnsEngine.Effect.Route.IsTcp
import DnsEngine.Effect.Queue.Push

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel


variable {L S A C Q P X : Usize}

/-- What a tick keeps: `Inv2`, and a queue that holds a list. -/
structure K (m : Nat) (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop where
  inv : Inv2 m tr s
  holds : QHolds s

/-- A write of the row in a live slot that keeps what `Inv2` reads. -/
theorem K.write {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : K m tr s) (at_ slot : Usize) (hp : LivePos s at_ slot)
    (hsL : slot.val < L.val) (p' : Pending S A)
    (hsame : SameRow (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) p')
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (hnow : s'.now = s.now) (hq : s'.output = s.output)
    (hcfg : s'.config = s.config := by rfl)
    (hg : RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle)
        (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) →
      RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle) p' :=
      by exact fun g => RowGood.keep Keep.of g)
    (htcps : p'.tcp_sends = (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).tcp_sends := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) : K m tr s' := by
  obtain ⟨hi, hh⟩ := h
  have hsa := rowAt_slot _ _ hi.slots at_ slot hp.1 hp.2; obtain ⟨o, ho, hso⟩ := hsa.order; have hrowAt := hsa.row
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hi.slots, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  refine ⟨Inv2.setRow hi (by rw [hl]; exact hi.slots.frame rfl rfl) at_.val p' (fun p hp' => ?_) ?_ hnow hq hcfg
      hconn, by rw [QHolds, hq]; exact hh⟩
  · rw [hpl] at hp'; cases hp'; exact ⟨hsame, hg, htcps⟩
  · rw [hl]
    have := set_live s.lookups hi.slots slot p' at_.val o ho hso
    simp only [hp.1, ↓reduceIte] at this
    exact this

/-- Queueing an output that is not a query keeps `K`. -/
theorem K.enqueue {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (x : Queued) (hx : isQuery x = false) (h : K m tr s)
    (hf : ∀ hh why, x = .Failed hh why → FailReason s.config tr hh why s.now.val :=
      by intro hh why he; cases he) :
    Ok (Dns.enqueue s x) (K m tr) := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h.holds
  obtain ⟨res, q2, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect s s' x).mp h'
  obtain ⟨po⟩ := DnsEffect.Queue.push_named s.output xs hxs x
  match po with
  | { r := b, q' := q3, run := hpush', pushed := hcase } =>
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  have hfilt : ∀ ys, ys = xs ++ [x] ∨ ys = xs → ys.filter isQuery = xs.filter isQuery := by
    rintro ys (rfl | rfl)
    · rw [List.filter_append]; simp [hx]
    · rfl
  cases hcase with
  | stored _ _ h3 =>
    refine ⟨Inv2.frame h.inv h.inv.slots rfl rfl (fun ys hys => ⟨xs, hxs, hfilt ys (Or.inl
      (QueueProofs.holds_unique _ _ _ hys h3)), fun hh why hm => ?_⟩), _, h3⟩
    rw [QueueProofs.holds_unique _ _ _ hys h3] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl hm
    · simp at hm; exact Or.inr (hf hh why hm.symm)
  | full _ _ h3 =>
    subst h3
    exact ⟨Inv2.frame h.inv h.inv.slots rfl rfl (fun ys hys => ⟨xs, hxs, hfilt ys (Or.inr
      (QueueProofs.holds_unique _ _ _ hys hxs)), fun hh why hm => Or.inl (by
        rwa [QueueProofs.holds_unique _ _ _ hys hxs] at hm)⟩), _, hxs⟩

theorem server_count_cnt (r : Lookup S) (c : Usize) (h : lookup.server_count r = ok c) :
    c.val = cntOf r := by
  rw [DnsEffect.Lookup.server_count_eq, ok_eq_ok] at h
  subst h
  exact DnsEffect.Lookup.serverCount_val r

theorem usize_add1 (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := spec_ok (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

theorem server_count_ok (r : Lookup S) :
    ∃ c, lookup.server_count r = ok c ∧ c.val = cntOf r :=
  ⟨_, DnsEffect.Lookup.server_count_eq r, DnsEffect.Lookup.serverCount_val r⟩

/-- A read of the source array is its element. -/
theorem source_read {cfg : Config P X} {i : Usize} {e : Endpoint}
    (read : Array.index_usize cfg.sources i = ok e) :
    ∃ hi : i.val < P.val, e = cfg.sources.val[i.val]'(by rw [cfg.sources.property]; exact hi) := by
  have hi := Loop.loopIndex_lt read
  have hl : i.val < cfg.sources.val.length := by rw [cfg.sources.property]; exact hi
  have hidx : Array.index_usize cfg.sources i = ok (cfg.sources.val[i.val]'hl) := by
    simp [Array.index_usize, List.getElem?_eq_getElem hl]
  rw [hidx] at read
  exact ⟨hi, (DnsEffect.Lib.ok_inj read).symm⟩

/-- `source_to`: a source that fits, or the source count exactly when the
server cannot be reached from this host (`Unreach`). -/
theorem source_to_spec (cfg : Config P X) (r : Lookup S) (j : Nat) (hj : j < S.val)
    (v : Usize)
    (h : tick.Config.source_to cfg (r.servers.val[j]'(by rw [r.servers.property]; exact hj))
      (r.sources.val[j]'(by rw [r.sources.property]; exact hj)) = ok v) :
    (v.val < cfg.source_count.val → ∃ hv : v.val < P.val,
      tick.fits (cfg.sources.val[v.val]'(by rw [cfg.sources.property]; exact hv))
        (r.servers.val[j]'(by rw [r.servers.property]; exact hj))
        (r.sources.val[j]'(by rw [r.sources.property]; exact hj)) = ok true) ∧
    (cfg.source_count.val ≤ v.val ↔ Unreach cfg r j hj) := by
  match (DnsEffect.Tick.source_to_effect cfg _ _ v).mp h with
  | .found (below := below) (read := read) (fit := fit) (before := before) .. =>
    obtain ⟨hi, rfl⟩ := source_read read
    exact ⟨fun _ => ⟨hi, fit⟩, fun hge => absurd below (by omega),
      fun hu => absurd fit (hu _ hi below)⟩
  | .none (all := all) .. =>
    refine ⟨fun hlt => absurd hlt (lt_irrefl _), fun _ => ?_, fun _ => le_refl _⟩
    intro k hk hkc hfit
    obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = k :=
      ⟨UScalar.ofNatCore k (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
    cases all i hkc with
    | far past => exact past hk
    | misfit read fit =>
      obtain ⟨_, rfl⟩ := source_read read
      rw [hfit] at fit
      exact absurd (DnsEffect.Lib.ok_inj fit) (by decide)
/-- With keys pairwise distinct, two connections with one key are one. -/
theorem key_inj {l : List Connection} (hk : l.Pairwise (fun a b => a.key ≠ b.key))
    {a b : Connection} (ha : a ∈ l) (hb : b ∈ l) (he : a.key = b.key) : a = b := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.pairwise_cons] at hk
    rcases List.mem_cons.mp ha with hax | hat
    · rcases List.mem_cons.mp hb with hbx | hbt
      · rw [hax, hbx]
      · rw [hax] at he; exact absurd he (hk.1 _ hbt)
    · rcases List.mem_cons.mp hb with hbx | hbt
      · rw [hbx] at he; exact absurd he.symm (hk.1 _ hat)
      · exact ih hk.2 hat hbt

/-- With one connection per key, a live connection's key names its remote end. -/
theorem srcOf_conn (s : Dns L S A C Q P X)
    (hk : (connsOf s).Pairwise (fun a b => a.key ≠ b.key)) (c : Connection) (hc : c ∈ connsOf s) :
    srcOf s (.Tcp c.key) = some (epOf c.remote) := by
  have hsome : DnsEffect.Reply.connectionRemoteOf s.connections s.connection_count c.key ≠ none := by
    rw [Ne, DnsEffect.Reply.connectionRemoteOf_none]
    intro hall
    exact hall c hc rfl
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨c', hc', hk', hr'⟩ := DnsEffect.Reply.connectionRemoteOf_some _ _ _ e he
  have hcc : c' = c := key_inj hk hc' hc hk'
  simp only [srcOf, DnsEffect.Reply.connection_remote_eq, he, ofResult_ok]
  rw [← hr', hcc]

/-- No query of a lookup is queued unless the lookup waits (`now < next`):
what a tick keeps while it services the lookups one by one, from a queue
with no query at its start. -/
def QNext (s : Dns L S A C Q P X) : Prop :=
  ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups,
    (∃ x ∈ xs, qIs p.request.handle x = true) → s.now.val < p.next.val

theorem QNext.of_sub {s s' : Dns L S A C Q P X} (h : QNext s)
    (hsub : ∀ p ∈ live s'.lookups, p ∈ live s.lookups) (hnow : s'.now = s.now)
    (hq : QueriesFrom s s') : QNext s' := by
  intro ys hys p hp hm
  obtain ⟨xs, hxs, hin⟩ := hq ys hys
  rw [hnow]
  obtain ⟨x, hx, hqx⟩ := hm
  exact h xs hxs p (hsub p hp) ⟨x, hin x hx (isQuery_of_qIs hqx), hqx⟩

theorem QNext.same {s s' : Dns L S A C Q P X} (h : QNext s)
    (hl : s'.lookups = s.lookups) (hnow : s'.now = s.now) (ho : s'.output = s.output) : QNext s' :=
  h.of_sub (fun p hp => by rw [hl] at hp; exact hp) hnow
    (fun ys hys => ⟨ys, by rw [← ho]; exact hys, fun _ hy _ => hy⟩)

/-- A row in a live slot rewritten with the same request, waiting while the
old one waited, keeps `QNext`. -/
theorem QNext.write {s s' : Dns L S A C Q P X} (h : QNext s)
    (hsl : SlotsOk s.lookups) (at_ slot : Usize) (hp : LivePos s at_ slot) (hsL : slot.val < L.val)
    (p' : Pending S A)
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (hnow : s'.now = s.now) (hq : s'.output = s.output)
    (hreq : p'.request = (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).request)
    (hnext : s.now.val < (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).next.val → s.now.val < p'.next.val) : QNext s' := by
  have hsa := rowAt_slot _ _ hsl at_ slot hp.1 hp.2; obtain ⟨o, ho, hso⟩ := hsa.order; have hrowAt := hsa.row
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  have hlive : live s'.lookups = (live s.lookups).set at_.val p' := by
    rw [hl]
    have := set_live s.lookups hsl slot p' at_.val o ho hso
    simp only [hp.1, ↓reduceIte] at this
    exact this
  intro ys hys y hy hm
  rw [hq] at hys
  rw [hnow]
  rw [hlive] at hy
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact h ys hys y hy hm
  · apply hnext
    rw [hreq] at hm
    exact h ys hys _ (List.mem_of_getElem? hpl) hm

theorem QNext.enqueue (s : Dns L S A C Q P X) (x : Queued)
    (hx : isQuery x = false) (h : QNext s) (hQ : QHolds s) : Ok (Dns.enqueue s x) QNext := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := hQ
  obtain ⟨res, q2, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect s s' x).mp h'
  obtain ⟨po⟩ := DnsEffect.Queue.push_named s.output xs hxs x
  match po with
  | { r := b, q' := q3, run := hpush', pushed := hcase } =>
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  refine h.of_sub (fun p hp => hp) rfl (fun ys hys => ⟨xs, hxs, fun y hy hyq => ?_⟩)
  cases hcase with
  | stored _ _ h3 =>
    rw [QueueProofs.holds_unique _ _ _ hys h3] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hy
    · simp at hy; subst hy; rw [hx] at hyq; cases hyq
  | full _ _ h3 =>
    subst h3; rw [QueueProofs.holds_unique _ _ _ hys hxs] at hy; exact hy

/-- `enqueue` of an output that is neither a query nor a failure keeps `K`. -/
theorem K.enqueue_nf {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (x : Queued) (hx : isQuery x = false) (hnf : isFailed x = false)
    (h : K m tr s) : Ok (Dns.enqueue s x) (K m tr) :=
  K.enqueue s x hx h (fun hh why he => by subst he; cases hnf)

/-- Whether a queued output writes on connection `key`. -/
def usesKey (key : U64) : Queued → Bool
  | .Query _ (.Tcp k) _ _ _ => decide (k = key)
  | _ => false

theorem uses_test (key : U64) (x : Queued) :
    table.Test.test table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key x = ok (usesKey key x) := by
  refine (DnsEffect.Table.uses_test key x).trans ?_
  cases x with
  | Query h r id q opt =>
    rw [DnsEffect.Lib.queued_uses_query, DnsEffect.Lib.route_is_tcp_eq]
    cases r <;> rfl
  | Connect loc rem => exact DnsEffect.Lib.queued_uses_connect loc rem key
  | Close k => exact DnsEffect.Lib.queued_uses_close k key
  | Failed hh why => exact DnsEffect.Lib.queued_uses_failed hh why key

/-- No live connection with the key: no remote end for it. -/
theorem srcOf_none (s : Dns L S A C Q P X) (k : U64)
    (hno : ∀ c ∈ connsOf s, c.key ≠ k) : srcOf s (.Tcp k) = none := by
  have hn := (DnsEffect.Reply.connectionRemoteOf_none s.connections s.connection_count k).mpr hno
  simp only [srcOf, DnsEffect.Reply.connection_remote_eq, hn, ofResult_ok]

/-- A state with other connections whose remote ends agree with the old ones
on every queued query keeps `Inv2`. -/
theorem Inv2.conns {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (cc : Usize) (cs : Array Connection C)
    (hkeys : (connsOf { s with connection_count := cc, connections := cs }).Pairwise
      (fun a b => a.key ≠ b.key))
    (hsrc : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ xs, ∀ hh r id q o, x = .Query hh r id q o →
      ∀ d, srcOf s r = some d → srcOf { s with connection_count := cc, connections := cs } r = some d) :
    Inv2 m tr { s with connection_count := cc, connections := cs } := by
  have hqt : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d,
      xs.countP (qTcpTo s hh d) ≤
        xs.countP (qTcpTo { s with connection_count := cc, connections := cs } hh d) := by
    intro xs hxs hh d
    apply List.countP_mono_left
    intro x hx hq
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm => simp [qTcpTo] at hq
      | Tcp k =>
        simp only [qTcpTo, decide_eq_true_eq] at hq ⊢
        exact ⟨hq.1, hsrc xs hxs _ hx h' (.Tcp k) id q o rfl d hq.2⟩
    | _ => simp [qTcpTo] at hq
  refine inv2_frame h [.dns .connections, .dns .connectionCount] (by inv2_same) (fun f hf => ?_)
  cases f with
  | keysOk => exact hkeys
  | tcpGe =>
    intro xs hxs p hp j hj hjc
    exact Nat.le_trans (h.tcpGe xs hxs p hp j hj hjc) (Nat.add_le_add_left (hqt xs hxs _ _) _)
  | _ => simp [Inv2Fld.Touched, Inv2Fld.reads] at hf

/-- `remove` of the connection `key`: the other live connections, in order. -/
theorem remove_conns (s : Dns L S A C Q P X) (key : U64) (cc : Usize)
    (cs : Array Connection C)
    (h : table.remove Connection.Insts.CoreMarkerCopy
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection s.connections s.connection_count key =
        ok (cc, cs)) :
    connsOf { s with connection_count := cc, connections := cs } =
      (connsOf s).filter (fun c => !decide (c.key = key)) := by
  have hrem := DnsEffect.Table.remove_eq Connection.Insts.CoreMarkerCopy
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection s.connections s.connection_count key
    (fun c => decide (c.key = key)) (fun x _ => DnsEffect.Table.keyIs_test key x)
  have hc := DnsEffect.Table.keptCount_val s.connections s.connection_count
    (fun c => decide (c.key = key))
  rw [hrem, ok_eq_ok, Prod.mk.injEq] at h
  obtain ⟨hcc, hcs⟩ := h
  subst hcc hcs
  simp only [connsOf, DnsEffect.Table.removed_val]
  rw [hc, List.take_left' rfl]
  rfl

end DnsResolverLog
