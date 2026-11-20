import Engine
import TcpEngineRefines.Events.Request
import TcpEngineRefines.Events.ResetReply

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

theorem find_key (rows : List (Option (endpoints.Binding × α))) (key : endpoints.Binding) :
    ((rows.findIdx? (TableProofs.hit (fun k => decide (k = key)))).bind
      (fun n => (rows[n]?).bind TableProofs.keyOf)) =
      (rows.filterMap TableProofs.keyOf).find? (fun k => decide (k = key)) := by
  rw [List.find?_filterMap, List.find?_eq_bind_findIdx?_getElem?, Option.bind_assoc]
  congr 2
  funext row
  cases row with
  | none => rfl
  | some entry => rfl

def lookupBinding (bs : List TcpSpec.Binding) (address : TcpSpec.Address) (port : UInt16) :=
  (bs.find? (fun b => b.port == port && b.address == some address)).or
    (bs.find? (fun b => b.port == port && b.address == none))

theorem lookupBinding_listener (h : TcpSpec.Host) (i : TcpSpec.Incoming)
    (valid : TcpHostSpec.ListenersOk h.listeners) :
    lookupBinding (h.listeners.map (·.binding)) i.destination i.pair.localSocket.port =
      (h.listenerFor i).map (·.binding) := by
  rw [← TcpHostSpec.lookup_eq_listenerFor h i valid]
  unfold lookupBinding TcpHostSpec.lookup
  simp only [List.find?_map, Function.comp_def]
  cases h.listeners.find? (fun l =>
    l.binding.port == i.pair.localSocket.port && l.binding.address == some i.destination) <;> rfl

/-- A search with at most one match is independent of list order. -/
theorem find_perm_unique {α : Type} (xs ys : List α) (p : α → Bool) (order : xs.Perm ys)
    (one : ys.Pairwise (fun a b => ¬ (p a = true ∧ p b = true))) :
    xs.find? p = ys.find? p := by
  cases found : xs.find? p with
  | none =>
    symm
    apply List.find?_eq_none.mpr
    intro x member hit
    exact List.find?_eq_none.mp found x (order.mem_iff.mpr member) hit
  | some x =>
    exact (TcpHostSpec.find?_unique p ys one x
      (order.mem_iff.mp (List.mem_of_find?_eq_some found)) (List.find?_some found)).symm

theorem lookupBinding_perm (xs ys : List TcpSpec.Binding) (order : xs.Perm ys)
    (valid : ys.Pairwise (fun a b => TcpHostSpec.overlap a b = false))
    (address : TcpSpec.Address) (port : UInt16) :
    lookupBinding xs address port = lookupBinding ys address port := by
  have first (target : Option TcpSpec.Address) :
      xs.find? (fun b => b.port == port && b.address == target) =
        ys.find? (fun b => b.port == port && b.address == target) := by
    apply find_perm_unique xs ys _ order
    apply valid.imp
    intro a b disjoint both
    obtain ⟨ha, hb⟩ := both
    simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
    simp [TcpHostSpec.overlap, ha.1, hb.1, ha.2, hb.2] at disjoint
  exact congrArg₂ Option.or (first (some address)) (first none)

theorem find_filter_unique {α : Type} (xs : List α) (p q : α → Bool)
    (one : xs.Pairwise (fun a b => ¬ (p a = true ∧ p b = true))) :
    (xs.filter q).find? p = (xs.find? p).filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp one
    by_cases px : p x = true
    · have absent : (xs.filter q).find? p = none := by
        apply List.find?_eq_none.mpr
        intro y hy py
        exact head y (List.mem_filter.mp hy).1 ⟨px, py⟩
      by_cases qx : q x = true <;> simp [px, qx, absent, Option.filter_some]
    · by_cases qx : q x = true <;> simp [px, qx, ih tail]

theorem listener_filter (h : TcpSpec.Host) (i : TcpSpec.Incoming)
    (valid : TcpHostSpec.ListenersOk h.listeners) (q : TcpSpec.Listener → Bool) :
    ({ h with listeners := h.listeners.filter q } : TcpSpec.Host).listenerFor i =
      (h.listenerFor i).filter q := by
  have pred : ∀ l ∈ h.listeners,
      (l.binding.port == i.pair.localSocket.port &&
        l.binding.address.all (fun a => a == i.destination) &&
        l.binding.remote.all (fun r => r == i.pair.remoteSocket)) =
      TcpHostSpec.takes i.destination i.pair.localSocket.port l := by
    intro l hl
    simp [valid.2 l hl, TcpHostSpec.takes]
  have one : h.listeners.Pairwise (fun a b =>
      ¬ (TcpHostSpec.takes i.destination i.pair.localSocket.port a = true ∧
        TcpHostSpec.takes i.destination i.pair.localSocket.port b = true)) :=
    valid.1.imp (fun hab ⟨ha, hb⟩ => by
      rw [TcpHostSpec.overlap_of_takes ha hb] at hab
      cases hab)
  unfold TcpSpec.Host.listenerFor
  have first := List.find?_congr (l := h.listeners.filter q)
    (fun l hl => pred l (List.mem_filter.mp hl).1)
  have second := List.find?_congr (l := h.listeners) pred
  rw [first, second, find_filter_unique _ _ _ one]

theorem lookup_row {V : Type} {N : Usize} (t : endpoints.Endpoints V N)
    (a : net.header.Address) (p : U16) :
    ∃ found, endpoints.Endpoints.lookup t a p = ok found ∧
      ∀ r, found = some r → ∃ entry, t.table.rows.val[r.val]? = some (some entry) := by
  obtain ⟨found, call, rows⟩ := EndpointsProofs.lookup_spec t a p
  refine ⟨found, call, ?_⟩
  intro r hr
  have occupied (test : endpoints.Binding → Bool) (n : Nat)
      (hn : t.table.rows.val.findIdx? (TableProofs.hit test) = some n) :
      ∃ entry, t.table.rows.val[n]? = some (some entry) := by
    obtain ⟨bound, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hn
    rw [List.getElem?_eq_getElem bound]
    cases he : t.table.rows.val[n] with
    | none => simp [he, TableProofs.hit] at hit
    | some entry => exact ⟨entry, rfl⟩
  rw [hr] at rows
  cases he : t.table.rows.val.findIdx?
      (TableProofs.hit (fun k => decide (k = ⟨some a, p⟩))) with
  | none =>
    have hw : t.table.rows.val.findIdx? (TableProofs.hit (fun k => decide (k = ⟨none, p⟩))) =
        some r.val := by simpa [he] using rows.symm
    exact occupied _ _ hw
  | some n =>
    have same : n = r.val := by simpa [he] using rows.symm
    simpa only [same] using occupied _ _ he

variable {P B W : Type} {N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

variable {E : Env B W} {issSource : TcpSpec.IssSource}

variable (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
  (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World W B)
  (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)

def dropIndex : host.DropReason → Usize
  | .NotLocal => 0#usize
  | .Invalid => 1#usize
  | .Full => 2#usize
  | .ReportWaiting => 3#usize
  | .NoConnection => 4#usize
  | .Ignored => 5#usize
  | .Retained => 6#usize
  | .Refused => 7#usize

theorem dropIndex_bound (r : host.DropReason) : (dropIndex r).val < (8#usize).val := by
  cases r <;> decide

/-- A drop changes just its counter, with the Rust wrapping increment. -/
theorem drop_spec (r : host.DropReason) :
    host.TcpHost.drop ip asRef asMut clone world s r = ok
      { s with drops := (s.drops.set (dropIndex r)
        (core.num.U64.wrapping_add
          (s.drops.val[(dropIndex r).val]'(by simpa using dropIndex_bound r)) 1#u64)) } := by
  have index : host.DropReason.index r = ok (dropIndex r) := by cases r <;> rfl
  simp only [host.TcpHost.drop, index, bind_ok,
    array_read s.drops (dropIndex r) (dropIndex_bound r), lift,
    array_write s.drops (dropIndex r) _ (dropIndex_bound r)]

theorem drop_preserves (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h)
    (reason : host.DropReason) :
    ∃ s', host.TcpHost.drop ip asRef asMut clone world s reason = ok s' ∧ Rel ip E issSource view s' h := by
  rw [drop_spec ip asRef asMut clone world s reason]
  exact ⟨_, rfl, rel.bookkeeping view s h s.located _⟩

/-- Rel kept, engine state unchanged: a completed loss changes only its counter. -/
theorem drop_result_rel (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h)
    (reason : host.DropReason)
    (s' : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (run : host.TcpHost.drop ip asRef asMut clone world s reason = ok s') :
    Rel ip E issSource view s' h := by
  obtain ⟨expected, call, kept⟩ := drop_preserves ip asRef asMut clone world s view h rel reason
  have same := ok.injEq.mp (call.symm.trans run)
  exact same ▸ kept

theorem quiet_spec (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h) (now : Time) :
    host.TcpHost.quiet ip asRef asMut clone world s now =
      ok (h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline))) := by
  rw [← rel.protocol_quiet view s h]
  cases he : s.quiet_until <;> simp [host.TcpHost.quiet, he, UScalar.lt_equiv]

/-- A non-local envelope either meets the quiet gate or changes only its drop counter. -/
theorem receive_nonlocal (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h)
    (now : Time) (i : host.Incoming B) (isLocal : ip.is_local s.ip i.destination = ok false) :
    host.TcpHost.receive ip asRef asMut clone world s now i =
      if h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline)) then ok s
      else host.TcpHost.drop ip asRef asMut clone world s .NotLocal := by
  rw [host.TcpHost.receive, quiet_spec ip asRef asMut clone world s view h rel now]
  simp only [bind_ok, isLocal]
  split <;> rfl

def listenerKey (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (r : Usize) : Option endpoints.Binding :=
  (s.listeners.table.rows.val[r.val]?).bind TableProofs.keyOf

def listenerValue (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (r : Usize) : Option host.Listener :=
  (s.listeners.table.rows.val[r.val]?).bind TableProofs.valueOf

/-- The shared endpoint search, before the host's backlog gate. -/
theorem lookup_spec (h : HostView) (rel : ListenRel s h) (view : B → Slice U8)
    (i : host.Incoming B) :
    ∃ found, endpoints.Endpoints.lookup s.listeners i.destination i.destination_port = ok found ∧
      (found.bind (listenerKey s)).map bindingOf =
        (h.protocol.listenerFor (incomingOf view i)).map (·.binding) := by
  obtain ⟨found, call, rows⟩ := EndpointsProofs.lookup_spec s.listeners i.destination i.destination_port
  refine ⟨found, call, ?_⟩
  have bridge (key : endpoints.Binding) :
      (((s.listeners.table.rows.val.findIdx? (TableProofs.hit (fun k => decide (k = key)))).bind
        (fun n => (s.listeners.table.rows.val[n]?).bind TableProofs.keyOf))).map bindingOf =
      ((listenerRows s).map (fun r => bindingOf r.1)).find? (fun b => decide (b = bindingOf key)) := by
    rw [find_key]
    have mapRows : (listenerRows s).map (fun r => bindingOf r.1) =
        (s.listeners.table.rows.val.filterMap TableProofs.keyOf).map bindingOf := by
      simp only [listenerRows, List.map_filterMap]
      congr 1
      funext row
      cases row <;> rfl
    rw [mapRows, List.find?_map]
    have pred : (fun k : endpoints.Binding => decide (k = key)) =
        (fun k => decide (bindingOf k = bindingOf key)) := by
      funext k
      exact decide_eq_decide.mpr ⟨congrArg _, fun h => bindingOf_injective h⟩
    rw [pred]
    rfl

  have search (key : endpoints.Binding) :
      ((listenerRows s).map (fun r => bindingOf r.1)).find?
        (fun b => b.port == UInt16.ofNat key.port.val && b.address == key.address.map addressOf) =
      ((listenerRows s).map (fun r => bindingOf r.1)).find?
        (fun b => decide (b = bindingOf key)) := by
    apply List.find?_congr
    intro b hb
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hb
    rw [Bool.eq_iff_iff]
    simp only [bindingOf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      TcpSpec.Binding.mk.injEq, and_true]
    tauto
  rw [← lookupBinding_listener h.protocol (incomingOf view i) rel.valid,
    ← rel.bindings]
  have mapped : found.bind (listenerKey s) = (found.map (·.val)).bind
      (fun n => (s.listeners.table.rows.val[n]?).bind TableProofs.keyOf) := by
    cases found <;> rfl
  rw [mapped, rows]
  unfold lookupBinding
  change _ = (((listenerRows s).map (fun r => bindingOf r.1)).find?
      (fun b => b.port == UInt16.ofNat i.destination_port.val &&
        b.address == some (addressOf i.destination))).or
    (((listenerRows s).map (fun r => bindingOf r.1)).find?
      (fun b => b.port == UInt16.ofNat i.destination_port.val && b.address == none))
  have exactSearch := search ⟨some i.destination, i.destination_port⟩
  have wildSearch := search ⟨none, i.destination_port⟩
  simp only [Option.map_some, Option.map_none] at exactSearch wildSearch
  rw [exactSearch, wildSearch]
  cases he : s.listeners.table.rows.val.findIdx?
      (TableProofs.hit (fun k => decide (k = ⟨some i.destination, i.destination_port⟩))) with
  | none =>
    have absent := bridge ⟨some i.destination, i.destination_port⟩
    simp only [he, Option.bind_none, Option.map_none] at absent
    rw [← absent]
    simpa only [Option.none_or] using bridge ⟨none, i.destination_port⟩
  | some n =>
    have first := bridge ⟨some i.destination, i.destination_port⟩
    rw [he] at first
    have foundEntry := List.findIdx?_eq_some_iff_getElem.mp he
    have hit := foundEntry.2.1
    have key : TableProofs.keyOf (s.listeners.table.rows.val[n]'foundEntry.1) =
        some ⟨some i.destination, i.destination_port⟩ := by
      cases entry : s.listeners.table.rows.val[n]'foundEntry.1 <;>
        simp [entry, TableProofs.hit, TableProofs.keyOf] at hit ⊢
      simpa using hit
    simp only [Option.bind_some, List.getElem?_eq_getElem foundEntry.1, key,
      Option.map_some] at first
    rw [← first]
    simp only [Option.some_or, Option.bind_some, List.getElem?_eq_getElem foundEntry.1,
      key, Option.map_some]

/-- A listener is selected exactly when the matching row has space in its backlog. -/
theorem listener_for_inventory_spec (h : HostView) (rel : ListenRel s h) (view : B → Slice U8)
    (i : host.Incoming B) :
    ∃ found, endpoints.Endpoints.lookup s.listeners i.destination i.destination_port = ok found ∧
      (found.bind (listenerKey s)).map bindingOf =
        (h.protocol.listenerFor (incomingOf view i)).map (·.binding) ∧
      host.TcpHost.listener_for ip asRef asMut clone world s i.destination i.destination_port =
        ok (found.filter (fun r => (listenerValue s r).any
          (fun l => decide (l.half_open.val < l.backlog.val)))) ∧
      (∀ r, found = some r → ∃ key l,
        listenerKey s r = some key ∧ listenerValue s r = some l) := by
  obtain ⟨found, call, spec⟩ := lookup_spec s h rel view i
  obtain ⟨found', call', occupied⟩ := lookup_row s.listeners i.destination i.destination_port
  have eq : found' = found := by simpa only [call, ok.injEq] using call'.symm
  subst found'
  have held : ∀ r, found = some r → ∃ key l,
      listenerKey s r = some key ∧ listenerValue s r = some l := by
    intro r hr
    obtain ⟨⟨key, l⟩, entry⟩ := occupied r hr
    exact ⟨key, l, by simp [listenerKey, entry, TableProofs.keyOf],
      by simp [listenerValue, entry, TableProofs.valueOf]⟩
  refine ⟨found, call, spec, ?_, held⟩
  unfold host.TcpHost.listener_for
  rw [call]
  simp only [bind_ok]
  cases found with
  | none => rfl
  | some r =>
    obtain ⟨key, l, _, hv⟩ := held r rfl
    have get : endpoints.Endpoints.get s.listeners r = ok (some l) := by
      rw [EndpointsProofs.get_spec]
      exact congrArg ok hv
    simp only [get, bind_ok, Option.filter_some]
    rw [hv]
    simp only [Option.any_some, decide_eq_true_eq, UScalar.lt_equiv]
    split <;> rfl

def bindingRoom (e : TcpSpec.HostEngine) (b : TcpSpec.Binding) : Bool :=
  decide (e.host.halfOpen b < e.backlog b)

/-- Filtering the endpoint inventory by the engine's count gives its live listeners. -/
theorem available_inventory (h : HostView) (rel : ListenRel s h) :
    ((h.protocol.listeners.filter (fun l => bindingRoom h.engine l.binding)).map (·.binding)).Perm
      (h.engine.host.listeners.map (·.binding)) := by
  have rows : (listenerRows s).filter (fun r => bindingRoom h.engine (bindingOf r.1)) =
      (listenerRows s).filter (fun r => decide (r.2.half_open.val < r.2.backlog.val)) := by
    apply List.filter_congr
    intro r hr
    obtain ⟨backlog, count, _⟩ := rel.counts r hr
    simp only [bindingRoom, ← backlog, ← count]
  have inventory := List.filter_map (f := fun l : TcpSpec.Listener => l.binding)
    (p := bindingRoom h.engine) (l := h.protocol.listeners)
  have concrete := List.filter_map (f := fun r : endpoints.Binding × host.Listener => bindingOf r.1)
    (p := bindingRoom h.engine) (l := listenerRows s)
  simp only [Function.comp_def] at inventory concrete
  rw [← inventory, ← rel.bindings, concrete, rows]
  exact rel.available

/-- The backlog gate is absorbed by the engine host's listener list. -/
theorem listener_for_spec (h : HostView) (rel : ListenRel s h) (view : B → Slice U8)
    (i : host.Incoming B) :
    ∃ found,
      host.TcpHost.listener_for ip asRef asMut clone world s i.destination i.destination_port = ok found ∧
      (found.bind (listenerKey s)).map bindingOf =
        (h.engine.host.listenerFor (incomingOf view i)).map (·.binding) ∧
      (∀ r, found = some r → ∃ key l,
        listenerKey s r = some key ∧ listenerValue s r = some l) := by
  obtain ⟨raw, lookup, spec, call, occupied⟩ :=
    listener_for_inventory_spec ip asRef asMut clone world s h rel view i
  let gate := fun r => (listenerValue s r).any
    (fun l => decide (l.half_open.val < l.backlog.val))
  refine ⟨raw.filter gate, call, ?_, ?_⟩
  · have gated : ((raw.filter gate).bind (listenerKey s)).map bindingOf =
        ((raw.bind (listenerKey s)).map bindingOf).filter (bindingRoom h.engine) := by
      cases raw with
      | none => rfl
      | some r =>
        obtain ⟨key, l, hk, hv⟩ := occupied r rfl
        have member : (key, l) ∈ listenerRows s := by
          unfold listenerKey at hk
          unfold listenerValue at hv
          cases he : s.listeners.table.rows.val[r.val]? with
          | none => simp [he] at hk
          | some cell =>
            cases cell with
            | none => simp [he, TableProofs.keyOf] at hk
            | some cell =>
              obtain ⟨key', l'⟩ := cell
              simp only [he, Option.bind_some, TableProofs.keyOf, Option.some.injEq] at hk
              simp only [he, Option.bind_some, TableProofs.valueOf, Option.some.injEq] at hv
              subst key'; subst l'
              exact List.mem_filterMap.mpr ⟨some (key, l),
                List.mem_of_getElem? he, rfl⟩
        obtain ⟨backlog, count, _⟩ := rel.counts (key, l) member
        simp only [Option.filter_some, gate, hv, Option.any_some, bindingRoom,
          ← backlog, ← count, Option.bind_some, hk, Option.map_some]
        split <;> simp [hk]
    rw [gated, spec]
    let filtered : TcpSpec.Host := { h.protocol with
      listeners := h.protocol.listeners.filter (fun l => bindingRoom h.engine l.binding) }
    have valid : TcpHostSpec.ListenersOk filtered.listeners := by
      exact ⟨rel.valid.1.filter _, fun l hl => rel.valid.2 l (List.mem_filter.mp hl).1⟩
    have bridge := lookupBinding_listener filtered (incomingOf view i) valid
    change lookupBinding ((h.protocol.listeners.filter
      (fun l => bindingRoom h.engine l.binding)).map (·.binding)) _ _ = _ at bridge
    rw [lookupBinding_perm _ _ (available_inventory s h rel)
      (List.pairwise_map.mpr rel.engineValid.1)] at bridge
    rw [lookupBinding_listener h.engine.host (incomingOf view i) rel.engineValid] at bridge
    change _ = (({ h.protocol with listeners := (h.protocol.listeners.filter
      (fun l => bindingRoom h.engine l.binding)) } : TcpSpec.Host).listenerFor _).map _ at bridge
    rw [listener_filter h.protocol (incomingOf view i) rel.valid] at bridge
    rw [bridge]
    cases h.protocol.listenerFor (incomingOf view i) <;> simp [Option.filter_some]
  · intro r hr
    exact occupied r (Option.filter_eq_some_iff.mp hr).1

/-- The checked cache changes only the cache; both paths return the map's row. -/
theorem locate_spec (h : TcpSpec.Host) (m : Map)
    (rel : ConnRel s h m) (pair : host.SocketPair) :
    ∃ cache, host.TcpHost.locate ip asRef asMut clone world s pair =
      ok (m.row pair, { s with located := cache }) ∧
      ConnRel { s with located := cache } h m := by
  have hf := hashed_find rel.shape s.index m rel.index pair
  let cache := match m.row pair with
    | none => s.located
    | some r => some r
  have miss : (do
      let found ← host.index.Hashed.find s.index pair
      match found with
      | none => ok (none, s)
      | some _ => ok (found, { s with located := found })) =
      ok (m.row pair, { s with located := cache }) := by
    rw [hf]
    cases hm : m.row pair <;> simp [hm, cache]
  unfold host.TcpHost.locate
  cases hc : s.located with
  | none =>
    exact ⟨cache, miss, rel.cache s h m cache⟩
  | some index =>
    simp only [TableProofs.key_spec, bind_ok]
    cases hk : (s.connections.rows.val[index.val]?).bind TableProofs.keyOf with
    | none => exact ⟨cache, miss, rel.cache s h m cache⟩
    | some key =>
      simp only [socket_pair_same_spec, bind_ok]
      by_cases eq : key = pair
      · subst key
        have hm := (rel.keys pair index).mpr hk
        refine ⟨s.located, ?_, rel.cache s h m s.located⟩
        simp only [decide_true, ↓reduceIte, hm, hc]
        have hs : { s with located := some index } = s := by rw [← hc]
        rw [hs]
      · simp only [eq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨cache, miss, rel.cache s h m cache⟩

theorem keyAt_has_value (r : Usize) (p : host.SocketPair) (hk : keyAt s r = some p) :
    ∃ row, rowAt s r = some row := by
  unfold keyAt at hk
  unfold rowAt
  cases he : s.connections.rows.val[r.val]? with
  | none => simp [he] at hk
  | some entry =>
    cases entry with
    | none => simp [he, TableProofs.keyOf] at hk
    | some entry => exact ⟨entry.2, rfl⟩

def liveRow (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (m : Map) (p : host.SocketPair) : Option Usize :=
  (m.row p).filter (fun r => (rowAt s r).any (fun row => !row.retired))

/-- The live search is the finite map filtered by retirement, with the same frame. -/
theorem find_spec (h : TcpSpec.Host) (m : Map)
    (rel : ConnRel s h m) (pair : host.SocketPair) :
    ∃ cache, host.TcpHost.find ip asRef asMut clone world s pair =
      ok (liveRow s m pair, { s with located := cache }) ∧
      ConnRel { s with located := cache } h m ∧
      (∀ i : TcpSpec.Incoming, i.pair = pairOf pair →
        (liveRow s m pair).isSome = (h.connectionFor i).isSome) := by
  obtain ⟨cache, hc, hr⟩ := locate_spec ip asRef asMut clone world s h m rel pair
  refine ⟨cache, ?_, hr, ?_⟩
  · unfold host.TcpHost.find
    simp only [hc, bind_ok, Aeneas.Std.uncurry]
    cases hm : m.row pair with
    | none => simp [liveRow, hm]
    | some r =>
      dsimp only
      obtain ⟨row, hv⟩ := keyAt_has_value s r pair ((rel.keys pair r).mp hm)
      have get : table.Table.get s.connections r = ok (some row) := by
        rw [TableProofs.get_spec]
        exact congrArg ok hv
      have retired : host.TcpHost.retired ip asRef asMut clone world
          { s with located := cache } r = ok row.retired := by
        unfold host.TcpHost.retired
        change (do
          let o ← table.Table.get s.connections r
          match o with
          | none => ok false
          | some row => ok row.retired) = _
        rw [get]
        simp only [bind_tc_eq, bind_ok]
      rw [retired]
      simp only [bind_ok]
      simp only [liveRow, hm, Option.filter_some]
      rw [hv]
      simp only [Option.any_some]
      by_cases hb : row.retired = true <;> simp [hb]
  · intro i hi
    rw [Bool.eq_iff_iff]
    have live : (liveRow s m pair).isSome = true ↔
        pairOf pair ∈ h.connections.map (·.engine.pair) := by
      rw [rel.live]
      unfold liveRow
      cases hm : m.row pair with
      | none => simp
      | some r =>
        obtain ⟨row, hv⟩ := keyAt_has_value s r pair ((rel.keys pair r).mp hm)
        simp [hv]
    rw [live]
    simp [TcpSpec.Host.connectionFor, List.isSome_find?, hi]

def normalized {B : Type} (i : host.Incoming B) : host.Incoming B :=
  { i with arrival := { i.arrival with broadcast_destination :=
    i.arrival.broadcast_destination || EndpointsProofs.isGroup i.destination } }

theorem incoming_normalized (view : B → Slice U8) (i : host.Incoming B) :
    (incomingOf view (normalized i)).arrival =
      { (incomingOf view i).arrival with broadcastDestination :=
        (incomingOf view i).arrival.broadcastDestination || (incomingOf view i).destination.group } := by
  simp only [incomingOf, normalized, TcpEngineRefines.arrival, address_group]

/-- An input rejected by the host's envelope gates is a receive step
whose host engine is unchanged, including when it matched a listener. -/
theorem ignored_engine_step (e : TcpSpec.HostEngine) (i : TcpSpec.Incoming) (src : TcpSpec.IssSource)
    (iss : Int) (fresh : e.host.ReceiveFresh src i iss)
    (cycle : (TcpSpec.Event.segment i.arrival iss).IssInCycle)
    (ignored : i.destination ∉ e.host.addresses ∨
      TcpSpec.validEnvelope { i.arrival with broadcastDestination :=
        i.arrival.broadcastDestination || i.destination.group } = false ∨
      e.host.quietUntil.any (fun d => decide (e.host.now < d)) = true) :
    e.host.receive i iss {} = e.host ∧ TcpSpec.HostEngineStep src e e := by
  have unchanged : e.host.receive i iss {} = e.host := by
    unfold TcpSpec.Host.receive
    apply ite_eq_left
    simpa only [Bool.not_eq_true] using ignored
  refine ⟨unchanged, ?_⟩
  have allowed : TcpSpec.HostChoice e.host {} := by
    constructor <;> intro record member <;> simp [TcpSpec.Allowed]
  have step := TcpSpec.HostEngineStep.receive e i iss {} allowed fresh cycle (by
    intro l _ found
    rw [unchanged]
    exact ⟨l, List.mem_of_find?_eq_some found, rfl⟩)
  simpa only [unchanged] using step

/-- Restoring a passive child to LISTEN overlaps an endpoint that the
backlog adapter has already reopened. -/
theorem collect_restores_overlapping_listener (h : TcpSpec.Host) (c : TcpSpec.Connection)
    (b : TcpSpec.Binding) (l : TcpSpec.Listener)
    (listening : c.engine.tcb.state = .listen) (origin : c.listener = some b)
    (member : l ∈ h.listeners) (binding : l.binding = b) :
    ¬ TcpHostSpec.ListenersOk (h.collect c).listeners := by
  have restored : (h.collect c).listeners = h.listeners ++ [⟨c.name, b, c.engine.tcb⟩] := by
    cases ips : c.engine.ipQueue <;> cases users : c.engine.userQueue <;>
      simp [TcpSpec.Host.collect, TcpSpec.Host.pendIp, TcpSpec.Host.pendUser,
        listening, origin, ips, users]
  intro valid
  rw [restored] at valid
  have cross := (List.pairwise_append.mp valid.1).2.2 l member
    (⟨c.name, b, c.engine.tcb⟩ : TcpSpec.Listener) (by simp)
  simp [binding, TcpHostSpec.overlap] at cross

/-- A live row is exactly the row of the connection selected by the spec. -/
theorem connection_route_iff (h : TcpSpec.Host) (m : Map) (rel : ConnRel s h m)
    (pair : host.SocketPair) (i : TcpSpec.Incoming) (same : i.pair = pairOf pair)
    (r : Usize) :
    liveRow s m pair = some r ↔ ∃ c row,
      h.connectionFor i = some c ∧ c.engine.pair = pairOf pair ∧
      keyAt s r = some pair ∧ rowAt s r = some row ∧ row.retired = false := by
  constructor
  · intro found
    obtain ⟨indexed, live⟩ := Option.filter_eq_some_iff.mp found
    obtain ⟨row, value⟩ := keyAt_has_value s r pair ((rel.keys pair r).mp indexed)
    have retired : row.retired = false := by
      cases retired : row.retired <;> simp_all
    have member : i.pair ∈ h.connections.map (·.engine.pair) := by
      rw [same, rel.live]
      exact ⟨r, row, indexed, value, retired⟩
    have present : (h.connectionFor i).isSome = true := by
      simpa [TcpSpec.Host.connectionFor, List.isSome_find?] using member
    obtain ⟨c, selected⟩ := Option.isSome_iff_exists.mp present
    have cp : c.engine.pair = pairOf pair := by
      have hit := List.find?_some selected
      simpa only [beq_iff_eq, same] using hit
    exact ⟨c, row, selected, cp, (rel.keys pair r).mp indexed, value, retired⟩
  · rintro ⟨c, row, _, _, key, value, retired⟩
    apply Option.filter_eq_some_iff.mpr
    exact ⟨(rel.keys pair r).mpr key, by simp only [value, Option.any_some,
      retired, Bool.not_false]⟩

/-- The selected listener row exists in both directions, with its binding. -/
theorem listener_route_iff (h : HostView) (rel : ListenRel s h) (view : B → Slice U8)
    (i : host.Incoming B) :
    ∃ found,
      host.TcpHost.listener_for ip asRef asMut clone world s i.destination i.destination_port = ok found ∧
      (found = none ↔ h.engine.host.listenerFor (incomingOf view i) = none) ∧
      ∀ r, found = some r → ∃ l b row,
        h.engine.host.listenerFor (incomingOf view i) = some l ∧
        listenerKey s r = some b ∧ listenerValue s r = some row ∧ bindingOf b = l.binding := by
  obtain ⟨found, call, bridge, occupied⟩ :=
    listener_for_spec ip asRef asMut clone world s h rel view i
  refine ⟨found, call, ?_, ?_⟩
  · cases selected : found with
    | none =>
      have absent : h.engine.host.listenerFor (incomingOf view i) = none := by
        apply Option.map_eq_none_iff.mp
        simpa only [selected, Option.bind_none, Option.map_none] using bridge.symm
      simp only [absent, iff_self]
    | some r =>
      obtain ⟨b, row, key, _⟩ := occupied r selected
      rw [selected, Option.bind_some, key, Option.map_some] at bridge
      have present : h.engine.host.listenerFor (incomingOf view i) ≠ none := by
        intro absent
        simp only [absent, Option.map_none] at bridge
        cases bridge
      simp only [reduceCtorEq, present]
  · intro r selected
    obtain ⟨b, row, key, value⟩ := occupied r selected
    have mapped := bridge
    rw [selected, Option.bind_some, key, Option.map_some] at mapped
    cases spec : h.engine.host.listenerFor (incomingOf view i) with
    | none => simp only [spec, Option.map_none] at mapped; cases mapped
    | some l =>
      exact ⟨l, b, row, rfl, key, value, by simpa only [spec,
        Option.map_some, Option.some.injEq] using mapped⟩

/-- The normalized envelope is tested by the same validity predicate as the connection spec. -/
theorem envelope_spec {S : Type} (env : TcpEngineRefines.World B S) (i : host.Incoming B) :
    rules.valid_envelope (normalized i).arrival =
      ok (TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival) :=
  TcpEngineRefines.valid_envelope_spec env (normalized i).arrival

/-- The arrival `receive` passes on: the broadcast flag set for a group
destination, which is `normalized`'s arrival. -/
theorem group_arrival {B : Type} (i : host.Incoming B) :
    (if EndpointsProofs.isGroup i.destination = true then
        ok { i.arrival with broadcast_destination := true }
      else ok i.arrival) = ok (normalized i).arrival := by
  cases h : EndpointsProofs.isGroup i.destination
  · simp only [Bool.false_eq_true, ↓reduceIte, normalized, h, Bool.or_false]
  · simp only [↓reduceIte, normalized, h, Bool.or_true]

/-- An invalid local envelope changes only its drop counter, unless the host is quiet. -/
theorem receive_invalid {S : Type} (env : TcpEngineRefines.World B S) (h : HostView)
    (rel : Rel ip E issSource env.view s h) (now : Time) (i : host.Incoming B)
    (isLocal : ip.is_local s.ip i.destination = ok true)
    (invalid : TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival = false) :
    host.TcpHost.receive ip asRef asMut clone world s now i =
      if h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline)) then ok s
      else host.TcpHost.drop ip asRef asMut clone world s .Invalid := by
  have envelope := envelope_spec env i
  rw [invalid] at envelope
  rw [host.TcpHost.receive, quiet_spec ip asRef asMut clone world s env.view h rel now]
  simp only [bind_ok]
  split
  · rfl
  · simp only [isLocal, bind_ok, ↓reduceIte, EndpointsProofs.is_group_spec, group_arrival]
    change (do
      let b ← rules.valid_envelope (normalized i).arrival
      if b then _ else host.TcpHost.drop ip asRef asMut clone world s .Invalid) = _
    simp only [envelope, bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- The host dispatches to the live pair's row, the listener with room, or CLOSED. -/
theorem receive_inventory_route {S : Type} (env : TcpEngineRefines.World B S) (h : HostView)
    (rel : Rel ip E issSource env.view s h) (now : Time) (i : host.Incoming B)
    (isLocal : ip.is_local s.ip i.destination = ok true)
    (valid : TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival = true) :
    ∃ (m : Map) (cache : Option Usize) (listener : Option Usize),
      ConnRel s h.protocol m ∧
      (listener.bind (listenerKey s)).map bindingOf =
        (h.protocol.listenerFor (incomingOf env.view i)).map (·.binding) ∧
      host.TcpHost.receive ip asRef asMut clone world s now i =
        if h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline)) then ok s else
        match liveRow s m ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ with
        | some r => do
          let (accepted, s') ← host.TcpHost.below ip asRef asMut clone world
            { s with located := cache } r now (.Segment (normalized i).arrival)
          if accepted then ok s' else host.TcpHost.drop ip asRef asMut clone world s' .Full
        | none =>
          match listener.filter (fun r => (listenerValue s r).any
            (fun l => decide (l.half_open.val < l.backlog.val))) with
          | some r => host.TcpHost.listen_segment ip asRef asMut clone world
              { s with located := cache } now r (normalized i)
          | none => host.TcpHost.closed ip asRef asMut clone world
              { s with located := cache } (normalized i) := by
  obtain ⟨m, conn⟩ := rel.protocol_connections env.view s h
  let pair : host.SocketPair := ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩
  obtain ⟨cache, find, _, _⟩ := find_spec ip asRef asMut clone world s h.protocol m conn pair
  dsimp only [pair] at find
  obtain ⟨listener, _, lookup, listens, _⟩ :=
    listener_for_inventory_spec ip asRef asMut clone world s h rel.listeners env.view i
  refine ⟨m, cache, listener, conn, lookup, ?_⟩
  have listenCache : host.TcpHost.listener_for ip asRef asMut clone world
      { s with located := cache } i.destination i.destination_port =
      host.TcpHost.listener_for ip asRef asMut clone world s i.destination i.destination_port := rfl
  have envelope := envelope_spec env i
  rw [valid] at envelope
  rw [host.TcpHost.receive, quiet_spec ip asRef asMut clone world s env.view h rel now]
  simp only [bind_ok]
  split
  · rfl
  · simp only [isLocal, bind_ok, ↓reduceIte, EndpointsProofs.is_group_spec, group_arrival]
    change (do
      let valid ← rules.valid_envelope (normalized i).arrival
      if valid then do
        let p ← host.Incoming.pair (normalized i)
        let (row, s') ← host.TcpHost.find ip asRef asMut clone world s p
        match row with
        | none => do
          let l ← host.TcpHost.listener_for ip asRef asMut clone world s' i.destination i.destination_port
          match l with
          | none => host.TcpHost.closed ip asRef asMut clone world s' (normalized i)
          | some r => host.TcpHost.listen_segment ip asRef asMut clone world s' now r (normalized i)
        | some r => do
          let (accepted, s'') ← host.TcpHost.below ip asRef asMut clone world s' r now
            (.Segment (normalized i).arrival)
          if accepted then ok s'' else host.TcpHost.drop ip asRef asMut clone world s'' .Full
      else host.TcpHost.drop ip asRef asMut clone world s .Invalid) = _
    rw [envelope]
    simp only [bind_tc_eq, bind_ok, ↓reduceIte, host.Incoming.pair, normalized,
      find, listenCache, listens]
    cases liveRow s m pair with
    | some r => rfl
    | none =>
      cases listener.filter (fun r => (listenerValue s r).any
        (fun l => decide (l.half_open.val < l.backlog.val))) <;> rfl

/-- Both searches agree in both directions with the engine host. The
quiet, locality and validity gates precede all three dispatch branches. -/
theorem receive_route {S : Type} (env : TcpEngineRefines.World B S) (h : HostView)
    (rel : Rel ip E issSource env.view s h) (now : Time) (i : host.Incoming B)
    (clock : now.val = h.engine.host.now) (localDestination : Bool)
    (isLocal : ip.is_local s.ip i.destination = ok localDestination) :
    ∃ (m : Map) (cache : Option Usize) (listener : Option Usize),
      ConnRel s h.engine.host m ∧
      (∀ r, liveRow s m ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ = some r ↔
        ∃ c row, h.engine.host.connectionFor (incomingOf env.view i) = some c ∧
          c.engine.pair = (incomingOf env.view i).pair ∧
          keyAt s r = some ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ ∧
          rowAt s r = some row ∧ row.retired = false) ∧
      (liveRow s m ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ = none ↔
        h.engine.host.connectionFor (incomingOf env.view i) = none) ∧
      (listener = none ↔ h.engine.host.listenerFor (incomingOf env.view i) = none) ∧
      (∀ r, listener = some r → ∃ l b row,
        h.engine.host.listenerFor (incomingOf env.view i) = some l ∧
        listenerKey s r = some b ∧ listenerValue s r = some row ∧ bindingOf b = l.binding) ∧
      host.TcpHost.receive ip asRef asMut clone world s now i =
        if h.engine.host.quietUntil.any (fun deadline => decide (h.engine.host.now < deadline)) then ok s
        else if localDestination then
          if TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival then
            match liveRow s m ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ with
            | some r => do
              let (accepted, s') ← host.TcpHost.below ip asRef asMut clone world
                { s with located := cache } r now (.Segment (normalized i).arrival)
              if accepted then ok s' else host.TcpHost.drop ip asRef asMut clone world s' .Full
            | none =>
              match listener with
              | some r => host.TcpHost.listen_segment ip asRef asMut clone world
                  { s with located := cache } now r (normalized i)
              | none => host.TcpHost.closed ip asRef asMut clone world
                  { s with located := cache } (normalized i)
          else host.TcpHost.drop ip asRef asMut clone world s .Invalid
        else host.TcpHost.drop ip asRef asMut clone world s .NotLocal := by
  obtain ⟨m, conn⟩ := rel.connections
  let pair : host.SocketPair := ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩
  obtain ⟨cache, find, _, presence⟩ := find_spec ip asRef asMut clone world s h.engine.host m conn pair
  dsimp only [pair] at find
  obtain ⟨listener, listens, absent, binding⟩ :=
    listener_route_iff ip asRef asMut clone world s h rel.listeners env.view i
  refine ⟨m, cache, listener, conn, ?_, ?_, absent, binding, ?_⟩
  · intro r
    exact connection_route_iff s h.engine.host m conn pair (incomingOf env.view i) rfl r
  · have present := presence (incomingOf env.view i) rfl
    apply Iff.of_eq
    simpa only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using
      (congrArg (fun b : Bool => b = false) present)
  · have quiet : host.TcpHost.quiet ip asRef asMut clone world s now =
        ok (h.engine.host.quietUntil.any (fun deadline => decide (h.engine.host.now < deadline))) := by
      have call := quiet_spec ip asRef asMut clone world s env.view h rel now
      have same := congrArg TcpSpec.Host.quietUntil rel.host
      change h.engine.host.quietUntil = h.protocol.quietUntil at same
      rw [← same, clock] at call
      exact call
    have listenCache : host.TcpHost.listener_for ip asRef asMut clone world
        { s with located := cache } i.destination i.destination_port =
        host.TcpHost.listener_for ip asRef asMut clone world s i.destination i.destination_port := rfl
    rw [host.TcpHost.receive, quiet]
    simp only [bind_ok]
    split
    · rfl
    · rw [isLocal]
      simp only [bind_ok]
      cases localDestination with
      | false => rfl
      | true =>
        simp only [↓reduceIte, EndpointsProofs.is_group_spec, group_arrival, bind_ok]
        change (do
          let valid ← rules.valid_envelope (normalized i).arrival
          if valid then do
            let p ← host.Incoming.pair (normalized i)
            let (row, s') ← host.TcpHost.find ip asRef asMut clone world s p
            match row with
            | none => do
              let l ← host.TcpHost.listener_for ip asRef asMut clone world s' i.destination i.destination_port
              match l with
              | none => host.TcpHost.closed ip asRef asMut clone world s' (normalized i)
              | some r => host.TcpHost.listen_segment ip asRef asMut clone world s' now r (normalized i)
            | some r => do
              let (accepted, s'') ← host.TcpHost.below ip asRef asMut clone world s' r now
                (.Segment (normalized i).arrival)
              if accepted then ok s'' else host.TcpHost.drop ip asRef asMut clone world s'' .Full
          else host.TcpHost.drop ip asRef asMut clone world s .Invalid) = _
        rw [envelope_spec env i]
        simp only [bind_tc_eq, bind_ok]
        split
        · simp only [host.Incoming.pair, normalized, find, bind_ok,
            listenCache, listens]
          cases liveRow s m pair with
          | some r => rfl
          | none => cases listener <;> rfl
        · rfl

/-- The three envelope gates preserve the relation and take the spec's
unchanged receive step. Locality is the external IP service's meaning. -/
theorem receive_ignored {S : Type} (env : TcpEngineRefines.World B S) (h : HostView)
    (rel : Rel ip E issSource env.view s h) (now : Time) (i : host.Incoming B)
    (clock : now.val = h.engine.host.now)
    (locality : ip.is_local s.ip i.destination =
      ok (decide (addressOf i.destination ∈ h.engine.host.addresses)))
    (ignored : addressOf i.destination ∉ h.engine.host.addresses ∨
      TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival = false ∨
      h.engine.host.quietUntil.any (fun d => decide (h.engine.host.now < d)) = true)
    (src : TcpSpec.IssSource) (iss : Int)
    (fresh : h.engine.host.ReceiveFresh src (incomingOf env.view i) iss)
    (cycle : (TcpSpec.Event.segment (incomingOf env.view i).arrival iss).IssInCycle) :
    ∃ s', host.TcpHost.receive ip asRef asMut clone world s now i = ok s' ∧
      Rel ip E issSource env.view s' h ∧
      h.engine.host.receive (incomingOf env.view i) iss {} = h.engine.host ∧
      TcpSpec.HostEngineStep src h.engine h.engine := by
  have spec := ignored_engine_step h.engine (incomingOf env.view i) src iss fresh cycle (by
    rw [← incoming_normalized env.view i]
    exact ignored)
  have same := congrArg TcpSpec.Host.quietUntil rel.host
  change h.engine.host.quietUntil = h.protocol.quietUntil at same
  have quiet : h.protocol.quietUntil.any (fun d => decide (now.val < d)) =
      h.engine.host.quietUntil.any (fun d => decide (h.engine.host.now < d)) := by
    rw [← same, clock]
  by_cases blocked : h.engine.host.quietUntil.any (fun d => decide (h.engine.host.now < d)) = true
  · refine ⟨s, ?_, rel, spec⟩
    rw [host.TcpHost.receive, quiet_spec ip asRef asMut clone world s env.view h rel now]
    simp only [quiet, blocked, bind_ok, ↓reduceIte]
  · by_cases member : addressOf i.destination ∈ h.engine.host.addresses
    · have invalid : TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival = false :=
        (ignored.resolve_left (not_not_intro member)).resolve_right blocked
      have isLocal : ip.is_local s.ip i.destination = ok true := by simpa only [member, decide_true] using locality
      obtain ⟨s', dropped, preserved⟩ := drop_preserves ip asRef asMut clone world s env.view h rel .Invalid
      refine ⟨s', ?_, preserved, spec⟩
      rw [receive_invalid ip asRef asMut clone world s env h rel now i isLocal invalid,
        quiet, ite_eq_right blocked, dropped]
    · have notLocal : ip.is_local s.ip i.destination = ok false := by
        simpa only [member, decide_false] using locality
      obtain ⟨s', dropped, preserved⟩ := drop_preserves ip asRef asMut clone world s env.view h rel .NotLocal
      refine ⟨s', ?_, preserved, spec⟩
      rw [receive_nonlocal ip asRef asMut clone world s env.view h rel now i notLocal,
        quiet, ite_eq_right blocked, dropped]

/-- Path construction returns whenever IP supplies the two sizes. -/
theorem path_total (pair : host.SocketPair) (receive send : Usize)
    (sizes : ip.max_sizes s.ip pair.local.address pair.remote.address 0#u8 = ok (receive, send)) :
    ∃ path, host.TcpHost.path ip asRef asMut clone world s pair = ok path := by
  unfold host.TcpHost.path
  simp only [sizes, bind_ok, Aeneas.Std.uncurry, EndpointsProofs.is_v4_spec]
  cases EndpointsProofs.isV4 pair.local.address <;> simp [lift, bind_ok]

/-- A path's family is its local address's. -/
theorem path_family (pair : host.SocketPair) (receive send : Usize)
    (sizes : ip.max_sizes s.ip pair.local.address pair.remote.address 0#u8 = ok (receive, send))
    (path : host.Path) (call : host.TcpHost.path ip asRef asMut clone world s pair = ok path) :
    path.ipv6 = !EndpointsProofs.isV4 pair.local.address := by
  unfold host.TcpHost.path at call
  simp only [sizes, bind_ok, Aeneas.Std.uncurry, EndpointsProofs.is_v4_spec] at call
  cases family : EndpointsProofs.isV4 pair.local.address <;>
    simp only [family, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte,
      lift, bind_ok] at call <;>
    simp only [ok.injEq] at call <;> rw [← call] <;> rfl

/-- The permission a closed port's reset to `destination` leaves with: the
family's default (`TcpSpec.Host.receive`'s closed branch). -/
def closedLimit (destination : net.header.Address) : U32 :=
  if EndpointsProofs.isV4 destination then host.RECEIVER_DEFAULT_V4 else host.RECEIVER_DEFAULT_V6

/-- Whenever CLOSED makes a report, its segment is exactly the RFC reset
reply, and it leaves with DSCP 0 and its family's default permission. -/
theorem closed_report {S : Type} (env : TcpEngineRefines.World B S) (i : host.Incoming B)
    (exact : TcpEngineRefines.PayloadExact env.view i.arrival.segment.payload)
    (sizes : ∀ l r t, ∃ receive send, ip.max_sizes s.ip l r t = ok (receive, send)) :
    ∀ s', host.TcpHost.closed ip env.asRef asMut clone world s i = ok s' →
      s'.report = s.report ∨ ∃ out,
        s'.report = some (.Send
          ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ (.Send out)
          0#u8 (closedLimit i.destination)) ∧
        [TcpEngineRefines.effect env.view (.Segment out.segment)] =
          TcpSpec.resetReply (TcpEngineRefines.segment env.view i.arrival.segment) := by
  obtain ⟨reply, reset, spec⟩ := TcpEngineRefines.reset_reply_spec env i.arrival.segment exact
  intro s' run
  unfold host.TcpHost.closed at run
  cases enabled : s.config.reset_closed with
  | false => simp [enabled] at run; subst s'; exact Or.inl rfl
  | true =>
    simp only [enabled, ↓reduceIte, host.Incoming.pair, reset, bind_ok] at run
    cases reply with
    | none => simp only [ok.injEq] at run; subst s'; exact Or.inl rfl
    | some reply =>
      dsimp only at run
      cases report : s.report with
      | some old =>
        simp [report, core.option.Option.is_some,
          drop_spec ip env.asRef asMut clone world s .ReportWaiting, ok.injEq] at run
        subst s'
        exact Or.inl rfl
      | none =>
        simp [report, core.option.Option.is_some] at run
        obtain ⟨receive, send, hs⟩ := sizes i.destination i.source 0#u8
        obtain ⟨path, pathCall⟩ := path_total ip env.asRef asMut clone world s
          ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ receive send hs
        have family := path_family ip env.asRef asMut clone world s _ receive send hs path pathCall
        have limit : host.receiver_default path.ipv6 = ok (closedLimit i.destination) := by
          rw [family]
          unfold closedLimit host.receiver_default
          cases EndpointsProofs.isV4 i.destination <;> rfl
        simp only [pathCall, bind_ok, lift, limit] at run
        split at run <;> simp [ok.injEq] at run <;>
          subst s' <;> exact Or.inr ⟨_, rfl, spec⟩

/-- CLOSED either keeps Rel with the engine unchanged, or puts its exact
reset reply in one pending IP source and relates the resulting report. -/
theorem closed_pending_rel {S : Type} (env : TcpEngineRefines.World B S)
    (h : HostView) (rel : Rel ip E issSource env.view s h) (i : host.Incoming B)
    (exact : TcpEngineRefines.PayloadExact env.view i.arrival.segment.payload)
    (sizes : ∀ l r t, ∃ receive send, ip.max_sizes s.ip l r t = ok (receive, send)) :
    ∀ s', host.TcpHost.closed ip env.asRef asMut clone world s i = ok s' →
      Rel ip E issSource env.view s' h ∨ ∃ out,
        Rel ip E issSource env.view s'
          (h.withReport ⟨TcpEngineRefines.ipOutput env.view
            (pairOf ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩) (.Send out),
            0, (closedLimit i.destination).val⟩) ∧
        [TcpEngineRefines.effect env.view (.Segment out.segment)] =
          TcpSpec.resetReply (TcpEngineRefines.segment env.view i.arrival.segment) := by
  obtain ⟨reply, reset, spec⟩ := TcpEngineRefines.reset_reply_spec env i.arrival.segment exact
  intro s' run
  unfold host.TcpHost.closed at run
  cases enabled : s.config.reset_closed with
  | false => simp [enabled] at run; subst s'; exact Or.inl rel
  | true =>
    simp only [enabled, ↓reduceIte, host.Incoming.pair, reset, bind_ok] at run
    cases reply with
    | none => simp only [ok.injEq] at run; subst s'; exact Or.inl rel
    | some reply =>
      dsimp only at run
      cases report : s.report with
      | some old =>
        simp only [report, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
        exact Or.inl (drop_result_rel ip env.asRef asMut clone world s env.view h rel
          .ReportWaiting s' run)
      | none =>
        simp only [report, core.option.Option.is_some, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨receive, send, hs⟩ := sizes i.destination i.source 0#u8
        obtain ⟨path, pathCall⟩ := path_total ip env.asRef asMut clone world s
          ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ receive send hs
        have family := path_family ip env.asRef asMut clone world s _ receive send hs path pathCall
        have limit : host.receiver_default path.ipv6 = ok (closedLimit i.destination) := by
          rw [family]
          unfold closedLimit host.receiver_default
          cases EndpointsProofs.isV4 i.destination <;> rfl
        simp only [pathCall, bind_ok, lift, limit] at run
        split at run <;> simp only [bind_ok, ok.injEq] at run <;> subst s'
        all_goals exact Or.inr ⟨_, rel.queue_report env.view s h _ _ _, spec⟩

/-- LISTEN ignores RST, answers ACK through CLOSED, and ignores a segment without SYN. -/
theorem listen_control_spec (now : Time) (r : Usize) (i : host.Incoming B) :
    (i.arrival.segment.flags.val.testBit 2 = true →
      host.TcpHost.listen_segment ip asRef asMut clone world s now r i =
        host.TcpHost.drop ip asRef asMut clone world s .Ignored) ∧
    (i.arrival.segment.flags.val.testBit 2 = false →
      i.arrival.segment.flags.val.testBit 4 = true →
      host.TcpHost.listen_segment ip asRef asMut clone world s now r i =
        host.TcpHost.closed ip asRef asMut clone world s i) ∧
    (i.arrival.segment.flags.val.testBit 2 = false →
      i.arrival.segment.flags.val.testBit 4 = false →
      i.arrival.segment.flags.val.testBit 1 = false →
      host.TcpHost.listen_segment ip asRef asMut clone world s now r i =
        host.TcpHost.drop ip asRef asMut clone world s .Ignored) := by
  have rst := TcpEngineRefines.has_rst i.arrival.segment.flags
  have ack := TcpEngineRefines.has_ack i.arrival.segment.flags
  have syn := TcpEngineRefines.has_syn i.arrival.segment.flags
  simp only [rules.has, lift, bind_ok, Result.ok.injEq] at rst ack syn
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    simp only [host.TcpHost.listen_segment, lift, bind_ok, rst, hr, ↓reduceIte]
  · intro hr ha
    simp only [host.TcpHost.listen_segment, lift, bind_ok, rst, hr, Bool.false_eq_true,
      ↓reduceIte, ack, ha]
  · intro hr ha hs
    simp only [host.TcpHost.listen_segment, lift, bind_ok, rst, hr, Bool.false_eq_true,
      ↓reduceIte, ack, ha]
    have noSyn : i.arrival.segment.flags &&& fictionet_proto_tcp.tcp.flags.SYN = 0#u8 := by
      simpa [hs] using syn
    simp only [noSyn, ↓reduceIte]

/-- The three control bits for a SYN that LISTEN can accept. -/
theorem syn_masks (flags : U8)
    (rst : flags.val.testBit 2 = false) (ack : flags.val.testBit 4 = false)
    (syn : flags.val.testBit 1 = true) :
    flags &&& fictionet_proto_tcp.tcp.flags.RST = 0#u8 ∧
      flags &&& fictionet_proto_tcp.tcp.flags.ACK = 0#u8 ∧
      flags &&& fictionet_proto_tcp.tcp.flags.SYN ≠ 0#u8 := by
  have hr := TcpEngineRefines.has_rst flags
  have ha := TcpEngineRefines.has_ack flags
  have hs := TcpEngineRefines.has_syn flags
  simp only [rules.has, lift, bind_ok, ok.injEq] at hr ha hs
  exact ⟨by simpa [rst] using hr, by simpa [ack] using ha, by simpa [syn] using hs⟩

/-- Rel kept, engine state unchanged: a SYN for a retained pair is counted. -/
theorem listen_syn_retained (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h) (now : Time)
    (i : host.Incoming B) (r : Usize) (b : endpoints.Binding)
    (binding : listenerKey s r = some b)
    (rst : i.arrival.segment.flags.val.testBit 2 = false)
    (ack : i.arrival.segment.flags.val.testBit 4 = false)
    (syn : i.arrival.segment.flags.val.testBit 1 = true) :
    ∀ m, ConnRel s h.engine.host m →
      m.row ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ ≠ none →
      ∃ s', host.TcpHost.listen_segment ip asRef asMut clone world s now r i = ok s' ∧
        host.TcpHost.drop ip asRef asMut clone world s .Retained = ok s' ∧ Rel ip E issSource view s' h := by
  intro m conn retained
  obtain ⟨hr, ha, hs⟩ := syn_masks i.arrival.segment.flags rst ack syn
  have bindingCall : endpoints.Endpoints.binding s.listeners r = ok (some b) := by
    rw [EndpointsProofs.binding_spec]
    exact congrArg ok binding
  obtain ⟨s', dropped, preserved⟩ := drop_preserves ip asRef asMut clone world s view h rel .Retained
  refine ⟨s', ?_, dropped, preserved⟩
  simp only [host.TcpHost.listen_segment, lift, bind_ok, hr, ha, hs, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, bindingCall, host.Incoming.pair,
    hashed_find conn.shape s.index m conn.index]
  cases found : m.row ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ with
  | none => exact False.elim (retained found)
  | some row => simpa only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] using dropped

/-- A probe that exhausts the index leaves every slot unchanged. -/
theorem index_insert_loop_failed (index : host.index.Hashed H) (pair : host.SocketPair) (row : Usize) :
    ∀ remaining pos tries, H.val - tries.val = remaining →
      ∀ last, host.index.Hashed.insert_loop index pair row pos tries = ok (false, last) → last = index := by
  intro remaining
  induction remaining with
  | zero =>
    intro pos tries count last run
    rw [host.index.Hashed.insert_loop.eq_def] at run
    split at run
    next testing => have := (UScalar.lt_equiv _ _).mp testing; omega
    next => simpa only [ok.injEq, Prod.mk.injEq, true_and] using run.symm
  | succ remaining ih =>
    intro pos tries count last run
    rw [host.index.Hashed.insert_loop.eq_def] at run
    split at run
    next testing =>
      have bound := (UScalar.lt_equiv _ _).mp testing
      obtain ⟨entry, _, run⟩ := bind_success run
      cases entry with
      | none =>
        obtain ⟨slots, _, run⟩ := bind_success run
        simp at run
      | some entry =>
        obtain ⟨pos', _, run⟩ := bind_success run
        obtain ⟨tries', added, run⟩ := bind_success run
        have increment := UScalar.add_equiv tries 1#usize
        simp only [added, show (1#usize).val = 1 from rfl] at increment
        exact ih pos' tries' (by have := increment.2.1; omega) last run
    next => simpa only [ok.injEq, Prod.mk.injEq, true_and] using run.symm

theorem index_insert_failed (index last : host.index.Hashed H) (pair : host.SocketPair) (row : Usize)
    (run : host.index.Hashed.insert index pair row = ok (false, last)) : last = index := by
  unfold host.index.Hashed.insert at run
  obtain ⟨pos, _, run⟩ := bind_success run
  exact index_insert_loop_failed index pair row H.val pos 0#usize (by simp) last run

theorem table_insert_refused {K V : Type} {C : Usize} (original last : table.Table K V C)
    (key : K) (value : V) (error : K × V)
    (run : table.Table.insert original key value = ok (.Err error, last)) : last = original := by
  obtain ⟨result, expected, call, effect⟩ := TableProofs.insert_spec original key value
  have same := call.symm.trans run
  simp only [ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  cases vacancy : original.rows.val.findIdx? Option.isNone with
  | none => simp only [vacancy] at effect; exact effect.2
  | some n =>
    simp only [vacancy] at effect
    obtain ⟨index, _, impossible, _⟩ := effect
    cases impossible

theorem table_insert_rollback {K V : Type} {C : Usize} (original inserted restored : table.Table K V C)
    (key : K) (value : V) (made : Usize) (removed : Option (K × V))
    (insertCall : table.Table.insert original key value = ok (.Ok made, inserted))
    (removeCall : table.Table.remove inserted made = ok (removed, restored)) : restored = original := by
  obtain ⟨result, expected, call, effect⟩ := TableProofs.insert_spec original key value
  have same := call.symm.trans insertCall
  simp only [ok.injEq, Prod.mk.injEq] at same
  obtain ⟨resultEq, expectedEq⟩ := same
  subst result
  subst expected
  cases vacancy : original.rows.val.findIdx? Option.isNone with
  | none => simp only [vacancy] at effect; cases effect.1
  | some n =>
    simp only [vacancy] at effect
    obtain ⟨index, position, eq, rows⟩ := effect
    have madeEq : made = index := by simpa only [core.result.Result.Ok.injEq] using eq
    subst index
    obtain ⟨back, call, removeRows⟩ := TableProofs.remove_spec inserted made
    have same := call.symm.trans removeCall
    have backEq := (Prod.mk.inj (ok.injEq.mp same)).2
    subst back
    have empty := (List.findIdx?_eq_some_iff_getElem.mp vacancy).2.1
    have rowsEq : restored.rows.val = original.rows.val := by
      rw [removeRows, rows, position, List.set_set]
      have empty : original.rows.val[n]'(List.findIdx?_eq_some_iff_getElem.mp vacancy).1 = none :=
        Option.isNone_iff_eq_none.mp empty
      rw [← empty, List.set_getElem_self]
    have arrayEq := Aeneas.Std.Array.ext restored.rows original.rows rowsEq
    cases restored
    cases original
    exact congrArg table.Table.mk arrayEq

/-- Every completed SYN admission records all losses and the insertion,
origin, count increment and callback of a successfully allocated row. -/
theorem listen_syn_admission (now : Time) (i : host.Incoming B) (r : Usize)
    (b : endpoints.Binding) (listener : host.Listener)
    (binding : listenerKey s r = some b) (value : listenerValue s r = some listener)
    (rst : i.arrival.segment.flags.val.testBit 2 = false)
    (ack : i.arrival.segment.flags.val.testBit 4 = false)
    (syn : i.arrival.segment.flags.val.testBit 1 = true) :
    let pair : host.SocketPair := ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩
    let fresh := fun engine : Tcp B (host.Keyed W) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER =>
      ({ engine, held := none, origin := some b, counted := true, sending := false, retired := false, wake := none } :
        host.Row _ _)
    ∀ s', host.TcpHost.listen_segment ip asRef asMut clone world s now r i = ok s' →
      (∃ retained, host.index.Hashed.find s.index pair = ok (some retained) ∧
        host.TcpHost.drop ip asRef asMut clone world s .Retained = ok s') ∨
      ∃ path offset, host.index.Hashed.find s.index pair = ok none ∧
        host.TcpHost.path ip asRef asMut clone world s pair = ok path ∧
        host.TcpHost.iss_offset ip asRef asMut clone world s pair = ok offset ∧
        ((host.TcpHost.open ip asRef asMut clone world s path offset = ok none ∧
          host.TcpHost.drop ip asRef asMut clone world s .Refused = ok s') ∨
        ∃ engine, host.TcpHost.open ip asRef asMut clone world s path offset = ok (some engine) ∧
          ((∃ error table, fictionet_core.table.Table.insert s.connections pair (fresh engine) = ok (.Err error, table) ∧
            table = s.connections ∧
            host.TcpHost.drop ip asRef asMut clone world { s with connections := table } .Full = ok s') ∨
          ∃ made table index, fictionet_core.table.Table.insert s.connections pair (fresh engine) = ok (.Ok made, table) ∧
            ((host.index.Hashed.insert s.index pair made = ok (false, index) ∧
              index = s.index ∧
              ∃ removed table', fictionet_core.table.Table.remove table made = ok (removed, table') ∧
                table' = s.connections ∧
                host.TcpHost.drop ip asRef asMut clone world
                  { s with connections := table', index } .Full = ok s') ∨
            (host.index.Hashed.insert s.index pair made = ok (true, index) ∧
              ∃ back count table' accepted after,
                endpoints.Endpoints.get_mut s.listeners r = ok (some listener, back) ∧
                (∀ x, (back x).table.rows.val = s.listeners.table.rows.val.modify r.val (TableProofs.putValue x)) ∧
                listener.half_open + 1#u16 = ok count ∧ count.val = listener.half_open.val + 1 ∧
                (∀ j, j ≠ made.val → table'.rows.val[j]? = table.rows.val[j]?) ∧
                host.TcpHost.below ip asRef asMut clone world
                  { s with
                    listeners := back (some { listener with half_open := count })
                    connections := table'
                    index } made now (.Segment i.arrival) = ok (accepted, after) ∧
                (if accepted then ok after else
                  host.TcpHost.drop ip asRef asMut clone world after .Full) = ok s')))) := by
  dsimp only
  intro s' run
  obtain ⟨hr, ha, hs⟩ := syn_masks i.arrival.segment.flags rst ack syn
  have bindingCall : endpoints.Endpoints.binding s.listeners r = ok (some b) := by
    rw [EndpointsProofs.binding_spec]
    exact congrArg ok binding
  simp only [host.TcpHost.listen_segment, lift, bind_ok, hr, ha, hs, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, bindingCall, host.Incoming.pair] at run
  obtain ⟨found, find, run⟩ := bind_success run
  cases found with
  | some retained =>
    exact Or.inl ⟨retained, find, by simpa only [core.option.Option.is_some,
      Option.isSome_some, ↓reduceIte] using run⟩
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨path, pathCall, run⟩ := bind_success run
    obtain ⟨offset, offsetCall, run⟩ := bind_success run
    refine Or.inr ⟨path, offset, find, pathCall, offsetCall, ?_⟩
    obtain ⟨opened, openCall, run⟩ := bind_success run
    cases opened with
    | none => exact Or.inl ⟨openCall, run⟩
    | some engine =>
      refine Or.inr ⟨engine, openCall, ?_⟩
      obtain ⟨⟨inserted, table⟩, insertedCall, run⟩ := bind_success run
      cases inserted with
      | Err error =>
        exact Or.inl ⟨error, table, insertedCall, table_insert_refused _ _ _ _ _ insertedCall, run⟩
      | Ok made =>
        obtain ⟨⟨indexed, index⟩, indexCall, run⟩ := bind_success run
        refine Or.inr ⟨made, table, index, insertedCall, ?_⟩
        cases indexed with
        | false =>
          obtain ⟨⟨removed, table'⟩, removeCall, run⟩ := bind_success run
          exact Or.inl ⟨indexCall, index_insert_failed s.index index _ made indexCall,
            removed, table', removeCall, table_insert_rollback _ _ _ _ _ _ _ insertedCall removeCall, run⟩
        | true =>
          refine Or.inr ⟨indexCall, ?_⟩
          obtain ⟨back, mutable, listenerFrame⟩ := EndpointsProofs.get_mut_spec s.listeners r
          change endpoints.Endpoints.get_mut s.listeners r = ok (listenerValue s r, back) at mutable
          rw [value] at mutable
          rw [mutable] at run
          simp only [bind_ok] at run
          obtain ⟨listeners, update, run⟩ := bind_success run
          obtain ⟨count, added, update⟩ := bind_success update
          have updated : listeners = back (some { listener with half_open := count }) :=
            (ok.injEq.mp update).symm
          subst listeners
          have countEq := UScalar.add_equiv listener.half_open 1#u16
          simp only [added] at countEq
          obtain ⟨⟨row, rowBack⟩, rowMutable, run⟩ := bind_success run
          obtain ⟨table', passiveCall, run⟩ := bind_success run
          have replaced : ∃ x, table' = rowBack x := by
            cases row with
            | none => exact ⟨none, (ok.injEq.mp passiveCall).symm⟩
            | some row =>
              obtain ⟨stepResult, _, passiveCall⟩ := bind_success passiveCall
              obtain ⟨nextResult, _, passiveCall⟩ := bind_success passiveCall
              exact ⟨_, (ok.injEq.mp passiveCall).symm⟩
          obtain ⟨replacement, replaced⟩ := replaced
          have frame := TableProofs.get_mut_only_its_row (M := Unit) table made replacement row rowBack rowMutable
          obtain ⟨⟨accepted, after⟩, belowCall, run⟩ := bind_success run
          exact ⟨back, count, table', accepted, after, mutable, listenerFrame, added,
            countEq.2.1, by rw [replaced]; exact frame.1, belowCall, run⟩

/-- Rel kept, engine state unchanged on retained, refused and allocation
losses. The other branch allocated and indexed a row; the connection
callbacks in `listen_syn_admission` still have to be related. -/
theorem listen_syn_preallocation_losses (view : B → Slice U8) (h : HostView)
    (rel : Rel ip E issSource view s h) (now : Time) (i : host.Incoming B) (r : Usize)
    (b : endpoints.Binding) (listener : host.Listener)
    (binding : listenerKey s r = some b) (value : listenerValue s r = some listener)
    (rst : i.arrival.segment.flags.val.testBit 2 = false)
    (ack : i.arrival.segment.flags.val.testBit 4 = false)
    (syn : i.arrival.segment.flags.val.testBit 1 = true)
    (s' : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (run : host.TcpHost.listen_segment ip asRef asMut clone world s now r i = ok s') :
    let pair : host.SocketPair := ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩
    Rel ip E issSource view s' h ∨ ∃ path offset engine made table index,
      host.index.Hashed.find s.index pair = ok none ∧
      host.TcpHost.path ip asRef asMut clone world s pair = ok path ∧
      host.TcpHost.iss_offset ip asRef asMut clone world s pair = ok offset ∧
      host.TcpHost.open ip asRef asMut clone world s path offset = ok (some engine) ∧
      fictionet_core.table.Table.insert s.connections pair
        { engine, held := none, origin := some b, counted := true, sending := false, retired := false,
          wake := none } =
          ok (.Ok made, table) ∧
      host.index.Hashed.insert s.index pair made = ok (true, index) := by
  have admission := listen_syn_admission ip asRef asMut clone world s now i r b listener
    binding value rst ack syn s' run
  dsimp only at admission ⊢
  rcases admission with ⟨_, _, dropped⟩ | ⟨path, offset, find, pathCall, offsetCall, rest⟩
  · exact Or.inl (drop_result_rel ip asRef asMut clone world s view h rel .Retained s' dropped)
  rcases rest with ⟨_, dropped⟩ | ⟨engine, opened, rest⟩
  · exact Or.inl (drop_result_rel ip asRef asMut clone world s view h rel .Refused s' dropped)
  rcases rest with ⟨_, table, _, same, dropped⟩ | ⟨made, table, index, inserted, rest⟩
  · subst table
    exact Or.inl (drop_result_rel ip asRef asMut clone world s view h rel .Full s' dropped)
  rcases rest with ⟨_, sameIndex, _, table', _, sameTable, dropped⟩ | ⟨indexed, _⟩
  · subst index
    subst table'
    exact Or.inl (drop_result_rel ip asRef asMut clone world s view h rel .Full s' dropped)
  · exact Or.inr ⟨path, offset, engine, made, table, index, find, pathCall, offsetCall,
      opened, inserted, indexed⟩

/-- Collect either keeps an old connection or appends the updated one. -/
theorem collect_connections (h : TcpSpec.Host) (c : TcpSpec.Connection) :
    (h.collect c).connections =
      if c.engine.tcb.state = .closed || c.engine.tcb.state = .listen then
        h.connections.filter (fun old => old.name != c.name)
      else h.connections.filter (fun old => old.name != c.name) ++ [c] := by
  unfold TcpSpec.Host.collect TcpSpec.Host.pendIp TcpSpec.Host.pendUser
  repeat' first | rfl | split

/-- The queues retained after retirement are exactly the pending sources
that collect appends, with every application result tagged by its name. -/
theorem collect_pending_sources (h : TcpSpec.Host) (c : TcpSpec.Connection)
    (retired : c.engine.tcb.state = .closed ∨ c.engine.tcb.state = .listen) :
    (c.engine.ipQueue = [] ∨
      ⟨c.engine.tcb.diffserv, c.engine.tcb.receiverLimit, c.engine.ipQueue⟩ ∈ (h.collect c).ipPending) ∧
    (c.engine.userQueue.map (fun u => (c.name, u)) = [] ∨
      c.engine.userQueue.map (fun u => (c.name, u)) ∈ (h.collect c).userPending) := by
  unfold TcpSpec.Host.collect
  simp only [Bool.or_eq_true, decide_eq_true_eq, retired, ↓reduceIte]
  unfold TcpSpec.Host.pendIp TcpSpec.Host.pendUser
  repeat' split
  all_goals simp_all

/-- A connection newly made by listener receive has the host's configured
capacities and current clock. Old connections retain their own engines. -/
theorem listener_receive_engine_configuration (h : TcpSpec.Host) (i : TcpSpec.Incoming)
    (iss : Int) (choice : TcpSpec.Choice) (l : TcpSpec.Listener)
    (noConn : h.connectionFor i = none) (found : h.listenerFor i = some l) :
    ∀ c ∈ (h.receive i iss choice).connections,
      c ∈ h.connections ∨ c.engine.ipCapacity = h.engineIpCapacity ∧
        c.engine.userCapacity = h.engineUserCapacity ∧
        c.engine.batchReserve = h.engineBatchReserve ∧ c.engine.tcb.now = h.now := by
  unfold TcpSpec.Host.receive
  dsimp only
  split
  · intro c member
    exact Or.inl member
  rw [noConn, found]
  dsimp only
  generalize engineEq : TcpSpec.enqueue _ _ = engine
  have capacities : engine.ipCapacity = h.engineIpCapacity ∧
      engine.userCapacity = h.engineUserCapacity ∧
      engine.batchReserve = h.engineBatchReserve := by
    rw [← engineEq]
    exact TcpSpec.enqueue_capacity _ _
  have clock : engine.tcb.now = h.now := by
    rw [← engineEq, TcpSpec.enqueue_now, (TcpSpec.step_framed _ _ _ _).1]
    exact Nat.max_self _
  intro c member
  rw [collect_connections] at member
  split at member
  · exact Or.inl (List.mem_filter.mp member).1
  · rcases List.mem_append.mp member with old | fresh
    · exact Or.inl (List.mem_filter.mp old).1
    · have same := List.mem_singleton.mp fresh
      subst c
      exact Or.inr ⟨capacities.1, capacities.2.1, capacities.2.2, clock⟩

/-- Passive OPEN changes no connection engine, so accept keeps the
capacities established by listener receive. -/
theorem passive_open_connections (h : TcpSpec.Host) (connectionName : Nat)
    (binding : TcpSpec.Binding) (config : TcpSpec.Tcb) (iss : Int)
    (choice : TcpSpec.Choice) :
    (h.open connectionName binding false config iss choice).connections = h.connections := by
  unfold TcpSpec.Host.open TcpSpec.Host.answer TcpSpec.Host.pendUser
  dsimp only
  repeat' first | rfl | split

/-- Exact row equality requires the received pair's configured capacities
and clock. This is a consistency condition, not admission preservation. -/
theorem listener_receive_row_configuration (view : B → Slice U8)
    (before : TcpSpec.Host) (i : TcpSpec.Incoming) (choice : TcpSpec.Choice)
    (l : TcpSpec.Listener) (noConn : before.connectionFor i = none)
    (found : before.listenerFor i = some l)
    (s' : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E issSource view s' h)
    (iss : Int)
    (received : h.engine.host.connections = (before.receive i iss choice).connections)
    (p : host.SocketPair) (r : Usize) (row : host.Row _ _)
    (pair : pairOf p = i.pair) (key : keyAt s' r = some p)
    (value : rowAt s' r = some row) (live : row.retired = false) :
    IPQ.val = before.engineIpCapacity ∧ USERQ.val = before.engineUserCapacity ∧
      row.engine.batch_reserve.val = before.engineBatchReserve ∧
      row.engine.tcb.now.val = before.now := by
  obtain ⟨c, member, samePair, ip, user, batch, clock⟩ :=
    rel.live_engine_configuration view s' h p r row key value live
  rw [received] at member
  rcases listener_receive_engine_configuration before i iss choice l noConn found c member with old | caps
  · have absent := List.find?_eq_none.mp noConn c old
    simp only [samePair, pair, beq_self_eq_true] at absent
    exact (absent trivial).elim
  · exact ⟨ip.symm.trans caps.1, user.symm.trans caps.2.1, batch.symm.trans caps.2.2.1,
      clock.trans caps.2.2.2⟩

/-- CLOSED never replies to a reset. -/
theorem closed_ignores_reset {S : Type} (env : TcpEngineRefines.World B S) (i : host.Incoming B)
    (exact : TcpEngineRefines.PayloadExact env.view i.arrival.segment.payload)
    (rst : i.arrival.segment.flags.val.testBit 2 = true) :
    host.TcpHost.closed ip env.asRef asMut clone world s i = ok s := by
  obtain ⟨reply, reset, spec⟩ := TcpEngineRefines.reset_reply_spec env i.arrival.segment exact
  have empty : reply = none := by
    cases reply <;> simp [TcpSpec.resetReply, TcpSpec.Segment.rst,
      TcpEngineRefines.segment, TcpEngineRefines.flags, rst] at spec ⊢
  rw [empty] at reset
  unfold host.TcpHost.closed
  cases s.config.reset_closed <;> simp only [↓reduceIte, host.Incoming.pair, reset, bind_ok,
    Bool.false_eq_true, ↓reduceIte]

/-- Demultiplexing to a connection uses the engine's receive constructor;
its listener condition is vacuous because established tuples have priority. -/
theorem connection_engine_step (e : TcpSpec.HostEngine) (i : TcpSpec.Incoming)
    (src : TcpSpec.IssSource) (choice : TcpSpec.Choice) (c : TcpSpec.Connection)
    (iss : Int) (fresh : e.host.ReceiveFresh src i iss)
    (cycle : (TcpSpec.Event.segment i.arrival iss).IssInCycle)
    (allowed : TcpSpec.HostChoice e.host choice) (found : e.host.connectionFor i = some c) :
    TcpSpec.HostEngineStep src e { e with host := e.host.receive i iss choice } := by
  apply TcpSpec.HostEngineStep.receive _ _ iss _ allowed fresh cycle
  intro l absent _
  rw [found] at absent
  cases absent

/-- With no matching listener, CLOSED also uses receive, including reset
suppression for an incoming reset. -/
theorem closed_engine_step (e : TcpSpec.HostEngine) (i : TcpSpec.Incoming)
    (src : TcpSpec.IssSource) (choice : TcpSpec.Choice)
    (iss : Int) (fresh : e.host.ReceiveFresh src i iss)
    (cycle : (TcpSpec.Event.segment i.arrival iss).IssInCycle)
    (allowed : TcpSpec.HostChoice e.host choice) (absent : e.host.listenerFor i = none) :
    TcpSpec.HostEngineStep src e { e with host := e.host.receive i iss choice } := by
  apply TcpSpec.HostEngineStep.receive _ _ iss _ allowed fresh cycle
  intro l _ found
  rw [absent] at found
  cases found

/-- Disabling closed-port resets leaves the translated host unchanged. -/
theorem closed_disabled (i : host.Incoming B) (disabled : s.config.reset_closed = false) :
    host.TcpHost.closed ip asRef asMut clone world s i = ok s := by
  simp only [host.TcpHost.closed, disabled, Bool.false_eq_true, ↓reduceIte]

/-- An occupied report slot loses the new reset rather than overwriting
the reset already waiting for IP. -/
theorem closed_report_waiting {S : Type} (env : TcpEngineRefines.World B S)
    (i : host.Incoming B) (reply : types.Segment B) (report : host.IpOutput B)
    (enabled : s.config.reset_closed = true) (waiting : s.report = some report)
    (reset : rules.reset_reply env.asRef i.arrival.segment = ok (some reply)) :
    host.TcpHost.closed ip env.asRef asMut clone world s i =
      host.TcpHost.drop ip env.asRef asMut clone world s .ReportWaiting := by
  simp only [host.TcpHost.closed, enabled, ↓reduceIte, host.Incoming.pair,
    reset, bind_ok, waiting, core.option.Option.is_some, Option.isSome_some]

/-- Rel kept, engine state unchanged: a suppressed closed-port reply is a loss. -/
theorem closed_disabled_rel (view : B → Slice U8) (h : HostView)
    (rel : Rel ip E issSource view s h) (i : host.Incoming B)
    (disabled : s.config.reset_closed = false) :
    ∃ s', host.TcpHost.closed ip asRef asMut clone world s i = ok s' ∧
      Rel ip E issSource view s' h :=
  ⟨s, closed_disabled ip asRef asMut clone world s i disabled, rel⟩

/-- Rel kept, engine state unchanged: an occupied report slot loses another reset. -/
theorem closed_report_waiting_rel {S : Type} (env : TcpEngineRefines.World B S)
    (h : HostView) (rel : Rel ip E issSource env.view s h)
    (i : host.Incoming B) (reply : types.Segment B) (report : host.IpOutput B)
    (enabled : s.config.reset_closed = true) (waiting : s.report = some report)
    (reset : rules.reset_reply env.asRef i.arrival.segment = ok (some reply)) :
    ∃ s', host.TcpHost.closed ip env.asRef asMut clone world s i = ok s' ∧
      Rel ip E issSource env.view s' h := by
  rw [closed_report_waiting ip asMut clone world s env i reply report enabled waiting reset]
  exact drop_preserves ip env.asRef asMut clone world s env.view h rel .ReportWaiting

#print axioms locate_spec
#print axioms keyAt_has_value
#print axioms find_spec
#print axioms find_key
#print axioms lookupBinding_listener
#print axioms find_perm_unique
#print axioms lookupBinding_perm
#print axioms lookup_row
#print axioms lookup_spec
#print axioms listener_for_spec
#print axioms listener_for_inventory_spec
#print axioms available_inventory
#print axioms listener_filter
#print axioms find_filter_unique
#print axioms dropIndex_bound
#print axioms drop_spec
#print axioms quiet_spec
#print axioms receive_nonlocal
#print axioms envelope_spec
#print axioms receive_invalid
#print axioms receive_inventory_route
#print axioms connection_route_iff
#print axioms listener_route_iff
#print axioms receive_route
#print axioms receive_ignored
#print axioms drop_preserves
#print axioms drop_result_rel
#print axioms incoming_normalized
#print axioms ignored_engine_step
#print axioms collect_restores_overlapping_listener
#print axioms closed_report
#print axioms closed_pending_rel
#print axioms path_total
#print axioms listen_control_spec
#print axioms syn_masks
#print axioms listen_syn_retained
#print axioms index_insert_loop_failed
#print axioms index_insert_failed
#print axioms table_insert_refused
#print axioms table_insert_rollback
#print axioms listen_syn_admission
#print axioms listen_syn_preallocation_losses
#print axioms collect_connections
#print axioms collect_pending_sources
#print axioms listener_receive_engine_configuration
#print axioms passive_open_connections
#print axioms listener_receive_row_configuration
#print axioms closed_ignores_reset
#print axioms connection_engine_step
#print axioms closed_engine_step
#print axioms closed_disabled
#print axioms closed_report_waiting
#print axioms closed_disabled_rel
#print axioms closed_report_waiting_rel

end TcpHostProofs
