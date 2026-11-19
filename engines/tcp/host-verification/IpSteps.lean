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

theorem dropIndex_bound (r : host.DropReason) : (dropIndex r).val < (6#usize).val := by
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

theorem quiet_spec (view : B → Slice U8) (h : HostView) (rel : Rel view s h) (now : Time) :
    host.TcpHost.quiet ip asRef asMut clone world s now =
      ok (h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline))) := by
  rw [← rel.quiet]
  cases he : s.quiet_until <;> simp [host.TcpHost.quiet, he, UScalar.lt_equiv]

/-- A non-local envelope either meets the quiet gate or changes only its drop counter. -/
theorem receive_nonlocal (view : B → Slice U8) (h : HostView) (rel : Rel view s h)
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
theorem listener_for_spec (h : HostView) (rel : ListenRel s h) (view : B → Slice U8)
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

/-- The checked cache changes only the cache; both paths return the map's row. -/
theorem locate_spec (h : TcpSpec.Host) (m : Map)
    (rel : ConnRel s h m) (pair : host.SocketPair) :
    ∃ cache, host.TcpHost.locate ip asRef asMut clone world s pair =
      ok (m.row pair, { s with located := cache }) ∧
      ConnRel { s with located := cache } h m := by
  have hf := hashed_find rel.shape s.index m rel.index pair
  let cache := match m.row pair with
    | none => s.located
    | some r => some (pair, r)
  have miss : (do
      let found ← host.index.Hashed.find s.index pair
      match found with
      | none => ok (none, s)
      | some r => ok (found, { s with located := some (pair, r) })) =
      ok (m.row pair, { s with located := cache }) := by
    rw [hf]
    cases hm : m.row pair <;> simp [hm, cache]
  unfold host.TcpHost.locate
  cases hc : s.located with
  | none =>
    exact ⟨cache, miss, rel.cache s h m cache⟩
  | some entry =>
    obtain ⟨last, index⟩ := entry
    simp only [Aeneas.Std.uncurry, socket_pair_same_spec, bind_ok]
    by_cases same : last = pair
    · simp only [same, decide_true, ↓reduceIte, TableProofs.key_spec, bind_ok]
      cases hk : (s.connections.rows.val[index.val]?).bind TableProofs.keyOf with
      | none => exact ⟨cache, miss, rel.cache s h m cache⟩
      | some key =>
        by_cases eq : key = pair
        · subst key
          have hm := (rel.keys pair index).mpr hk
          refine ⟨s.located, ?_, rel.cache s h m s.located⟩
          simp only [decide_true, ↓reduceIte, hm]
        · simp only [eq, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨cache, miss, rel.cache s h m cache⟩
    · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte]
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

/-- The normalized envelope is tested by the same validity predicate as the connection spec. -/
theorem envelope_spec {S : Type} (env : TcpEngineRefines.World B S) (i : host.Incoming B) :
    rules.valid_envelope (normalized i).arrival =
      ok (TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival) :=
  TcpEngineRefines.valid_envelope_spec env (normalized i).arrival

/-- An invalid local envelope changes only its drop counter, unless the host is quiet. -/
theorem receive_invalid {S : Type} (env : TcpEngineRefines.World B S) (h : HostView)
    (rel : Rel env.view s h) (now : Time) (i : host.Incoming B)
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
  · simp only [isLocal, bind_ok, ↓reduceIte, EndpointsProofs.is_group_spec]
    change (do
      let b ← rules.valid_envelope (normalized i).arrival
      if b then _ else host.TcpHost.drop ip asRef asMut clone world s .Invalid) = _
    simp only [envelope, bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- The host dispatches to the live pair's row, the listener with room, or CLOSED. -/
theorem receive_route {S : Type} (env : TcpEngineRefines.World B S) (h : HostView)
    (rel : Rel env.view s h) (now : Time) (i : host.Incoming B)
    (isLocal : ip.is_local s.ip i.destination = ok true)
    (valid : TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival = true) :
    ∃ (m : Map) (cache : Option (host.SocketPair × Usize)) (listener : Option Usize),
      ConnRel s h.protocol m ∧
      (listener.bind (listenerKey s)).map bindingOf =
        (h.protocol.listenerFor (incomingOf env.view i)).map (·.binding) ∧
      host.TcpHost.receive ip asRef asMut clone world s now i =
        if h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline)) then ok s else
        match liveRow s m ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ with
        | some r => do
          let (accepted, s') ← host.TcpHost.below ip asRef asMut clone world
            { s with located := cache } r now (some (.Segment (normalized i).arrival))
          if accepted then ok s' else host.TcpHost.drop ip asRef asMut clone world s' .Full
        | none =>
          match listener.filter (fun r => (listenerValue s r).any
            (fun l => decide (l.half_open.val < l.backlog.val))) with
          | some r => host.TcpHost.listen_segment ip asRef asMut clone world
              { s with located := cache } now r (normalized i)
          | none => host.TcpHost.closed ip asRef asMut clone world
              { s with located := cache } (normalized i) := by
  obtain ⟨m, conn⟩ := rel.connections
  let pair : host.SocketPair := ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩
  obtain ⟨cache, find, _, _⟩ := find_spec ip asRef asMut clone world s h.protocol m conn pair
  dsimp only [pair] at find
  obtain ⟨listener, _, lookup, listens, _⟩ :=
    listener_for_spec ip asRef asMut clone world s h rel.listeners env.view i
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
  · simp only [isLocal, bind_ok, ↓reduceIte, EndpointsProofs.is_group_spec]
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
            (some (.Segment (normalized i).arrival))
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

/-- Path construction returns whenever IP supplies the two sizes. -/
theorem path_total (pair : host.SocketPair) (receive send : Usize)
    (sizes : ip.max_sizes s.ip pair.local.address pair.remote.address 0#u8 = ok (receive, send)) :
    ∃ path, host.TcpHost.path ip asRef asMut clone world s pair = ok path := by
  unfold host.TcpHost.path
  simp only [sizes, bind_ok, Aeneas.Std.uncurry, EndpointsProofs.is_v4_spec]
  cases EndpointsProofs.isV4 pair.local.address <;> simp [lift, bind_ok]

/-- Whenever CLOSED makes a report, its segment is exactly the RFC reset reply. -/
theorem closed_report {S : Type} (env : TcpEngineRefines.World B S) (i : host.Incoming B)
    (exact : TcpEngineRefines.PayloadExact env.view i.arrival.segment.payload)
    (sizes : ∀ l r t, ∃ receive send, ip.max_sizes s.ip l r t = ok (receive, send)) :
    ∀ s', host.TcpHost.closed ip env.asRef asMut clone world s i = ok s' →
      s'.report = s.report ∨ ∃ out,
        s'.report = some (.Send
          ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ (.Send out)) ∧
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
        simp only [pathCall, bind_ok, lift] at run
        split at run <;> simp [ok.injEq] at run <;>
          subst s' <;> exact Or.inr ⟨_, rfl, spec⟩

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

#print axioms locate_spec
#print axioms keyAt_has_value
#print axioms find_spec
#print axioms find_key
#print axioms lookupBinding_listener
#print axioms lookup_row
#print axioms lookup_spec
#print axioms listener_for_spec
#print axioms dropIndex_bound
#print axioms drop_spec
#print axioms quiet_spec
#print axioms receive_nonlocal
#print axioms envelope_spec
#print axioms receive_invalid
#print axioms receive_route
#print axioms closed_report
#print axioms path_total
#print axioms listen_control_spec
#print axioms closed_ignores_reset

end TcpHostProofs
