import Engine

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

def BindAllocation {N : Usize} (t : endpoints.Endpoints host.Listener N)
    (address : Option net.header.Address) (port : U16) (foreign : Bool)
    (range : endpoints.PortRange) (chosen : core.result.Result endpoints.Binding endpoints.BindError) : Prop :=
  if foreign then chosen = .Err .AddressNotLocal
  else if port = 0#u16 then
    if ordered : range.low.val ≤ range.high.val then
      ∃ found : Option U16,
        chosen = (match found with | none => .Err .NoEphemeral | some p => .Ok ⟨address, p⟩) ∧
        found.map (·.val) = (EntropySpec.alg3 (EndpointsProofs.range range ordered)
          (EndpointsProofs.suitable t address) 0 (EndpointsProofs.range range ordered).count 0).1 ∧
        ∀ p, found = some p → EndpointsProofs.conflicts t ⟨address, p⟩ = false ∧
          range.low.val ≤ p.val ∧ p.val ≤ range.high.val
    else chosen = .Err .NoEphemeral
  else chosen = (if EndpointsProofs.conflicts t ⟨address, port⟩ then .Err .InUse
    else .Ok ⟨address, port⟩)

theorem BindAllocation.fresh {N : Usize} (t : endpoints.Endpoints host.Listener N)
    (address : Option net.header.Address) (port : U16) (foreign : Bool)
    (range : endpoints.PortRange) (b : endpoints.Binding)
    (allocation : BindAllocation t address port foreign range (.Ok b)) :
    EndpointsProofs.conflicts t b = false := by
  cases foreign with
  | true => simp [BindAllocation] at allocation
  | false =>
    by_cases hp : port = 0#u16
    · by_cases ordered : range.low.val ≤ range.high.val
      · simp only [BindAllocation, Bool.false_eq_true, ↓reduceIte, hp, ordered] at allocation
        obtain ⟨found, eq, _, safe⟩ := allocation
        cases found with
        | none => cases eq
        | some p =>
          have same : b = ⟨address, p⟩ := by simpa using eq
          rw [same]
          exact (safe p rfl).1
      · simp [BindAllocation, hp, ordered] at allocation
    · simp only [BindAllocation, Bool.false_eq_true, ↓reduceIte, hp] at allocation
      cases conflict : EndpointsProofs.conflicts t ⟨address, port⟩ with
      | true => simp [conflict] at allocation
      | false =>
        have same : b = ⟨address, port⟩ := by simpa [conflict] using allocation
        simpa only [same] using conflict

theorem overlap_symmetric (a b : TcpSpec.Binding) :
    TcpHostSpec.overlap a b = TcpHostSpec.overlap b a := by
  rw [Bool.eq_iff_iff]
  simp only [TcpHostSpec.overlap, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Option.isNone_iff_eq_none]
  aesop

theorem listeners_ok_of_rows (rows : List (endpoints.Binding × host.Listener))
    (pairwise : (rows.map (fun r => bindingOf r.1)).Pairwise
      (fun a b => TcpHostSpec.overlap a b = false))
    (listeners : List TcpSpec.Listener)
    (bindings : rows.map (fun r => bindingOf r.1) = listeners.map (·.binding)) :
    TcpHostSpec.ListenersOk listeners := by
  constructor
  · rw [bindings] at pairwise
    exact List.pairwise_map.mp pairwise
  · intro l hl
    have member : l.binding ∈ rows.map (fun r => bindingOf r.1) := by rw [bindings]; exact List.mem_map_of_mem hl
    obtain ⟨row, _, eq⟩ := List.mem_map.mp member
    rw [← eq]
    rfl

theorem fill_listener_nonoverlap (rows : List (Option (endpoints.Binding × host.Listener)))
    (n : Nat) (bound : n < rows.length) (empty : rows[n] = none)
    (binding : endpoints.Binding) (listener : host.Listener)
    (old : ((rows.filterMap id).map (fun r => bindingOf r.1)).Pairwise
      (fun a b => TcpHostSpec.overlap a b = false))
    (fresh : rows.any (TableProofs.hit (fun k => EndpointsProofs.overlap k binding)) = false) :
    (((rows.set n (some (binding, listener))).filterMap id).map (fun r => bindingOf r.1)).Pairwise
      (fun a b => TcpHostSpec.overlap a b = false) := by
  have safe : ∀ row ∈ rows.filterMap id,
      TcpHostSpec.overlap (bindingOf binding) (bindingOf row.1) = false := by
    intro row member
    obtain ⟨entry, member, eq⟩ := List.mem_filterMap.mp member
    change entry = some row at eq
    subst entry
    have hf := List.any_eq_false.mp fresh (some row) member
    rw [overlap_symmetric, overlap_bindingOf]
    apply Bool.eq_false_iff.mpr
    simpa only [TableProofs.hit] using hf
  have cons : (bindingOf binding :: (rows.filterMap id).map (fun r => bindingOf r.1)).Pairwise
      (fun a b => TcpHostSpec.overlap a b = false) := by
    rw [List.pairwise_cons]
    refine ⟨?_, old⟩
    intro b member
    obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp member
    exact safe row rowMem
  have perm := (fill_permutation rows n bound empty (binding, listener)).map
    (fun r => bindingOf r.1)
  exact cons.perm perm.symm (fun hab => by rw [overlap_symmetric]; exact hab)

variable {P B W : Type} {N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

variable {E : Env B W} {issSource : TcpSpec.IssSource}


variable (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
  (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World W B)
  (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)

noncomputable def outboundSuitable
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (m : Map) (key : host.Outbound) (port : Nat) : Bool := by
  classical
  exact decide (∀ p : U16, p.val = port → m.row ⟨⟨key.local, p⟩, key.remote⟩ = none) &&
    EndpointsProofs.suitable s.listeners (some key.local) port

/-- An active port is suitable exactly when its whole pair is absent and no listener overlaps. -/
theorem suitable_spec (h : TcpSpec.Host) (m : Map) (rel : ConnRel s h m)
    (key : host.Outbound) :
    EndpointsProofs.PureSuitable
      (host.TcpHost.Insts.Fictionet_coreEndpointsSuitableOutbound N M H SLOTS SENT SACK_WORDS
        RECV RECV_WORDS IPQ USERQ DEFER ip asRef asMut clone world)
      s key (outboundSuitable s m key) := by
  intro port
  classical
  have rows : (∀ p : U16, p.val = port.val → m.row ⟨⟨key.local, p⟩, key.remote⟩ = none) ↔
      m.row ⟨⟨key.local, port⟩, key.remote⟩ = none := by
    constructor
    · intro all; exact all port rfl
    · intro found p eq
      have same : p = port := UScalar.eq_of_val_eq eq
      simpa only [same] using found
  simp only [host.TcpHost.Insts.Fictionet_coreEndpointsSuitableOutbound.suitable,
    hashed_find rel.shape s.index m rel.index, bind_ok, host.local_binding,
    EndpointsProofs.conflicts_spec, outboundSuitable,
    EndpointsProofs.suitable_port, decide_eq_decide.mpr rows]
  cases m.row ⟨⟨key.local, port⟩, key.remote⟩ <;>
    simp [core.option.Option.is_some]

/-- The active OPEN port search is Algorithm 3 using the whole pair and the listener table. -/
theorem connect_port_spec (h : TcpSpec.Host) (m : Map) (rel : ConnRel s h m)
    (key : host.Outbound) (range : endpoints.PortRange)
    (ordered : range.low.val ≤ range.high.val) (offset next : U32) :
    ∃ p, endpoints.select_port
        (host.TcpHost.Insts.Fictionet_coreEndpointsSuitableOutbound N M H SLOTS SENT SACK_WORDS
          RECV RECV_WORDS IPQ USERQ DEFER ip asRef asMut clone world)
        range offset next s key = ok p ∧
      p.1.map (·.val) = (EntropySpec.alg3 (EndpointsProofs.range range ordered)
        (outboundSuitable s m key) offset.val (EndpointsProofs.range range ordered).count next.val).1 ∧
      p.2.val = (EntropySpec.alg3 (EndpointsProofs.range range ordered)
        (outboundSuitable s m key) offset.val (EndpointsProofs.range range ordered).count next.val).2 :=
  EndpointsProofs.select_port_spec _ s key _
    (suitable_spec ip asRef asMut clone world s h m rel key) range ordered offset next

noncomputable def namedLocalResult
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (m : Map) (isLocal : net.header.Address → Bool) (source : Option net.header.Address)
    (directed : Bool) (address : Option net.header.Address) (port : U16) (remote : host.Socket) :
    core.result.Result host.Socket host.ConnectError :=
  if EndpointsProofs.isGroup remote.address || directed then .Err .BadRemote
  else match address.or source with
  | none => .Err .NoSource
  | some a =>
    if EndpointsProofs.isV4 a != EndpointsProofs.isV4 remote.address then .Err .NoSource
    else if !(isLocal a) then .Err (.Bind .AddressNotLocal)
    else if outboundSuitable s m ⟨a, remote⟩ port.val then .Ok ⟨a, port⟩
    else .Err (.Bind .InUse)

/-- A named active port preserves its number and checks the selected address and complete pair. -/
theorem local_for_named_spec (h : TcpSpec.Host) (m : Map) (rel : ConnRel s h m)
    (isLocal : net.header.Address → Bool) (law : ∀ a, ip.is_local s.ip a = ok (isLocal a))
    (source : Option net.header.Address) (directed : Bool)
    (address : Option net.header.Address) (port : U16) (remote : host.Socket)
    (named : port ≠ 0#u16)
    (select : ip.source s.ip remote.address 0#u8 = ok source)
    (broadcast : ip.directed_broadcast s.ip remote.address = ok directed) :
    host.TcpHost.local_for ip asRef asMut clone world s address port remote =
      ok (namedLocalResult s m isLocal source directed address port remote, s) := by
  have suitable (a : net.header.Address) :
      host.TcpHost.Insts.Fictionet_coreEndpointsSuitableOutbound.suitable
        ip asRef asMut clone world s ⟨a, remote⟩ port =
        ok (outboundSuitable s m ⟨a, remote⟩ port.val) :=
    suitable_spec ip asRef asMut clone world s h m rel ⟨a, remote⟩ port
  simp only [host.TcpHost.local_for, EndpointsProofs.is_group_spec, broadcast, bind_ok,
    select, EndpointsProofs.is_v4_spec, law, suitable]
  unfold namedLocalResult
  cases address <;> cases source <;> simp_all [Option.or]
  all_goals split_ifs <;> simp_all

/-- Passive OPEN uses the shared bind decision and initializes exactly one vacant listener row. -/
theorem bind_spec (isLocal : net.header.Address → Bool)
    (law : ∀ a, ip.is_local s.ip a = ok (isLocal a))
    (address : Option net.header.Address) (port backlog : U16) :
    ∃ chosen result listeners,
      host.TcpHost.bind ip asRef asMut clone world s address port backlog =
        ok { s with listeners, answer := some (.Bound address port result) } ∧
      BindAllocation s.listeners address port (address.any (fun a => !(isLocal a)))
        ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩ chosen ∧
      match chosen with
      | .Err e => result = .Err e ∧ listeners = s.listeners
      | .Ok b =>
        match s.listeners.table.rows.val.findIdx? Option.isNone with
        | none => result = .Err .NoRoom ∧ listeners = s.listeners
        | some n => result = .Ok b ∧ listeners.table.rows.val =
            s.listeners.table.rows.val.set n (some (b, ⟨backlog, 0#u16⟩)) := by
  let range : endpoints.PortRange := ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩
  let foreign := address.any (fun a => !(isLocal a))
  have hf : host.TcpHost.foreign ip asRef asMut clone world s address = ok foreign := by
    cases address <;> simp [host.TcpHost.foreign, foreign, law]
  have allocation := EndpointsProofs.bind_result_spec s.listeners address port foreign range 0#u32 0#u32
  obtain ⟨chosen, after, call, decision⟩ := allocation
  dsimp only [range] at call
  have alloc : BindAllocation s.listeners address port foreign range chosen := by
    unfold BindAllocation
    cases hf : foreign with
    | true =>
      simp [hf] at decision ⊢
      exact decision.1
    | false =>
      simp [hf] at decision ⊢
      by_cases hp : port = 0#u16
      · simp [hp] at decision ⊢
        by_cases ordered : range.low.val ≤ range.high.val
        · simp [ordered] at decision ⊢
          obtain ⟨found, hc, hv, _, hs⟩ := decision
          exact ⟨found, hc, hv, hs⟩
        · simp [ordered] at decision ⊢
          exact decision.1
      · simp [hp] at decision ⊢
        exact decision.1
  cases chosen with
  | Err e =>
    refine ⟨.Err e, .Err e, s.listeners, ?_, alloc, rfl, rfl⟩
    simp only [host.TcpHost.bind, hf, host.TcpHost.ephemeral_ports, bind_ok,
      Aeneas.Std.uncurry, call]
  | Ok b =>
    obtain ⟨inserted, listeners, hi, rows⟩ := EndpointsProofs.insert_spec s.listeners b
      (⟨backlog, 0#u16⟩ : host.Listener)
    cases vacancy : s.listeners.table.rows.val.findIdx? Option.isNone with
    | none =>
      rw [vacancy] at rows
      obtain ⟨rfl, rfl⟩ := rows
      refine ⟨.Ok b, .Err .NoRoom, s.listeners, ?_, alloc, rfl, rfl⟩
      simp only [host.TcpHost.bind, hf, host.TcpHost.ephemeral_ports, bind_ok,
        Aeneas.Std.uncurry, call, hi]
    | some n =>
      rw [vacancy] at rows
      obtain ⟨index, _, rfl, rows⟩ := rows
      refine ⟨.Ok b, .Ok b, listeners, ?_, alloc, rfl, rows⟩
      simp only [host.TcpHost.bind, hf, host.TcpHost.ephemeral_ports, bind_ok,
        Aeneas.Std.uncurry, call, hi]

/-- Every bind outcome preserves the RFC host's non-overlapping listeners. -/
theorem bind_listeners_ok (h : HostView) (rel : ListenRel s h)
    (isLocal : net.header.Address → Bool) (law : ∀ a, ip.is_local s.ip a = ok (isLocal a))
    (address : Option net.header.Address) (port backlog : U16) :
    ∃ s', host.TcpHost.bind ip asRef asMut clone world s address port backlog = ok s' ∧
      ∀ listeners : List TcpSpec.Listener,
        (listenerRows s').map (fun r => bindingOf r.1) = listeners.map (·.binding) →
        TcpHostSpec.ListenersOk listeners := by
  obtain ⟨chosen, result, table, call, allocation, effect⟩ :=
    bind_spec ip asRef asMut clone world s isLocal law address port backlog
  have old : ((listenerRows s).map (fun r => bindingOf r.1)).Pairwise
      (fun a b => TcpHostSpec.overlap a b = false) := by
    rw [rel.bindings]
    exact List.pairwise_map.mpr rel.valid.1
  have after : ((table.table.rows.val.filterMap id).map (fun r => bindingOf r.1)).Pairwise
      (fun a b => TcpHostSpec.overlap a b = false) := by
    cases chosen with
    | Err e => obtain ⟨_, rfl⟩ := effect; exact old
    | Ok b =>
      have fresh := allocation.fresh s.listeners address port _ _ b
      cases vacancy : s.listeners.table.rows.val.findIdx? Option.isNone with
      | none => rw [vacancy] at effect; obtain ⟨_, rfl⟩ := effect; exact old
      | some n =>
        rw [vacancy] at effect
        obtain ⟨_, rows⟩ := effect
        obtain ⟨bound, vacant, _⟩ := List.findIdx?_eq_some_iff_getElem.mp vacancy
        have empty : s.listeners.table.rows.val[n] = none := by simpa using vacant
        rw [rows]
        exact fill_listener_nonoverlap _ n bound empty b ⟨backlog, 0#u16⟩ old fresh
  refine ⟨{ s with listeners := table, answer := some (.Bound address port result) }, call, ?_⟩
  intro listeners bindings
  exact listeners_ok_of_rows _ after listeners bindings

/-- A row is a listener's embryonic child exactly when the listener on `b`
made it and it is still in SYN-RECEIVED. -/
theorem embryonic_spec (r : Usize) (b : endpoints.Binding) :
    host.TcpHost.embryonic ip asRef asMut clone world s r b =
      ok (match rowAt s r with
        | none => false
        | some row => decide (row.origin = some b) &&
            (row.engine.tcb.state matches .SynReceived)) := by
  unfold host.TcpHost.embryonic rowAt
  rw [TableProofs.get_spec, bind_ok]
  cases (s.connections.rows.val[r.val]?).bind TableProofs.valueOf with
  | none => rfl
  | some row =>
    cases o : row.origin with
    | none =>
      simp only [o, bind_ok, reduceCtorEq, decide_false, Bool.false_and, Tcp.state]
      cases row.engine.tcb.state <;> simp
    | some origin =>
      simp only [o, EndpointsProofs.binding_same_spec, bind_ok, Option.some.injEq, Tcp.state]
      cases row.engine.tcb.state <;> simp

/-- Unbind (RFC 9293 section 3.10.4, CLOSE in LISTEN, as ruled for the
host): the exact listener row is found; each of its children still in
SYN-RECEIVED is aborted (`unbind_loop`, `embryonic_spec`); the listener row
is removed exactly when every abort was taken, and otherwise stays. -/
theorem unbind_spec (now : Time) (binding : endpoints.Binding) :
    ∃ found : Option Usize,
      found.map (·.val) = s.listeners.table.rows.val.findIdx?
        (TableProofs.hit (fun k => decide (k = binding))) ∧
      match found with
      | none => host.TcpHost.unbind ip asRef asMut clone world s now binding = ok (true, s)
      | some r =>
          host.TcpHost.unbind ip asRef asMut clone world s now binding =
            (host.TcpHost.unbind_loop ip asRef asMut clone world s now binding true 0#usize >>=
              fun p => if p.2 then
                endpoints.Endpoints.remove p.1.listeners r >>=
                  fun q => ok (p.2, { p.1 with listeners := q.2 })
              else ok (p.2, p.1)) ∧
          ∀ s₁ done,
            host.TcpHost.unbind_loop ip asRef asMut clone world s now binding true 0#usize =
              ok (s₁, done) →
            ∃ listeners : endpoints.Endpoints host.Listener N,
              listeners.table.rows.val = s₁.listeners.table.rows.val.set r.val none ∧
              host.TcpHost.unbind ip asRef asMut clone world s now binding =
                ok (done, if done then { s₁ with listeners } else s₁) := by
  obtain ⟨found, call, rows⟩ := EndpointsProofs.find_spec s.listeners binding
  refine ⟨found, rows, ?_⟩
  cases found with
  | none => simp [host.TcpHost.unbind, call]
  | some r =>
    refine ⟨?_, ?_⟩
    · simp only [host.TcpHost.unbind, call, bind_ok]
      apply congrArg
      funext p
      obtain ⟨s₁, done⟩ := p
      cases done <;> simp
      apply congrArg
      funext q
      obtain ⟨_, e⟩ := q
      rfl
    intro s₁ done loop
    obtain ⟨listeners, remove, after⟩ := EndpointsProofs.remove_spec s₁.listeners r
    refine ⟨listeners, after, ?_⟩
    cases done <;> simp [host.TcpHost.unbind, call, loop, remove]

/-- Source selection is IP's answer, with the requested destination and TOS. -/
theorem source_address_spec (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h)
    (now : Time) (remote : net.header.Address) (tos : U8) (result : Option net.header.Address)
    (source : ip.source s.ip remote tos = ok result) :
    host.TcpHost.command ip asRef asMut clone world s now (.SourceAddress remote tos) =
      ok { s with answer := some (.Source remote tos result) } ∧
    Rel ip E issSource view { s with answer := some (.Source remote tos result) }
      { h with answer := some (.source (addressOf remote) tos.val (result.map addressOf)) } := by
  refine ⟨?_, ?_⟩
  · simp only [host.TcpHost.command, source, bind_ok]
  have hr := rel.slots view s h (some (.Source remote tos result)) s.pending
  simpa only [Option.map_some, answerOf, rel.pending] using hr

/-- Both segment sizes are forwarded exactly, including TOS and both addresses. -/
theorem max_sizes_spec (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h)
    (now : Time) (localAddress remote : net.header.Address) (tos : U8) (receive send : Usize)
    (sizes : ip.max_sizes s.ip localAddress remote tos = ok (receive, send)) :
    host.TcpHost.command ip asRef asMut clone world s now (.MaxSizes localAddress remote tos) =
      ok { s with answer := some (.MaxSizes localAddress remote tos receive send) } ∧
    Rel ip E issSource view { s with answer := some (.MaxSizes localAddress remote tos receive send) }
      { h with answer := some (.maxSizes (addressOf localAddress) (addressOf remote)
        tos.val receive.val send.val) } := by
  refine ⟨?_, ?_⟩
  · simp only [host.TcpHost.command, host.TcpHost.max_sizes, sizes, bind_ok, Aeneas.Std.uncurry]
  have hr := rel.slots view s h (some (.MaxSizes localAddress remote tos receive send)) s.pending
  simpa only [Option.map_some, answerOf, rel.pending] using hr

/-- Advice occupies the pending IP slot and is acknowledged with the same value. -/
theorem advise_spec (view : B → Slice U8) (h : HostView) (rel : Rel ip E issSource view s h)
    (now : Time) (a : endpoints.Advice) :
    host.TcpHost.command ip asRef asMut clone world s now (.Advise a) =
      ok { s with pending := some a, answer := some (.Advised a) } ∧
    Rel ip E issSource view { s with pending := some a, answer := some (.Advised a) }
      { h with pending := some (adviceOf a), answer := some (.advised (adviceOf a)) } := by
  exact ⟨rfl, rel.slots view s h (some (.Advised a)) (some a)⟩

/-- The service clock keeps exactly the low 32 bits of the four-microsecond clock plus F. -/
theorem iss_spec (services : host.Keyed W) (now : U64) :
    ∃ iss, host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world services now =
      ok (iss, services) ∧ iss.val = (now.val * 250 + services.offset.val) % 2 ^ 32 := by
  refine ⟨core.num.U32.wrapping_add
    (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64)) services.offset, ?_, ?_⟩
  · simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss, lift, bind_ok]
  rw [EndpointsProofs.wrapping_add_u32, UScalar.cast_val_eq,
    core.num.U64.wrapping_mul_val_eq]
  simp only [UScalarTy.numBits, UScalar.size_UScalarTyU64, U64.size_eq]
  change ((now.val * 250) % (2 ^ 64) % (2 ^ 32) + services.offset.val) % (2 ^ 32) = _
  have divides : 2 ^ 32 ∣ 2 ^ 64 := by norm_num
  rw [Nat.mod_mod_of_dvd _ divides, Nat.mod_add_mod]

/-- The keyed offset is the shared hash on the actual pair, in wire order. -/
theorem iss_offset_spec (pair : host.SocketPair) :
    host.TcpHost.iss_offset ip asRef asMut clone world s pair =
      endpoints.isn_hash entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
        s.isn_key pair.local.address pair.local.port pair.remote.address pair.remote.port := rfl

/-- The clock service is the wire ISS source for every keyed function of the pair. -/
theorem iss_source_spec (keyed : Nat → Nat → U32) (key : Nat) (pair : TcpSpec.SocketPair)
    (value : W) (now : U64) :
    let source : TcpSpec.IssSource := ⟨key, 0, fun k p => (keyed k p).val⟩
    let services : host.Keyed W := ⟨value, keyed key pair.key⟩
    ∃ iss, host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world services now =
      ok (iss, services) ∧ TcpEngineRefines.seq iss =
        TcpSpec.wireSeq ((source.forPair pair).at now.val) := by
  dsimp only
  obtain ⟨iss, call, val⟩ := iss_spec world (⟨value, keyed key pair.key⟩ : host.Keyed W) now
  refine ⟨iss, call, ?_⟩
  unfold TcpEngineRefines.seq TcpSpec.wireSeq TcpSpec.IssSource.at TcpSpec.IssSource.forPair
    TcpSpec.modulus SerialArithmetic.modulus SerialArithmetic.tcpBits
  congr 1

/-- The actual shared hash followed by the opened connection's clock has the specified ISS value. -/
theorem iss_hash_spec (pair : host.SocketPair) (value : W) (now : U64) :
    (do
      let offset ← host.TcpHost.iss_offset ip asRef asMut clone world s pair
      let (iss, _) ← host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world
        (⟨value, offset⟩ : host.Keyed W) now
      ok iss.val) =
    (do
      let offset ← endpoints.isn_hash entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
        s.isn_key pair.local.address pair.local.port pair.remote.address pair.remote.port
      ok ((now.val * 250 + offset.val) % 2 ^ 32)) := by
  rw [iss_offset_spec]
  congr 1
  funext offset
  obtain ⟨iss, call, val⟩ := iss_spec world (⟨value, offset⟩ : host.Keyed W) now
  simp only [call, bind_tc_eq, bind_ok]
  exact congrArg ok val

#print axioms source_address_spec
#print axioms bind_spec
#print axioms BindAllocation.fresh
#print axioms overlap_symmetric
#print axioms listeners_ok_of_rows
#print axioms fill_listener_nonoverlap
#print axioms bind_listeners_ok
#print axioms embryonic_spec
#print axioms unbind_spec
#print axioms suitable_spec
#print axioms connect_port_spec
#print axioms local_for_named_spec
#print axioms max_sizes_spec
#print axioms advise_spec
#print axioms iss_spec
#print axioms iss_offset_spec
#print axioms iss_source_spec
#print axioms iss_hash_spec

end TcpHostProofs
