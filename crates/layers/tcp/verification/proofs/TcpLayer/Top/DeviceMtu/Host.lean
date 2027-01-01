import TcpLayer.Top.DeviceMtu.AfterWrite
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.HostReadsSnocListenSyn
import TcpLayer.Top.Join.SettleSpec

/-! Interleaved dynamic-MTU timeline and per-incarnation / per-event MTU-indexed
TCP RFC host reading:
1. `effectiveMtu`, `dynHostMtuList`, and `eventMtuAt` track live `device_mtu`
   and each host event's exact dispatch-time MTU along `TcpDynamicMtuEv`.
2. `MtuIncReopens`, `MtuRecReads`, `MtuHostRules`, and `MtuHostReads` index
   each incarnation by its opening MTU and each host event by its dispatch MTU,
   with conservative-extension equivalence `mtuHostReads_const_iff` at constant
   MTU and `evOk_mtu_indep_non_listen_cookie` isolating event-time MTU reads
   strictly to `.listen` and `.cookie` events.
3. `mtuHostReads_snoc_fresh_conn` and `mtuHostReads_snoc_listen_syn` extend
   `MtuHostReads` across a fresh OPEN or passive SYN accept while preserving
   all unaffected records and prior host events under their original MTUs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeListenSynTrace
  (ListenEntryOk stateOf_snoc_listen_le inc_start_fresh_or_listen listen_proto_take_nil)

set_option autoImplicit false

namespace TcpDeviceMtu

/-! ## Section 1: Interleaved dynamic-MTU timeline -/

/-- Live `device_mtu` after executing `dynLog` starting from `initMtu`. -/
def effectiveMtu (initMtu : U32) : List TcpDynamicMtuEv → U32
  | [] => initMtu
  | .settle _ :: rest => effectiveMtu initMtu rest
  | .setDeviceMtu mtu :: rest => effectiveMtu mtu rest

@[simp] theorem effectiveMtu_nil (initMtu : U32) : effectiveMtu initMtu [] = initMtu := rfl

@[simp] theorem effectiveMtu_append (initMtu : U32) (l₁ l₂ : List TcpDynamicMtuEv) :
    effectiveMtu initMtu (l₁ ++ l₂) = effectiveMtu (effectiveMtu initMtu l₁) l₂ := by
  induction l₁ generalizing initMtu with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | settle _ => exact ih initMtu
    | setDeviceMtu mtu => exact ih mtu

@[simp] theorem effectiveMtu_settle (initMtu : U32) (e : TcpSettleEv) :
    effectiveMtu initMtu [.settle e] = initMtu := rfl

@[simp] theorem effectiveMtu_setDeviceMtu (initMtu mtu : U32) :
    effectiveMtu initMtu [.setDeviceMtu mtu] = mtu := rfl

@[simp] theorem effectiveMtu_map_settle (initMtu : U32) (l : List TcpSettleEv) :
    effectiveMtu initMtu (l.map TcpDynamicMtuEv.settle) = initMtu := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Host-level events projected from one `TcpSettleEv`. -/
def hostEvsOfSettle : TcpSettleEv → List (HostEv Msg)
  | .base e => toHostLog [e]
  | .settleNoop .. | .settleClean .. | .settleFlush .. | .settleWaits .. | .pullReport _ => []

private theorem toHostLog_append_local {Message : Type} (l₁ l₂ : List (CallsEv Message)) :
    toHostLog (l₁ ++ l₂) = toHostLog l₁ ++ toHostLog l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [toHostLog, ih]

theorem hostEvsOfSettle_eq_toHostLog (e : TcpSettleEv) :
    hostEvsOfSettle e = toHostLog e.toBase := by
  cases e <;> rfl

/-- Pairs every host event in `dynLog` with the exact `device_mtu` active at its dispatch. -/
def dynHostMtuList (curMtu : U32) : List TcpDynamicMtuEv → List (HostEv Msg × U32)
  | [] => []
  | .setDeviceMtu mtu :: rest => dynHostMtuList mtu rest
  | .settle e :: rest => (hostEvsOfSettle e).map (·, curMtu) ++ dynHostMtuList curMtu rest

@[simp] theorem dynHostMtuList_nil (curMtu : U32) : dynHostMtuList curMtu [] = [] := rfl

@[simp] theorem dynHostMtuList_append (initMtu : U32) (l₁ l₂ : List TcpDynamicMtuEv) :
    dynHostMtuList initMtu (l₁ ++ l₂) =
      dynHostMtuList initMtu l₁ ++ dynHostMtuList (effectiveMtu initMtu l₁) l₂ := by
  induction l₁ generalizing initMtu with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | setDeviceMtu mtu => exact ih mtu
    | settle ev => simp [dynHostMtuList, effectiveMtu, ih initMtu, List.append_assoc]

@[simp] theorem dynHostMtuList_setDeviceMtu (curMtu mtu : U32) :
    dynHostMtuList curMtu [.setDeviceMtu mtu] = [] := rfl

theorem dynHostMtuList_map_fst (initMtu : U32) (dynLog : List TcpDynamicMtuEv) :
    (dynHostMtuList initMtu dynLog).map Prod.fst =
      toHostLog (project (projectDynamicMtu dynLog)) := by
  induction dynLog generalizing initMtu with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | setDeviceMtu mtu =>
      simp only [dynHostMtuList, projectDynamicMtu, List.flatMap_cons, TcpDynamicMtuEv.toSettle,
        List.nil_append]
      exact ih mtu
    | settle ev =>
      simp only [dynHostMtuList, List.map_append, List.map_map, Function.comp_def, List.map_id',
        projectDynamicMtu, List.flatMap_cons, TcpDynamicMtuEv.toSettle, List.singleton_append,
        project_cons, toHostLog_append_local, hostEvsOfSettle_eq_toHostLog]
      exact congrArg _ (ih initMtu)

theorem dynHostMtuList_length (initMtu : U32) (dynLog : List TcpDynamicMtuEv) :
    (dynHostMtuList initMtu dynLog).length =
      (toHostLog (project (projectDynamicMtu dynLog))).length := by
  rw [← dynHostMtuList_map_fst initMtu dynLog, List.length_map]

theorem dynHostMtuList_map_settle (initMtu : U32) (l : List TcpSettleEv) :
    dynHostMtuList initMtu (l.map TcpDynamicMtuEv.settle) =
      (toHostLog (project l)).map (·, initMtu) := by
  induction l with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.map_cons, dynHostMtuList, project_cons, toHostLog_append_local,
      List.map_append, hostEvsOfSettle_eq_toHostLog, ih]

/-- Effective dispatch-time `device_mtu` of host event `i` in `dynLog`. -/
def eventMtuAt (initMtu : U32) (dynLog : List TcpDynamicMtuEv) (i : Nat) : U32 :=
  ((dynHostMtuList initMtu dynLog)[i]?.map Prod.snd).getD (effectiveMtu initMtu dynLog)

theorem eventMtuAt_map_settle (initMtu : U32) (l : List TcpSettleEv) (i : Nat) :
    eventMtuAt initMtu (l.map TcpDynamicMtuEv.settle) i = initMtu := by
  unfold eventMtuAt
  rw [dynHostMtuList_map_settle, effectiveMtu_map_settle, List.getElem?_map]
  cases (toHostLog (project l))[i]? <;> rfl

theorem eventMtuAt_append_left (initMtu : U32) (dynLog suf : List TcpDynamicMtuEv) {i : Nat}
    (hlt : i < (toHostLog (project (projectDynamicMtu dynLog))).length) :
    eventMtuAt initMtu (dynLog ++ suf) i = eventMtuAt initMtu dynLog i := by
  have hlt' : i < (dynHostMtuList initMtu dynLog).length := by rwa [dynHostMtuList_length]
  unfold eventMtuAt
  rw [dynHostMtuList_append, List.getElem?_append_left hlt']
  cases hget : (dynHostMtuList initMtu dynLog)[i]? with
  | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (Nat.not_le_of_lt hlt')
  | some p => rfl

theorem eventMtuAt_append_setDeviceMtu (initMtu newMtu : U32) (dynLog : List TcpDynamicMtuEv)
    {i : Nat} (hlt : i < (toHostLog (project (projectDynamicMtu dynLog))).length) :
    eventMtuAt initMtu (dynLog ++ [.setDeviceMtu newMtu]) i = eventMtuAt initMtu dynLog i :=
  eventMtuAt_append_left initMtu dynLog [.setDeviceMtu newMtu] hlt

theorem eventMtuAt_append_host (initMtu : U32) (dynLog : List TcpDynamicMtuEv) (he : HostEv Msg) :
    eventMtuAt initMtu (dynLog ++ [.settle (.base (.host he))])
      (toHostLog (project (projectDynamicMtu dynLog))).length =
      effectiveMtu initMtu dynLog := by
  unfold eventMtuAt
  rw [dynHostMtuList_append, ← dynHostMtuList_length initMtu dynLog,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  simp [dynHostMtuList, hostEvsOfSettle, toHostLog]

/-! ## Section 2: Per-incarnation and per-event MTU-indexed host reading -/

/-- Per-incarnation MTU-indexed `IncReopens`: checks each reopened pair `(b, c)`
with `b` at `incMtu idx` and `c` at `incMtu (idx + 1)`. -/
def MtuIncReopens (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (incMtu : Nat → U32) (incs : List (Inc Msg)) : Prop :=
  ∀ idx b c, incs[idx]? = some b → incs[idx + 1]? = some c →
    c.start = .reopened → ∀ net, network b.pair = some net →
      ValidTraceUntimed (tcpLocalConfigOf receiveBytes (incMtu idx)) key net 0 b.agreed b.proto ∧
      ValidTraceUntimed (tcpLocalConfigOf receiveBytes (incMtu (idx + 1))) key net 0 c.agreed c.proto ∧
      (∃ x y tail, b.proto.getLast? = some (.received x) ∧ x.d.action = .reopen ∧
        c.proto = .received y :: tail ∧ y.t = x.t ∧ y.bytes = x.bytes ∧ y.arrival = x.arrival) ∧
      (∀ iss, (sndState c.agreed c.proto).iss = some iss → ReopenIsnOk b.agreed b.proto iss) ∧
      (((∃ z, c.proto.getLast? = some (.received z) ∧ z.d.action = .toListen) ∨
        (∃ t, c.proto.getLast? = some (.closed t .toListenTimeout))) →
        ValidTraceUntimed (tcpLocalConfigOf receiveBytes (incMtu idx)) key net 0 b.agreed
          (b.proto.dropLast ++ proj (entries (resumedOwn ((incs.drop (idx + 2)).map Inc.toConn)))) ∧
        ∀ last, c.proto.getLast? = some last →
          ∀ e ∈ proj (entries (resumedOwn ((incs.drop (idx + 2)).map Inc.toConn))),
            last.time ≤ e.time) ∧
      ReopenTsForNewOk b.proto c.agreed

theorem mtuIncReopens_const_iff (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (m : U32) (incs : List (Inc Msg)) :
    MtuIncReopens receiveBytes key (fun _ => m) incs ↔
      IncReopens (tcpLocalConfigOf receiveBytes m) key 0 incs := by
  induction incs with
  | nil => exact ⟨fun _ => trivial, fun _ _ _ _ h => by simp at h⟩
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨fun _ => trivial, fun _ idx _ _ _ h1 => by cases idx <;> simp at h1⟩
    | cons d tail =>
      constructor
      · intro h
        exact ⟨fun hreop net hnet => h 0 a d rfl rfl hreop net hnet,
          ih.mp (fun idx b c hb hc => h (idx + 1) b c hb hc)⟩
      · intro ⟨hhead, htail⟩ idx b c hb hc hreop net hnet
        cases idx with
        | zero => cases Option.some.inj hb; cases Option.some.inj hc; exact hhead hreop net hnet
        | succ k => exact (ih.mpr htail) k b c hb hc hreop net hnet

/-- Per-incarnation MTU-indexed `RecReads`: identical structural clauses to
`RecReads`, with each incarnation `incs[idx]? = some c` checked at `incMtu idx`. -/
def MtuRecReads (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (incMtu : Nat → U32) (log : List (Tagged Msg)) (incs : List (Inc Msg))
    (staleOffer : Inc Msg → Nat → List (Option Bool) := fun _ _ => [])
    (handedOff : Inc Msg → Bool := fun _ => false) : Prop :=
  (∃ c rest, incs = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
  Linked none (incs.map Inc.toConn) ∧ PairsLinked incs ∧
  MtuIncReopens receiveBytes key incMtu incs ∧
  (∀ c, incs.getLast? = some c → ended c.proto = true →
    nextStart c.toConn = .fresh ∨ nextStart c.toConn = .listen) ∧
  log.map Tagged.ev = (incs.map fun c => c.own).flatten ∧
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb)
    (log.map Tagged.ev) ∧
  (∀ k x, log[k]? = some x → ∃ c, incAt incs k = some c ∧ TagOk c.pair x) ∧
  ∀ idx c, incs[idx]? = some c →
    Inc.Ok (tcpLocalConfigOf receiveBytes (incMtu idx)) key 0 tcpEndpointConfig c
      (staleOffer c) (handedOff c)

theorem mtuRecReads_const_iff (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (m : U32) (log : List (Tagged Msg)) (incs : List (Inc Msg))
    (staleOffer : Inc Msg → Nat → List (Option Bool))
    (handedOff : Inc Msg → Bool) :
    MtuRecReads receiveBytes key (fun _ => m) log incs staleOffer handedOff ↔
      RecReads (tcpLocalConfigOf receiveBytes m) key 0 tcpEndpointConfig log incs
        staleOffer handedOff := by
  unfold MtuRecReads RecReads
  rw [mtuIncReopens_const_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hc
    exact h9 idx _ (List.getElem?_eq_getElem hlt)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun idx c hget => h9 c (List.mem_of_getElem? hget)⟩

/-- Per-event MTU-indexed `HostRules`: `EvOk` at host index `i` reads `evMtu i`,
while the seven non-MTU host rules match `HostRules` verbatim. -/
def MtuHostRules (receiveBytes : Nat → Usize) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (evMtu : Nat → U32)
    (log : List (HostEv Msg)) (cs : Nat → List (Inc Msg)) : Prop :=
  (∀ i e, log[i]? = some e →
    EvOk (tcpNamedConfigOf receiveBytes (evMtu i) key).host.mmsSAtOpen cs (log.take i) e
      (tcpNamedConfigOf receiveBytes (evMtu i) key).host.dropListenSynFin
      ((tcpCookieTags cookieKey).map fun tag =>
        ⟨tag, (tcpNamedConfigOf receiveBytes (evMtu i) key).host.mmsR, tcpEndpointConfig.diffserv⟩)) ∧
  IncHostOpenOk log cs ∧
  (∀ i nm₁ nm₂ p, nm₁ ≠ nm₂ →
    p ∈ (recordAt cs (log.take i) nm₁).tcbs →
    p ∉ (recordAt cs (log.take i) nm₂).tcbs) ∧
  (∀ i nm x t l b r p, log[i]? = some (.conn nm x) →
    x.ev = .entry (.user t (.openActive l b r)) →
    (x.pair = some p ∨
      ∃ c, incAt (cs nm) (subLog nm (log.take i)).length = some c ∧ c.pair = p) →
    ∀ nm', nm' ≠ nm → p ∉ (recordAt cs (log.take i) nm').tcbs) ∧
  ToListenOk log cs ∧
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) log ∧
  HandOffsOk log cs ∧
  CookieOpensOk ((tcpCookieTags cookieKey).map fun tag => tag) log cs

theorem mtuHostRules_const_iff (receiveBytes : Nat → Usize) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (m : U32)
    (log : List (HostEv Msg)) (cs : Nat → List (Inc Msg)) :
    MtuHostRules receiveBytes key cookieKey (fun _ => m) log cs ↔
      HostRules (tcpNamedConfigOf receiveBytes m key).host.mmsSAtOpen log cs
        (tcpNamedConfigOf receiveBytes m key).host.dropListenSynFin
        ((tcpCookieTags cookieKey).map fun tag =>
          ⟨tag, (tcpNamedConfigOf receiveBytes m key).host.mmsR, tcpEndpointConfig.diffserv⟩) := by
  unfold MtuHostRules HostRules
  have hck : ((tcpCookieTags cookieKey).map fun tag => tag) =
      ((tcpCookieTags cookieKey).map fun tag =>
        (⟨tag, (tcpNamedConfigOf receiveBytes m key).host.mmsR, tcpEndpointConfig.diffserv⟩ : Cookie.Keyed)).map
            Cookie.Keyed.tag := by
    cases tcpCookieTags cookieKey <;> rfl
  rw [hck]

/-- Per-incarnation and per-event MTU-indexed TCP host reading. -/
def MtuHostReads (receiveBytes : Nat → Usize) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (incMtu : Nat → Nat → U32) (evMtu : Nat → U32)
    (log : List (HostEv Msg)) (cs : Nat → List (Inc Msg)) : Prop :=
  (∀ nm ∈ names log, MtuRecReads (receiveBytes nm) key (incMtu nm) (subLog nm log) (cs nm)
    (hostStaleOffer log cs nm) (hostHandedOff log cs nm)) ∧
  MtuHostRules receiveBytes key cookieKey evMtu log cs

/-- Conservative-extension equivalence: at constant `incMtu` and `evMtu`,
`MtuHostReads` is logically equivalent to standard fixed-MTU `HostReads`. -/
theorem mtuHostReads_const_iff (receiveBytes : Nat → Usize) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (m : U32)
    (log : List (HostEv Msg)) (cs : Nat → List (Inc Msg)) :
    MtuHostReads receiveBytes key cookieKey (fun _ _ => m) (fun _ => m) log cs ↔
      HostReads (tcpNamedConfigOf receiveBytes m) key 0 tcpEndpointConfig log cs
        (tcpCookieTags cookieKey) := by
  unfold MtuHostReads HostReads
  rw [mtuHostRules_const_iff]
  constructor
  · rintro ⟨hrec, hrules⟩
    exact ⟨fun nm hnm => (mtuRecReads_const_iff ..).mp (hrec nm hnm), hrules⟩
  · rintro ⟨hrec, hrules⟩
    exact ⟨fun nm hnm => (mtuRecReads_const_iff ..).mpr (hrec nm hnm), hrules⟩

/-- Event-time MTU isolation: `EvOk` reads event-time `mmsSAtOpen` / `mmsR`
only on `.listen` and `.cookie` host events (where native `syn_would_owe_reset`
and `cookie_overflow` actually read `self.device_mtu`). All other host events
are invariant across `m₁` and `m₂`. -/
theorem evOk_mtu_indep_non_listen_cookie (receiveBytes : Nat → Usize) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (m₁ m₂ : U32)
    (cs : Nat → List (Inc Msg)) (pre : List (HostEv Msg)) (e : HostEv Msg)
    (hNotListen : ∀ t nm a r, e ≠ .listen t nm a r)
    (hNotCookie : ∀ t a diffserv r, e ≠ .cookie t a diffserv r) :
    EvOk (tcpNamedConfigOf receiveBytes m₁ key).host.mmsSAtOpen cs pre e
      (tcpNamedConfigOf receiveBytes m₁ key).host.dropListenSynFin
      ((tcpCookieTags cookieKey).map fun tag =>
          ⟨tag, (tcpNamedConfigOf receiveBytes m₁ key).host.mmsR, tcpEndpointConfig.diffserv⟩) ↔
    EvOk (tcpNamedConfigOf receiveBytes m₂ key).host.mmsSAtOpen cs pre e
      (tcpNamedConfigOf receiveBytes m₂ key).host.dropListenSynFin
      ((tcpCookieTags cookieKey).map fun tag =>
          ⟨tag, (tcpNamedConfigOf receiveBytes m₂ key).host.mmsR, tcpEndpointConfig.diffserv⟩) := by
  cases e with
  | conn nm x => simp only [EvOk, tcpNamedConfigOf, tcpLocalConfigOf]
  | closed t a reply => simp only [EvOk]
  | listen t nm a reply => exact absurd rfl (hNotListen t nm a reply)
  | ignored t a => simp only [EvOk]
  | discarded t src dst s err => simp only [EvOk]
  | refused t l la why => simp only [EvOk]
  | cookie t a diffserv reply => exact absurd rfl (hNotCookie t a diffserv reply)
  | cookieHeld t a => simp only [EvOk]; cases tcpCookieTags cookieKey <;> simp
  | dropped t a cause => cases cause; simp only [EvOk]; cases tcpCookieTags cookieKey <;> simp

/-! ## Section 3: Extending `MtuHostReads` across fresh OPEN and passive SYN accept -/

/-- Preserves `MtuRecReads` for an untouched record `nm` across a log suffix,
retaining every incarnation's exact opening MTU `incMtu`. -/
theorem mtuRecReads_append_same {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {incMtu : Nat → U32} {log suffix : List (HostEv Msg)}
    {cs cs' : Nat → List (Inc Msg)} {nm : Nat}
    (reads : MtuRecReads receiveBytes key incMtu (subLog nm log) (cs nm)
      (hostStaleOffer log cs nm) (hostHandedOff log cs nm))
    (sameLog : subLog nm (log ++ suffix) = subLog nm log) (sameRecords : cs' nm = cs nm)
    (donorFrame : ∀ i donor x t, i + 1 < log.length → log[i]? = some (.conn donor x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' donor) (subLog donor (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs donor) (subLog donor (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (prefixFrame : ∀ i < log.length, ∀ n ∈ names (log.take i),
      (recordAt cs' (log.take i) n).listening = (recordAt cs (log.take i) n).listening ∧
      tsForNewAt cs' (log.take i) n = tsForNewAt cs (log.take i) n) :
    MtuRecReads receiveBytes key incMtu (subLog nm (log ++ suffix)) (cs' nm)
      (hostStaleOffer (log ++ suffix) cs' nm) (hostHandedOff (log ++ suffix) cs' nm) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := reads
  have offer := hostStaleOffer_append_same (suf := suffix)
    sameRecords h6 prefixFrame
  have empty : subLog nm suffix = [] := by
    have appended := (subLog_append nm log suffix).symm.trans
      (sameLog.trans (List.append_nil (subLog nm log)).symm)
    apply List.length_eq_zero_iff.mp
    have lengths := congrArg List.length appended
    simp only [List.length_append, List.length_nil] at lengths
    omega
  have inPrefix : ∀ i tag, (log ++ suffix)[i]? = some (.conn nm tag) → i < log.length := by
    intro i tag got
    by_contra outside
    rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at got
    have member := mem_subLog_of_mem_conn (List.mem_of_getElem? got)
    rw [empty] at member
    cases member
  have handed := hostHandedOff_append_same sameRecords
    (fun i _ _ _ recipient _ _ => inPrefix (i + 1) recipient) donorFrame
    (fun i bound n named => (prefixFrame i bound n named).1)
  rw [sameLog, sameRecords]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun idx c hget => ?_⟩
  have hmem : c ∈ cs' nm := by rw [sameRecords]; exact List.mem_of_getElem? hget
  have ho := h9 idx c hget
  obtain ⟨net, hnet, hevC, htr⟩ := ho
  have hts : TimestampOfferOkWith (hostStaleOffer (log ++ suffix) cs' nm c) c.agreed (entries c.log) c.start.isReopened := by
    have hts0 := htr.timestampOfferOk
    refine ⟨hts0.1, fun i rx0 m0 hi hcond => ?_⟩
    rw [offer c hmem i]
    exact hts0.2 i rx0 m0 hi hcond
  have hisn : IsnClockDrivenOkWith (hostHandedOff (log ++ suffix) cs' nm c) (c.own.any Ev.isRebuilt)
      net (tcpLocalConfigOf receiveBytes (incMtu idx) key) c.agreed (entries c.log) c.start.isReopened := by
    rw [handed c hmem]; exact htr.isnClockDrivenOk
  exact ⟨net, hnet, hevC, (htr.replace_timestampOfferOk hts).replace_isnClockDrivenOk hisn⟩

/-- Append a fresh record `.conn nm x` at opening MTU `openMtu` to `MtuHostReads`,
preserving every existing record's `incMtu` and every prior host event's `evMtu`. -/
theorem mtuHostReads_snoc_fresh_conn {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {incMtu : Nat → Nat → U32} {evMtu evMtu' : Nat → U32}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : MtuHostReads receiveBytes key cookieKey incMtu evMtu log cs)
    (nm : Nat) (x : Tagged Msg) (inc : Inc Msg) (openMtu : U32)
    (hevSame : ∀ i < log.length, evMtu' i = evMtu i)
    (hfresh : nm ∉ names log)
    (hstart : inc.start = .fresh) (hcar : inc.carried = []) (hown : inc.own = [x.ev])
    (hend_ns : ended inc.proto = true → nextStart inc.toConn = .fresh)
    (htag : TagOk inc.pair x)
    (hok : Inc.Ok (tcpLocalConfigOf (receiveBytes nm) openMtu) key 0 tcpEndpointConfig inc)
    (hev : EvOk (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.mmsSAtOpen
      (fun n => if n = nm then [inc] else cs n) log (.conn nm x)
      (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.dropListenSynFin
      ((tcpCookieTags cookieKey).map fun tag =>
        ⟨tag, (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.mmsR, tcpEndpointConfig.diffserv⟩))
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (notHandoff : ∀ t, x.ev ≠ .entry (.wire (.closed t .handOff)))
    (hnorb : ∀ en, x.ev ≠ .rebuilt en) :
    MtuHostReads receiveBytes key cookieKey
      (fun n idx => if n = nm then openMtu else incMtu n idx) evMtu'
      (log ++ [.conn nm x]) (fun n => if n = nm then [inc] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, htoL, hpw, handoffs, cookieOpens⟩ := hreads
  set cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
  have hrec_ne : ∀ pre n, n ≠ nm → recordAt cs' pre n = recordAt cs pre n := fun _ n hne => by
    simp [recordAt, cs', hne]
  have other : ∀ n ∈ names log, cs' n = cs n := fun n hn => by
    simp [cs', show n ≠ nm from fun he => hfresh (he ▸ hn)]
  have hrec_nm_pre : ∀ k, recordAt cs' (log.take k) nm = ⟨[], []⟩ := fun k => by
    have hnf : nm ∉ names (log.take k) := fun hm => hfresh (mem_names_take hm)
    have hsub : subLog nm (log.take k) = [] := subLog_eq_nil_of_not_mem_names hnf
    have haw : awaitsAt nm (log.take k) = none := by simp [awaitsAt, hsub]
    simp [recordAt, cs', hsub, haw, stateOf_singleton_zero_empty inc hcar]
  have hheld_pre : ∀ k, held cs' (log.take k) = held cs (log.take k) := fun k =>
    held_eq_of_recordAt fun n named =>
      hrec_ne (log.take k) n (fun equal => hfresh (equal ▸ mem_names_take named))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [names_append] at hn
    rcases List.mem_append.mp hn with hn_old | hn_new
    · have hne : n ≠ nm := fun he => hfresh (he ▸ hn_old)
      simpa only [hne, ↓reduceIte] using
        mtuRecReads_append_same (hrecs n hn_old) (subLog_snoc_ne (Ne.symm hne) log x)
          (other n hn_old)
          (fun i donor y t _ hy _ => by rw [other donor (mem_names_of_getElem?_conn hy)])
          (fun i _ m named => by
            have oldName := mem_names_take named
            exact ⟨congrArg (·.listening) (hrec_ne (log.take i) m (fun he => hfresh (he ▸ oldName))),
              by simp [tsForNewAt, other m oldName]⟩)
    · simp only [names, List.mem_singleton] at hn_new; subst n
      have hcs_nm : cs' nm = [inc] := ite_eq_left rfl
      rw [hcs_nm]
      have hsub : subLog nm (log ++ [.conn nm x]) = [x] := by
        rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
      rw [hsub]
      simp only [↓reduceIte]
      refine ⟨⟨inc, [], rfl, hstart, hcar⟩, trivial, trivial,
        (fun idx _ _ _ hc => by cases idx <;> simp at hc),
        (fun c hc => by simp at hc; subst hc; exact fun he => Or.inl (hend_ns he)),
        (by simp [hown]), List.pairwise_singleton _ _, ?_, ?_⟩
      · intro k y hk
        match k with
        | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
               exact ⟨inc, by simp [incAt, hown], htag⟩
        | _ + 1 => simp at hk
      · intro idx c hget
        cases idx with
        | succ _ => simp at hget
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          obtain ⟨net, hnet, hevOk, htr⟩ := hok
          have offers := htr.timestampOfferOk
          refine ⟨net, hnet, hevOk, (htr.replace_timestampOfferOk ⟨offers.1, ?_⟩).replace_isnClockDrivenOk
            (fun _ ck => htr.isnClockDrivenOk rfl ck)⟩
          intro i rx msg hi hcond
          have ilen := (List.getElem?_eq_some_iff.mp hi).1
          have bound : (entries inc.log).length ≤ 1 := by
            unfold Conn.log; rw [hcar, hown]; cases x.ev <;> simp [entries]
          have izero : i = 0 := by omega
          subst i
          have noDrop : isTwSynDrop inc.agreed (proj ([] : List (Entry Msg))) rx = false := rfl
          simpa only [List.take_zero, noDrop, Bool.false_eq_true, ↓reduceIte] using
            offers.2 0 rx msg hi hcond
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), hevSame i hlt]
      refine evOk_congr (hheld_pre i).symm
        (fun n hn => (hrec_ne (log.take i) n (fun he => hfresh (he ▸ mem_names_take hn))).symm)
        (fun n y heq => by subst heq; exact (hrec_ne (log.take i) n (fun he => hfresh (he ▸ mem_names_of_getElem?_conn hi))).symm)
        (fun n hn => by simp [tsForNewAt, cs', show n ≠ nm from fun he => hfresh (he ▸ mem_names_take hn)])
        (fun n y heq => by subst heq; simp [tsForNewAt, cs', show n ≠ nm from fun he => hfresh (he ▸ mem_names_of_getElem?_conn hi)])
        (fun n y heq => by subst heq; simp [cs', show n ≠ nm from fun he => hfresh (he ▸ mem_names_of_getElem?_conn hi)])
        (TcpLayerCookie.KeptAlike.of_current (cs := cs') (cs' := cs) fun n named => by
          simp [cs', show n ≠ nm from fun he => hfresh (he ▸ mem_names_take named)]).symm
        (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hev
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · have heq : i = log.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [List.getElem?_append_left hji] at hj
        exact hfresh (mem_names_of_getElem?_conn hj)
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : i = log.length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi; simp at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      have hne : n ≠ nm := fun he => hfresh (he ▸ mem_names_take hn)
      exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      by_cases h1 : nm₁ = nm
      · subst h1; rw [hrec_nm_pre i] at hp1; cases hp1
      · by_cases h2 : nm₂ = nm
        · subst h2; rw [hrec_nm_pre i]; simp
        · rw [hrec_ne (log.take i) nm₁ h1] at hp1; rw [hrec_ne (log.take i) nm₂ h2]
          exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      have hsub : subLog nm (log ++ [.conn nm x]) = [x] := by
        rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
      by_cases h1 : nm₁ = nm
      · subst nm₁
        have hne2 : nm₂ ≠ nm := Ne.symm hne
        have hr1 : recordAt cs' (log ++ [.conn nm x]) nm =
            stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x])) := by simp [recordAt, cs', hsub]
        have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
          simp [recordAt, cs', hne2, subLog_snoc_ne (Ne.symm hne2), awaitsAt_snoc_ne (Ne.symm hne2)]
        rw [hr1] at hp1; rw [hr2]; exact huniq_tcb nm₂ p hne2 hp1
      · by_cases h2 : nm₂ = nm
        · subst nm₂
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm =
              stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x])) := by simp [recordAt, cs', hsub]
          rw [hr1] at hp1; rw [hr2]; intro hp2; exact huniq_tcb nm₁ p h1 hp2 hp1
        · have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
            simp [recordAt, cs', h2, subLog_snoc_ne (Ne.symm h2), awaitsAt_snoc_ne (Ne.symm h2)]
          rw [hr1] at hp1; rw [hr2]
          simpa using huniq_all log.length nm₁ nm₂ p hne (by simpa using hp1)
  · intro i n y t0 l b r p hi hy hp nm' hne
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      have hn_ne : n ≠ nm := fun he => hfresh (he ▸ mem_names_of_getElem?_conn hi)
      have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        simpa [cs', hn_ne] using hp
      by_cases hnm' : nm' = nm
      · subst hnm'; rw [hrec_nm_pre i]; simp
      · rw [hrec_ne (log.take i) nm' hnm']; exact hact_all i n y t0 l b r p hi hy hp' nm' hne
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hp ⊢
      rw [hrec_ne log nm' hne]
      have hp' : x.pair = some p ∨ p = inc.pair := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · have hsub : subLog nm log = [] := subLog_eq_nil_of_not_mem_names hfresh
          have hcs_nm : cs' nm = [inc] := ite_eq_left rfl
          rw [hcs_nm, hsub] at hc
          simp only [List.length_nil, incAt, hown, List.length_singleton, Nat.zero_lt_one,
            ↓reduceIte, Option.some.injEq] at hc
          subst hc; exact Or.inr hcp.symm
      exact hact t0 l b r p hy hp' nm' hne
  · refine TcpLayerTopFrameToListen.toListenOk_frame htoL (nm := nm) ?_
      (fun n hne => ite_eq_right hne) ?_
    · intro n hn hne
      rw [names_append] at hn
      rcases List.mem_append.mp hn with h | h
      · exact h
      · simp [names] at h; exact absurd h hne
    · rw [show cs' nm = [inc] from ite_eq_left rfl]
      exact TcpLayerTopFrameToListen.listenNext_single
        (fun hend hns => by rw [hend_ns hend] at hns; cases hns)
  · rw [List.pairwise_append]
    exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => by
      rw [List.mem_singleton] at hb; subst hb; exact htime a ha ta tb hta htb⟩
  · exact TcpLayerTopFrameToListen.handOffsOk_append_same handoffs complete
      (fun n y t hm => by obtain rfl := (HostEv.conn.inj (List.mem_singleton.mp hm)).2; exact notHandoff t)
      other (fun k _ => hheld_pre k)
  · exact TcpLayerCookie.cookieOpensOk_snoc cookieOpens
      (fun i _ n named => hrec_ne (log.take i) n (fun he => hfresh (he ▸ mem_names_take named)))
      (fun _ _ en same => by cases same; exact hnorb en)


#print axioms effectiveMtu_append
#print axioms dynHostMtuList_map_fst
#print axioms eventMtuAt_map_settle
#print axioms eventMtuAt_append_left
#print axioms eventMtuAt_append_host
#print axioms mtuIncReopens_const_iff
#print axioms mtuRecReads_const_iff
#print axioms mtuHostRules_const_iff
#print axioms mtuHostReads_const_iff
#print axioms evOk_mtu_indep_non_listen_cookie
#print axioms mtuRecReads_append_same
#print axioms mtuHostReads_snoc_fresh_conn

end TcpDeviceMtu
