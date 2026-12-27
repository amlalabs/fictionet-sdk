import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.OpenedNames
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Join.ProjectCrossed
import TcpLayer.Top.Join.RecordEveryReading
import TcpLayer.Top.Join.RecordPair
import TcpLayer.Top.Join.RecordPeer
import TcpLayer.Top.Join.SegmentCrossed
import TcpLayer.Top.Wake.PutOffConnection

/-! # Where the local address of a live connection or owed reset comes from

RFC 9293 3.10.1 and 3.9.2.3: a live connection that has moved past `.start` got its local socket
from an active OPEN on its record or from an arriving unicast segment that TCP admitted
(`TcpRel.connection_local_end`); likewise for any reset TCP owes (RFC 9293 3.10.7.1,
`TcpRel.owed_local_end`). -/

open Aeneas.Std (U8 U32 Usize)
open fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A segment that TCP took is a datagram that IP handed up, addressed to its destination and
delivered as unicast whenever TCP did not classify its destination as broadcast. -/
private theorem datagram_of_segment {src dst : Address} {x : SegmentIn} : ∀ {h done : List LayerEvSettle},
    .host (.segment src dst x) ∈ tookBelow tcpReadingWithSettle done h →
      ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
        tcpDgDestination datagram.endpoints = dst ∧
        (x.facts.broadcastDestination = false → datagram.delivery = .Unicast)
  | [], _, took => nomatch took
  | e :: rest, _, took => by
    rcases List.mem_append.mp took with here | later
    · cases e with
      | below up =>
        cases up with
        | ProbeDue => cases List.mem_singleton.mp here
        | Upward up =>
          cases up with
          | Error => cases List.mem_singleton.mp here
          | Transport number datagram =>
            cases List.mem_singleton.mp here
            refine ⟨number, datagram, List.mem_cons_self, rfl, fun notBcast => ?_⟩
            cases del : datagram.delivery with
            | Unicast => rfl
            | Broadcast => simp [del] at notBcast
            | Multicast => simp [del] at notBcast
      | unsent why => cases why <;> cases List.mem_singleton.mp here
      | _ => simp [tcpReadingWithSettle, tcpReading] at here
    · obtain ⟨number, datagram, inside, is⟩ := datagram_of_segment later
      exact ⟨number, datagram, List.mem_cons_of_mem _ inside, is⟩

/-- Every active OPEN on TCP's record crossed as an `OpenActive` call, so its local address is
explicitly named (`some`). -/
private theorem active_open_named_local (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {id : Nat} {pair opens t here b route}
    (inside : ⟨pair, opens, .entry (.user t (.openActive here b route))⟩ ∈ subLog id (toHostLog (project l))) :
    ∃ la, here = some (tcpToAddr la) := by
  have inProj := host_of_open inside rfl
  obtain ⟨ask, asks, isActive⟩ : ∃ ask, CallsEv.above (.host (.conn id ⟨pair, opens, .entry (.user t
      (.openActive here b route))⟩) : CallsEv Msg) = [ask] ∧
      (opens = none ∧ ask = .call id (.openActive here b route) ∨
        ∃ o, opens = some o ∧ ask = .opens o (.openActive here b route)) := by
    cases opens with
    | none => exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
    | some o => exact ⟨_, rfl, .inr ⟨o, rfl, rfl⟩⟩
  have inAbove : .base ask ∈ l.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).above :=
    base_above.mpr (List.mem_flatMap.mpr ⟨_, inProj, asks ▸ List.mem_singleton_self _⟩)
  rw [rel.1.above] at inAbove
  obtain ⟨w, -, reads⟩ := crossed_of_took h [] inAbove
  cases w with
  | unit rq _ | request rq => cases rq
  | refusal _ => rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩ <;> rw [is] at reads <;> cases reads
  | call q =>
    rcases q with ⟨c, data⟩ | _ | _
    · cases c with
      | OpenActive _ la _ _ _ =>
        rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩
        · rw [is] at reads; cases reads
        · rw [is] at reads; cases reads; exact ⟨la, rfl⟩
      | Set _ setting =>
        have notOpen := asked_of_setting setting
        rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩
        · rw [is] at reads
          have h : tcpSettingAsk setting = .openActive here b route := (Above.call.inj (TcpSettleAbove.base.inj reads)).2
          rw [h] at notOpen
          exact notOpen.elim
        · rw [is] at reads; cases reads
      | _ => rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩ <;> (rw [is] at reads; cases reads)
    · cases reads
    · cases reads

/-- A received segment on a connection's record was admitted by `Dispatch`, so it came from a
unicast datagram addressed to the connection's local address. -/
private theorem unicast_of_received (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} {x : Tagged Msg} {pair : Lookup.Pair Address} {r : Rx} {m : RecvMore}
    (onRecord : x ∈ subLog nm (toHostLog (project l))) (isPair : x.pair = some pair)
    (isEv : x.ev = .entry (.received r m)) :
    ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
      tcpDgDestination datagram.endpoints = pair.localSocket.address ∧
      datagram.delivery = .Unicast := by
  obtain ⟨idx, atLog⟩ := List.mem_iff_getElem?.mp (Uniq.mem_subLog onRecord)
  have rule := own.2.1 idx (.conn nm x) atLog
  simp only [EvOk, isEv, isPair] at rule
  obtain ⟨w, dispatch, holdsW, -⟩ := rule
  have notBcast : (r.input m).facts.broadcastDestination = false := by
    have quiet : discardsIngress r.arrival = false := by
      cases w with
      | tcb _ => exact dispatch.1
      | listen _ => exact dispatch.1
      | ignored => exact holdsW.elim
      | closed _ => exact holdsW.elim
    simp only [discardsIngress, discardsBroadcast, Bool.or_eq_false_iff] at quiet
    exact quiet.1
  have crossed : .host (.segment pair.remoteSocket.address pair.localSocket.address (r.input m)) ∈
      (project l).flatMap CallsEv.below := by
    refine segment_below.mpr ⟨.conn nm x, Uniq.mem_subLog onRecord, ?_⟩
    obtain ⟨pair', opens, ev⟩ := x
    cases isPair
    cases isEv
    exact List.mem_flatMap.mpr ⟨.segment (r.input m), List.mem_singleton_self _, List.mem_singleton_self _⟩
  rw [← base_below, rel.1.below] at crossed
  obtain ⟨number, datagram, inside, dst, deliv⟩ := datagram_of_segment crossed
  exact ⟨number, datagram, inside, dst, deliv notBcast⟩

/-- A connection log with an active OPEN has that OPEN on its record naming the connection's
local address. -/
private theorem local_end_of_active
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (inside : nm ∈ names (toHostLog (project l)))
    (openFirst : Uniq.OpenFirst (subLog nm (toHostLog (project l))))
    {k : Nat} {c : Inc Msg} (place : (cs nm)[k]? = some c)
    {t : Nat} {here : Option Address} {b : Bool} {route : Option (List Nat)}
    (active : Entry.user t (.openActive here b route) ∈ entries c.log) :
    ∃ x ∈ subLog nm (toHostLog (project l)), ∃ port remote t b route,
      x.opens = some (.active port remote) ∧
      x.ev = .entry (.user t (.openActive (some c.pair.localSocket.address) b route)) := by
  have record := own.1 nm inside
  have passiveFirst := Uniq.passiveFirst_of_hostRules own.2 nm
  have logged := Uniq.user_entry_mem (Uniq.rebuilt_call_not_mem record place) active
  obtain ⟨x, first, is⟩ := Uniq.open_events_first record openFirst passiveFirst k c place _ logged rfl
  cases k with
  | succ k =>
    exact (Uniq.no_openActive_in_later record openFirst passiveFirst first is.symm
      (Uniq.activeNoPassiveIcmp_of_hostReads own inside openFirst _ _ _ _ _ first is.symm)
      _ c place (Nat.le_add_left 1 k) _ _ _ _ active).elim
  | zero =>
    unfold Conn.log at logged
    rw [(Uniq.first_of_recReads record place).2, List.nil_append] at logged
    obtain ⟨j, atOwn⟩ := List.mem_iff_getElem?.mp logged
    obtain ⟨_, y, -, isOpen, onRecord, tag, -⟩ := place_of_own own inside (List.mem_of_getElem? place) atOwn
    have opens := tag.2.2.2
    rw [isOpen] at opens
    cases hOpens : y.opens with
    | none => simp [hOpens, OpensOk, Ev.openCall] at opens
    | some o =>
      cases o with
      | passive _ => simp [hOpens, OpensOk, Ev.openCall] at opens
      | active port remote =>
        obtain ⟨yPair, yOpens, yEv⟩ := y
        cases isOpen
        cases hOpens
        obtain ⟨la, rfl⟩ := active_open_named_local rel onRecord
        have pairEq := Uniq.activeOpen_pair (record.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? place))
          (List.mem_of_getElem? atOwn) tag rfl rfl
        have localEq : tcpToAddr la = c.pair.localSocket.address := by
          rw [pairEq]
        exact ⟨_, onRecord, port, remote, t, b, route, rfl, by rw [localEq]⟩

/-- A connection log starting with no segment that has a segment or an active OPEN got its local
address from an active OPEN on its record or from a unicast datagram IP handed up. -/
private theorem local_end_of_start
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (inside : nm ∈ names (toHostLog (project l)))
    (openFirst : Uniq.OpenFirst (subLog nm (toHostLog (project l))))
    (clean : Uniq.AllListenStartClean (cs nm))
    {k : Nat} {c : Inc Msg} (place : (cs nm)[k]? = some c)
    (start : c.start = .fresh ∨ c.start = .listen)
    (some_ : ¬ NoSegments c.proto ∨ openedActively (entries c.log) = true) :
    (∃ x ∈ subLog nm (toHostLog (project l)), ∃ port remote t b route,
      x.opens = some (.active port remote) ∧
      x.ev = .entry (.user t (.openActive (some c.pair.localSocket.address) b route))) ∨
    ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
      tcpDgDestination datagram.endpoints = c.pair.localSocket.address ∧
      datagram.delivery = .Unicast := by
  by_contra unnamed
  have passive : ∀ t here b route, Entry.user t (.openActive here b route) ∉ entries c.log :=
    fun _ _ _ _ active => unnamed (.inl (local_end_of_active rel own inside openFirst place active))
  refine some_.elim (fun some_ => some_ ?_) fun active =>
    let ⟨_, _, _, _, there⟩ := active_mem active
    passive _ _ _ _ there
  have none_ := noSegments_of_unheard own inside (List.mem_of_getElem? place)
    (by rw [Uniq.carried_proj_nil (own.1 nm inside) clean place start]; exact fun _ no => nomatch no) passive
    (fun _ x there r m pair is =>
      (unnamed (.inr (unicast_of_received rel own there pair is))).elim)
    c.own.length
  rwa [List.take_length] at none_

/-- Any connection log on a record that has a segment or an active OPEN got its local address
from an active OPEN on its record or from a unicast datagram IP handed up. -/
private theorem local_end_of_log
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (inside : nm ∈ names (toHostLog (project l)))
    (openFirst : Uniq.OpenFirst (subLog nm (toHostLog (project l))))
    (clean : Uniq.AllListenStartClean (cs nm)) :
    ∀ (k : Nat) (c : Inc Msg), (cs nm)[k]? = some c →
      ¬ NoSegments c.proto ∨ openedActively (entries c.log) = true →
      (∃ x ∈ subLog nm (toHostLog (project l)), ∃ port remote t b route,
        x.opens = some (.active port remote) ∧
        x.ev = .entry (.user t (.openActive (some c.pair.localSocket.address) b route))) ∨
      ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
        tcpDgDestination datagram.endpoints = c.pair.localSocket.address ∧
        datagram.delivery = .Unicast := by
  have record := own.1 nm inside
  intro k
  induction k with
  | zero =>
    exact fun c place =>
      local_end_of_start rel own inside openFirst clean place (.inl (Uniq.first_of_recReads record place).1)
  | succ k ih =>
    intro c place some_
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)
    obtain ⟨b, ⟨-, next, carried⟩, -⟩ := Uniq.follows_at none _ k _ c record.2.1 before place
    cases start : c.start with
    | fresh => exact local_end_of_start rel own inside openFirst clean place (.inl start) some_
    | listen => exact local_end_of_start rel own inside openFirst clean place (.inr start) some_
    | resumed => simp only [start] at carried
    | reopened =>
      rw [start] at next
      obtain ⟨r, last, -⟩ := Uniq.nextStart_reopened _ b (next.resolve_right nofun).symm
      rw [(Uniq.pairsLinked_at _ k _ c record.2.2.1 before place).resolve_right (by simp [start])]
      exact ih _ before (.inl fun none_ => none_ _ (List.mem_of_getLast? last) (.inr ⟨r, rfl⟩))

/-- The local address of a live connection that has moved past `.start` (for instance one that may
send, RFC 9293 3.10.1 and 3.9.2.3) is one that an active OPEN on its record names, or the
destination of a unicast datagram that IP handed up. -/
theorem TcpRel.connection_local_end
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat}
    {cs : Nat → List (Inc Msg)}
    (named : nm ∈ names (toHostLog (project l)))
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (begun : phase c.agreed (proj (entries log)) ≠ .start) :
    (∃ x ∈ subLog nm (toHostLog (project l)), ∃ port remote t b route,
      x.opens = some (.active port remote) ∧
      x.ev = .entry (.user t (.openActive (some c.pair.localSocket.address) b route))) ∨
    ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
      tcpDgDestination datagram.endpoints = c.pair.localSocket.address ∧
      datagram.delivery = .Unicast := by
  obtain ⟨_, base, -⟩ := rel.2
  obtain ⟨cs₀, own, rows, -⟩ := base.witness
  obtain ⟨last, rfl⟩ := last_now reads named now
  have tcb : Uniq.tcbsOf c = [c.pair] := by
    unfold Uniq.tcbsOf Conn.proto
    simp [live, begun]
  have recPair : (recordAt cs₀ (toHostLog (project l)) nm).tcbs = [c.pair] := by
    rw [← recordAt_same_reading base.toRel own rows.rows reads named, Uniq.recordAt_tcbs (reads.1 nm named) last, tcb]
  cases last₀ : (cs₀ nm).getLast? with
  | none =>
    have nil₀ : cs₀ nm = [] := List.getLast?_eq_none_iff.mp last₀
    unfold recordAt at recPair
    rw [nil₀] at recPair
    simp [stateOf, current] at recPair
  | some inc =>
    have holds : Uniq.tcbsOf inc = [c.pair] := (Uniq.recordAt_tcbs (own.1 nm named) last₀).symm.trans recPair
    have same : inc.pair = c.pair := pair_of_tcbs holds
    obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? last₀)
    rw [← same]
    refine local_end_of_log rel own named (base.toRel.opened.first _) (rows.rows.listen_start_clean _ named)
      k inc place (or_iff_not_imp_left.mpr fun none_ => ?_)
    have start := phase_of_noSegments (a := inc.agreed) (not_not.mp none_)
    have nonNil : Uniq.tcbsOf inc ≠ [] := holds ▸ List.cons_ne_nil _ _
    unfold Uniq.tcbsOf at nonNil
    rw [start] at nonNil
    change activeOpen inc.log = true
    grind

private theorem eraseFirstAbort_subset (nm : Nat) : ∀ ps : List (Nat × QueuedReply),
    ∀ x ∈ eraseFirstAbort nm ps, x ∈ ps
  | [], _, h => nomatch h
  | p :: ps, x, h => by
    unfold eraseFirstAbort at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (eraseFirstAbort_subset nm ps x tail)

private theorem mem_toHostLog_tail {e : CallsEv Msg} {rest : List (CallsEv Msg)} {ev : HostEv Msg}
    (mem : ev ∈ toHostLog rest) : ev ∈ toHostLog (e :: rest) := by
  cases e <;> simp [toHostLog, mem]

/-- Every queued reset in `owedFrom` was either already queued before or comes from a host
event emitted by the call log. -/
private theorem owedFrom_origin : ∀ {st₀ st : OwedState} {es : List (CallsEv Msg)} {q : QueuedReply},
    owedFrom st₀ es = some st → q ∈ st.replies ++ st.aborts.map Prod.snd →
      q ∈ st₀.replies ++ st₀.aborts.map Prod.snd ∨
      match q with
      | .reply a r bs => ∃ t, .closed t a (some (r, bs)) ∈ toHostLog es ∨
          (∃ nm, .listen t nm a (some (r, bs)) ∈ toHostLog es) ∨
          .cookie t a (r, bs) ∈ toHostLog es
      | .conn src _ _ _ => ∃ nm pair, pair.localSocket.address = src ∧
          ((∃ x m, .conn nm ⟨some pair, none, .entry (.received x m)⟩ ∈ toHostLog es) ∨
           (∃ tx more, .conn nm ⟨some pair, none, .entry (.sent tx more)⟩ ∈ toHostLog es))
  | _, _, [], _, owed, inside => by
    cases owed
    exact .inl inside
  | st₀, st, e :: rest, q, owed, inside => by
    unfold owedFrom at owed
    cases step : TcpProtoSpec.HostCalls.owedStep st₀ e with
    | none => rw [step] at owed; cases owed
    | some st₁ =>
      rw [step] at owed
      rcases owedFrom_origin owed inside with fromStep | later
      · cases e with
        | host ev =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at step
          split at step <;> cases step
          exact .inl fromStep
        | closedOwe t a r bs =>
          cases step
          rcases List.mem_append.mp fromStep with inR | inA
          · rcases List.mem_append.mp inR with old | added
            · exact .inl (List.mem_append_left _ old)
            · obtain rfl := List.mem_singleton.mp added
              exact .inr ⟨t, .inl List.mem_cons_self⟩
          · exact .inl (List.mem_append_right _ inA)
        | listenOwe t nm a r bs =>
          cases step
          rcases List.mem_append.mp fromStep with inR | inA
          · rcases List.mem_append.mp inR with old | added
            · exact .inl (List.mem_append_left _ old)
            · obtain rfl := List.mem_singleton.mp added
              exact .inr ⟨t, .inr (.inl ⟨nm, List.mem_cons_self⟩)⟩
          · exact .inl (List.mem_append_right _ inA)
        | cookieOwe t a r bs =>
          cases step
          rcases List.mem_append.mp fromStep with inR | inA
          · rcases List.mem_append.mp inR with old | added
            · exact .inl (List.mem_append_left _ old)
            · obtain rfl := List.mem_singleton.mp added
              exact .inr ⟨t, .inr (.inr List.mem_cons_self)⟩
          · exact .inl (List.mem_append_right _ inA)
        | connRstOwe t nm pair x m tx more =>
          cases step
          rcases List.mem_append.mp fromStep with inR | inA
          · rcases List.mem_append.mp inR with old | added
            · exact .inl (List.mem_append_left _ old)
            · obtain rfl := List.mem_singleton.mp added
              exact .inr ⟨nm, pair, rfl, .inl ⟨x, m, List.mem_cons_self⟩⟩
          · exact .inl (List.mem_append_right _ inA)
        | abortOwe t nm pair tx more =>
          cases step
          rcases List.mem_append.mp fromStep with inR | inA
          · exact .inl (List.mem_append_left _ inR)
          · rw [List.map_append] at inA
            rcases List.mem_append.mp inA with old | added
            · exact .inl (List.mem_append_right _ old)
            · obtain rfl := List.mem_singleton.mp added
              exact .inr ⟨nm, pair, rfl, .inr ⟨tx, more, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
        | keepAliveAbortOwe t nm pair tx more =>
          cases step
          rcases List.mem_append.mp fromStep with inR | inA
          · exact .inl (List.mem_append_left _ inR)
          · rw [List.map_append] at inA
            rcases List.mem_append.mp inA with old | added
            · exact .inl (List.mem_append_right _ old)
            · obtain rfl := List.mem_singleton.mp added
              exact .inr ⟨nm, pair, rfl, .inr ⟨{ tx with t := t }, more, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
        | flushAbort t nm =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at step
          cases found : st₀.aborts.find? (fun p => p.1 == nm) with
          | none => rw [found] at step; cases step
          | some p =>
            rw [found] at step
            cases step
            rcases List.mem_append.mp fromStep with inR | inA
            · rcases List.mem_append.mp inR with old | moved
              · exact .inl (List.mem_append_left _ old)
              · obtain rfl := List.mem_singleton.mp moved
                exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some found, rfl⟩))
            · obtain ⟨x, inErase, rfl⟩ := List.mem_map.mp inA
              exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨x, eraseFirstAbort_subset nm st₀.aborts x inErase, rfl⟩))
        | sendReply _ _ _ _ | unsentReply _ _ _ _ _ | sendConnReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at step
          cases hr : st₀.replies with
          | nil => rw [hr] at step; cases step
          | cons hd tl =>
            rw [hr] at step
            cases hd <;> simp only [] at step <;> (try cases step)
            split at step <;> cases step
            rcases List.mem_append.mp fromStep with inR | inA
            · exact .inl (List.mem_append_left _ (hr ▸ List.mem_cons_of_mem _ inR))
            · exact .inl (List.mem_append_right _ inA)
        | droppedReply _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at step
          split at step
          · cases hr : st₀.replies with
            | nil => rw [hr] at step; cases step
            | cons hd tl =>
              rw [hr] at step
              cases step
              rcases List.mem_append.mp fromStep with inR | inA
              · exact .inl (List.mem_append_left _ (hr ▸ List.mem_cons_of_mem _ inR))
              · exact .inl (List.mem_append_right _ inA)
          · cases step
        | _ =>
          cases step
          exact .inl fromStep
      · refine .inr ?_
        cases q with
        | reply a r bs =>
          obtain ⟨t, closed | ⟨nm, listen⟩ | cookie⟩ := later
          · exact ⟨t, .inl (mem_toHostLog_tail closed)⟩
          · exact ⟨t, .inr (.inl ⟨nm, mem_toHostLog_tail listen⟩)⟩
          · exact ⟨t, .inr (.inr (mem_toHostLog_tail cookie))⟩
        | conn _ _ _ _ =>
          obtain ⟨nm, pair, rfl, ⟨x, m, got⟩ | ⟨tx', more', sent⟩⟩ := later
          · exact ⟨nm, pair, rfl, .inl ⟨x, m, mem_toHostLog_tail got⟩⟩
          · exact ⟨nm, pair, rfl, .inr ⟨tx', more', mem_toHostLog_tail sent⟩⟩

/-- The local address of any reset that TCP owes is one that an active OPEN on TCP's record
names, or the destination of a unicast datagram that IP handed up (RFC 9293 3.10.7.1 and 3.9.2.3). -/
theorem TcpRel.owed_local_end
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {st : OwedState} (owed : owedState (project l) = some st)
    {q : QueuedReply} (inside : q ∈ st.replies ++ st.aborts.map Prod.snd) :
    let local_ := match q with | .reply a _ _ => a.destination | .conn source _ _ _ => source
    (∃ id, ∃ x ∈ subLog id (toHostLog (project l)), ∃ port remote t b route,
      x.opens = some (.active port remote) ∧
      x.ev = .entry (.user t (.openActive (some local_) b route))) ∨
    ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
      tcpDgDestination datagram.endpoints = local_ ∧
      datagram.delivery = .Unicast := by
  obtain ⟨_, base, -⟩ := rel.2
  obtain ⟨_, own, rows, -⟩ := base.witness
  have origin := (owedFrom_origin owed inside).resolve_left (by simp [OwedState.empty])
  cases q with
  | reply a r bs =>
    right
    obtain ⟨t, evMem | ⟨nm, evMem⟩ | evMem⟩ := origin
    · obtain ⟨idx, atLog⟩ := List.mem_iff_getElem?.mp evMem
      have rule := own.2.1 idx _ atLog
      obtain ⟨-, -, -, -, -, closedOk⟩ := rule
      have notBcast : a.s.facts.broadcastDestination = false := by
        unfold ClosedOk at closedOk
        split at closedOk
        · cases closedOk
        · rename_i no
          simp only [Bool.or_eq_true, discardsBroadcast, not_or] at no
          exact Bool.eq_false_iff.mpr no.1.2
      have crossed : .host (.segment a.source a.destination a.s) ∈ (project l).flatMap CallsEv.below :=
        segment_below.mpr ⟨_, evMem, List.mem_singleton_self _⟩
      rw [← base_below, rel.1.below] at crossed
      obtain ⟨number, datagram, memH, dst, deliv⟩ := datagram_of_segment crossed
      exact ⟨number, datagram, memH, dst, deliv notBcast⟩
    · obtain ⟨idx, atLog⟩ := List.mem_iff_getElem?.mp evMem
      have rule := own.2.1 idx _ atLog
      obtain ⟨-, -, -, _, dispatch, -⟩ := rule
      have notBcast : a.s.facts.broadcastDestination = false := by
        have quiet := dispatch.1
        simp only [discardsIngress, discardsBroadcast, Bool.or_eq_false_iff] at quiet
        exact quiet.1
      have crossed : .host (.segment a.source a.destination a.s) ∈ (project l).flatMap CallsEv.below :=
        segment_below.mpr ⟨_, evMem, List.mem_singleton_self _⟩
      rw [← base_below, rel.1.below] at crossed
      obtain ⟨number, datagram, memH, dst, deliv⟩ := datagram_of_segment crossed
      exact ⟨number, datagram, memH, dst, deliv notBcast⟩
    · obtain ⟨idx, atLog⟩ := List.mem_iff_getElem?.mp evMem
      have rule := own.2.1 idx _ atLog
      obtain ⟨-, -, -, quiet, -⟩ := rule
      have notBcast : a.s.facts.broadcastDestination = false := by
        simp only [discardsIngress, discardsBroadcast, Bool.or_eq_false_iff] at quiet
        exact quiet.1
      have crossed : .host (.segment a.source a.destination a.s) ∈ (project l).flatMap CallsEv.below :=
        segment_below.mpr ⟨_, evMem, List.mem_singleton_self _⟩
      rw [← base_below, rel.1.below] at crossed
      obtain ⟨number, datagram, memH, dst, deliv⟩ := datagram_of_segment crossed
      exact ⟨number, datagram, memH, dst, deliv notBcast⟩
  | conn src _ _ _ =>
    obtain ⟨nm, pair, rfl, ⟨x, m, got⟩ | ⟨tx', more', sent⟩⟩ := origin
    · exact .inr (unicast_of_received rel own (mem_subLog_of_entry got) rfl rfl)
    · have named : nm ∈ names (toHostLog (project l)) := mem_names_of_conn_mem sent
      have record := own.1 nm named
      obtain ⟨i, atSub⟩ := List.mem_iff_getElem?.mp (mem_subLog_of_entry sent)
      obtain ⟨c, inc, tag⟩ := record.tagAt atSub
      obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp (incAt_mem _ _ _ inc)
      have inOwn : Ev.entry (.sent tx' more') ∈ c.own :=
        own_of_incAt (by rw [← record.ownEvents, List.getElem?_map, atSub]; rfl) inc
      have samePair : pair = c.pair := tag.1 pair rfl
      dsimp only
      rw [samePair]
      refine (local_end_of_log rel own named (base.toRel.opened.first _)
        (rows.rows.listen_start_clean _ named) k c place (.inl fun none_ =>
          none_ (.sent tx') (List.mem_filterMap.mpr ⟨.sent tx' more',
            mem_entries (.inl rfl) (List.mem_append_right _ inOwn), rfl⟩) (.inl ⟨tx', rfl⟩))).imp_left ?_
      exact fun ⟨x, memX, rest⟩ => ⟨nm, x, memX, rest⟩

end TcpTop
