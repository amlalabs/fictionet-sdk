import RfcFormTcpUniqAnswers
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.Scale
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Lemmas.NothingLeft.PutOff
import TcpLayer.Lemmas.NothingLeft.SameScale
import TcpLayer.Lemmas.NothingLeft.SameTerms
import TcpLayer.Lemmas.NothingLeft.Text
import TcpLayer.Lemmas.NothingLeft.TickSpent

/-! # Once the host has no segment left, text that may go was put off, or has a named reason to stay -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle}

/-- One of the three rules of RFC 9293 3.8.6.2.1 lets queued text of a connection with nothing in flight go
with the window `window`: (1) a full segment fits, (2) all the text fits, (3) half the largest window fits. -/
def RuleLets (version : IpVersion) (inc : Inc Msg) (window : Nat) : Prop :=
  sendMssNow version inc.agreed inc.proto ≤ min (queued inc.agreed (entries inc.log)) window ∨
    queued inc.agreed (entries inc.log) ≤ window ∨
    (sndState inc.agreed inc.proto).maxWnd ≤ 2 * min (queued inc.agreed (entries inc.log)) window

/-- Why text that a rule lets go is still there and does not wait for the layer below. `s` is the host, `nm` the
connection, `now` the time, and `d` the last log of the connection in the host's own reading `ds`. -/
inductive TextLeft (s : Tcp M Bf Rn Rw Ow) (mem : memory.Memory M Bf Rn Rw Ow) (now nm : Nat)
    (d : Inc Msg) : Prop where
  /-- An ACK too old to bring a window acknowledged all up to the highest right edge the peer ever offered.
  SND.WND is open, and RFC 7323 2.4 (3) lets no octet past that edge go. Native: `edge` of
  `sendable_unsent`. -/
  | olderAck {edge : UInt32} (highest : maxOfferedEdge d.agreed d.proto = some edge)
      (reached : lt32 (sndState d.agreed d.proto).una edge = false) : TextLeft s mem now nm d
  /-- RFC 3168 6.1.2: after an ECN-Echo at a congestion window of one segment, new data waits for the
  retransmission timer. Native: `plan_ecn_hold`. Only the host's field shows it here: the row's
  clauses go from an echo in the log to `timer_hold` (`ecn_sync`), and none goes back. -/
  | ecnHold (i : Usize) (row : conn.Conn Bf Rn) (at_ : SlotSome mem s i row) (is : slotRecordId i row = nm)
      (hold : row.ecn.timer_hold = true) : TextLeft s mem now nm d
  /-- RFC 7323 5.4 (a): the timestamp clock "MUST tick at least once for each 2^31 bytes sent". One octet more at
  `now` would make 2^31 in this millisecond, and the clock ticks once a millisecond. Native: `ts_byte_room`. -/
  | stampLimit (stamps : d.agreed.tsOk = true)
      (full : 2 ^ 31 ≤ (((txs d.proto).filter (·.t = now)).map (·.seg.data.length)).sum + 1) :
      TextLeft s mem now nm d

/-- After a quiet `prepare`, a connection that may send text at once, with every condition of the clause
`NothingLeft.connections` (nothing in flight, sending not held off by `sendHeld`, one of the three rules),
waits for the layer below, or keeps the text for a reason of `TextLeft`. Of an option that the peer's SYN has
twice the reading takes the first value, as the host does (`took`; `option` gives the first).
`NothingLeft.connections` is stronger: it has no such reasons. It is not proved, for the code keeps to the rules
that `TextLeft` names, and the runs of `nothing_left_data.rs` reach every one of them. -/
theorem nothing_left_data_but_text_left (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (open_ : established inc.agreed inc.proto = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    {net : Network} (_on : network inc.pair = some net) (free : ¬ sendHeld net inc.agreed inc.proto)
    {base : UInt32} {window : Nat}
    (offered : peerAckWindow inc.agreed inc.proto = some (base, window))
    (text : 0 < queued inc.agreed (entries inc.log))
    (option : List Nat → Nat) (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns inc.proto = syn :: rest →
      (syn.mssValues ≠ [] → inc.agreed.sendMss = flooredMss (option syn.mssValues)) ∧
      (syn.wsValues ≠ [] → inc.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (inc.agreed.sndShift = 0 ∧ (ourSyns inc.proto).any (·.wsValues.isEmpty) = true)))
    (rule : RuleLets net.version inc window) :
    (Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es)) ∨
    ∃ ds d, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project (l ++ es))) ds (tcpCookieTags cookieKey) ∧ (ds nm).getLast? = some d ∧
      TextLeft s' mem ((tcpForm config key cookieKey deviceMtu).clock l now) nm d := by
  rw [clock_of_rel rel]
  have opened : 0 < window := Nat.pos_of_ne_zero fun zero => free (.inl ⟨base, by rw [offered, zero]⟩)
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨own, reads₀, rows, notBefore, due⟩ := inv'.toRel.witness
  have past : phase inc.agreed inc.proto ≠ .start := by
    rw [phase_synchronized_of_established open_]; exact nofun
  obtain ⟨i, row, inc₀, active, rfl, four, proto, sends, closes⟩ :=
    row_of_open inv'.toRel reads₀ rows reads named member live (holds_tcb live (.inl past))
  suffices found : (Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred (max s.clock.val (callTime now)) (slotRecordId i row) ∈ project (l ++ es)) ∨
      TextLeft s' mem (max s.clock.val (callTime now)) (slotRecordId i row) inc₀ from
    found.imp_right fun why => ⟨own, inc₀, reads₀, active.2.2.1, why⟩
  have open₀ : established inc₀.agreed inc₀.proto = true := (Uniq.established_eq _ _ proto).trans open_
  obtain ⟨-, una, nxt, syn⟩ := Uniq.sndState_core_eq inc₀.agreed inc.agreed proto
  have acked : (sndState inc.agreed inc.proto).synAcked = true := ((Bool.and_eq_true _ _).mp open_).2
  have acked₀ := syn.trans acked
  have idle₀ := una.trans (idle.trans nxt.symm)
  obtain ⟨net₀, on₀, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? active.2.2.1)
  obtain ⟨net₁, on₁, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc member
  have offset := (Uniq.saysSame_of_protoRel trace₀.valid_trace trace.valid_trace proto
    (rows.all_syns_ws _ named inc₀ (List.mem_of_getLast? active.2.2.1))).acked
  have count : queued inc₀.agreed (entries inc₀.log) = queued inc.agreed (entries inc.log) := by
    have here := all_sent_is_acked trace₀.1 trace₀.events_ok acked₀ idle₀
    have there := all_sent_is_acked trace.1 trace.events_ok acked idle
    have fins : ourFinSeq (proj (entries inc₀.log)) = ourFinSeq (proj (entries inc.log)) :=
      Uniq.ourFinSeq_protoRel proto
    rw [fins] at here
    unfold queued written
    rw [sends]
    omega
  -- The host's own reading has the same send MSS and, where scaling is in force, the same shift.
  obtain rfl : net₀ = net₁ := by
    have pair := same_pair inv'.toRel reads₀ rows reads named active.2.2.1
      (TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live) active.2.2.2.not_ended live
      (by rw [phase_synchronized_of_established open₀]; exact nofun) past
    rw [pair, on₁] at on₀
    exact (Option.some.inj on₀).symm
  have ok₀ := TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace₀.valid_trace
  have ok := agreedOk_protoRel proto (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace.valid_trace)
  obtain ⟨syn, found⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp open₀).1
  obtain ⟨rest, syns⟩ := List.head?_eq_some_iff.mp (TcpLayerPeerFirstSyn.peerSyns_head trace₀.events_ok found)
  rw [← Uniq.peerSyns_protoRel proto, ← Uniq.ourSyns_protoRel proto] at took
  have firsts := rows.first_values _ named inc₀ (List.mem_of_getLast? active.2.2.1)
  have mss := same_sendMss ok₀ ok found (firsts syn found).1 fun m is => by
    obtain ⟨ms, all⟩ := List.head?_eq_some_iff.mp is
    rw [← first m ms, ← all]
    exact (took _ _ syns).1 (by rw [all]; exact List.cons_ne_nil _ _)
  have scale := TookScale.same trace₀.events_ok active.2.2.2.our_syns_ws ok₀ ok
    (.of_first trace₀.events_ok firsts first) fun syn rest is => (took syn rest is).2
  have state : sndState inc₀.agreed inc₀.proto = sndState inc.agreed inc.proto :=
    sndState_same_scale rfl scale trace₀.events_ok proto acked
  have seen : peerAckWindow inc₀.agreed inc₀.proto = some (base, window) := by
    unfold peerAckWindow at offered ⊢
    rw [state]; exact offered
  unfold RuleLets sendMssNow at rule
  rw [← state, ← count, ← mss, ← Uniq.peerSyn_isSome_protoRel proto, found, Option.isSome_some, ite_eq_left rfl] at rule
  have notSyn : row.state ≠ .SynSent := fun syn => by
    have at_ := active.2.2.2.phase_eq
    rw [phase_synchronized_of_established open₀] at at_
    unfold rowPhase at at_
    rw [syn] at at_
    revert at_
    dsimp only
    split <;> exact nofun
  have some₀ : 0 < queued inc₀.agreed (entries inc₀.log) := by rw [count]; exact text
  cases hold : row.ecn.timer_hold with
  | true => exact .inr (.ecnHold i row active.1 rfl hold)
  | false =>
    obtain ⟨past, all, some_, may, edge⟩ := text_of_log reads₀ rows notBefore active four notSyn acked₀ idle₀ some₀
      seen opened rule
    by_cases shut : WindowShut row.send
    · obtain ⟨_, highest, reached⟩ := edge shut
      exact .inr (.olderAck highest reached)
    rcases due.text_kept i row inc₀ active four past all some_ shut hold may with ready | full
    · exact .inl (owing_row_put_off inv.toRel none_ inv'.toRel.host_queue active.1 active.2.1 ready)
    · by_cases put : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
      · obtain ⟨-, later, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now inv.toRel none_ i row active.1
          fun deferred => deferred.2 put
        have wake := notBefore.timers_wake_eq i row active.1
        have far := inv.toRel.clock_inv.clock_lt_far
        have call := TcpLayerStepClock.callTime_lt_far now
        have later := later (by omega)
        change max s.clock.val (callTime now) < row.timers.wake.val at later
        have := full.wakes
        have spent := tick_spent active.2.2.2 four notSyn full
          ((inv'.toRel.clock_inv.row_now_le i row active.1).trans (clock_le_of_none inv.toRel none_)) (by omega)
        exact .inr (.stampLimit spent.1 spent.2)
      · exact .inl (owing_row_put_off inv.toRel none_ inv'.toRel.host_queue active.1 active.2.1 (.inr put))

end TcpTop
