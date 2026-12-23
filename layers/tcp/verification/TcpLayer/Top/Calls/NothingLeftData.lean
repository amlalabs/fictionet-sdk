import RfcFormTcpUniqAnswers
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Lemmas.NothingLeft.PutOff
import TcpLayer.Lemmas.NothingLeft.SameScale
import TcpLayer.Lemmas.NothingLeft.Text

/-! # Once the host has no segment left, text that may go was put off, or has a named reason to stay -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft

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

/-- Why text that a rule lets go, by the reading `inc` of the log, is still there and does not wait for the
layer below. `s` is the host, `nm` the connection, `now` the time, and `d` the last log of the connection in
the reading `ds` that takes the options of the peer as the host does. -/
inductive TextLeft (version : IpVersion) (s : Tcp M Bf Rn Rw Ow) (mem : memory.Memory M Bf Rn Rw Ow) (now nm : Nat)
    (inc d : Inc Msg) : Prop where
  /-- The peer gave two values for Window Scale or MSS in its SYNs, the RFCs leave open which one counts, and
  by the one the host takes no rule lets the text go. Native: `agreed.send_shift` and `agreed.send_mss`. -/
  | otherTerms (other : ¬ (d.agreed.sndShift = inc.agreed.sndShift ∧ d.agreed.sendMss = inc.agreed.sendMss))
      (kept : ¬ ∃ base window, peerAckWindow d.agreed d.proto = some (base, window) ∧ 0 < window ∧
        RuleLets version d window) :
      TextLeft version s mem now nm inc d
  /-- An ACK that brought no newer window took what it acknowledged off the window in use, and with that
  window, which may be zero, no rule lets the text go. Native: `take_window`. -/
  | olderAck {base : UInt32} {window : Nat} (used : effectiveWindow d.agreed d.proto = some (base, window))
      (kept : ¬ (0 < window ∧ RuleLets version d window)) : TextLeft version s mem now nm inc d
  /-- RFC 3168 6.1.2: after an ECN-Echo at a congestion window of one segment, new data waits for the
  retransmission timer. Native: `plan_ecn_hold`. Only the host's field shows it here: the row's
  clauses go from an echo in the log to `timer_hold` (`ecn_sync`), and none goes back. -/
  | ecnHold (i : Usize) (row : conn.Conn Bf Rn) (at_ : SlotSome mem s i row) (is : slotRecordId i row = nm)
      (hold : row.ecn.timer_hold = true) : TextLeft version s mem now nm inc d
  /-- RFC 7323 5.4: with Timestamps, fewer than 2^31 octets go in one millisecond, and the host has
  sent 2^31 - 1 at `now`. Native: `ts_byte_room`. Only the host's count shows it here: `ts_sync` bounds the
  octets of the log by the count, and no clause bounds the count by the log. -/
  | stampLimit (i : Usize) (row : conn.Conn Bf Rn) (at_ : SlotSome mem s i row) (is : slotRecordId i row = nm)
      (stamps : row.agreed.stamps = .On) (full : 2147483647 ≤ row.send_cold.ts_bytes.val)
      (current : now ≤ row.send_cold.ts_bytes_at.val) : TextLeft version s mem now nm inc d

/-- After a quiet `prepare`, a connection that may send text at once, with every condition of the clause
`NothingLeft.connections` (nothing in flight, sending not held off by `sendHeld`, one of the three rules),
waits for the layer below, or keeps the text for a reason of `TextLeft`. `NothingLeft.connections` is stronger: it
has no such reasons. It is not proved, for the code keeps to the rules that `TextLeft` names, and the runs of
`nothing_left_data.rs` reach every reason. -/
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
    (rule : RuleLets net.version inc window) :
    (Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es)) ∨
    ∃ ds d, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project (l ++ es))) ds (tcpCookieTags cookieKey) ∧ (ds nm).getLast? = some d ∧
      TextLeft net.version s' mem ((tcpForm config key cookieKey deviceMtu).clock l now) nm inc d := by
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
      TextLeft net.version s' mem (max s.clock.val (callTime now)) (slotRecordId i row) inc inc₀ from
    found.imp_right fun why => ⟨own, inc₀, reads₀, active.2.2.1, why⟩
  have open₀ : established inc₀.agreed inc₀.proto = true := (Uniq.established_eq _ _ proto).trans open_
  obtain ⟨-, una, nxt, syn⟩ := Uniq.sndState_core_eq inc₀.agreed inc.agreed proto
  have acked : (sndState inc.agreed inc.proto).synAcked = true := ((Bool.and_eq_true _ _).mp open_).2
  have acked₀ := syn.trans acked
  have idle₀ := una.trans (idle.trans nxt.symm)
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? active.2.2.1)
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc member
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
  by_cases rule₀ : ∃ base window, peerAckWindow inc₀.agreed inc₀.proto = some (base, window) ∧
      0 < window ∧ RuleLets net.version inc₀ window
  case neg =>
    refine .inr (.otherTerms (fun terms => rule₀ ⟨base, window, ?_, opened, ?_⟩) rule₀)
    all_goals have state : sndState inc₀.agreed inc₀.proto = sndState inc.agreed inc.proto :=
      sndState_same_scale rfl terms.1 trace₀.events_ok proto acked
    · unfold peerAckWindow at offered ⊢
      rw [state]; exact offered
    · unfold RuleLets sendMssNow at rule ⊢
      rw [state, count, terms.2, Uniq.peerSyn_isSome_protoRel proto]; exact rule
  obtain ⟨from_, _, given, -, -⟩ := rule₀
  obtain ⟨used, seen⟩ : ∃ used, effectiveWindow inc₀.agreed inc₀.proto = some (from_, used) := by
    unfold peerAckWindow at given
    obtain ⟨w, set_, is⟩ := Option.map_eq_some_iff.mp given
    unfold effectiveWindow
    dsimp only
    rw [set_]
    exact ⟨_, congrArg (fun at_ => some (at_, _)) (congrArg Prod.fst is)⟩
  by_cases lets : 0 < used ∧ RuleLets net.version inc₀ used
  case neg => exact .inr (.olderAck seen lets)
  have mss : sendMssNow net.version inc₀.agreed inc₀.proto = inc₀.agreed.sendMss := by
    unfold sendMssNow
    rw [((Bool.and_eq_true _ _).mp open₀).1, ite_eq_left rfl]
  have notSyn : row.state ≠ .SynSent := fun syn => by
    have at_ := active.2.2.2.phase_eq
    rw [phase_synchronized_of_established open₀] at at_
    unfold rowPhase at at_
    rw [syn] at at_
    revert at_
    dsimp only
    split <;> exact nofun
  have some₀ : 0 < queued inc₀.agreed (entries inc₀.log) := by rw [count]; exact text
  obtain ⟨room, lets⟩ := lets
  unfold RuleLets at lets
  rw [mss] at lets
  cases hold : row.ecn.timer_hold with
  | true => exact .inr (.ecnHold i row active.1 rfl hold)
  | false =>
    obtain ⟨past, all, some_, wide, may⟩ := text_of_log reads₀ rows notBefore active four notSyn acked₀ idle₀ some₀
      seen lets
    rcases due.text_kept i row inc₀ active four past all some_ (by rw [wide]; exact room) hold may with ready | full
    · exact .inl (owing_row_put_off inv.toRel none_ inv'.toRel.host_queue active.1 active.2.1 ready)
    · by_cases put : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
      · obtain ⟨-, later, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now inv.toRel none_ i row active.1
          fun deferred => deferred.2 put
        have wake := notBefore.timers_wake_eq i row active.1
        have far := inv.toRel.clock_inv.clock_lt_far
        have call := TcpLayerStepClock.callTime_lt_far now
        have later := later (by omega)
        have := full.wakes
        exact .inr (.stampLimit i row active.1 rfl full.stamps full.full (by
          change max s.clock.val (callTime now) < row.timers.wake.val at later
          omega))
      · exact .inl (owing_row_put_off inv.toRel none_ inv'.toRel.host_queue active.1 active.2.1 (.inr put))

end TcpTop
