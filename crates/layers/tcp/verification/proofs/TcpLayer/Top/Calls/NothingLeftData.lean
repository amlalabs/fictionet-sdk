import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Late.HoldInLog
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.Late.SameStamps
import TcpLayer.Lemmas.NothingLeft.Plans
import TcpLayer.Lemmas.NothingLeft.PutOff
import TcpLayer.Lemmas.NothingLeft.SameScale
import TcpLayer.Lemmas.NothingLeft.SameTerms
import TcpLayer.Lemmas.NothingLeft.Text
import TcpLayer.Lemmas.NothingLeft.TickSpent
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation

/-! # Before the host wakes, text that may go was put off, or has a named reason to stay -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft TcpLayerEcnEcho TcpLayerTopTimersTickSlot

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64} {t : Nat}

/-- One of the three rules of RFC 9293 3.8.6.2.1 lets queued text of a connection with nothing in flight go
with the window `window`: (1) a full segment fits, (2) all the text fits, (3) half the largest window fits. -/
def RuleLets (version : IpVersion) (inc : Inc Msg) (window : Nat) : Prop :=
  sendMssNow version inc.agreed inc.proto ≤ min (queued inc.agreed (entries inc.log)) window ∨
    queued inc.agreed (entries inc.log) ≤ window ∨
    (sndState inc.agreed inc.proto).maxWnd ≤ 2 * min (queued inc.agreed (entries inc.log)) window

/-- Why text that a rule lets go is still there and does not wait for the layer below. `now` is the time, and `d` the
log of the connection in the reading that is judged. -/
inductive TextLeft (now : Nat) (d : Inc Msg) : Prop where
  /-- An ACK too old to bring a window acknowledged all up to the highest right edge the peer ever offered.
  SND.WND is open, and RFC 7323 2.4 (3) lets no octet past that edge go. Native: `edge` of
  `sendable_unsent`. -/
  | olderAck {edge : UInt32} (highest : maxOfferedEdge d.agreed d.proto = some edge)
      (reached : lt32 (sndState d.agreed d.proto).una edge = false) : TextLeft now d
  /-- RFC 3168 6.1.2: after an ECN-Echo at a congestion window of one segment, new data waits for the
  retransmission timer. The log has the echo, no timer ran out since, and the timeout after it ends later than
  `now`. Native: `plan_ecn_hold`. -/
  | ecnHold (held : EchoHoldsUntil tcpEndpointConfig.rto d.agreed (entries d.log) ((now + 1 : Nat) : Rat)) :
      TextLeft now d
  /-- RFC 7323 5.4 (a): the timestamp clock "MUST tick at least once for each 2^31 bytes sent". One octet more at
  `now` would make 2^31 in this millisecond, and the clock ticks once a millisecond. Native: `ts_byte_room`. -/
  | stampLimit (stamps : d.agreed.tsOk = true)
      (full : 2 ^ 31 ≤ (((txs d.proto).filter (·.t = now)).map (·.seg.data.length)).sum + 1) :
      TextLeft now d

/-- At a time `t` before the wake, a connection that may send text at once, with every condition of the clause
`NothingLeft.connections` (nothing in flight, sending not held off by `sendHeld`, one of the three rules),
was put off by the layer below at the host's clock, or keeps the text for a reason of `TextLeft`. Of an option that
the peer's SYN has twice the reading takes the first value, as the host does (`took`; `option` gives the first).
`NothingLeft.connections` excuses text by the log alone: `stampLimit` is its `AwaitsTick`, and `ecnHold` gives its
`EcnHeld`: `EchoHoldsUntil` has the same echo and the same timeout, and no expiry after the echo. The run of
`left_at_rest.rs` reaches every reason of `TextLeft`, with no `prepare` between the last call and the wake. -/
theorem nothing_left_data_but_text_left (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (clock : s.clock.val ≤ t) (later : t < w.val)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) (open_ : established c.agreed (proj (entries log)) = true)
    (idle : (sndState c.agreed (proj (entries log))).una = (sndState c.agreed (proj (entries log))).nxt)
    {net : Network} (_on : network c.pair = some net) (free : ¬ sendHeld net c.agreed (proj (entries log)))
    {base : UInt32} {window : Nat}
    (offered : peerAckWindow c.agreed (proj (entries log)) = some (base, window))
    (text : 0 < queued c.agreed (entries log))
    (option : List Nat → Nat) (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest →
      (syn.mssValues ≠ [] → c.agreed.sendMss = flooredMss (option syn.mssValues)) ∧
      (syn.wsValues ≠ [] → c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true)))
    (rule : RuleLets net.version c window) : PutOff mem s nm ∨ TextLeft t c := by
  have opened : 0 < window := Nat.pos_of_ne_zero fun zero => free (.inl ⟨base, by rw [offered, zero]⟩)
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  rw [show proj (entries c.log) = c.proto from rfl] at live open_ idle free offered took
  obtain ⟨own, reads₀, plus, notBefore, due⟩ := inv.witness
  have rows := plus.rows
  have past : phase c.agreed c.proto ≠ .start := by
    rw [phase_synchronized_of_established open_]; exact nofun
  have tcb := holds_tcb live (.inl past)
  obtain ⟨i, row, inc₀, active, rfl, four, tcb₀, same, scale, sends, -⟩ :=
    TcpLayerLate.row_same_events inv.toRel reads₀ rows reads named member live tcb first
      fun syn rest is => (took syn rest is).2
  have state := sndState_same_shift scale
  have acked : (sndState c.agreed c.proto).synAcked = true := ((Bool.and_eq_true _ _).mp open_).2
  obtain ⟨net₀, on₀, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? active.2.2.1)
  obtain ⟨net₁, on₁, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 c member
  have count := queued_same trace₀.1 trace.1 trace₀.events_ok trace.events_ok (.inl same) sends acked idle
  have open₀ : established inc₀.agreed inc₀.proto = true := by
    unfold established at open_ ⊢; rwa [state, same]
  -- The host's own reading has the same ends and the same send MSS.
  obtain rfl : net₀ = net₁ := by
    have pair := same_pair inv.toRel reads₀ rows reads named active.2.2.1
      (TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live) active.2.2.2.not_ended live
      (by rw [phase_synchronized_of_established open₀]; exact nofun) past
    rw [pair, on₁] at on₀
    exact (Option.some.inj on₀).symm
  obtain ⟨syn, found⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp open₀).1
  obtain ⟨rest, syns⟩ := List.head?_eq_some_iff.mp (TcpLayerPeerFirstSyn.peerSyns_head trace₀.events_ok found)
  have ok₀ := TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace₀.valid_trace
  have ok : AgreedOk _ _ c.proto c.agreed := TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace.valid_trace
  have values := rows.first_values _ named inc₀ (List.mem_of_getLast? active.2.2.1)
  have events : ∀ pe ∈ withPrefix c.proto, EventOk _ _ c.agreed pe := trace.events_ok
  rw [← same] at ok idle offered took acked events open_
  have mss := same_sendMss ok₀ ok found (values syn found).1 fun m is => by
      obtain ⟨ms, all⟩ := List.head?_eq_some_iff.mp is
      rw [← first m ms, ← all]
      exact (took _ _ syns).1 (by rw [all]; exact List.cons_ne_nil _ _)
  rw [← state] at idle acked
  unfold peerAckWindow at offered
  rw [← state] at offered
  unfold RuleLets sendMssNow at rule
  rw [← same, ← state, ← count, ← mss, found, Option.isSome_some, ite_eq_left rfl] at rule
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
  | true =>
    obtain ⟨-, all, len⟩ := all_acked rows active four acked idle
    exact (TcpLayerLate.put_off_or_held inv.toRel run later reads₀ plus notBefore reads active named member live tcb
      tcb₀ same scale sends four (not_timeWait_of_text reads₀ rows notBefore active (len ▸ some₀)) all
      hold).imp_right .ecnHold
  | false =>
    obtain ⟨past, all, some_, may, edge⟩ := text_of_log reads₀ rows notBefore active four notSyn acked idle some₀
      offered opened rule
    by_cases shut : WindowShut row.send
    · obtain ⟨_, highest, reached⟩ := edge shut
      rw [state] at reached
      rw [maxOfferedEdge_same_shift scale] at highest
      rw [same] at highest reached
      exact .inr (.olderAck highest reached)
    rcases due.text_kept i row inc₀ active four past all some_ shut hold may with ready | full
    · exact .inl (owing_put_off rows inv.toRel.host_queue run later active.1 active.2.1 ready
        (plans_text (slotInv_of_invs inv.toRel.clock_inv inv.toRel.host_queue rows notBefore due active.1) four
          (not_timeWait_of_text reads₀ rows notBefore active some_) all some_))
    · refine (put_off_or_ahead rows inv.toRel.host_queue run later active.1 active.2.1).imp_right fun ahead => ?_
      have wake := notBefore.timers_wake_eq i row active.1
      have := full.wakes
      have spent := tick_spent active.2.2.2 four notSyn full
        ((inv.toRel.clock_inv.row_now_le i row active.1).trans clock) (by omega)
      exact .stampLimit (TcpLayerLate.stamps_in_every_reading events ok₀ ok active.2.2.2.our_syns_ws values
        open_ spent.1) (same ▸ spent.2)

end TcpTop
