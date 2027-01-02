import TcpLayer.Lemmas.Cookie.NoRebuiltKeyless
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Late.HostCodeRead
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.RowKept.Kept
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Top.Calls.HeedsIcmp
import TcpLayer.Top.Calls.OpensOnce
import TcpLayer.Lemmas.Late.Scale
import TcpLayer.Lemmas.Cookie.NoRebuiltKeyless

/-! # A listener's connection stays half open in a call

Then it is the connection that it was (`stays_half_open`): the call brought one segment at most, and the wait for the ACK of our
SYN began before (`RetriesSince`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpRowKept TcpLayerLate TcpLayerTopDataReclaimCore

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)} {h h' : List LayerEv} {i : Usize} {old row : conn.Conn Bf Rn}
  {inc : Inc Msg} {now : Nat}

section Row

variable (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
  (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (state : row.incarnation.state = .SynReceived)
include rows active state

/-- The wait for the ACK of our SYN, on the row and on its log. -/
private theorem waits_since (y : UInt32) (since : Nat) :
    (earliestRtoPosition inc.agreed (entries inc.log) = some y ∧ ordinaryRtoStallSince inc.agreed (entries inc.log) y = some
        since) ↔
      y = UInt32.ofNat row.send.una.val ∧ ∃ f, RetriesSince row f ∧ f.val = since := by
  have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
  have wf := (rows.1.slot_wf i row active.1).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have synced := ((rows.2.records i row active.1).last inc active.2.2.1).1
  by_cases went : row.send.una.val < row.send.max.val
  · obtain ⟨first, stalled, -⟩ := synced.retrans_origin_sync four went
    rw [first]
    constructor
    · rintro ⟨is, clock⟩
      cases is
      exact ⟨rfl, _, ⟨.inr went, rfl⟩, Option.some.inj (stalled.symm.trans clock)⟩
    · rintro ⟨rfl, _, ⟨-, rfl⟩, rfl⟩
      exact ⟨rfl, stalled⟩
  · have at_ : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
    obtain ⟨put, none_⟩ := synced.handoff_sync four at_
    have idle : ∀ f, RetriesSince row f ↔ row.retrans.first_handoff = .Deferred ∧ row.retrans.retry_since = f :=
      fun f => and_congr_left' (or_iff_left went)
    simp only [idle]
    cases first : row.retrans.first_handoff with
    | None =>
      have := TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none active.2.2.2 four (by omega) at_
      unfold earliestRtoPosition
      simp [none_ first, show proj (entries inc.log) = inc.proto from rfl, this]
    | Deferred =>
      obtain ⟨o, origin, seq, time, position, -⟩ := put first
      unfold ordinaryRtoStallSince
      simp only [position, origin, Option.some.injEq, true_and]
      constructor
      · rintro ⟨rfl, clock⟩
        exact ⟨rfl, _, rfl, by simpa [seq, time] using clock⟩
      · rintro ⟨rfl, _, rfl, rfl⟩
        simp [seq, time]

end Row

/-- Two connections of the host with the same events up to `c₀`'s have the scale of the peer's first SYN. -/
private theorem same_scale {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {tl₁ tl₂ : List (Tagged Msg)} {xs ys : List (Inc Msg)} {s₁ s₂ : Inc Msg → Nat → List (Option Bool)} {h₁ h₂ : Inc Msg → Bool}
    {c₀ y : Inc Msg} (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁) (two : CodeRead cfgOf secret tolPpm tl₂ ys s₂ h₂)
    (old : c₀ ∈ xs) (inside : y ∈ ys) (ours : OurSynsWs c₀.proto) (first : TakesFirst c₀.agreed c₀.proto)
    (first' : TakesFirst y.agreed y.proto) (on : c₀.proto <+: y.proto) (seen : windowScaleSeen c₀.proto = true) :
    c₀.agreed.sndShift = y.agreed.sndShift := by
  obtain ⟨_, _, _, trace⟩ := one.reads.2.2.2.2.2.2.2.2 c₀ old
  obtain ⟨_, _, _, trace'⟩ := two.reads.2.2.2.2.2.2.2.2 y inside
  obtain ⟨more, grown⟩ := on
  have some_ : 0 < c₀.proto.length := List.length_pos_iff.mpr fun none_ => by
    simp [none_, windowScaleSeen, ourSyns, txs] at seen
  have allowed := Uniq.agreedOk_of_validTraceUntimed_prefix trace'.valid_trace (k := c₀.proto.length) some_ (by
    rw [show proj (entries y.log) = y.proto from rfl, ← grown]; simp)
  rw [show proj (entries y.log) = y.proto from rfl, ← grown, List.take_left' rfl] at allowed
  exact TcpLayerLetGo.TookScale.same (option := (·.headD 0)) trace.events_ok ours
      (agreedOk_of_validUntimed trace.valid_trace) allowed
    (.of_first trace.events_ok first fun _ _ => rfl)
    (.of_first trace.events_ok (fun r known => first' r (grown ▸ peerSyn_append known more)) fun _ _ => rfl) seen

section Call

variable {config₀ : TcpHostConfig} (rel : TcpTopInvPlus mem laws config₀ key cookieKey deviceMtu s l h)
  (rel' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h')
  (prior : SlotSome mem s i old) (slot : SlotSome mem s' i row) (same : row.generation = old.generation)
  (named : slotRecordId i row ∈ names (toHostLog l))
  (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config₀.receive_bytes deviceMtu)
    (tcpNamedConfigOf config.receive_bytes deviceMtu))
include rel rel' prior slot same named sizes

/-- **A listener's connection that stays half open** is the one that it was: no event of the call opens it, and it takes no SYN. -/
theorem stays_half_open (state₀ : old.incarnation.state = .SynReceived) (state : row.incarnation.state = .SynReceived)
    (passive : row.incarnation.opened = .Passive) (stays : Stays default row old)
    (call : QuietCall now (subLog (slotRecordId i row) (toHostLog es)))
    (heeds : cookieKey = none ∨ HeedsIcmp l (slotRecordId i row) old) :
    ∀ x ∈ subLog (slotRecordId i row) (toHostLog es), opens (slotRecordId i row) (.host (.conn (slotRecordId i row) x)) = false ∧
      ∀ rx more, x.ev = .entry (.received rx more) → rx.d.action = .process → rx.seg.isInitialSyn = false := by
  have here : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
  have record : subLog (slotRecordId i row) (toHostLog (l ++ es)) = subLog (slotRecordId i row) (toHostLog l) ++
      subLog (slotRecordId i row) (toHostLog es) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append]
  have named' := toHostLog_append l es ▸ TcpLayerTopFrameToListen.mem_names_append.mpr (.inl named)
  obtain ⟨_, reads₀, rows₀, -⟩ := rel.witness
  obtain ⟨_, reads, rows, -⟩ := rel'.witness
  obtain ⟨c₀, active₀, -⟩ := active_of_open rows₀.1 prior (by rw [show old.state = _ from state₀]; nofun)
  obtain ⟨c, active, -⟩ := active_of_open rows.1 slot (by rw [show row.state = _ from state]; nofun)
  obtain ⟨number, lasts⟩ := stays passive (.inr state)
  have known {s cs l i} {row : conn.Conn Bf Rn} {inc config} (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
      (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (state : row.incarnation.state = .SynReceived) :
      (peerSyn inc.proto).isSome = true :=
    TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ (active.2.2.2.phase_eq.trans (by
      unfold rowPhase; rw [show row.state = _ from state]))
  have one := sizes.own named ▸ CodeRead.of_host rel.only_logged rel.opened reads₀ rows₀.1 named
  have two := CodeRead.of_host rel'.only_logged rel'.opened reads rows.1 named'
  rw [record] at two
  have took : TookBefore _ _ := .of_still_open one two (still_open one two call (here ▸ active₀.2.2.1)
      active₀.2.2.2.not_ended (known active₀ rows₀.1 state₀) active.2.2.1 (known active rows.1 state)
      (begun_of_match active.2.2.2 active.2.1) ?_ ?_ ?_ ?_) (here ▸ active₀.2.2.1) (known active₀ rows₀.1 state₀)
  · exact fun x inside => ⟨took.unopened two x inside, fun _ _ => took.untaken two inside⟩
  · obtain ⟨-, -, -, -, -, timers, probes, -⟩ := active₀.2.2.2.no_pending_obl
    exact ⟨timers, probes⟩
  · intro began y since first clock
    obtain ⟨-, f, waits, rfl⟩ := (waits_since rows₀ active₀ state₀ y since).mp ⟨first, clock⟩
    have wait := (((lasts.waits.resolve_left id).resolve_left id) (.inr state)).resolve_left (by
      have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
      have four₀ : HasFourTuple old.state := by rw [show old.state = _ from state₀]; trivial
      have una : row.send.una.val = row.send.iss.val :=
        congrArg UScalar.val (((rows.1.rows i row slot).syn_una_iss_sync four).1 (.inr state))
      have una₀ : old.send.una.val = old.send.iss.val :=
        congrArg UScalar.val (((rows₀.1.rows i old prior).syn_una_iss_sync four₀).1 (.inr state₀))
      have iss : row.send.iss.val = old.send.iss.val := congrArg (·.2.1.val) number
      rintro (acked | acked)
      · have acked : old.send.una.val < row.send.una.val := acked
        omega
      · have acked : row.send.iss.val < row.send.una.val := acked
        omega)
    obtain ⟨first, clock⟩ := (waits_since rows active state _ f.val).mpr ⟨rfl, f, wait.2 f waits, rfl⟩
    exact began _ _ first clock
  · exact fun y inside => same_scale one two (here ▸ List.mem_of_getLast? active₀.2.2.1) inside active₀.2.2.2.our_syns_ws
      (rows₀.1.first_values _ (here ▸ named) _ (List.mem_of_getLast? active₀.2.2.1)) (rows.1.first_values _ named' y inside)
  · intro new t e last hard
    have four₀ : HasFourTuple old.incarnation.state := by rw [state₀]; trivial
    refine Bool.eq_false_iff.mpr fun flight => ?_
    have quotes := (inFlight_iff rows₀.1 active₀ four₀ e).mp flight
    refine heeds.elim (fun plain => ?_) fun heeds => heeds t e last hard quotes
    -- Without cookies the connection has sent nothing: the call sends nothing, and it is new in the call.
    have : NoCookieKey cookieKey := ⟨plain⟩
    have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
    have inside := List.mem_of_getLast? active.2.2.1
    have silent : ourSyns c.proto = [] := call.no_syn two inside new fun e there =>
      List.any_eq_false.mp (TcpLayerCookie.own_rebuilt_false_keyless reads named' inside) _ there rfl
    by_cases went : row.send.iss.val < row.send.max.val
    · exact nomatch (SendStream.iss_none_of_ourSyns_nil _ silent).symm.trans (active.2.2.2.snd_sync four went).1
    · have sent : old.send.max.val ≤ row.send.max.val := lasts.sent
      have iss : row.send.iss.val = old.send.iss.val := congrArg (·.2.1.val) number
      have : old.send.iss.val < old.send.max.val := quotes.1
      omega

end Call

end TcpTop
