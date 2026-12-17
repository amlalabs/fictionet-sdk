import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainCore

/-! # The calls of the plain lost step, kept

What `plain_unsent_core` leaves (`PlainOut`) from any host whose log is `L`:
the lost segment `unsentSeg` appended to the calls keeps `Kept` (given that
it is a lawful size refusal under every reading of `L`, `sized`), the host
log's lifecycle facts, and is on time at the call's clock. Used by the plain
step (`plain_unsent_step`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrameHost (active_after active_before other_id_ne names_after recordId_eq)
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

/-- `PathLimitOk` across one event that is a lawful size refusal under every
reading of the log before it. -/
theorem pathLimitOk_snoc_read {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {L : List (CallsEv Msg)} {x : CallsEv Msg}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg L cookies)
    (hx : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog L) cs cookies →
      sizeRefusalOk (cfgOf secret) cs (toHostLog L) x) :
    PathLimitOk cfgOf secret tolPpm cfg (L ++ [x]) cookies := by
  intro i y hi cs hr
  by_cases hlt : i < L.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i y hi cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    have atLen : i = L.length := by
      cases hk : i - L.length with
      | zero => omega
      | succ k => rw [hk] at hi; simp at hi
    subst atLen
    rw [Nat.sub_self] at hi
    obtain rfl : y = x := by simpa using hi.symm
    rw [List.take_left' rfl] at hr ⊢
    exact hx cs hr

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The lost segment that `plain_unsent_core` logs, appended to the calls of a
host holding `TcpTopInvPlus`: `Kept`, the host log's lifecycle facts, `At`
and `OnTime` at the call's clock. -/
theorem plain_out_calls
    {sX s'' : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    {cs cs' : Nat → List (Inc Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg} {tx : Tx} {more : SendMore} {nm : Nat}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (f : Nr) (reason : IpRefusal)
    (refusalRead : reason.below (Message := Msg) = (tcpRefusalOf f).below)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu sX L h)
    (sameId : slotRecordId at_ row = nm)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog L) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu sX cs L)
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sX s'' cs cs' L
      [.unsentSeg nm inc.pair tx more reason] sX.clock.val at_ row row' init inc inc2)
    (readsAfter : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (L ++ [.unsentSeg nm inc.pair tx more reason])) cs' (tcpCookieTags cookieKey))
    (rowsAfter : RowsInv mem laws config key cookieKey deviceMtu s'' cs'
      (L ++ [.unsentSeg nm inc.pair tx more reason]))
    (clockInvAfter : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s''
      (L ++ [.unsentSeg nm inc.pair tx more reason]))
    (queueAfter : HostQueueInv mem laws s'' (L ++ [.unsentSeg nm inc.pair tx more reason]))
    (live : row.state ≠ .Closed)
    (proto : inc2.proto = inc.proto ++ [.sent tx])
    (owns : ActiveRowOwns deviceMtu mem laws s'' (L ++ [.unsentSeg nm inc.pair tx more reason]) nm inc2)
    (htx : tx.t = sX.clock.val)
    (clockAfter : s''.clock.val ≤ sX.clock.val)
    (downOk : List.Forall₂ tcpReading.down
      (downs ([.down (.request hd.requested), .unsent f] : List LayerEv))
      ([CallsEv.unsentSeg nm inc.pair tx more reason].flatMap
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).down))
    (sized : ∀ cs₀, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
        tcpEndpointConfig (toHostLog L) cs₀ (tcpCookieTags cookieKey) →
      sizeRefusalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog L)
        (.unsentSeg nm inc.pair tx more reason))
    (hclk : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L now =
      sX.clock.val) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let ev : CallsEv Msg := .unsentSeg nm inc.pair tx more reason
    Kept r tcpReading (L ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) ∧
      NoWireClose (toHostLog (L ++ [ev])) ∧ NoRttClearLog (toHostLog (L ++ [ev])) ∧
      OpenFirstLog (toHostLog (L ++ [ev])) ∧
      r.At (r.clock L now) [ev] ∧ OnTime r L [ev] (r.clock L now) (r.clock L now) := by
  intro r ev
  subst sameId
  have rel' := H'.toRel
  have hci := rel'.clock_inv
  set t := sX.clock.val
  have hev_time : ∀ e ∈ ([ev] : List (CallsEv Msg)), e.time = some t := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact congrArg some htx
  have hnd' : NonDecreasing (L ++ [ev]) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hev_time
  obtain ⟨ost, host0, _⟩ := rel'.host_queue.owed_match
  have host' : owedState (L ++ [ev]) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    rfl
  obtain ⟨prs, hprs', _⟩ := queueAfter.pending_reports_match
  have pathOk : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      L (tcpCookieTags cookieKey) →
      PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (L ++ [ev]) (tcpCookieTags cookieKey) :=
    fun old => ⟨pathLimitOk_snoc_read old.1 sized, hostReceiveRefusedOk_append old.2 (by receive_quiet)⟩
  have hKept'' : Kept r tcpReading (L ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) := by
    have hhost2 : r.Allowed (L ++ [ev]) := by
      refine ⟨⟨cs', readsAfter⟩, ⟨ost, host'⟩, ⟨prs, hprs'⟩, hnd', ?_,
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
        pathOk rel'.kept.allowed.2.2.2.2.2.2⟩
      exact unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
        (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; exact fun hc => nomatch hc)
    refine TcpLayerTopDataKept.kept_step rel'.kept hhost2 ?_ ?_ ?_ downOk
    · simp [r, tcpHostForm, HostCalls.form, CallsEv.below, tookBelow, tcpReading, ev, refusalRead]
    · simp [r, tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, ev]
    · simp [r, ups, Machines.Calls.Ev.asUp, tcpHostForm, HostCalls.form, CallsEv.up, ev]
  have hnw'' : NoWireClose (toHostLog (L ++ [ev])) :=
    rel'.no_wire_close.appendCalls (NoWireClose.conn (fun _ hc => by cases hc))
  have hnw''_nrc : NoRttClearLog (toHostLog (L ++ [ev])) :=
    rel'.no_rtt_cleared.appendCalls (NoRttClearLog.conn (fun _ hc => by cases hc))
  have hof'' : OpenFirstLog (toHostLog (L ++ [ev])) :=
    rel'.open_first.appendCalls (NoActiveOpen.conn (fun _ _ _ _ hc => by cases hc))
  have hAt : r.At (r.clock L now) [ev] := by
    rw [hclk]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hev_time
  have hStep := step
  have hOnTime : OnTime r L [ev] (r.clock L now) (r.clock L now) := by
    rw [hclk]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step_path hci hR hRows clockInvAfter queueAfter
      readsAfter rowsAfter (le_refl t) clockAfter (active_before hStep live) hStep.cs_nm
      hStep.cs'_nm hStep.cs'_other (fun n named => (names_after hStep n).mp named)
      hStep.agreed_eq ?_
      (Or.inl ⟨⟨[.sent tx], proto,
        (fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc),
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact htx)⟩, owns⟩)
      (fun e he _ _ heq => by obtain rfl := List.mem_singleton.mp he; nomatch heq)
      pathOk
    intro j r0 cur hact
    rcases active_after hStep hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨[.sent tx], proto,
        fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc⟩,
        recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  exact ⟨hKept'', hnw'', hnw''_nrc, hof'', hAt, hOnTime⟩

end TcpLayerTopAssemblyDischarges
