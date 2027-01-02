import StackProofs.Top.Glue.PollPublicPollJoinStackDrain
import LinkLayer.Top.FrameLength
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Effect.Tx.FrameLen
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Top.Glue.PollEgressKept
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollEgress
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall
import StackProofs.Top.Glue.PollPublicPollJoinEgress
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollTcpStepNumbers
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # What an egress loop asked the device room for

Each ask for more than 310 octets is for a frame around a unit that IP, TCP or UDP had ready at a state of the
loop. 310 octets are the 14 of Ethernet, at most 40 of IP and 256 of a transport. A frame of Link's own is shorter.

The loop runs over the recording device, so the asks are read off its list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop StackDriven.Prepare

set_option autoImplicit false

namespace StackGlue.Poll

/-- One point of an egress loop, its state and its model, of a call that began in `start` at `m₀`: every frame
that came since is one of `read`, and every row of TCP has the generation it had. It says nothing of the marks. -/
structure LoopPoint (p : PublicProfile) (start : p.State) (m₀ : PublicModel p) (read : List (List U8))
    (s : p.State) (m : PublicModel p) : Prop where
  synced : PublicSynced p s m
  seen : ∃ seen T,
    PublicPollSeen p start s m₀ (fun events => ∀ frame, .received frame ∈ events → frame.val ∈ read) m seen T True
  rows : TcpLayerTopJoin.HoldersKept p.tcp.fictionet_layer_tcpmemoryMemoryInst start.sockets.tcp.host s.sockets.tcp.host

section Cursor

variable {p : PublicProfile} {start s s' : p.State} {m₀ m : PublicModel p} {read : List (List U8)}

theorem LoopPoint.reached (cur : LoopPoint p start m₀ read s m) : PublicReached p s m :=
  let ⟨_, _, seen⟩ := cur.seen; seen.there

theorem LoopPoint.ran {device : List (PublicDeviceEvent p.D) → Prop} {extra : PublicModel p → Prop} {told : Prop}
    (cur : LoopPoint p start m₀ read s m) (ran : PublicPollRan p s s' m device extra (told := told))
    (quiet : ∀ events, device events → ∀ frame, .received frame ∉ events)
    (synced : ∀ next, next.base = m.base → extra next → PublicSynced p s' next)
    (rows : TcpLayerTopJoin.HoldersKept p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host
      s'.sockets.tcp.host) :
    ∃ next, LoopPoint p start m₀ read s' next ∧ extra next := by
  obtain ⟨_, _, before⟩ := cur.seen
  obtain ⟨next, seen, follows, sent, frames, bypass, short, over, limit, still, timed, there, more⟩ := ran
  exact ⟨next, ⟨synced next follows.base more, ⟨_, _, before.trans
    ⟨follows, sent, frames, bypass, short, over, limit, still.tells fun _ => trivial, timed, there⟩
    (fun _ _ old new frame here =>
      (List.mem_append.mp here).elim (old frame) fun here => (quiet _ new frame here).elim) .inr⟩,
    cur.rows.trans rows⟩, more⟩

private theorem sent_no_frame {now : fictionet_core.Time} (events : List (PublicDeviceEvent p.D))
    (sent : PublicDeviceSent p now s s' events) (frame : Slice U8) : .received frame ∉ events := by
  obtain ⟨_, _, rfl⟩ := sent
  exact fun here => nomatch (List.mem_map.mp here).choose_spec.2

end Cursor

/-- What the call asked room of `len` octets for. A long frame holds a unit ready at a point of the loop. -/
inductive AskedFor (p : PublicProfile) (start : p.State) (m₀ : PublicModel p) (read : List (List U8))
    (len : Nat) : Prop where
  | short (most : len ≤ 310)
  | ip {s m unit after} (point : LoopPoint p start m₀ read s m)
      (ready : (ipTakes p.ip).LayerInst.prepare s.ifaceState.stack.ip s.ifaceState.stack.last_now =
        ok (some unit, after)) (long : 296 < unit.len.val)
  | tcp {s m unit after} (point : LoopPoint p start m₀ read s m)
      (ready : (StackHeadlineJoin.tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare
        s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some unit, after)) (long : 256 < unit.len.val)
  | udp {s m unit after} (point : LoopPoint p start m₀ read s m)
      (ready : (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare
        s.sockets.udp.udp s.ifaceState.stack.last_now = ok (some unit, after))

/-- Every ask in the list. -/
def AllAskedFor (p : PublicProfile) (start : p.State) (m₀ : PublicModel p) (read : List (List U8))
    {D : Type} (entries : List (PublicDeviceEntry D)) : Prop :=
  ∀ ask ∈ PublicDeviceEntry.asks entries, AskedFor p start m₀ read ask.2.val

theorem AllAskedFor.add {p : PublicProfile} {start : p.State} {m₀ : PublicModel p} {read : List (List U8)} {D : Type}
    {old new : List (PublicDeviceEntry D)} {now : fictionet_core.Time} {len : Usize} (before : AllAskedFor p start m₀ read old)
    (one : AskedFor p start m₀ read len.val)
    (added : PublicDeviceEntry.asks new = PublicDeviceEntry.asks old ++ [(now, len)]) :
    AllAskedFor p start m₀ read new := fun ask here => by
  rw [added] at here
  rcases List.mem_append.mp here with here | here
  · exact before ask here
  · obtain rfl := List.mem_singleton.mp here; exact one

section Asks

variable {D : Type} {driver : device.Device D} {now : fictionet_core.Time} {len : Usize}
  {dev dev' : D × List (PublicDeviceEntry D)}

private theorem asks_append (a b : List (PublicDeviceEntry D)) :
    PublicDeviceEntry.asks (a ++ b) = PublicDeviceEntry.asks a ++ PublicDeviceEntry.asks b := List.filterMap_append ..

/-- One ask, whatever the device gets back. -/
private theorem asks_of_lent {loan : Option (Slice U8)} {back : Option (Slice U8) → D × List (PublicDeviceEntry D)}
    (lent : iface.egress.lent (recordingDevice driver) dev now len = ok (loan, back)) (given : Option (Slice U8)) :
    PublicDeviceEntry.asks (back given).2 = PublicDeviceEntry.asks dev.2 ++ [(now, len)] := by
  cases transmit_receipt_of_lent lent with
  | denied asked | granted asked =>
    unfold recordingDevice at asked
    obtain ⟨⟨_, _⟩, _, asked⟩ := Library.bind_ok_inv asked
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj asked
    exact asks_append ..

private theorem asks_of_send (sent : (recordingDevice driver).send dev = ok dev') :
    PublicDeviceEntry.asks dev'.2 = PublicDeviceEntry.asks dev.2 := by
  unfold recordingDevice at sent
  obtain ⟨_, _, sent⟩ := Library.bind_ok_inv sent
  cases Library.ok_inj sent
  exact (asks_append ..).trans (List.append_nil _)

end Asks

section Steps

variable {p : PublicProfile} {start before : p.recording.State} {m₀ m : PublicModel p.recording} {read : List (List U8)}
  {now : fictionet_core.Time} {went : iface.Went}

/-- An IP header has at most 40 octets. -/
private theorem ip_header_short {s : stackOn! p.link p.ip} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {header : layer.Header (fictionet_interface_packets.Frame U32)}
    (ran : tx.Stack.tx_ip_header p.link.mem p.ip.mem s request = ok (.Now header)) : header.len.val ≤ 40 := by
  obtain ⟨_, headed⟩ := StackGlue.tx_ip_header_now_inv ran
  obtain ⟨_, ready, same⟩ := Library.bind_ok_inv headed
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj same
  exact (IpLayerPads.header_shape _ s.ip request header ready).1

private theorem lower_step_asked {stack : stackOn! p.link p.ip} {dev : p.recording.D}
    (at_ : ∃ m, LoopPoint p.recording start m₀ read before m ∧ AllAskedFor p.recording start m₀ read before.dev.2)
    (settled : InsideSettled before.ifaceState.stack)
    (step : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.recording.driver before.ifaceState.stack now before.dev =
      ok (went, stack, dev)) :
    ∃ m, LoopPoint p.recording start m₀ read ⟨{ before.ifaceState with stack }, dev, before.sockets⟩ m ∧
      AllAskedFor p.recording start m₀ read dev.2 := by
  obtain ⟨m, cur, asks⟩ := at_
  obtain ⟨next, cur', -⟩ := cur.ran ((public_poll_step_laws p.recording).lowerStep step settled m cur.reached) sent_no_frame
    (fun _ base _ => by unfold PublicSynced; rw [base]; exact cur.synced) (.refl _)
  refine ⟨next, cur', ?_⟩
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, _⟩, prepared, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases plan with
  | none => cases Library.ok_inj step; exact asks
  | some plan =>
    have ready := cur.reached.lower.ready
    have called := cur.reached.lower.called
    obtain ⟨⟨_, _, source⟩, -⟩ :=
      coldWildcardLowerPrepared_of_run ⟨ready.linkDue, ready.linkClock, ready.ipClock⟩ prepared
    have link {l l' : p.link.State} {hd : layer.Header fictionet_interface_frames.Device} {t : U64}
        (called : LinkCalled .DEFAULT False l) (made : p.link.takes.LayerInst.prepare l t = ok (some hd, l')) :
        AskedFor p.recording start m₀ read hd.len.val := .short (by have := (prepare_length called made).1; omega)
    have asked : AskedFor p.recording start m₀ read
        (match plan with | .Link plan => plan.frame_len | .Ip plan => plan.frame_len).val := by
      generalize planned : some plan = found at source
      cases source with
      | idle => cases planned
      | link made => cases planned; exact link called made
      | @ip _ unit hd total _ made headed size =>
        cases planned
        have framed :
            (if total < hd.least then hd.least else total).val = max (hd.len.val + unit.len.val) hd.least.val := by
          split <;> scalar_tac
        change AskedFor _ _ _ _ (if total < hd.least then hd.least else total).val
        rw [framed]
        by_cases long : 310 < max (hd.len.val + unit.len.val) hd.least.val
        · exact .ip cur made (long_frame_long_unit headed long)
        · exact .short (by omega)
      | @refused _ _ _ _ _ next idle _ never _ again =>
        cases next with
        | none => cases planned
        | some _ => cases planned; exact link ((called.prepare idle).header never) again
      | @deferred _ _ _ _ _ _ _ next idle _ later wanted again =>
        cases next with
        | none => cases planned
        | some _ =>
          cases planned
          have headed := (called.prepare idle).header later
          exact link (wanted.elim headed.want_retry (·.1 ▸ headed)) again
    unfold iface.egress.InterfaceOf.lower_send at step
    dsimp only at step
    rw [StackEffect.Tx.frame_len_eq, Std.bind_ok] at step
    obtain ⟨⟨loan, _⟩, lent, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases loan with
    | none => cases Library.ok_inj step; exact asks.add asked (asks_of_lent lent _)
    | some _ =>
      obtain ⟨⟨_, _⟩, _, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      obtain ⟨_, sent, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      exact asks.add asked ((asks_of_send sent).trans (asks_of_lent lent _))

private theorem bare_length {header unit total : Usize} (size : header + unit = ok total) (long : 310 < total.val)
    (short : header.val ≤ 40) : 256 < unit.val := by
  have whole := UScalar.add_equiv header unit
  rw [size] at whole
  have whole := whole.2.1
  scalar_tac

/-- Where a transport may go next. -/
private abbrev AtTurn (start : p.recording.State) (m₀ : PublicModel p.recording) (read : List (List U8))
    (s : p.recording.State) : Prop :=
  ∃ m, LoopPoint p.recording start m₀ read s m ∧ PublicTurnReady p.recording s m ∧
    AllAskedFor p.recording start m₀ read s.dev.2

private theorem tcp_step_notes {isIp : Bool} {after : p.recording.State} (at_ : AtTurn start m₀ read before)
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.recording.driver p.tcp p.udp before.ifaceState now before.dev
      before.sockets = ok (went, after.toTuple)) : AtTurn start m₀ read after := by
  obtain ⟨m, cur, ready, asks⟩ := at_
  obtain ⟨next, cur', ⟨-, ready'⟩, -⟩ := cur.ran
    ((public_poll_step_laws p.recording).tcpStep medium step m cur.reached cur.synced ready) sent_no_frame
    (fun _ _ more => more.1.1)
    (((tcp_step_polled p.storage.tcpLayer.rows step).tcp cur.reached.lower.maxTime).numbers p.storage.tcpLayer).holders
  refine ⟨next, cur', ready', ?_⟩
  obtain ⟨_, _, _⟩ := after
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases StackEffect.Tx.PrepareTcpIp.of_run prepared with
    | @emit _ _ _ total offered headed size =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      have one : AskedFor p.recording start m₀ read total.val := by
        by_cases long : 310 < total.val
        · exact .tcp cur offered (bare_length size long (ip_header_short headed))
        · exact .short (by omega)
      cases StackEffect.Tx.SendTcpIp.of_run sent with
      | refused lent => cases Library.ok_inj step; exact asks.add one (asks_of_lent lent _)
      | sent lent _ sent =>
        cases Library.ok_inj step; exact asks.add one ((asks_of_send sent).trans (asks_of_lent lent _))
    | inside =>
      obtain ⟨⟨_, _, _⟩, _, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step; exact asks
    | _ => cases Library.ok_inj step; exact asks
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases StackEffect.Tx.PrepareTcpEth.of_run prepared with
    | @emit _ _ _ _ _ _ total offered headed _ headers size =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      have one : AskedFor p.recording start m₀ read
          (if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total).val := by
        by_cases long : 310 <
            (if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total).val
        · rw [ethernet_frame_length headers size] at long
          have short := ip_header_short headed
          exact .tcp cur offered (by omega)
        · exact .short (by omega)
      cases StackEffect.Tx.SendTcpEth.of_run sent with
      | refused lent => cases Library.ok_inj step; exact asks.add one (asks_of_lent lent _)
      | sent lent _ sent =>
        cases Library.ok_inj step; exact asks.add one ((asks_of_send sent).trans (asks_of_lent lent _))
    | inside =>
      obtain ⟨⟨_, _, _⟩, _, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step; exact asks
    | _ => cases Library.ok_inj step; exact asks

private theorem udp_step_notes {isIp : Bool} {after : p.recording.State} (at_ : AtTurn start m₀ read before)
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.recording.driver p.tcp p.udp before.ifaceState now before.dev
      before.sockets = ok (went, after.toTuple)) : AtTurn start m₀ read after := by
  obtain ⟨m, cur, ready, asks⟩ := at_
  obtain ⟨next, cur', ⟨-, ready'⟩, -⟩ := cur.ran
    ((public_poll_step_laws p.recording).udpStep medium step m cur.reached cur.synced ready) sent_no_frame
    (fun _ _ more => more.1.1)
    (((udp_step_tcp_polled p.storage.tcpLayer.rows step).tcp cur.reached.lower.maxTime).numbers p.storage.tcpLayer).holders
  refine ⟨next, cur', ready', ?_⟩
  obtain ⟨_, _, _⟩ := after
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases StackEffect.Tx.PrepareUdpIp.of_run prepared with
    | emit offered =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      cases StackEffect.Tx.SendUdpIp.of_run sent with
      | refused lent => cases Library.ok_inj step; exact asks.add (.udp cur offered) (asks_of_lent lent _)
      | sent lent _ sent =>
        cases Library.ok_inj step
        exact asks.add (.udp cur offered) ((asks_of_send sent).trans (asks_of_lent lent _))
    | inside =>
      obtain ⟨⟨_, _, _⟩, _, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step; exact asks
    | _ => cases Library.ok_inj step; exact asks
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases StackEffect.Tx.PrepareUdpEth.of_run prepared with
    | emit offered =>
      obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      cases StackEffect.Tx.SendUdpEth.of_run sent with
      | refused lent => cases Library.ok_inj step; exact asks.add (.udp cur offered) (asks_of_lent lent _)
      | sent lent _ sent =>
        cases Library.ok_inj step
        exact asks.add (.udp cur offered) ((asks_of_send sent).trans (asks_of_lent lent _))
    | inside =>
      obtain ⟨⟨_, _, _⟩, _, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step; exact asks
    | _ => cases Library.ok_inj step; exact asks

end Steps

section Loop

variable {p : PublicProfile} {start s : p.recording.State} {m₀ m : PublicModel p.recording} {read : List (List U8)}

private theorem LoopPoint.medium (cur : LoopPoint p.recording start m₀ read s m) :
    s.ifaceState.stack.link.medium = m₀.base.medium := by
  obtain ⟨_, _, seen⟩ := cur.seen
  rw [cur.reached.lower.medium, seen.follows.base]

/-- The socket table's own clock and deadline are not in the model. -/
private theorem LoopPoint.facade (cur : LoopPoint p.recording start m₀ read s m) {next : p.TcpTable}
    (same : next.host = s.sockets.tcp.host) (entries : next.entries = s.sockets.tcp.entries) :
    LoopPoint p.recording start m₀ read { s with sockets := { s.sockets with tcp := next } } m := by
  obtain ⟨_, _, seen⟩ := cur.seen
  exact ⟨cur.synced.withTcp (congrArg (·.device_mtu) same),
    ⟨_, _, { seen with
      there := seen.there.tcpFacade same
      timed := { seen.timed with micros := same ▸ seen.timed.micros }
      quiet := { seen.quiet with
        stood := by rw [same]; exact seen.quiet.stood
        tcpReports := by
          rw [← List.append_nil (PublicObservation.tcps _)]
          exact seen.quiet.tcpReports.trans (.of_entries entries) } }⟩,
    cur.rows.trans (.of_rows (congrArg (·.rows) same))⟩

/-- Nor are the marks of the loop itself. -/
private theorem LoopPoint.begun (cur : LoopPoint p.recording start m₀ read s m) :
    LoopPoint p.recording start m₀ read s.begun m := by
  obtain ⟨_, _, seen⟩ := cur.seen
  exact ⟨cur.synced, ⟨_, _, { seen with
    there := seen.there.withTurns _ _, quiet := { seen.quiet with }, timed := { seen.timed with } }⟩, cur.rows⟩

/-- Nor is whose turn it is between two frames. -/
private theorem LoopPoint.gaveBetween (cur : LoopPoint p.recording start m₀ read s m) :
    LoopPoint p.recording start m₀ read s.gaveBetween m := by
  obtain ⟨_, _, seen⟩ := cur.seen
  exact ⟨cur.synced, ⟨_, _, { seen with
    there := PublicReached.gaveBetween seen.there, quiet := { seen.quiet with }, timed := { seen.timed with } }⟩, cur.rows⟩

private theorem no_frames {a b : p.recording.State} (events) (none_ : PublicNoDevice a b events) (frame : Slice U8) :
    .received frame ∉ events := by rw [none_.1]; exact List.not_mem_nil

/-- The end of a phase reads no frame and writes none. -/
private theorem LoopPoint.settle {out : p.recording.State} {ended : EgressEnd} {marked : Bool}
    {answer : Bool × Bool} (cur : LoopPoint p.recording start m₀ read s m)
    (run : ended.settle p.tcp p.udp s marked = ok (answer, out)) : ∃ next, LoopPoint p.recording start m₀ read out next := by
  obtain ⟨_, next, _, -, saw, here, -⟩ := public_end_sent (now := s.ifaceState.now) (public_poll_step_laws p.recording) run
    cur.reached ⟨cur.synced, rfl⟩
  have ⟨last, there, _⟩ := cur.ran ⟨next, _, saw.follows, saw.device, saw.frames, saw.bypass, saw.read, saw.overLimit,
    saw.limit, saw.quiet, saw.timed, saw.there, here.synced⟩ sent_no_frame (fun _ _ => id)
    (((settle_polled p.storage.tcpLayer.rows run).tcp cur.reached.lower.maxTime).numbers p.storage.tcpLayer).holders
  exact ⟨last, there⟩

/-- **The asks of an egress loop**, from a point of the call. -/
theorem LoopPoint.loop {out : p.recording.State} {now : fictionet_core.Time} {isIp udpEmpty marked changed : Bool}
    (cur : LoopPoint p.recording start m₀ read s m) (asks : AllAskedFor p.recording start m₀ read s.dev.2)
    (medium : isIp = isIpMediumBool s.ifaceState.stack.link.medium)
    (run : EgressLoopRun p.recording.driver now p.tcp p.udp isIp udpEmpty s out marked changed) :
    AllAskedFor p.recording start m₀ read out.dev.2 := by
  have medium {s' m'} (at_ : LoopPoint p.recording start m₀ read s' m') :
      isIp = isIpMediumBool s'.ifaceState.stack.link.medium := by rw [medium, cur.medium, at_.medium]
  have laws := public_poll_step_laws p.recording
  have kept : EgressKept p.recording.driver now p.tcp p.udp isIp
      (fun s : p.recording.State =>
        ∃ m, LoopPoint p.recording start m₀ read s m ∧ AllAskedFor p.recording start m₀ read s.dev.2)
      (fun s => (∃ m, LoopPoint p.recording start m₀ read s m ∧ AllAskedFor p.recording start m₀ read s.dev.2) ∧
        InsideSettled s.ifaceState.stack)
      (AtTurn start m₀ read) :=
    { lower := fun ⟨at_, settled⟩ step =>
        have ⟨_, cur, _⟩ := id at_
        ⟨lower_step_asked at_ settled step, laws.lower_settled step cur.reached settled⟩
      clocks := fun ⟨⟨_, cur, asks⟩, settled⟩ clocked => by
        have ran := laws.between clocked settled _ cur.reached cur.synced
        cases clocked
        obtain ⟨next, cur', _, _, ready⟩ := cur.ran ran no_frames (fun _ _ more => more.1) (.refl _)
        exact ⟨next, cur', ready, asks⟩
      between := fun ⟨m, cur, ready, asks⟩ => ⟨⟨m, cur.gaveBetween, asks⟩, ready.settled⟩
      drained := fun ⟨⟨_, before, _⟩, settled⟩ run ⟨⟨m, cur, asks⟩, _⟩ => by
        obtain ⟨_, _, _, _, _, ⟨_, drained⟩, _⟩ := lower_drain_sent laws run before.reached
          ⟨⟨before.synced, (medium before).trans (congrArg isIpMediumBool before.reached.lower.medium)⟩, settled⟩
        exact ⟨m, cur, (drained rfl).ready laws cur.reached, asks⟩
      settles := fun ⟨m, cur, asks⟩ settles => by
        have ⟨next, cur', _, _, settled, _⟩ := cur.ran (laws.inside settles m cur.reached cur.synced) no_frames
          (fun _ _ more => more.1)
          (((settles.tcp_polled p.storage.tcpLayer.rows).tcp cur.reached.lower.maxTime).numbers p.storage.tcpLayer).holders
        cases settles
        exact ⟨⟨next, cur', asks⟩, settled⟩
      here := And.left
      below := fun ⟨m, cur, ready, asks⟩ => ⟨⟨m, cur, asks⟩, ready.settled⟩
      tcpStep := fun at_ step => tcp_step_notes at_ (medium at_.choose_spec.1) step
      udpStep := fun at_ step => udp_step_notes at_ (medium at_.choose_spec.1) step
      facade := fun ⟨m, cur, ready, asks⟩ same entries => ⟨m, cur.facade same entries, { ready with }, asks⟩
      pullPhase := fun ⟨m, cur, asks⟩ pulled =>
        have ⟨next, cur', _⟩ := cur.ran (laws.pullPhase pulled m cur.reached cur.synced) no_frames
          (fun _ _ more => more.1)
          ((pull_phase_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows p.storage.tcpEntries
            cur.reached.lower.maxTime pulled).1.numbers p.storage.tcpLayer).holders
        ⟨next, cur', asks⟩
      ends := fun ⟨_, cur, asks⟩ run =>
        have ⟨next, there⟩ := cur.settle run
        ⟨next, there, (EgressEnd.settle_beside run).1 ▸ asks⟩ }
  exact (kept.loop ⟨m, cur.begun, asks⟩ run).choose_spec.2

end Loop

#print axioms LoopPoint.loop

end StackGlue.Poll
