import StackProofs.Top.Glue.InsideTurned
import StackProofs.Effect.Iface.Stayed
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderRecord
import StackProofs.Top.Glue.PollEgressTx

/-! # The device calls of one native step

A step asks for room at most once. `PublicStepOrder` says how it went, with the call it
made. The same step over the recording device returns the same, with exactly those entries
added. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}

/-- Only a transport on bare IP writes past the native Link. -/
def publicWriteOf {D : Type} (bareTransport : Bool) (op : GrantFrameOp D) : DeviceTransmitFrame D :=
  if bareTransport then .fromIp op else .throughLink op

@[simp] theorem publicWriteOf_operation {D : Type} (bareTransport : Bool) (op : GrantFrameOp D) :
    (publicWriteOf bareTransport op).operation = op := by cases bareTransport <;> rfl

/-- How one step went, and the entries and the call it made. -/
inductive PublicStepOrder (driver : device.Device D) (now : fictionet_core.Time) (bareTransport : Bool) (dev : D) :
    iface.Went → List (PublicDeviceEntry D) → List (PublicDeviceCall D) → D → Prop where
  /-- It asked nothing. -/
  | idle {went : iface.Went} (none_ : went = .Nothing ∨ went = .Retry) :
      PublicStepOrder driver now bareTransport dev went [] [] dev
  /-- Its packet stays inside the host, or waits for the next poll. It asked nothing. -/
  | inside : PublicStepOrder driver now bareTransport dev .Sent [] [] dev
  | later : PublicStepOrder driver now bareTransport dev .Full [] [] dev
  /-- It asked once, and had no room. -/
  | full {len : Usize} {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buffer, raw = some buffer ∧ buffer.len < len) :
      PublicStepOrder driver now bareTransport dev .Full [.asked now dev len raw raw (back raw)] [.noRoom now len]
        (back raw)
  /-- It asked once, and wrote a frame. -/
  | sent {next : D} {len : Usize} {buffer emitted written : Slice U8} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev now len = ok (some buffer, back)) (enough : len ≤ buffer.len)
      (length : emitted.len = len) (filled : written = grantWriteback buffer emitted)
      (send : driver.send (back (some written)) = ok next) :
      PublicStepOrder driver now bareTransport dev .Sent
        [.asked now dev len (some buffer) (some written) (back (some written)), .sent (back (some written)) next]
        [.wrote now (publicWriteOf bareTransport ⟨dev, len, buffer, emitted, written, next⟩)] next

theorem PublicStepOrder.order {bareTransport : Bool} {dev next : D} {went : iface.Went}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (step : PublicStepOrder driver now bareTransport dev went entries calls next) :
    PublicDeviceOrder driver dev entries calls next ∧ ∀ call ∈ calls, call.now = now := by
  cases step with
  | idle | inside | later => exact ⟨.done _, fun _ here => nomatch here⟩
  | full transmit unavailable =>
    exact ⟨.noRoom transmit unavailable (.done _), fun _ here => by rw [List.mem_singleton.mp here]; rfl⟩
  | sent transmit enough length filled send =>
    exact ⟨.wrote transmit enough length filled send (publicWriteOf_operation _ _) (.done _),
      fun _ here => by rw [List.mem_singleton.mp here]; rfl⟩

/-- What the native `lent` answers over the recording device. -/
private theorem lent_recorded {dev : D} {len : Usize} {answer : Option (Slice U8)} {back : Option (Slice U8) → D}
    (returned : iface.egress.lent driver dev now len = ok (answer, back)) :
    (∃ raw back', driver.transmit dev now len = ok (raw, back') ∧
      (raw = none ∨ ∃ buffer, raw = some buffer ∧ buffer.len < len) ∧ answer = none ∧ back = (fun _ => back' raw) ∧
      ∀ l, iface.egress.lent (recordingDevice driver) (dev, l) now len =
        ok (none, fun _ => (back' raw, l ++ [.asked now dev len raw raw (back' raw)]))) ∨
    (∃ buffer back', driver.transmit dev now len = ok (some buffer, back') ∧ len ≤ buffer.len ∧
      answer = some buffer ∧ (∀ written, back (some written) = back' (some written)) ∧
      ∀ l, ∃ back'', iface.egress.lent (recordingDevice driver) (dev, l) now len = ok (some buffer, back'') ∧
        ∀ written, back'' (some written) = (back' (some written),
          l ++ [.asked now dev len (some buffer) (some written) (back' (some written))])) := by
  have asked {raw : Option (Slice U8)} {back' : Option (Slice U8) → D}
      (transmit : driver.transmit dev now len = ok (raw, back')) (l : List (PublicDeviceEntry D)) :
      (recordingDevice driver).transmit (dev, l) now len =
        ok (raw, fun given => (back' given, l ++ [.asked now dev len raw given (back' given)])) := by
    simp only [recordingDevice, transmit, Std.bind_ok, uncurry_apply_pair]
  cases transmit_receipt_of_lent returned with
  | @denied raw back' transmit unavailable =>
    refine .inl ⟨raw, back', transmit, unavailable, rfl, rfl, fun l => ?_⟩
    rcases unavailable with rfl | ⟨buffer, rfl, short⟩
    · exact lent_none _ _ _ _ _ (asked transmit l)
    · exact lent_short _ _ _ _ _ _ (asked transmit l) short
  | @granted buffer back' transmit enough =>
    exact .inr ⟨buffer, back', transmit, enough, rfl, fun _ => rfl, fun l =>
      ⟨_, lent_granted _ _ _ _ _ _ (asked transmit l) enough, fun _ => rfl⟩⟩

private theorem send_recorded {dev next : D} (sent : driver.send dev = ok next) (l : List (PublicDeviceEntry D)) :
    (recordingDevice driver).send (dev, l) = ok (next, l ++ [.sent dev next]) := by
  simp only [recordingDevice, sent, Std.bind_ok]

/-- A step of Link's or IP's own output. It answers Full only of the device. -/
theorem lower_step_recorded {s s' : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, s', dev')) :
    ∃ entries calls, PublicStepOrder driver now false dev went entries calls dev' ∧ (went = .Full → calls ≠ []) ∧
      ∀ l, iface.egress.InterfaceOf.lower_step lm.mem im.mem (recordingDevice driver) s now (dev, l) =
        ok (went, s', dev', l ++ entries) := by
  unfold iface.egress.InterfaceOf.lower_step at returned ⊢
  obtain ⟨⟨plan, stack⟩, prepared, returned⟩ := Library.bind_ok_inv returned
  simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
  cases plan with
  | none =>
    cases Library.ok_inj returned
    exact ⟨[], [], .idle (.inl rfl), nofun, fun l => by simp only [List.append_nil]⟩
  | some plan =>
    simp only [iface.egress.InterfaceOf.lower_send] at returned ⊢
    obtain ⟨len, length, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨⟨_, _⟩, lent, returned⟩ := Library.bind_ok_inv returned
    simp only [length, Std.bind_ok]
    rcases lent_recorded lent with ⟨raw, back, transmit, unavailable, rfl, rfl, over⟩ |
      ⟨buffer, back, transmit, enough, rfl, same, over⟩
    · cases Library.ok_inj returned
      exact ⟨_, _, .full transmit unavailable, nofun, fun l => by simp only [over l, Std.bind_ok, uncurry_apply_pair]⟩
    · simp only [uncurry_apply_pair] at returned
      obtain ⟨⟨_, bytes⟩, emit, returned⟩ := Library.bind_ok_inv returned
      simp only [uncurry_apply_pair, same] at returned
      obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      obtain ⟨emitted, emittedLen, _, filled⟩ := emit_lower_prefix_local length enough emit
      refine ⟨_, _, .sent transmit enough emittedLen filled sent, nofun, fun l => ?_⟩
      obtain ⟨back', lent', same'⟩ := over l
      simp only [lent', Std.bind_ok, uncurry_apply_pair, emit, same', send_recorded sent, List.append_assoc,
        List.cons_append, List.nil_append]

section Transport

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The shape of the four native sends of a transport. -/
private def transportWriteShape {D A : Type} (driver : device.Device D) (now : fictionet_core.Time) (dev : D) (len : Usize)
    (s : stackOn! lm im) (set : Sockets) (emit : Slice U8 → Result (stackOn! lm im × A × Slice U8)) (write : A → Sockets) :
    Result (Bool × stackOn! lm im × Sockets × D) := do
  let (loan, back) ← iface.egress.lent driver dev now len
  match loan with
  | none => ok (false, s, set, back none)
  | some buffer =>
    let (next, host, bytes) ← emit buffer
    let after ← driver.send (back (some bytes))
    ok (true, { next with sent := true }, write host, after)

private theorem transport_send_recorded {A : Type} {bareTransport : Bool} {dev dev' : D} {len : Usize}
    {s s' : stackOn! lm im} {set set' : Sockets} {sent : Bool} {emit : Slice U8 → Result (stackOn! lm im × A × Slice U8)}
    {write : A → Sockets}
    (prefixLocal : ∀ {buffer : Slice U8} {s₁ : stackOn! lm im} {a : A} {bytes : Slice U8} (h : len ≤ buffer.len),
      emit buffer = ok (s₁, a, bytes) → ∃ emitted, emitted.len = len ∧
        emit (grantUsedPrefix buffer len h) = ok (s₁, a, emitted) ∧ bytes = grantWriteback buffer emitted)
    (returned : transportWriteShape driver now dev len s set emit write = ok (sent, s', set', dev')) :
    ∃ entries calls, PublicStepOrder driver now bareTransport dev (if sent then .Sent else .Full) entries calls dev' ∧
      calls ≠ [] ∧ ∀ l, transportWriteShape (recordingDevice driver) now (dev, l) len s set emit write =
        ok (sent, s', set', dev', l ++ entries) := by
  unfold transportWriteShape at returned ⊢
  obtain ⟨⟨_, _⟩, lent, returned⟩ := Library.bind_ok_inv returned
  rcases lent_recorded lent with ⟨raw, back, transmit, unavailable, rfl, rfl, over⟩ |
    ⟨buffer, back, transmit, enough, rfl, same, over⟩
  · cases Library.ok_inj returned
    exact ⟨_, _, .full transmit unavailable, nofun, fun l => by simp only [over l, Std.bind_ok, uncurry_apply_pair]⟩
  · simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨_, _, bytes⟩, emitted_, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair, same] at returned
    obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    obtain ⟨emitted, emittedLen, _, filled⟩ := prefixLocal enough emitted_
    refine ⟨_, _, .sent transmit enough emittedLen filled sent, nofun, fun l => ?_⟩
    obtain ⟨back', lent', same'⟩ := over l
    simp only [lent', Std.bind_ok, uncurry_apply_pair, emitted_, same', send_recorded sent, List.append_assoc,
      List.cons_append, List.nil_append]

theorem tcp_step_recorded {isIp : Bool} {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    ∃ entries calls, PublicStepOrder driver now isIp dev went entries calls dev' ∧
      (calls = [] → went = .Nothing ∨ went = .Retry ∨ TcpTurned isIp tcp udp state set went state' set') ∧
      ∀ l, iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, l) set =
        ok (went, state', (dev', l ++ entries), set') := by
  unfold iface.egress.InterfaceOf.tcp_step at returned ⊢
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, s, host⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
    cases plan with
    | None => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inl rfl), fun _ => .inl rfl, fun l => by simp only [List.append_nil]⟩
    | Retry => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inr rfl), fun _ => .inr (.inl rfl), fun l => by simp only [List.append_nil]⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      refine ⟨[], [], ?_, fun _ => .inr (.inr (.mk prepared turned)),
        fun l => by simp only [turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]⟩
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      exacts [.later, .inside]
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨entries, calls, step, asked, over⟩ := transport_send_recorded (bareTransport := false)
        (emit := tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host plan)
        (write := fun host' => { set with tcp := { set.tcp with host := host' } })
        (fun h e => emit_tcp_eth_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem (recordingDevice driver) tcp udp s
          { set with tcp := { set.tcp with host := host } } plan now (dev, l) = ok (sent, _, _, (_, l ++ entries)) := over
      cases sent <;> cases Library.ok_inj returned <;>
        exact ⟨entries, calls, step, fun none_ => (asked none_).elim, fun l => by
          simp only [over' l, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]⟩
  | true =>
    simp only [↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, s, host⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
    cases plan with
    | None => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inl rfl), fun _ => .inl rfl, fun l => by simp only [List.append_nil]⟩
    | Retry => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inr rfl), fun _ => .inr (.inl rfl), fun l => by simp only [List.append_nil]⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      refine ⟨[], [], ?_, fun _ => .inr (.inr (.mk prepared turned)),
        fun l => by simp only [turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]⟩
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      exacts [.later, .inside]
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨entries, calls, step, asked, over⟩ := transport_send_recorded (bareTransport := true)
        (emit := tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host plan)
        (write := fun host' => { set with tcp := { set.tcp with host := host' } })
        (fun h e => emit_tcp_ip_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem (recordingDevice driver) tcp udp s
          { set with tcp := { set.tcp with host := host } } plan now (dev, l) = ok (sent, _, _, (_, l ++ entries)) := over
      cases sent <;> cases Library.ok_inj returned <;>
        exact ⟨entries, calls, step, fun none_ => (asked none_).elim, fun l => by
          simp only [over' l, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]⟩

theorem udp_step_recorded {isIp : Bool} {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    ∃ entries calls, PublicStepOrder driver now isIp dev went entries calls dev' ∧
      (calls = [] → went = .Nothing ∨ went = .Retry ∨ UdpTurned isIp tcp udp state set went state' set') ∧
      ∀ l, iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, l) set =
        ok (went, state', (dev', l ++ entries), set') := by
  unfold iface.egress.InterfaceOf.udp_step at returned ⊢
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, s, host⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
    cases plan with
    | None => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inl rfl), fun _ => .inl rfl, fun l => by simp only [List.append_nil]⟩
    | Retry => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inr rfl), fun _ => .inr (.inl rfl), fun l => by simp only [List.append_nil]⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      refine ⟨[], [], ?_, fun _ => .inr (.inr (.mk prepared turned)),
        fun l => by simp only [turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]⟩
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨rfl | rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      exacts [.later, .idle (.inl rfl), .inside]
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨entries, calls, step, asked, over⟩ := transport_send_recorded (bareTransport := false)
        (emit := tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s host plan)
        (write := fun host' => { set with udp := { set.udp with udp := host' } })
        (fun h e => emit_udp_eth_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem (recordingDevice driver) tcp udp s
          { set with udp := { set.udp with udp := host } } plan now (dev, l) = ok (sent, _, _, (_, l ++ entries)) := over
      cases sent <;> cases Library.ok_inj returned <;>
        exact ⟨entries, calls, step, fun none_ => (asked none_).elim, fun l => by
          simp only [over' l, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]⟩
  | true =>
    simp only [↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, s, host⟩, prepared, returned⟩ := Library.bind_ok_inv returned
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
    cases plan with
    | None => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inl rfl), fun _ => .inl rfl, fun l => by simp only [List.append_nil]⟩
    | Retry => cases Library.ok_inj returned; exact ⟨[], [], .idle (.inr rfl), fun _ => .inr (.inl rfl), fun l => by simp only [List.append_nil]⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      refine ⟨[], [], ?_, fun _ => .inr (.inr (.mk prepared turned)),
        fun l => by simp only [turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]⟩
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨rfl | rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      exacts [.later, .idle (.inl rfl), .inside]
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨entries, calls, step, asked, over⟩ := transport_send_recorded (bareTransport := true)
        (emit := tx.Stack.emit_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s host plan)
        (write := fun host' => { set with udp := { set.udp with udp := host' } })
        (fun h e => emit_udp_ip_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem (recordingDevice driver) tcp udp s
          { set with udp := { set.udp with udp := host } } plan now (dev, l) = ok (sent, _, _, (_, l ++ entries)) := over
      cases sent <;> cases Library.ok_inj returned <;>
        exact ⟨entries, calls, step, fun none_ => (asked none_).elim, fun l => by
          simp only [over' l, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]⟩

end Transport

#print axioms PublicStepOrder.order
#print axioms lower_step_recorded
#print axioms tcp_step_recorded
#print axioms udp_step_recorded

end StackGlue.Poll
