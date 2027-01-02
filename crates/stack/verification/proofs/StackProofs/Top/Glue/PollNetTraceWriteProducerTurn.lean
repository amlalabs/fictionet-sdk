import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollNetTraceWriteProducerCross
import StackProofs.Top.Glue.TcpPlanBare

/-! # The producer of a transport step's write -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)
open fictionet_layer_link (HEADER MIN_FRAME)

open private lent_recorded send_recorded transportWriteShape from
  StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O P Q Rows Addr : Type}
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE P Q Rows Addr}
variable {now : fictionet_core.Time}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr

/-! ## Asking IP for a header writes nothing -/

private theorem want_quiet {at_ : U64} {ip : StackEffect.StackIp im} {request answer} {calls : List (IpCallAt im)}
    (made : wantCalls at_ ip request answer = ok calls) : ipCallsWriting calls = [] := by
  unfold wantCalls at made
  cases answer with
  | Later =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made; rfl
  | _ => cases Library.ok_inj made; rfl

theorem read_ask_quiet {s : stackOn! lm im} {found} {calls : List (IpCallAt im)}
    (made : readAskCalls s found = ok calls) : ipCallsWriting calls = [] := by
  unfold readAskCalls at made
  cases found with
  | none => cases Library.ok_inj made; rfl
  | some _ =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    exact want_quiet made

theorem header_ask_quiet {s : stackOn! lm im} {found} {calls : List (IpCallAt im)}
    (made : headerAskCalls s found = ok calls) : ipCallsWriting calls = [] := by
  unfold headerAskCalls at made
  cases found with
  | none => cases Library.ok_inj made; rfl
  | some _ =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    split at made
    · exact read_ask_quiet made
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨_, want, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      have none_ := want_quiet want
      exact none_

/-! ## The device call of a transport's send, with the room it wrote -/

private theorem shape_recorded {A : Type} {bareTransport : Bool} {dev dev' : D} {len : Usize}
    {s s' : stackOn! lm im} {set set' : Sockets} {sent : Bool} {emit : Slice U8 → Result (stackOn! lm im × A × Slice U8)}
    {write : A → Sockets}
    (prefixLocal : ∀ {buffer : Slice U8} {s₁ : stackOn! lm im} {a : A} {bytes : Slice U8} (h : len ≤ buffer.len),
      emit buffer = ok (s₁, a, bytes) → ∃ emitted, emitted.len = len ∧
        emit (grantUsedPrefix buffer len h) = ok (s₁, a, emitted) ∧ bytes = grantWriteback buffer emitted)
    (returned : transportWriteShape driver now dev len s set emit write = ok (sent, s', set', dev')) :
    ∃ (room : Option (Slice U8)) (back : Option (Slice U8) → D),
      iface.egress.lent driver dev now len = ok (room, back) ∧
      ∃ entries calls, PublicStepOrder driver now bareTransport dev (if sent then .Sent else .Full) entries calls dev' ∧
        (∀ l, transportWriteShape (recordingDevice driver) now (dev, l) len s set emit write =
          ok (sent, s', set', dev', l ++ entries)) ∧
        ((sent = false ∧ room = none ∧ set' = set) ∨ (sent = true ∧ ∃ op : GrantFrameOp D, ∃ a after,
          room = some op.grantBuf ∧ len ≤ op.grantBuf.len ∧ emit op.grantBuf = ok (after, a, op.writtenBuf) ∧
          s' = { after with sent := true } ∧ write a = set' ∧
          op.emitted.len = len ∧ op.writtenBuf = grantWriteback op.grantBuf op.emitted ∧
          calls = [.wrote now (publicWriteOf bareTransport op)])) := by
  unfold transportWriteShape at returned ⊢
  obtain ⟨⟨_, _⟩, lent, returned⟩ := Library.bind_ok_inv returned
  refine ⟨_, _, lent, ?_⟩
  rcases lent_recorded lent with ⟨raw, back, transmit, unavailable, rfl, rfl, over⟩ |
    ⟨buffer, back, transmit, enough, rfl, same, over⟩
  · cases Library.ok_inj returned
    exact ⟨_, _, .full transmit unavailable, fun l => by simp only [over l, Std.bind_ok, uncurry_apply_pair],
      .inl ⟨rfl, rfl, rfl⟩⟩
  · simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨_, _, bytes⟩, emitted_, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair, same] at returned
    obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    obtain ⟨emitted, emittedLen, _, filled⟩ := prefixLocal enough emitted_
    refine ⟨_, _, .sent transmit enough emittedLen filled sent, fun l => ?_,
      .inr ⟨rfl, _, _, _, rfl, enough, emitted_, rfl, rfl, emittedLen, filled, rfl⟩⟩
    obtain ⟨back', lent', same'⟩ := over l
    simp only [lent', Std.bind_ok, uncurry_apply_pair, emitted_, same', send_recorded sent, List.append_assoc,
      List.cons_append, List.nil_append]

/-- The frame is the front of what was written. -/
private theorem front_of {op : GrantFrameOp D} {len : Usize} (size : op.emitted.len = len)
    (enough : len ≤ op.grantBuf.len) (filled : op.writtenBuf = grantWriteback op.grantBuf op.emitted)
    {body rest : List U8} (whole : op.writtenBuf.val = body ++ rest) (same : body.length = len.val) :
    op.emitted.val = body := by
  have size' : op.emitted.val.length = len.val := congrArg UScalar.val size
  have fits : len.val ≤ op.grantBuf.val.length := enough
  have all := grantWriteback_val (buf := op.grantBuf) (emitted := op.emitted)
    (by change op.emitted.val.length ≤ op.grantBuf.val.length; omega)
  rw [← filled, whole] at all
  exact ((List.append_inj all (by omega)).1).symm

private theorem writer_of {A : Type} {run : Result (A × Slice U8)} {a : A} {body : Slice U8}
    (ran : run = ok (a, body)) :
    (do let (_, body) ← run; ok body) = ok body := by
  rw [ran, Std.bind_ok, uncurry_apply_pair]

/-- Link keeps its medium when it resolves a destination. -/
private theorem resolved_medium {link next : lm.State} {request : fictionet_interface_packets.Frame U32}
    {mac : Array U8 6#usize} (medium : link.medium = .Ethernet)
    (resolved : fictionet_layer_link.Link.send_to lm.mem link request = ok (.Now mac, next)) :
    next.medium = .Ethernet := by
  rcases LinkEffect.prepare_header_frame lm.mem _ _ _ _ (LinkLayerArp.ethernet_send_to_prepared medium resolved) with
    same | ⟨slot, remembered⟩
  · rw [← same]; exact medium
  · rw [remembered.frame]; exact medium

/-- TCP's emit functions are given the front of the room. -/
private theorem prefix_room {size : Usize} {out : Slice U8} {room : Option (Slice U8)} (fits : size ≤ out.len)
    (run : prefixRoom size (some out) = ok room) : ∃ part, room = some part ∧ part.val = out.val.take size.val := by
  unfold prefixRoom at run
  have g : size ≤ Slice.len out := fits
  simp only [g, ↓reduceIte] at run
  obtain ⟨⟨part, _⟩, opened, run⟩ := Library.bind_ok_inv run
  obtain ⟨part', _, opened', partVal, _⟩ := Machines.Calls.index_to_mut out size fits
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at opened
  cases Library.ok_inj (opened.symm.trans opened')
  cases Library.ok_inj run
  exact ⟨part, rfl, by rw [partVal, List.slice, List.drop_zero, Nat.sub_zero]⟩

theorem tcp_step_produced {isIp : Bool} {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went} {calls : List (IpCallAt im)} (medium : went = .Sent → isIp = isIpMediumBool state.stack.link.medium)
    (ran : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp state now dev set = ok (went, state', dev', set'))
    (made : tcpStepCalls driver tcp udp isIp now state dev set = ok calls) :
    ∃ entries device, PublicStepOrder driver now isIp dev went entries device dev' ∧
      (∀ l, iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, l) set =
        ok (went, state', (dev', l ++ entries), set')) ∧
      ∃ host, TurnProduced isIp state.stack state'.stack now calls
        (fun unit => (tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare set.tcp.host
          state.stack.last_now = ok (some unit, host))
        ((tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.emit host state.stack.last_now) set'.tcp.host
        went device := by
  unfold iface.egress.InterfaceOf.tcp_step at ran
  unfold tcpStepCalls at made
  obtain ⟨⟨found, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran made
    obtain ⟨ask, askMade, made⟩ := Library.bind_ok_inv made
    have quiet := read_ask_quiet askMade
    obtain ⟨⟨plan, ready, host⟩, prepared, ran⟩ := Library.bind_ok_inv ran
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at ran made
    cases plan with
    | None =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inl rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.tcp_step
      simp only [Bool.false_eq_true, ↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Retry =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inr rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.tcp_step
      simp only [Bool.false_eq_true, ↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      obtain ⟨_, listed, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      obtain ⟨_, _, asked, planned, rfl⟩ := tcp_eth_inside prepared
      obtain ⟨_, again, crossed⟩ := tcp_crossCalls_ran turned
      cases Library.ok_inj (listed.symm.trans again)
      refine ⟨[], [], crossed.order, fun l => ?_, host, crossed.produced planned asked quiet tcp_emit_length⟩
      unfold iface.egress.InterfaceOf.tcp_step
      simp only [Bool.false_eq_true, ↓reduceIte, prepared, turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Emit plan =>
      obtain ⟨⟨went_, _, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨room, back, lent, entries, device, order, over, outcome⟩ := shape_recorded (bareTransport := false)
        (emit := tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst ready host plan)
        (write := fun host' => { set with tcp := { set.tcp with host := host' } })
        (fun h e => emit_tcp_eth_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem (recordingDevice driver) tcp udp ready
          { set with tcp := { set.tcp with host := host } } plan now (dev, l) =
          ok (went_, _, _, (_, l ++ entries)) := over
      simp only [lent, Std.bind_ok, uncurry_apply_pair] at made
      obtain ⟨part, taken, made⟩ := Library.bind_ok_inv made
      obtain ⟨emit, emitMade, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      rcases outcome with ⟨rfl, rfl, _⟩ | ⟨rfl, op, a, _, rfl, enough, wrote, rfl, rfl, size, filled, rfl⟩
      · cases Library.ok_inj ran
        cases Library.ok_inj taken
        cases Library.ok_inj emitMade
        refine ⟨entries, device, order, fun l => ?_, host, .unwritten nofun (by rw [List.append_nil]; exact quiet)⟩
        unfold iface.egress.InterfaceOf.tcp_step
        simp only [Bool.false_eq_true, ↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
      · cases Library.ok_inj ran
        refine ⟨entries, _, order, fun l => ?_, host, ?_⟩
        · unfold iface.egress.InterfaceOf.tcp_step
          simp only [Bool.false_eq_true, ↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
        have both : ipCallsWriting (ask ++ emit) = ipCallsWriting emit := by
          rw [ipCallsWriting_append, quiet, List.nil_append]
        obtain ⟨unit, head, link, asked, planned, rfl⟩ := tcp_eth_plan prepared
        have ether : link.medium = .Ethernet := resolved_medium (by
          have medium := medium rfl; revert medium; cases state.stack.link.medium <;> simp [isIpMediumBool]) planned.resolved
        have fourteen : HEADER.val = 14 := by simp [HEADER]
        have a₁ : 14 ≤ plan.hdr_len.val := by rw [planned.headLen]; omega
        have a₂ : plan.hdr_len.val ≤ plan.total.val := by rw [planned.total]; omega
        have a₃ : plan.total.val ≤ plan.frame_len.val := by rw [planned.frame]; exact Nat.le_max_left _ _
        obtain ⟨w, native⟩ := emit_tcp_eth_written ((tcp_eth_plan_bare prepared).1 _ rfl) ether a₁ a₂ a₃ enough wrote
        obtain ⟨part, rfl, partIs⟩ := prefix_room enough taken
        have whole : plan.frame_len.val ≤ op.grantBuf.val.length := enough
        have fits : plan.frame_len.val ≤ part.length := le_of_eq (by
          rw [Slice.length, partIs, List.length_take]; exact (Nat.min_eq_left enough).symm)
        have one := wrap_calls_one (s := { state.stack with link })
          (write := tcpWriter tcp host state.stack.last_now) (request := plan.ip_request) (start := HEADER)
          (header := plan.hdr_len) (total := plan.total) (out := part) (lent := w.body) (by omega) a₂
          (le_trans a₃ fits)
          (by rw [partIs, List.take_take, Nat.min_eq_left a₃]; exact native.body)
          (writer_of native.tcp) (native.wireLength.trans native.bodyLength)
          (by rw [partIs, List.take_take, Nat.min_eq_left (le_trans a₂ a₃), fourteen]; exact native.packet) native.ip
        have g₁ : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ _; omega
        have g₂ : plan.hdr_len ≤ plan.total := a₂
        have g₃ : plan.total ≤ plan.frame_len := a₃
        have g₄ : plan.frame_len ≤ Slice.len part := fits
        simp only [etherEmitCalls, g₁, g₂, g₃, g₄, decide_true, Bool.and_self, ↓reduceIte] at emitMade
        cases Library.ok_inj (emitMade.symm.trans one)
        exact planned.produced asked (le_trans a₃ enough) native.body native.tcp native.packet
          (by rw [both]; rfl) native.ip
          (native.octets ether (le_trans a₁ a₂)) native.linkLength (front_of size enough filled native.out (by
            rw [List.length_append, List.length_replicate]
            have := native.linkLength
            change w.linkWire.val.length = _ at this
            omega))
  | true =>
    simp only [↓reduceIte] at ran made
    obtain ⟨ask, askMade, made⟩ := Library.bind_ok_inv made
    have quiet := read_ask_quiet askMade
    obtain ⟨⟨plan, ready, host⟩, prepared, ran⟩ := Library.bind_ok_inv ran
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at ran made
    cases plan with
    | None =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inl rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.tcp_step
      simp only [↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Retry =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inr rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.tcp_step
      simp only [↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      obtain ⟨_, listed, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      obtain ⟨_, _, asked, planned, rfl⟩ := tcp_ip_inside prepared
      obtain ⟨_, again, crossed⟩ := tcp_crossCalls_ran turned
      cases Library.ok_inj (listed.symm.trans again)
      refine ⟨[], [], crossed.order, fun l => ?_, host, crossed.produced planned asked quiet tcp_emit_length⟩
      unfold iface.egress.InterfaceOf.tcp_step
      simp only [↓reduceIte, prepared, turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Emit plan =>
      obtain ⟨⟨went_, _, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨room, back, lent, entries, device, order, over, outcome⟩ := shape_recorded (bareTransport := true)
        (emit := tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst ready host plan)
        (write := fun host' => { set with tcp := { set.tcp with host := host' } })
        (fun h e => emit_tcp_ip_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem (recordingDevice driver) tcp udp ready
          { set with tcp := { set.tcp with host := host } } plan now (dev, l) =
          ok (went_, _, _, (_, l ++ entries)) := over
      simp only [lent, Std.bind_ok, uncurry_apply_pair] at made
      obtain ⟨part, taken, made⟩ := Library.bind_ok_inv made
      obtain ⟨emit, emitMade, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      rcases outcome with ⟨rfl, rfl, _⟩ | ⟨rfl, op, a, _, rfl, enough, wrote, rfl, rfl, size, filled, rfl⟩
      · cases Library.ok_inj ran
        cases Library.ok_inj taken
        cases Library.ok_inj emitMade
        refine ⟨entries, device, order, fun l => ?_, host, .unwritten nofun (by rw [List.append_nil]; exact quiet)⟩
        unfold iface.egress.InterfaceOf.tcp_step
        simp only [Bool.false_eq_true, ↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
      · cases Library.ok_inj ran
        refine ⟨entries, _, order, fun l => ?_, host, ?_⟩
        · unfold iface.egress.InterfaceOf.tcp_step
          simp only [↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
        have both : ipCallsWriting (ask ++ emit) = ipCallsWriting emit := by
          rw [ipCallsWriting_append, quiet, List.nil_append]
        obtain ⟨unit, head, asked, planned, rfl⟩ := tcp_ip_plan prepared
        have ordered : plan.hdr_len.val ≤ plan.total.val := by rw [planned.total, planned.headLen]; omega
        obtain ⟨lentTo, body, inner, written, used, wroteBody, bodyLen, innerIs, wrapped, writtenLen, whole⟩ :=
          emit_tcp_ip_written (tcp_ip_plan_bare prepared (.inl rfl)) ordered enough wrote
        obtain ⟨part, rfl, partIs⟩ := prefix_room enough taken
        have fits : plan.total.val ≤ part.length := le_of_eq (by
          rw [Slice.length, partIs, List.length_take]; exact (Nat.min_eq_left enough).symm)
        have one := wrap_calls_one (s := state.stack)
          (write := tcpWriter tcp host state.stack.last_now) (request := plan.request) (start := 0#usize)
          (header := plan.hdr_len) (total := plan.total) (out := part) (lent := lentTo) (Nat.zero_le _) ordered fits
          (by rw [partIs, List.take_take, Nat.min_self]; exact used)
          (writer_of wroteBody) bodyLen
          (by rw [partIs, List.take_take, Nat.min_eq_left ordered]; exact innerIs) wrapped
        have g₁ : plan.hdr_len ≤ plan.total := ordered
        have g₂ : plan.total ≤ Slice.len part := fits
        simp only [bareEmitCalls, g₁, g₂, decide_true, Bool.and_self, ↓reduceIte] at emitMade
        cases Library.ok_inj (emitMade.symm.trans one)
        exact planned.produced asked enough used wroteBody innerIs (by rw [both]; rfl) wrapped writtenLen
          (front_of size enough filled whole writtenLen)

theorem udp_step_produced {isIp : Bool} {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went} {calls : List (IpCallAt im)} (medium : went = .Sent → isIp = isIpMediumBool state.stack.link.medium)
    (ran : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp state now dev set = ok (went, state', dev', set'))
    (made : udpStepCalls driver tcp udp isIp now state dev set = ok calls) :
    ∃ entries device, PublicStepOrder driver now isIp dev went entries device dev' ∧
      (∀ l, iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, l) set =
        ok (went, state', (dev', l ++ entries), set')) ∧
      ∃ host, TurnProduced isIp state.stack state'.stack now calls
        (fun unit => (udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare set.udp.udp
          state.stack.last_now = ok (some unit, host))
        ((udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit host state.stack.last_now) set'.udp.udp
        went device := by
  unfold iface.egress.InterfaceOf.udp_step at ran
  unfold udpStepCalls at made
  obtain ⟨⟨found, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran made
    obtain ⟨ask, askMade, made⟩ := Library.bind_ok_inv made
    have quiet := header_ask_quiet askMade
    obtain ⟨⟨plan, ready, host⟩, prepared, ran⟩ := Library.bind_ok_inv ran
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at ran made
    cases plan with
    | None =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inl rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.udp_step
      simp only [Bool.false_eq_true, ↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Retry =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inr rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.udp_step
      simp only [Bool.false_eq_true, ↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      obtain ⟨_, listed, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      obtain ⟨_, _, asked, planned, rfl⟩ := udp_eth_inside prepared
      obtain ⟨_, again, crossed⟩ := udp_crossCalls_ran turned
      cases Library.ok_inj (listed.symm.trans again)
      refine ⟨[], [], crossed.order, fun l => ?_, host,
        crossed.produced planned asked quiet (UdpLayerTop.udp_emit_length (now := state.stack.last_now))⟩
      unfold iface.egress.InterfaceOf.udp_step
      simp only [Bool.false_eq_true, ↓reduceIte, prepared, turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Emit plan =>
      obtain ⟨⟨went_, _, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨room, back, lent, entries, device, order, over, outcome⟩ := shape_recorded (bareTransport := false)
        (emit := tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst ready host plan)
        (write := fun host' => { set with udp := { set.udp with udp := host' } })
        (fun h e => emit_udp_eth_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem (recordingDevice driver) tcp udp ready
          { set with udp := { set.udp with udp := host } } plan now (dev, l) =
          ok (went_, _, _, (_, l ++ entries)) := over
      simp only [lent, Std.bind_ok, uncurry_apply_pair] at made
      obtain ⟨emit, emitMade, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      rcases outcome with ⟨rfl, rfl, _⟩ | ⟨rfl, op, a, _, rfl, enough, wrote, rfl, rfl, size, filled, rfl⟩
      · cases Library.ok_inj ran
        cases Library.ok_inj emitMade
        refine ⟨entries, device, order, fun l => ?_, host, .unwritten nofun (by rw [List.append_nil]; exact quiet)⟩
        unfold iface.egress.InterfaceOf.udp_step
        simp only [Bool.false_eq_true, ↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
      · cases Library.ok_inj ran
        refine ⟨entries, _, order, fun l => ?_, host, ?_⟩
        · unfold iface.egress.InterfaceOf.udp_step
          simp only [Bool.false_eq_true, ↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
        have both : ipCallsWriting (ask ++ emit) = ipCallsWriting emit := by
          rw [ipCallsWriting_append, quiet, List.nil_append]
        obtain ⟨unit, head, link, asked, planned, rfl⟩ := udp_eth_plan prepared
        have ether : link.medium = .Ethernet := resolved_medium (by
          have medium := medium rfl; revert medium; cases state.stack.link.medium <;> simp [isIpMediumBool]) planned.resolved
        have fourteen : HEADER.val = 14 := by simp [HEADER]
        have a₁ : 14 ≤ plan.hdr_len.val := by rw [planned.headLen]; omega
        have a₂ : plan.hdr_len.val ≤ plan.total.val := by rw [planned.total]; omega
        have a₃ : plan.total.val ≤ plan.frame_len.val := by rw [planned.frame]; exact Nat.le_max_left _ _
        obtain ⟨w, native⟩ := emit_udp_eth_written a₁ a₂ a₃ enough wrote
        have whole : plan.frame_len.val ≤ op.grantBuf.val.length := enough
        have fits : plan.frame_len.val ≤ op.grantBuf.length := enough
        have one := wrap_calls_one (s := { state.stack with link })
          (write := udpWriter udp host state.stack.last_now) (request := plan.ip_request) (start := HEADER)
          (header := plan.hdr_len) (total := plan.total) (out := op.grantBuf) (lent := w.body) (by omega) a₂
          (le_trans a₃ fits)
          (by exact native.body)
          (writer_of native.udp) (native.wireLength.trans native.bodyLength)
          (by rw [fourteen]; exact native.packet) native.ip
        have g₁ : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ _; omega
        have g₂ : plan.hdr_len ≤ plan.total := a₂
        have g₃ : plan.total ≤ plan.frame_len := a₃
        have g₄ : plan.frame_len ≤ Slice.len op.grantBuf := fits
        simp only [etherEmitCalls, g₁, g₂, g₃, g₄, decide_true, Bool.and_self, ↓reduceIte] at emitMade
        cases Library.ok_inj (emitMade.symm.trans one)
        exact planned.produced asked (le_trans a₃ enough) native.body native.udp native.packet
          (by rw [both]; rfl) native.ip
          (native.octets ether (le_trans a₁ a₂)).1 native.linkLength (front_of size enough filled native.out (by
            rw [List.length_append, List.length_replicate]
            have := native.linkLength
            change w.linkWire.val.length = _ at this
            omega))
  | true =>
    simp only [↓reduceIte] at ran made
    obtain ⟨ask, askMade, made⟩ := Library.bind_ok_inv made
    have quiet := read_ask_quiet askMade
    obtain ⟨⟨plan, ready, host⟩, prepared, ran⟩ := Library.bind_ok_inv ran
    simp only [prepared, Std.bind_ok, uncurry_apply_pair] at ran made
    cases plan with
    | None =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inl rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.udp_step
      simp only [↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Retry =>
      cases Library.ok_inj ran
      cases Library.ok_inj made
      refine ⟨[], [], .idle (.inr rfl), fun l => ?_, host, .unwritten nofun quiet⟩
      unfold iface.egress.InterfaceOf.udp_step
      simp only [↓reduceIte, prepared, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      obtain ⟨_, listed, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      obtain ⟨_, _, asked, planned, rfl⟩ := udp_ip_inside prepared
      obtain ⟨_, again, crossed⟩ := udp_crossCalls_ran turned
      cases Library.ok_inj (listed.symm.trans again)
      refine ⟨[], [], crossed.order, fun l => ?_, host,
        crossed.produced planned asked quiet (UdpLayerTop.udp_emit_length (now := state.stack.last_now))⟩
      unfold iface.egress.InterfaceOf.udp_step
      simp only [↓reduceIte, prepared, turned, Std.bind_ok, uncurry_apply_pair, List.append_nil]
    | Emit plan =>
      obtain ⟨⟨went_, _, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨room, back, lent, entries, device, order, over, outcome⟩ := shape_recorded (bareTransport := true)
        (emit := tx.Stack.emit_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst ready host plan)
        (write := fun host' => { set with udp := { set.udp with udp := host' } })
        (fun h e => emit_udp_ip_prefix_local h e) send
      have over' : ∀ l, iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem (recordingDevice driver) tcp udp ready
          { set with udp := { set.udp with udp := host } } plan now (dev, l) =
          ok (went_, _, _, (_, l ++ entries)) := over
      simp only [lent, Std.bind_ok, uncurry_apply_pair] at made
      obtain ⟨emit, emitMade, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      rcases outcome with ⟨rfl, rfl, _⟩ | ⟨rfl, op, a, _, rfl, enough, wrote, rfl, rfl, size, filled, rfl⟩
      · cases Library.ok_inj ran
        cases Library.ok_inj emitMade
        refine ⟨entries, device, order, fun l => ?_, host, .unwritten nofun (by rw [List.append_nil]; exact quiet)⟩
        unfold iface.egress.InterfaceOf.udp_step
        simp only [Bool.false_eq_true, ↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
      · cases Library.ok_inj ran
        refine ⟨entries, _, order, fun l => ?_, host, ?_⟩
        · unfold iface.egress.InterfaceOf.udp_step
          simp only [↓reduceIte, prepared, over' l, Std.bind_ok, uncurry_apply_pair]
        have both : ipCallsWriting (ask ++ emit) = ipCallsWriting emit := by
          rw [ipCallsWriting_append, quiet, List.nil_append]
        obtain ⟨unit, head, asked, planned, rfl⟩ := udp_ip_plan prepared
        have ordered : plan.hdr_len.val ≤ plan.total.val := by rw [planned.total, planned.headLen]; omega
        obtain ⟨lentTo, body, inner, written, used, wroteBody, bodyLen, innerIs, wrapped, writtenLen, whole⟩ :=
          emit_udp_ip_written ordered enough wrote
        have fits : plan.total.val ≤ op.grantBuf.length := enough
        have one := wrap_calls_one (s := state.stack)
          (write := udpWriter udp host state.stack.last_now) (request := plan.request) (start := 0#usize)
          (header := plan.hdr_len) (total := plan.total) (out := op.grantBuf) (lent := lentTo)
          (Nat.zero_le _) ordered fits
          (by exact used)
          (writer_of wroteBody) bodyLen
          (by exact innerIs) wrapped
        have g₁ : plan.hdr_len ≤ plan.total := ordered
        have g₂ : plan.total ≤ Slice.len op.grantBuf := fits
        simp only [bareEmitCalls, g₁, g₂, decide_true, Bool.and_self, ↓reduceIte] at emitMade
        cases Library.ok_inj (emitMade.symm.trans one)
        exact planned.produced asked enough used wroteBody innerIs (by rw [both]; rfl) wrapped writtenLen
          (front_of size enough filled whole writtenLen)

#print axioms tcp_step_produced
#print axioms udp_step_produced

end StackGlue.Poll
