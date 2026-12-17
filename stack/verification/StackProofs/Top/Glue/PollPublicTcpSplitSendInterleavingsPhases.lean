import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPull
import StackProofs.Top.Glue.PollUdpTcpFrame
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollReceiveLoop

/-! # What the frames of a poll do to the marks of a room

A segment taken and a segment sent may move the send buffer. They write no entry, no poll
count and not the mark that a room was given, so the end of the poll still finds the
room, and ends it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A step that writes no entry, no poll count and not the mark of a room given. -/
structure TcpRoomMarksSame (before after : TcpSocks) : Prop where
  entries : after.entries = before.entries
  epoch : after.epoch = before.epoch
  given : after.room_given = before.room_given
  touched : before.touched = true → after.touched = true

theorem TcpRoomMarksSame.refl (table : TcpSocks) : TcpRoomMarksSame table table := ⟨rfl, rfl, rfl, id⟩

theorem TcpRoomMarksSame.trans {a b c : TcpSocks} (first : TcpRoomMarksSame a b) (second : TcpRoomMarksSame b c) :
    TcpRoomMarksSame a c :=
  ⟨second.entries.trans first.entries, second.epoch.trans first.epoch, second.given.trans first.given,
    fun was => second.touched (first.touched was)⟩

theorem TcpRoomMarksSame.marks {slot : Usize} {before after : TcpSocks} (same : TcpRoomMarksSame before after) :
    TcpSlotMarks tcp slot before after :=
  ⟨.of_same same.entries, same.epoch, fun given => same.given.trans given, same.touched⟩

/-! ### A frame taken -/

theorem socketSet_unblocked_marks {before after : Socks} (run : (socketUpper tcp udp).unblocked before = ok after) :
    TcpRoomMarksSame before.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem socketSet_arrive_marks {before after : Socks} {tick : U64} {record answer}
    (run : (socketUpper tcp udp).arrive before tick record = ok (answer, after)) :
    TcpRoomMarksSame before.tcp after.tcp := by
  have cold : ∀ {next : Socks} {rec1 ans1},
      sockets.upper.SocketSet.arrive_udp_cold tcp udp before tick rec1 = ok (ans1, next) → next.tcp = before.tcp := by
    intro next rec1 ans1 run
    unfold sockets.upper.SocketSet.arrive_udp_cold at run
    obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj run).2; rfl
    | Up rep =>
      cases rep <;> try (cases (Library.ok_pair_inj run).2; rfl)
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      rfl
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before tick record = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · unfold sockets.tcp.TcpSockets.mark_input at run
    rw [Std.bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases a <;>
    · cases (Library.ok_pair_inj run).2
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · have same : after.tcp = before.tcp := by
      split at run
      · cases record with
        | ProbeDue => exact cold run
        | Upward r =>
          cases r with
          | Error _ _ => exact cold run
          | Transport _ _ =>
            unfold sockets.upper.SocketSet.arrive_udp at run
            obtain ⟨⟨_, acquiring⟩, _, run⟩ := Library.bind_ok_inv run
            cases acquiring with
            | true => exact cold run
            | false =>
              obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
              cases a <;> (cases (Library.ok_pair_inj run).2; rfl)
      · cases (Library.ok_pair_inj run).2; rfl
    rw [same]
    exact .refl _

theorem socketSet_learned_marks {before after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) :
    TcpRoomMarksSame before.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp before = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  simp only [Std.bind_ok, Std.uncurry_apply_pair] at run
  split at run <;> (cases (Library.ok_pair_inj run).2; exact ⟨rfl, rfl, rfl, id⟩)

theorem deliver_ip_packet_marks {i i' : StackDriven.IpState R MB} {tick p answer} {before after : Socks}
    (run : deliver_ip_packet (socketUpper tcp udp) i before tick p = ok (answer, i', after)) :
    TcpRoomMarksSame before.tcp after.tcp := by
  have learned : ∀ {i i' : StackDriven.IpState R MB} {tick} {b a : Socks},
      error_taken (socketUpper tcp udp) i b tick = ok (i', a) → TcpRoomMarksSame b.tcp a.tcp := by
    intro i i' tick b a run
    unfold error_taken at run
    obtain ⟨⟨lesson, m⟩, read, run⟩ := Library.bind_ok_inv run
    have first := socketSet_learned_marks read
    cases lesson with
    | none => cases (Library.ok_pair_inj run).2; exact first
    | some =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact first
  have heldBack : ∀ {i i' : StackDriven.IpState R MB} {tick} {b a : Socks},
      deliver_ip_held (socketUpper tcp udp) i b tick = ok (i', a) → TcpRoomMarksSame b.tcp a.tcp := by
    intro i i' tick b a run
    unfold deliver_ip_held at run
    obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨mid, _⟩, off, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    have first : TcpRoomMarksSame b.tcp mid.tcp := by
      cases held with
      | none => cases (Library.ok_pair_inj off).1; exact .refl _
      | some =>
        obtain ⟨⟨_, _⟩, arrived, off⟩ := Library.bind_ok_inv off
        obtain ⟨_, _, off⟩ := Library.bind_ok_inv off
        cases (Library.ok_pair_inj off).1
        exact socketSet_arrive_marks arrived
    exact first.trans (learned read)
  unfold deliver_ip_packet at run
  obtain ⟨⟨act, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases act with
  | Done =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact socketSet_unblocked_marks told
  | Up =>
    obtain ⟨isErr, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrived, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have first := socketSet_arrive_marks arrived
    cases isErr with
    | false => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact first
    | true =>
      obtain ⟨⟨_, _⟩, read, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
      exact first.trans (learned read)
  | Held =>
    obtain ⟨⟨_, _⟩, delivered, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact heldBack delivered
  | Refused => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact .refl _

private theorem ip_refused_marks {st out : Stack R MB} {mid after : Socks} {now why}
    (run : Stack.ip_refused (socketUpper tcp udp) st mid now why = ok (out, after)) :
    TcpRoomMarksSame mid.tcp after.tcp := by
  unfold Stack.ip_refused at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact socketSet_unblocked_marks told

theorem deliver_frame_marks {st st' : Stack R MB} {before after : Socks} {frame}
    (run : Stack.deliver_frame (socketUpper tcp udp) st before frame = ok (st', after)) :
    TcpRoomMarksSame before.tcp after.tcp := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  cases a with
  | Done =>
    unfold Stack.link_took at step
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socketSet_unblocked_marks told
  | Up =>
    obtain ⟨⟨o, _, mid⟩, delivered, step⟩ := Library.bind_ok_inv step
    refine (deliver_ip_packet_marks delivered).trans ?_
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact .refl _
    | some => exact ip_refused_marks step
  | Held =>
    obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socketSet_unblocked_marks told
  | Refused => cases (Library.ok_pair_inj step).2; exact .refl _

theorem deliver_frame_ip_marks {st st' : Stack R MB} {before after : Socks} {frame}
    (run : Stack.deliver_frame_ip (socketUpper tcp udp) st before frame = ok (st', after)) :
    TcpRoomMarksSame before.tcp after.tcp := by
  unfold Stack.deliver_frame_ip Stack.deliver_frame_slow at run
  obtain ⟨empty, _, run⟩ := Library.bind_ok_inv run
  cases empty with
  | true => exact deliver_frame_marks run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨limit, _, run⟩ := Library.bind_ok_inv run
    by_cases fits : Slice.len frame ≤ limit
    · rw [ite_eq_left fits] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨version, _, run⟩ := Library.bind_ok_inv run
      by_cases four : version = 4#u8
      · rw [ite_eq_left four] at run
        obtain ⟨⟨o, _, mid⟩, delivered, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        refine (deliver_ip_packet_marks delivered).trans ?_
        cases o with
        | none => cases (Library.ok_pair_inj step).2; exact .refl _
        | some => exact ip_refused_marks step
      · rw [ite_eq_right four] at run
        exact deliver_frame_marks run
    · rw [ite_eq_right fits] at run
      exact deliver_frame_marks run

theorem deliver_frame_eth_marks {st st' : Stack R MB} {before after : Socks} {frame}
    (run : Stack.deliver_frame_eth (socketUpper tcp udp) st before frame = ok (st', after)) :
    TcpRoomMarksSame before.tcp after.tcp := by
  unfold Stack.deliver_frame_eth Stack.deliver_frame_slow at run
  dsimp only at run
  split at run
  · split at run
    · obtain ⟨limit, _, run⟩ := Library.bind_ok_inv run
      by_cases fits : Slice.len frame ≤ limit
      · rw [ite_eq_left fits] at run
        iterate 20 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o, _, mid⟩, delivered, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).2
          refine (deliver_ip_packet_marks delivered).trans ?_
          cases o with
          | none => cases (Library.ok_pair_inj step).2; exact .refl _
          | some => exact ip_refused_marks step
        · exact deliver_frame_marks run
      · rw [ite_eq_right fits] at run
        exact deliver_frame_marks run
    · exact deliver_frame_marks run
  · exact deliver_frame_marks run

theorem receive_frames_marks {isIp acquiring : Bool} {s next : iface.InterfaceOf R MB} {tick : time.Instant}
    {d d' : D} {before after : Socks} {received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick d before =
      ok (received, next, d', after)) : TcpRoomMarksSame before.tcp after.tcp := by
  have loop : ∀ {s0 : iface.InterfaceOf R MB} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res →
      TcpRoomMarksSame b0.tcp res.2.2.2.tcp := by
    intro s0 d0 b0 rec0 res walk
    induction walk with
    | stop _ => exact .refl _
    | step _ delivered _ _ ih =>
      refine TcpRoomMarksSame.trans ?_ ih
      unfold deliverForBranch at delivered
      cases acquiring with
      | true => exact deliver_frame_marks delivered
      | false =>
        cases isIp with
        | true => exact deliver_frame_ip_marks delivered
        | false => exact deliver_frame_eth_marks delivered
  exact loop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run)

/-! ### Frames sent -/

theorem tcp_step_marks {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set = ok (went, s', dev', set')) :
    TcpRoomMarksSame set.tcp set'.tcp := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, _, _, rfl⟩ := step
      exact ⟨rfl, rfl, rfl, id⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have first : TcpRoomMarksSame set.tcp set1.tcp := by
        unfold iface.egress.InterfaceOf.send_tcp_ip at send
        obtain ⟨⟨held, _⟩, _, send⟩ := Library.bind_ok_inv send
        simp only [Std.uncurry_apply_pair] at send
        cases held with
        | none => simp only [ok.injEq, Prod.mk.injEq] at send; obtain ⟨_, _, rfl, _⟩ := send; exact ⟨rfl, rfl, rfl, id⟩
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, send⟩ := Library.bind_ok_inv send
          simp only [Std.uncurry_apply_pair] at send
          obtain ⟨_, _, send⟩ := Library.bind_ok_inv send
          simp only [ok.injEq, Prod.mk.injEq] at send
          obtain ⟨_, _, rfl, _⟩ := send
          exact ⟨rfl, rfl, rfl, id⟩
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨_, _, _, rfl⟩ := step; exact first)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, _, _, rfl⟩ := step
      exact ⟨rfl, rfl, rfl, id⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have first : TcpRoomMarksSame set.tcp set1.tcp := by
        unfold iface.egress.InterfaceOf.send_tcp_eth at send
        obtain ⟨⟨held, _⟩, _, send⟩ := Library.bind_ok_inv send
        simp only [Std.uncurry_apply_pair] at send
        cases held with
        | none => simp only [ok.injEq, Prod.mk.injEq] at send; obtain ⟨_, _, rfl, _⟩ := send; exact ⟨rfl, rfl, rfl, id⟩
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, send⟩ := Library.bind_ok_inv send
          simp only [Std.uncurry_apply_pair] at send
          obtain ⟨_, _, send⟩ := Library.bind_ok_inv send
          simp only [ok.injEq, Prod.mk.injEq] at send
          obtain ⟨_, _, rfl, _⟩ := send
          exact ⟨rfl, rfl, rfl, id⟩
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨_, _, _, rfl⟩ := step; exact first)

theorem turn_marks {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) : TcpRoomMarksSame set.tcp set'.tcp := by
  have tcpRun : ∀ {udpMay' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D} {set0 set1 : Socks}
      {sent0 sent1 : Bool} {w : iface.Went},
      TcpTurnRun isIp driver tcp udp ts udpMay' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      TcpRoomMarksSame set0.tcp set1.tcp := by
    intro _ _ _ _ _ _ _ _ _ _ walk
    induction walk with
    | stop _ step | sentYield step _ _ => exact tcp_step_marks step
    | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ => exact (tcp_step_marks step).trans ⟨rfl, rfl, rfl, id⟩
    | sentMore step _ _ _ ih => exact (tcp_step_marks step).trans ih
    | sentMoreWake step _ _ _ _ _ ih =>
      refine (tcp_step_marks step).trans (TcpRoomMarksSame.trans ?_ ih)
      exact ⟨rfl, rfl, rfl, id⟩
  have tcpTurn : ∀ {udpMay' changed0 changed1 : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {w : iface.Went},
      iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s0 ts dev0 set0 udpMay' changed0 =
        ok (w, s1, dev1, set1, changed1) → TcpRoomMarksSame set0.tcp set1.tcp := by
    intro _ _ _ _ _ _ _ _ _ _ turned
    obtain ⟨_, _, _, walk, done, rfl, _⟩ := tcp_turn_to_run turned
    refine (tcpRun walk).trans ?_
    unfold sockets.tcp.TcpSockets.egress_done at done
    split at done
    · obtain rfl := Library.ok_inj done; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
      obtain rfl := Library.ok_inj done
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  have udpRun : ∀ {tcpDue' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D} {set0 set1 : Socks}
      {sent0 sent1 : Bool} {w : iface.Went},
      UdpTurnRun isIp driver tcp udp ts tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w → set1.tcp = set0.tcp := by
    intro _ _ _ _ _ _ _ _ _ _ walk
    induction walk with
    | stop _ step | sentYield step _ => exact udp_step_tcp_eq _ step
    | sentMore step _ _ ih => exact ih.trans (udp_step_tcp_eq _ step)
  have udpTurn : ∀ {tcpDue' changed0 changed1 : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {w : iface.Went},
      iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s0 ts dev0 set0 tcpDue' changed0 =
        ok (w, s1, dev1, set1, changed1) → TcpRoomMarksSame set0.tcp set1.tcp := by
    intro _ _ _ _ _ _ _ _ _ _ turned
    obtain ⟨_, walk, _⟩ := udp_turn_to_run turned
    rw [udpRun walk]
    exact .refl _
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨firstTcp, _, run⟩ := Library.bind_ok_inv run
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨_, _, set1, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have one : TcpRoomMarksSame set.tcp set1.tcp := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨_, _, rfl, _⟩ := first; exact .refl _
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, set2, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨_, _, rfl, _⟩ := first
        exact tcpTurn turned
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨_, _, _, rfl, _⟩ := run; exact one
    | Nothing =>
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨_, _, _, rfl, _⟩ := run; exact one
      | true => exact one.trans (udpTurn run)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨_, _, set1, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have one : TcpRoomMarksSame set.tcp set1.tcp := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨_, _, rfl, _⟩ := first; exact .refl _
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, set2, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨_, _, rfl, _⟩ := first
        exact udpTurn turned
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨_, _, _, rfl, _⟩ := run; exact one
    | Nothing =>
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨_, _, _, rfl, _⟩ := run; exact one
      | true => exact one.trans (tcpTurn run)

end StackGlue.Poll
