import StackProofs.Top.Glue.PollPublicIngressSingleCalls
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicAcquisition
import StackProofs.Top.Glue.PollNativeOwedOutputPrefix
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! # Link and IP over each native call of `poll_ingress_single`, on both media -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- Where the lower histories stand. `target` is the time up to which Link's has
been read. -/
structure IngressLowerLog (E : Type) where
  target : U64
  link : List E
  linkCrossed : List PollLinkEv
  ip : List IpNativeRoutedEv
  ipCrossed : List IpEv

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}

/-- Link and IP at a native state: their histories, the cached UDP sources and the
clocks. Link may stand behind the stack's clock. -/
structure IngressLowerLive (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (log : IngressLowerLog E) (stack : Stack R MB) : Prop where
  lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor stack log.target log.link log.linkCrossed log.ip
    log.ipCrossed
  sources : StackUdpSourcesValid stack
  ready : LowerStackReady stack

/-- What Link and IP gained between two states. The device frames in Link's history
are exactly `frames`, each received, and IP emitted no packet. -/
structure IngressLowerGained (frames : List (Slice U8)) (before after : IngressLowerLog E)
    (linkCrossed : List PollLinkEv) (ipCrossed : List IpEv) : Prop where
  linkLog : ∃ events, after.link = before.link ++ events
  ipLog : ∃ events, after.ip = before.ip ++ events
  linkHistory : after.linkCrossed = before.linkCrossed ++ linkCrossed
  ipHistory : after.ipCrossed = before.ipCrossed ++ ipCrossed
  frames : linkDeviceFrames linkCrossed = frames.map fun frame => .received frame.val
  noPacket : IpEvDeltaNoUnit ipCrossed

variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : StartSix} {ctor : Whole.State → Prop}

/-- A frame at a Link that stands behind the clock is taken as at one that does
not, so a law for the second is enough. -/
theorem ColdWildcardLowerAt.deliver_at_clock {Q : Type} {upper : Upper Q} {start final : Stack R MB} {before after : Q}
    {frame : Slice U8} {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv}
    {ih : List IpEv} (live : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor start target ll lh il ih)
    (run : Stack.deliver_frame upper start before frame = ok (final, after)) :
    ∃ link, ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor { start with link } ll lh il ih ∧
      Stack.deliver_frame upper { start with link } before frame = ok (final, after) ∧
      ∀ {linkCrossed ipCrossed}, LinkFrameCrossed upper { start with link } before frame linkCrossed ipCrossed →
        LinkFrameCrossed upper start before frame linkCrossed ipCrossed := by
  rcases live with staged | aligned
  · have same_ := laws.arrive_bridge { bytes := frame } staged.link staged.targetTime
    refine ⟨_, ⟨laws.at_target staged.link, staged.ip, staged.clock⟩,
      (deliver_frame_eq_of_link_arrive_eq same_).symm.trans run, ?_⟩
    intro _ _ crossed
    cases crossed with
    | taken arrived => exact .taken (same_.trans arrived)
    | untaken arrived => exact .untaken (same_.trans arrived)
    | refused arrived => exact .refused (same_.trans arrived)
    | up arrived crossed => exact .up (same_.trans arrived) crossed
  · exact ⟨start.link, aligned, run, id⟩

/-- The histories with these events at their ends. -/
def IngressLowerLog.add (log : IngressLowerLog E) (link : List E) (linkCrossed : List PollLinkEv)
    (ip : List IpNativeRoutedEv) (ipCrossed : List IpEv) : IngressLowerLog E :=
  ⟨log.target, log.link ++ link, log.linkCrossed ++ linkCrossed, log.ip ++ ip, log.ipCrossed ++ ipCrossed⟩

theorem IngressLowerGained.add {log : IngressLowerLog E} {frames : List (Slice U8)} {link : List E}
    {linkCrossed : List PollLinkEv} {ip : List IpNativeRoutedEv} {ipCrossed : List IpEv}
    (device : linkDeviceFrames linkCrossed = frames.map fun frame => .received frame.val)
    (noPacket : IpEvDeltaNoUnit ipCrossed) :
    IngressLowerGained frames log (log.add link linkCrossed ip ipCrossed) linkCrossed ipCrossed :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, device, noPacket⟩

theorem IngressLowerGained.refl (log : IngressLowerLog E) : IngressLowerGained [] log log [] [] where
  linkLog := ⟨[], (List.append_nil _).symm⟩
  ipLog := ⟨[], (List.append_nil _).symm⟩
  linkHistory := (List.append_nil _).symm
  ipHistory := (List.append_nil _).symm
  frames := rfl
  noPacket := by simp [IpEvDeltaNoUnit]

theorem IngressLowerGained.trans {first second : List (Slice U8)} {a b c : IngressLowerLog E}
    {linkCrossed linkCrossed' : List PollLinkEv} {ipCrossed ipCrossed' : List IpEv}
    (left : IngressLowerGained first a b linkCrossed ipCrossed)
    (right : IngressLowerGained second b c linkCrossed' ipCrossed') :
    IngressLowerGained (first ++ second) a c (linkCrossed ++ linkCrossed') (ipCrossed ++ ipCrossed') where
  linkLog := by
    obtain ⟨_, one⟩ := left.linkLog
    obtain ⟨_, two⟩ := right.linkLog
    exact ⟨_, by rw [two, one, List.append_assoc]⟩
  ipLog := by
    obtain ⟨_, one⟩ := left.ipLog
    obtain ⟨_, two⟩ := right.ipLog
    exact ⟨_, by rw [two, one, List.append_assoc]⟩
  linkHistory := by rw [right.linkHistory, left.linkHistory, List.append_assoc]
  ipHistory := by rw [right.ipHistory, left.ipHistory, List.append_assoc]
  frames := by rw [linkDeviceFrames_append, left.frames, right.frames, List.map_append]
  noPacket := left.noPacket.append right.noPacket

/-- The clock a layer is called with grows with the stack's. -/
private theorem callNow_mono {a b : U64} (le : a.val ≤ b.val) :
    (Machines.callNow a).val ≤ (Machines.callNow b).val := by
  have top : U64.max = 18446744073709551615 := by rw [U64.max_eq]
  unfold Machines.callNow
  split <;> split <;> simp_all <;> omega

/-- The clock advance leaves both lower histories as they are. -/
theorem IngressLowerLive.clock {before timed : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    {log : IngressLowerLog E} (live : IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log before.stack)
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (eff, timed)) :
    IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log timed.stack := by
  have stack := iface_advance_time_stack advance
  obtain ⟨ready, mono, _⟩ := advance_time_keeps_ready advance live.ready
  have calls : callTime before.stack.last_now ≤ callTime timed.stack.last_now := by unfold callTime; omega
  refine ⟨?_, live.sources.of_cache_eq (by rw [stack]) (by rw [stack]), ready⟩
  rcases live.lower with staged | aligned
  · refine .inl ⟨?_, staged.targetTime.trans (callNow_mono mono), ?_, ?_⟩
    · rw [stack]; exact staged.link
    · rw [stack]; exact staged.ip
    · rw [show timed.stack.ip = before.stack.ip by rw [stack]]; exact staged.clock.trans calls
  · refine .inr ⟨?_, ?_, ?_⟩
    · rw [stack]; exact aligned.link
    · rw [stack]; exact aligned.ip
    · rw [show timed.stack.ip = before.stack.ip by rw [stack]]; exact aligned.clock.trans calls

/-- The switch that lets IP take an IPv4 address changes IP only. -/
theorem IngressLowerLive.acquiring {before after : Stack R MB} {active : Bool} {log : IngressLowerLog E}
    (live : IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log before)
    (run : Stack.set_acquiring4 before active = ok after) :
    ∃ log' ipCrossed, IngressLowerGained [] log log' [] ipCrossed ∧
      IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log' after := by
  have ready := (set_acquiring4_keeps_ready run live.ready).1
  obtain ⟨_, ipCrossed, lower, noPacket⟩ : ∃ ipEvents ipCrossed, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor
      after log.target log.link log.linkCrossed (log.ip ++ ipEvents) (log.ipCrossed ++ ipCrossed) ∧
      IpEvDeltaNoUnit ipCrossed := by
    rcases live.lower with staged | aligned
    · obtain ⟨ip, native, _, reached⟩ :=
        staged.ip.set_acquiring4_step (match before.link.medium with | .Ethernet => active | .Ip => false)
      have written : after = { before with ip } := by
        unfold Stack.set_acquiring4 at run
        cases medium : before.link.medium <;>
          simp only [medium, Bool.and_true, Bool.and_false] at native run <;>
          rw [native, Std.bind_ok] at run <;> exact (Library.ok_inj run).symm
      subst written
      refine ⟨_, _, .inl ⟨staged.link, staged.targetTime, reached, ?_⟩, by simp [IpEvDeltaNoUnit]⟩
      change ip.host.now.val ≤ _
      rw [ip_set_acquiring4_keeps_now native]
      exact staged.clock
    · exact ⟨_, _, .inr (coldWildcardIngress_set_acquiring4 aligned live.sources run).2.2.2, by simp [IpEvDeltaNoUnit]⟩
  have sources : StackUdpSourcesValid after := by
    unfold Stack.set_acquiring4 at run
    cases medium : before.link.medium <;> rw [medium] at run <;>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run <;>
      cases Library.ok_inj run <;> exact live.sources.of_cache_eq rfl rfl
  exact ⟨log.add [] [] _ ipCrossed, ipCrossed, .add rfl noPacket, by simpa [IngressLowerLog.add] using lower, sources,
    ready⟩

/-- IP's addresses are copied to the stack. Link and IP stay. -/
theorem IngressLowerLive.addresses {before after : Stack R MB} {changed : Bool} {log : IngressLowerLog E}
    (live : IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log before)
    (run : Stack.sync6 before = ok (changed, after)) :
    IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log after := by
  refine ⟨live.lower.sync6 run, live.sources.sync6 run live.lower.ip.stack_copied_udpSourcesValid, ?_⟩
  unfold Stack.sync6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact live.ready
  · obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨link, ip, _, now, due, _⟩ := copied_preserves_layers copy
    exact ⟨by rw [due, link]; exact live.ready.linkDue, by rw [link, now]; exact live.ready.linkClock,
      by rw [ip, now]; exact live.ready.ipClock⟩

/-- Link's notices go up to IP. No frame crosses the device. -/
theorem IngressLowerLive.notices {Q : Type} {upper : Upper Q} {before after : Stack R MB} {set set' : Q}
    {log : IngressLowerLog E}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) (live : IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log before)
    (run : Stack.drain_link_up upper before set = ok (after, set')) :
    ∃ log' linkCrossed ipCrossed, IngressLowerGained [] log log' linkCrossed ipCrossed ∧
      IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log' after := by
  obtain ⟨_, _, _, _, lower, frames, noPacket⟩ := live.lower.drain_link_up_device_frames_ip_delta hands ipMtu run
  obtain ⟨sources, addresses, _⟩ := drain_link_up_keeps_udp_source_fields upper run
  exact ⟨log.add _ _ _ _, _, _, .add frames noPacket, lower,
    live.sources.of_cache_eq sources addresses, (drain_link_up_keeps_ready upper run live.ready).1⟩

/-- One frame. It is the one frame Link's history gains. -/
theorem IngressLowerLive.deliver {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {frame : Slice U8}
    {log : IngressLowerLog E}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) (live : IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log before)
    (run : Stack.deliver_frame (socketUpper tcp udp) before set frame = ok (after, set')) :
    ∃ log' linkCrossed ipCrossed, IngressLowerGained [frame] log log' linkCrossed ipCrossed ∧
      LinkFrameCrossed (socketUpper tcp udp) before set frame linkCrossed ipCrossed ∧
      IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log' after := by
  obtain ⟨_, aligned, atClock, same_⟩ := live.lower.deliver_at_clock run
  obtain ⟨_, _, _, _, lower⟩ := coldWildcardMany_ingress_lower_of_run tcp udp pack hands aligned.link aligned.ip ipMtu
    aligned.clock atClock
  obtain ⟨sources, addresses, _⟩ := deliver_frame_keeps_udp_source_fields (socketUpper tcp udp) run
  exact ⟨log.add _ _ _ _, _, _, .add lower.crossed.device_frame lower.crossed.ip_no_unit,
    same_ lower.crossed, .inr ⟨lower.link, lower.ip, lower.clock⟩,
    live.sources.of_cache_eq sources addresses, (deliver_frame_keeps_ready (socketUpper tcp udp) run live.ready).1⟩

#print axioms ColdWildcardLowerAt.deliver_at_clock
#print axioms IngressLowerLive.clock
#print axioms IngressLowerLive.acquiring
#print axioms IngressLowerLive.addresses
#print axioms IngressLowerLive.notices
#print axioms IngressLowerLive.deliver

end StackGlue.Poll
