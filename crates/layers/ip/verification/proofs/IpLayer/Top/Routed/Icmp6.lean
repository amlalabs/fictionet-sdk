import IpLayer.Top.Routed.Learned6
import IpLayer.Top.Routed.Deliver6

/-! # An ICMPv6 message that is no Echo Request arrives -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- **Any other ICMPv6 message in a whole IPv6 packet arrives.** The host sends no reply. It can lower an estimate for a quoted Echo Reply or hand an error to a transport. -/
theorem arrive_icmp6 {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (now : U64) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8) (group : Bool)
    {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (upper : header.tail = .Upper 58#u8 offset) (other : byteAt (wire p.val) offset.val ≠ 128) :
    ∃ a s' st0 st' ev router, (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s') ∧
      Answered6 mem c₀ h (callNow now) s st ev (st.takenFor6 c₀ (callNow now) (wire p.val)) router st0 s' st' ∧
      st'.q.owed = st0.q.owed ∧
      ((a = .Done ∧ (ev = .recv6 (wire p.val) group .none ∨
          ∃ act, ev = .icmp6 (callNow now).val (wire p.val) group .none act [])) ∨
        ∃ protocol e out act, a = .Up (.Upward (.Error protocol e)) ∧ ReadUp6 (.Upward (.Error protocol e)) (.upward out) ∧
          ev = .icmp6 (callNow now).val (wire p.val) group out act []) := by
  rcases at_.arrive_message6 now forward group decode upper with
    ⟨s', _, st0, st', run, answered, ⟨rfl, rfl⟩ | ⟨asks, -⟩⟩ | ⟨s1, host, q, at1, redirect, idle, message, accepted, quiet, ⟨time, aged, -, run⟩ | ⟨asks, -⟩⟩
  · exact ⟨.Done, s', _, _, _, none, run, answered, rfl, .inl ⟨rfl, .inl rfl⟩⟩
  all_goals try exact absurd asks.1 other
  obtain ⟨a, out, act, after, paths, ran, learned, step, told⟩ :=
    v6_icmp_told mem (cfg := hostConfigTaking h.host _) (fun _ => rfl) host q
      (callNow now) group message accepted (.inl other) quiet.left.inv.unchanged6
      (quiet.left.inv.reports time.symm aged rfl rfl rfl message.inside message.limit)
  rw [ran, bind_ok] at run
  have left := quiet.left.learned6 learned
  have shape := learned.2.1
  generalize paths.paths = estimates at shape
  subst shape
  refine ⟨a, { s1 with host := after }, { st with q }, _, .icmp6 (callNow now).val (wire p.val) group out act [], none, run,
    quiet.answered (host' := after) (estimates := estimates) (fragmented := q.sent6Frag) at1 redirect idle
      message accepted nofun (by simpa [hostConfigWithStatic] using step)
      (fun request => (accepted.not_echo other request).elim) (by simp) (by simpa only [List.append_nil] using left)
      (by rw [learned.1]; rfl) (by rw [learned.1]; rfl) (by rw [learned.1]; exact time), by simp, ?_⟩
  cases a with
  | Done => cases told; exact .inl ⟨rfl, .inr ⟨act, rfl⟩⟩
  | Up above =>
    rcases above with (⟨protocol, d⟩ | ⟨protocol, e⟩) | _
    · cases out with
      | transport => obtain ⟨up, -⟩ := step; cases act <;> first | exact up.elim | cases up
      | _ => exact told.elim
    · exact .inr ⟨protocol, e, out, act, rfl, told, rfl⟩
    · exact told.elim
  | Held | Refused _ => exact told.elim

end IpLayerTop
