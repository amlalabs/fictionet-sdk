import StackProofs.Top.Accept.MessagesCount
import StackProofs.Top.Glue.PollIpNoWaitKept
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsIpFrames

/-! # What the frames that came tell of the state of IP

On bare IP, while no fragment comes, IP counts at most one error for each frame that is no Echo Request, and waits for
nothing (`frames_tell`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (LinkMemory)
open fictionet_layer_ip IpLayerTop
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {lm : LinkMemory} {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What the packets `read` tell of IP, if none of them is a fragment. -/
def FramesTell (read : List (List U8)) (ip : StackEffect.StackIp im) : Prop :=
  (∀ f ∈ read, word f 6 % 16384 = 0) → ErrorsWithin ip.host.limit4 (read.filter notEcho).length ∧ NoWait ip

/-- A configuration tells nothing else of IP. -/
theorem frames_tell_configure (read : List (List U8)) : ConfigureKeepsIp lm im (FramesTell read) :=
  fun _ _ _ _ _ _ _ _ ran held whole =>
    ⟨by rw [stack_configure_keeps_limit4 ran]; exact (held whole).1,
      configure_no_wait _ _ _ _ _ _ _ _ ran (held whole).2⟩

theorem frames_tell : IpAlong (lm := lm) (im := im) tcp udp .Ip FramesTell where
  quiet read := ((quiet_errors _).and noWaitKeeper.toIpQuietKeeper).under _
  frame {read} _ _ _ _ frame bare ran held whole := by
    have last := whole _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨errors, waits⟩ := held fun f member => whole f (List.mem_append_left _ member)
    refine ⟨?_, deliver_frame_keeps_ip_property noWaitKeeper.toIpAnswerKeeper _ (fun _ => noWaitKeeper.arrive) ran waits⟩
    rw [List.filter_append, List.length_append]
    rcases frame_counts bare last ran errors with same | ⟨more, other⟩
    · exact ⟨same.1, same.2.trans (by omega)⟩
    · simpa [other] using more

#print axioms frames_tell

end StackAccept
