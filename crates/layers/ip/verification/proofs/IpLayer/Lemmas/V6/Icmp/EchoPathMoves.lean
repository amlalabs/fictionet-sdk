import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Top.Join.ToldPathsOnly
import FictionetLayerIp.Groups.v6_echo_path

/-! # An Echo Reply report changes no settings -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A discarded report changes nothing. A learned one changes only path entries. -/
theorem echo_path_moves {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64} {hd : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {d : Slice U8} {mtu : U32}
    (ran : v6.echo_path mem h t hd at_ d mtu = ok out) : HostMoves now h out := by
  have frame : v6.echo_path mem h t hd at_ d mtu =
      Std.bind (v6.echo_path mem h t hd at_ d mtu) (fun r => ok (withPaths h (hostPaths r))) := by
    unfold v6.echo_path
    frame_steps [← too_big6_paths_only]
  rw [ran, bind_ok, ok.injEq] at frame
  rw [frame]
  exact .same rfl rfl ⟨rfl, rfl⟩

end IpLayerMoves
