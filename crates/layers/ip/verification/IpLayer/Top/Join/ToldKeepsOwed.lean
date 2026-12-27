import IpLayer.Top.Join.HostParts
import FictionetLayerIp.Groups.v4_lower_path_loop
import Library
import FictionetLayerIp.Groups.Ip_path_too_big

/-! # Lowering a path MTU reads nothing the host owes and keeps it

`v4::lower_path` (with `Host::lower_pmtu4` and `Host::payload_max4`) and
`Host::too_big6` (with `Host::mtu6`), what `Ip::path_too_big` does after
moving the clock, read the configuration, the clock, the link MTUs and the
path-MTU tables, never the ICMP rate limits or the ICMP messages owed, and
do not write those. So on a host owing something else they answer what they
answer on the host, owing that (`lower_path_owed`, `too_big6_owed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem lower_pmtu4_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (destination : U32) (mtu : U16) :
    Host.lower_pmtu4 mem (withOwed h o) destination mtu =
      Std.bind (Host.lower_pmtu4 mem h destination mtu) (fun r => ok (withOwed r o)) := by
  unfold Host.lower_pmtu4
  frame_steps

theorem lower_path_loop_owed_fuel (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (destination : U32) (corrected : U16) (plateaus : Array U16 9#usize) :
    ∀ (n : Nat) (index : Usize), Usize.max - index.val ≤ n →
      v4.lower_path_loop mem (withOwed h o) destination corrected plateaus index =
        Std.bind (v4.lower_path_loop mem h destination corrected plateaus index)
          (fun r => ok (withOwed r o)) := by
  intro n
  induction n with
  | zero =>
    intro index hk
    unfold v4.lower_path_loop
    simp only [lift, bind_ok]
    have hge : ¬ index < Slice.len (Array.to_slice plateaus) := by scalar_tac
    simp only [hge, ↓reduceIte]
    frame_steps [← lower_pmtu4_owed]
  | succ n ih =>
    intro index hk
    unfold v4.lower_path_loop
    simp only [lift, bind_ok]
    by_cases hlt : index < Slice.len (Array.to_slice plateaus)
    · obtain ⟨index1, hadd, hv⟩ := Library.usize_add_ok index 1#usize (by scalar_tac)
      have hfuel : Usize.max - index1.val ≤ n := by
        have : index.val < (Slice.len (Array.to_slice plateaus)).val := hlt
        have : (Slice.len (Array.to_slice plateaus)).val ≤ Usize.max := by scalar_tac
        have : index1.val = index.val + 1 := by simpa using hv
        omega
      simp only [hlt, ↓reduceIte, hadd, bind_ok]
      frame_steps [← lower_pmtu4_owed, ← ih index1 hfuel]
    · simp only [hlt, ↓reduceIte]
      frame_steps [← lower_pmtu4_owed]

theorem lower_path_loop_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (destination : U32) (corrected : U16) (plateaus : Array U16 9#usize) (index : Usize) :
    v4.lower_path_loop mem (withOwed h o) destination corrected plateaus index =
      Std.bind (v4.lower_path_loop mem h destination corrected plateaus index)
        (fun r => ok (withOwed r o)) :=
  lower_path_loop_owed_fuel mem h o destination corrected plateaus _ index le_rfl

theorem lower_path_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (destination : U32) (t : fictionet_interface_datagrams.TooBig) :
    v4.lower_path mem (withOwed h o) destination t =
      Std.bind (v4.lower_path mem h destination t) (fun r => ok (withOwed r o)) := by
  unfold v4.lower_path
  frame_steps [← lower_pmtu4_owed, ← lower_path_loop_owed]

theorem too_big6_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (destination : U128) (mtu : U32) :
    Host.too_big6 mem (withOwed h o) now destination mtu =
      Std.bind (Host.too_big6 mem h now destination mtu) (fun r => ok (withOwed r o)) := by
  unfold Host.too_big6
  frame_steps

end IpLayerTop
