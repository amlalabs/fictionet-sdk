import FictionetLayerIp
import Library

/-! `Host.join_group6` refuses every group on a link under the IPv6 minimum MTU; on another it
changes the table of IPv6 groups, and nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem join_group6_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U128) :
    Host.join_group6 mem host group = (do
      if host.config.mtu < v6.MTU_MIN then ok (false, host)
      else
        let (joined, table, len) ← multicast.join_group6 host.groups6.to_slice host.groups6_len group
        ok (joined, { host with
          groups6_len := len, groups6 := Array.from_slice host.groups6 table })) := by
  unfold Host.join_group6
  simp only [lift, Array.to_slice_mut, bind_ok]
  rfl

/-- Only the table of IPv6 groups changes. -/
theorem join_group6_frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {group : U128} {joined : Bool}
    (run : Host.join_group6 mem host group = ok (joined, after)) :
    ∃ groups len, after = { host with groups6_len := len, groups6 := groups } := by
  rw [join_group6_eq] at run
  split at run
  · obtain rfl := (Library.ok_pair_inj run).2; exact ⟨host.groups6, host.groups6_len, rfl⟩
  · obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := (Library.ok_pair_inj run).2; exact ⟨_, _, rfl⟩

end IpEffect
