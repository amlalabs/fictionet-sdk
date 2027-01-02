import FictionetLayerIpCounted.Host_path_mtu_clock
import FictionetLayerIpCounted.Host_set_now
import FictionetLayerIpCounted.Host_tick
import IpWork.Waits

/-! # What a call leaves of the host's sizes

The bounds on work read the lengths of the host's tables and the messages of its ring. A call that writes no table and leaves the ring in
order keeps them all: `HostKept mem n`, where `n` is the most messages it adds. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after last : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cost : Nat}

structure HostKept (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (n : Nat) (host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Prop where
  queue : icmp.Icmp.Kept mem host.icmp after.icmp
  owed : after.icmp.len.val ≤ host.icmp.len.val + n
  v4 : after.v4_len = host.v4_len
  routes4 : after.routes4_len = host.routes4_len
  groups4 : after.groups4_len = host.groups4_len
  v6 : after.v6_len = host.v6_len
  routes6 : after.routes6_len = host.routes6_len
  groups6 : after.groups6_len = host.groups6_len

namespace HostKept

variable {m n : Nat}

theorem refl : HostKept mem 0 host host := ⟨.refl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mono (kept : HostKept mem m host after) (more : m ≤ n) : HostKept mem n host after :=
  { kept with owed := kept.owed.trans (Nat.add_le_add_left more _) }

theorem trans (one : HostKept mem m host after) (two : HostKept mem n after last) : HostKept mem (m + n) host last :=
  ⟨one.queue.trans two.queue, by have := one.owed; have := two.owed; omega, two.v4.trans one.v4, two.routes4.trans one.routes4, two.groups4.trans one.groups4,
    two.v6.trans one.v6, two.routes6.trans one.routes6, two.groups6.trans one.groups6⟩

/-- A call that writes the ring alone. -/
theorem of_queue {ring} (kept : icmp.Icmp.Kept mem host.icmp ring) (owed : ring.len.val ≤ host.icmp.len.val + n) :
    HostKept mem n host { host with icmp := ring } :=
  ⟨kept, owed, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem waits (kept : HostKept mem n host after) (waits : icmp.Icmp.Waits mem host.icmp) : icmp.Icmp.Waits mem after.icmp :=
  kept.queue.waits waits

end HostKept

/-- The host is `after` of `kept` but for fields that `HostKept` does not read. -/
macro "same_sizes " kept:term : tactic =>
  `(tactic| (have same := $kept
             exact ⟨same.queue, same.owed, same.v4, same.routes4, same.groups4, same.v6, same.routes6, same.groups6⟩))

/-- A call that only moves clocks: the tables and the ring are as they were. -/
structure Clocked (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Prop extends HostKept mem 0 host after where
  icmp : after.icmp = host.icmp

theorem Clocked.refl : Clocked mem host host := ⟨.refl, rfl⟩

theorem Clocked.len (clocked : Clocked mem host after) : after.icmp.len = host.icmp.len := congrArg (·.len) clocked.icmp

theorem Clocked.trans (one : Clocked mem host after) (two : Clocked mem after last) : Clocked mem host last :=
  ⟨one.toHostKept.trans two.toHostKept, two.icmp.trans one.icmp⟩

theorem Host.set_now_clocked (run : (Host.set_now mem host now).run = ok (after, cost)) : Clocked mem host after := by
  unfold Host.set_now at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
    exact ⟨⟨.refl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem Host.tick_clocked {at_ : U64} (run : (Host.tick mem host now).run = ok ((at_, after), cost)) : Clocked mem host after := by
  unfold Host.tick at run
  run_walk run
  all_goals
    cases (Counted.run_pure_value_ok run).1
    exact ⟨⟨.refl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem Host.path_mtu_clock_clocked (run : (Host.path_mtu_clock mem host now).run = ok (after, cost)) : Clocked mem host after := by
  unfold Host.path_mtu_clock at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
    first
    | exact .refl
    | have ticked := Host.tick_clocked (by assumption)
      exact ⟨⟨ticked.queue, ticked.owed, ticked.v4, ticked.routes4, ticked.groups4, ticked.v6, ticked.routes6, ticked.groups6⟩, ticked.icmp⟩

end fictionet_layer_ip.Counted
