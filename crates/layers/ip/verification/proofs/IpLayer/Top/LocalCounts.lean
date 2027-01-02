import IpLayer.Top.LocalCall
import IpLayer.Top.Report4

/-! # A call for a packet that stays inside counts no ICMPv4 error

Linux limits no error inside the host, and `v4::report` takes no token for one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerMoves IpLayerV4

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {n : Nat}

private theorem refused_local_counts {why} (run : Host.refused_local mem h now why = ok h') (within : ErrorsWithin h.limit4 n) :
    ErrorsWithin h'.limit4 n := by
  have ticked {t c} (ran : Host.tick mem h now = ok (t, c)) : ErrorsWithin c.limit4 n := (host_tick_moves ran).1.limit4 ▸ within
  walk run h'
  unfold Host.refused_local
  answer_steps
  all_goals first
    | exact within
    | exact fun _ ran => v6_refused_keeps_limit4 ran ▸ ticked (by assumption)
    | exact fun _ ran => (v4_refused_counts ran (ticked (by assumption))).resolve_right fun more => Bool.noConfusion more.1

private theorem path_too_big_local_limit4 {told} (run : Host.path_too_big_local mem h now told = ok h') :
    h'.limit4 = h.limit4 := by
  have written {t : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
      (first : t.limit4 = h.limit4) (frame : x = Std.bind x fun r => ok (withPaths t (hostPaths r))) {r} (ran : x = ok r) :
      r.limit4 = h.limit4 := by
    rw [ran, Std.bind_ok, ok.injEq] at frame
    rw [frame]; exact first
  walk run h'
  unfold Host.path_too_big_local
  answer_steps
  all_goals first
    | exact (host_tick_moves (by assumption)).1.limit4
    | exact fun _ ran => written (host_tick_moves (by assumption)).1.limit4 (lower_path_paths_only ..) ran
    | exact fun _ ran => written (host_tick_moves (by assumption)).1.limit4 (too_big6_paths_only ..) ran

theorem LocalCall.counts (call : LocalCall mem now h h') (within : ErrorsWithin h.limit4 n) : ErrorsWithin h'.limit4 n := by
  cases call with
  | ticks run => exact (host_set_now_moves run).limit4 ▸ within
  | drops run => exact (host_settle_owed_moves run).limit4 ▸ within
  | wraps run => obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := IpEffect.host_wrap_writes run; exact within
  | leaves run =>
    unfold Host.emit_icmp_at at run
    obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact (host_tick_moves tick).1.limit4 ▸ within
  | arrives run => exact (arrive_local_rests run).2 ▸ within
  | refuses run => exact refused_local_counts run within
  | learns run => exact path_too_big_local_limit4 run ▸ within

end IpLayerTop
