import IpLayer.Effect.Ip.Wake
import IpLayer.Lemmas.Arrive.Answers
import IpLayer.Step.DropTo
import IpLayer.Step.Prepare
import IpLayer.Top.LaterClock

/-! # The calls `Ip.prepare` makes, one after another -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerExpire Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- A run of `prepare` at `now`, from `s` to `next`. It asks for a wake at `want`, brings the clock to the call on a host
with routes (`h1`), ages the learned path sizes (`h2`), settles what it owes (`h3`) and ends the reassemblies whose time
has come (`s1`). What it answers after that changes neither the host nor the reassemblies. -/
structure PrepareRan (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now want : U64) (h1 h2 h3 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s1 next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  later : max (callNow now).val s.host.now.val < U64.max - 1 → max (callNow now).val s.host.now.val < want.val
  timed : ¬ IpEffect.NoRoutes s.host ∧ Host.set_now mem { s.host with want_wake := want } (callNow now) = ok h1 ∨
    IpEffect.NoRoutes s.host ∧ h1 = { s.host with want_wake := want }
  aged : Host.path_mtu_clock mem h1 (callNow now) = ok h2
  settled : Host.settle_owed mem h2 (callNow now) = ok h3 ∨ h3 = h2
  ended : (∃ eff : U64, eff.val = max (callNow now).val h3.now.val ∧ s.reasm.earliest.val ≤ eff.val ∧
      Ip.expire mem { s with host := h3 } eff = ok s1) ∨
    s1 = { s with host := h3 } ∧
      (s.reasm.earliest = core.num.U64.MAX ∨ max (callNow now).val h3.now.val < s.reasm.earliest.val)
  host : next.host = s1.host
  reasm : next.reasm = s1.reasm

theorem prepare_ran {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (o, next)) :
    ∃ want timed aged settled ended, PrepareRan mem s now want timed aged settled ended next := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare at run
  rw [call_time_eq, bind_ok] at run
  obtain ⟨want, woken, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, both, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj both
  obtain ⟨timed, time, run⟩ := Library.bind_ok_inv run
  obtain ⟨aged, age, run⟩ := Library.bind_ok_inv run
  obtain ⟨settled, settle, run⟩ := Library.bind_ok_inv run
  obtain ⟨ended, expire, run⟩ := Library.bind_ok_inv run
  have routes : (s.host.routes4_len ||| s.host.routes6_len != 0#usize) = true ↔ ¬ IpEffect.NoRoutes s.host := by
    rw [bne_iff_ne, Ne, IpEffect.no_routes_iff]
  suffices kept : next.host = ended.host ∧ next.reasm = ended.reasm by
    refine ⟨want, timed, aged, settled, ended, ?_, ?_, age, ?_, ?_, kept.1, kept.2⟩
    · obtain ⟨_, post⟩ := prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
      cases Library.ok_inj (post.run.symm.trans woken)
      exact post.after_now
    · split at time
      · exact .inl ⟨routes.mp ‹_›, time⟩
      · exact .inr ⟨not_not.mp (mt routes.mpr ‹_›), (Library.ok_inj time).symm⟩
    · split at settle
      · exact .inl settle
      · exact .inr (Library.ok_inj settle).symm
    · split at expire
      · obtain ⟨eff, picked, expire⟩ := Library.bind_ok_inv expire
        obtain ⟨_, wake, expire⟩ := Library.bind_ok_inv expire
        cases Library.ok_inj wake
        have value : eff.val = max (callNow now).val settled.now.val :=
          (later_clock_val picked).trans (Nat.max_comm _ _)
        split at expire
        · exact .inl ⟨eff, value, ‹_›, expire⟩
        · rename_i due
          exact .inr ⟨(Library.ok_inj expire).symm, .inr (value ▸ Nat.lt_of_not_le due)⟩
      · exact .inr ⟨(Library.ok_inj expire).symm, .inl (not_not.mp (mt bne_iff_ne.mpr ‹_›))⟩
  refine (?_ : ∀ r, _ = ok r → r.2.host = ended.host ∧ r.2.reasm = ended.reasm) _ run
  answer_steps
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (rename_i cleared
       rw [IpEffect.ip_unblocked_effect] at cleared
       cases Library.ok_inj cleared
       exact ⟨rfl, rfl⟩)

end IpLayerTop
