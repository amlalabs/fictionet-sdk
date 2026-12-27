import IpLayer.Step.Expire
import IpLayer.Effect.Ip.Wake
import IpLayer.Effect.Ip.Unblocked

/-! A maximum wake leaves no reassembly deadline. If a packet is queued,
clearing the deferral makes the next wake immediate. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue IpLayerExpire IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem max_wake_reasm_empty
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (w : U64)
    (inv : IpInv mem c e4 e6 g4 g6 s q)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w)
    (never : w.val = U64.max) : q.reasm = [] := by
  obtain ⟨front, read, _, _⟩ := front_spec mem s.host.icmp q.owed inv.owed
  obtain ⟨wake, woke, bound⟩ := IpEffect.ip_wake_readable mem s (Or.inl ⟨inv.routes4Empty, inv.routes6Empty⟩) ⟨front, read⟩
  have same := Library.ok_inj (woke.symm.trans run)
  subst wake
  cases entries : q.reasm with
  | nil => rfl
  | cons entry rest =>
    obtain ⟨before, finite⟩ :=
      earliest_le_first_timeout mem c e4 e6 g4 g6 s q inv entry (by simp [entries])
    omega

theorem unblocked_wake_for_owed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (noRoutes : IpEffect.NoRoutes s.host) (owed : Owes mem s.host.icmp q.owed) (pending : q.owed ≠ []) :
    ∃ released,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem s =
        ok released ∧
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem released =
        ok 0#u64 := by
  refine ⟨_, IpEffect.ip_unblocked_effect mem s, ?_⟩
  have nonempty : s.host.icmp.len ≠ 0#usize := by
    intro empty
    apply pending
    apply List.eq_nil_of_length_eq_zero
    have size := owed.frames_len
    rw [empty] at size
    exact size.trans rfl
  rw [IpEffect.ip_wake_exact mem { s with deferred_at := core.num.U64.MAX, retry := none } noRoutes]
  change IpEffect.ipWake mem { s with deferred_at := core.num.U64.MAX, retry := none } = _
  unfold IpEffect.ipWake
  simp [nonempty]

end IpLayerTop

