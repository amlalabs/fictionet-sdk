import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrameHost

/-! # Top-level `Ip` parametric framing and non-reconfiguring RFC step lifting

Completes the `(host.six, host.address_limits)` framing for all top-level `Ip`
operations and provides `IpNativeCapInv.of_shadowStep` and `wholeStep_lift_six`
for lifting non-reconfiguring shadow executions onto capacity-aware states. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section SixLimFrameIp

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {R MB : Usize}

theorem withShadowSix_eq_imp_eq {s1 s2 : StackDriven.IpState R MB} {e6 : List Cidr6}
    (hSh : withShadowSix s1 e6 = withShadowSix s2 e6)
    (hSix : s1.host.six = s2.host.six)
    (hLim : s1.host.address_limits = s2.host.address_limits) : s1 = s2 := by
  have h1 := congrArg (fun u => withSixLimIp u s1.host.six s1.host.address_limits) hSh
  have hL : withSixLimIp (withShadowSix s1 e6) s1.host.six s1.host.address_limits = s1 := rfl
  have hR : withSixLimIp (withShadowSix s2 e6) s1.host.six s1.host.address_limits = s2 := by
    rw [hSix, hLim]; rfl
  exact hL.symm.trans (h1.trans hR)

private theorem bind_congr_ok {α β : Type} {x : Result α} {f g : α → Result β}
    (h : ∀ a, x = ok a → f a = g a) : Std.bind x f = Std.bind x g := by
  cases x with
  | ret a => simp only [bind_ok]; exact h a rfl
  | vis e k =>
    cases e with
    | fail _ => simp only [bind_vis]; congr 1; funext o; exact nomatch o
  | div => simp only [bind_div]

private theorem bind_congr_sixLim {α β : Type} {a1 a2 : Result α} {wrap : α → α} {k1 k2 : α → Result β}
    (ha : a1 = Std.bind a2 (fun r => ok (wrap r)))
    (hk : ∀ r, k1 (wrap r) = k2 r) :
    Std.bind a1 k1 = Std.bind a2 k2 := by
  rw [ha, Std.bind_assoc]
  exact IpLayerTop.bind_congr_fun fun r => by rw [bind_ok]; exact hk r

private theorem bind_congr_read {α β : Type} {a1 a2 : Result α} {k1 k2 : α → Result β}
    (ha : a1 = a2) (hk : ∀ r, k1 r = k2 r) :
    Std.bind a1 k1 = Std.bind a2 k2 := by
  rw [ha]; exact IpLayerTop.bind_congr_fun hk

private theorem bind_congr_pair {α β γ : Type} {m : Result (α × β)} {f g : α × β → Result γ}
    (h : ∀ a b, f (a, b) = g (a, b)) : Std.bind m f = Std.bind m g :=
  IpLayerTop.bind_congr_fun fun ⟨a, b⟩ => h a b

theorem ip_max_sizes4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (q : U32 × U32 × U8)
    (x : Configured6) (lim : Usize × Usize) :
    Ip.max_sizes4 mem (withSixLimIp s x lim) now q = Ip.max_sizes4 mem s now q := rfl

theorem ip_path_too_big_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (x : Configured6) (lim : Usize × Usize) :
    Ip.path_too_big mem (withSixLimIp s x lim) now t =
      Std.bind (Ip.path_too_big mem s now t) (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.path_too_big
  frame_steps [host_tick_sixLim, v4_lower_path_sixLim, host_too_big6_sixLim]

private theorem v4_timed_out_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (g : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    v4.timed_out mem (withSixLimHost h x lim) g at_ now =
      Std.bind (v4.timed_out mem h g at_ now) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v4.timed_out
  frame_steps [v4_host_addressed4_sixLim, v4_source_for_error4_sixLim, v4_send_sixLim]

private theorem v6_timed_out_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (g : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    v6.timed_out mem (withSixLimHost h x lim) g at_ now =
      Std.bind (v6.timed_out mem h g at_ now) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v6.timed_out
  frame_steps [v6_report_sixLim]

private theorem v4_timed_out_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {g at_ now x lim}
    (hEq : h1 = withSixLimHost h2 x lim) :
    v4.timed_out mem h1 g at_ now = Std.bind (v4.timed_out mem h2 g at_ now) (fun r => ok (withSixLimHost r x lim)) := by
  rw [hEq]; exact v4_timed_out_sixLim mem h2 g at_ now x lim

private theorem v6_timed_out_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {g at_ now x lim}
    (hEq : h1 = withSixLimHost h2 x lim) :
    v6.timed_out mem h1 g at_ now = Std.bind (v6.timed_out mem h2 g at_ now) (fun r => ok (withSixLimHost r x lim)) := by
  rw [hEq]; exact v6_timed_out_sixLim mem h2 g at_ now x lim

theorem ip_end_slot_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    Ip.end_slot mem (withSixLimIp s x lim) at_ now =
      Std.bind (Ip.end_slot mem s at_ now) (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.end_slot
  obtain ⟨c, hc⟩ : ∃ c, (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok c := by
    split <;> exact ⟨_, rfl⟩
  simp only [call_time_eq, Std.bind_assoc, bind_ok]
  rw [show (withSixLimIp s x lim).host.now = s.host.now from rfl, hc, bind_ok, bind_ok]
  -- `frame_steps` without its closing `rfl`, which would unfold `v4.timed_out` on both sides.
  repeat (first
    | (simp only [bind_ok, IpLayerTop.ite_bind])
    | (apply IpLayerTop.bind_congr_fun; intro _)
    | (apply IpLayerTop.ite_same <;> intro _)
    | split)
  · apply bind_congr_sixLim (wrap := fun r => withSixLimHost r x lim)
    · apply v4_timed_out_sixLim_eq mem (x := x) (lim := lim); rfl
    · intro _; frame_steps
  · apply bind_congr_sixLim (wrap := fun r => withSixLimHost r x lim)
    · apply v6_timed_out_sixLim_eq mem (x := x) (lim := lim); rfl
    · intro _; frame_steps
  · rfl

theorem ip_expire_key_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    Ip.expire_key mem (withSixLimIp s x lim) key now =
      Std.bind (Ip.expire_key mem s key now) (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.expire_key
  frame_steps [ip_end_slot_sixLim]

private theorem reasm_free_count_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {g r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : Usize}
    (hr : reasm.Reassembly.free mem g at_ = ok r) : r.count = g.count := by
  unfold reasm.Reassembly.free at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  unfold reasm.Reassembly.recount at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr; rfl

private theorem ip_end_slot_count_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : Usize} {now : U64}
    (h : Ip.end_slot mem s at_ now = ok s') : s'.reasm.count = s.reasm.count := by
  unfold Ip.end_slot at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨r, hr, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact reasm_free_count_eq mem hr

private theorem ip_expire_loop_sixLim_fuel (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (x : Configured6) (lim : Usize × Usize) (now : U64) :
    ∀ n (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize), s.reasm.count.val - at_.val ≤ n →
      Ip.expire_loop mem (withSixLimIp s x lim) now at_ =
        Std.bind (Ip.expire_loop mem s now at_)
          (fun t => ok (withSixLimHost t.1 x lim, t.2)) := by
  intro n
  induction n with
  | zero =>
    intro s at_ hk
    unfold Ip.expire_loop
    have hge : ¬ at_ < s.reasm.count := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok]
  | succ n ih =>
    intro s at_ hk
    unfold Ip.expire_loop
    by_cases hlt : at_ < s.reasm.count
    · obtain ⟨at1, hat1, hval⟩ := Library.usize_add_ok at_ 1#usize (by scalar_tac)
      simp only [hlt, ↓reduceIte, Std.bind_assoc]
      apply IpLayerTop.bind_congr_fun; intro expired
      cases expired with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hat1]
        have hltv : at_.val < s.reasm.count.val := hlt
        have hval' : at1.val = at_.val + 1 := by simpa using hval
        exact ih s at1 (by omega)
      | true =>
        simp only [↓reduceIte, ip_end_slot_sixLim, Std.bind_assoc]
        apply bind_congr_ok
        intro s1 hend
        simp only [bind_ok, hat1]
        have hcnt := ip_end_slot_count_eq mem hend
        have hltv : at_.val < s.reasm.count.val := hlt
        have hval' : at1.val = at_.val + 1 := by simpa using hval
        exact ih s1 at1 (by rw [hcnt]; omega)
    · simp only [hlt, ↓reduceIte, bind_ok]

theorem ip_expire_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (x : Configured6) (lim : Usize × Usize) :
    Ip.expire mem (withSixLimIp s x lim) now =
      Std.bind (Ip.expire mem s now) (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.expire
  simp only [Std.bind_assoc]
  apply IpLayerTop.bind_congr_fun; intro now1
  rw [ip_expire_loop_sixLim_fuel mem x lim now1 s.reasm.count.val s 0#usize (by scalar_tac)]
  frame_steps

theorem ip_layer_header_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (rq : IpSend U32 Unit)
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).header
        (withSixLimIp s x lim) rq =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).header s rq)
        (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  frame_steps [host_header_for_sixLim]

private theorem host_cache_hop4_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s d tos x lim} (hEq : h1 = withSixLimHost h2 x lim) :
    Host.cache_hop4 mem h1 s d tos = Std.bind (Host.cache_hop4 mem h2 s d tos) (fun r => ok (withSixLimHost r x lim)) := by
  rw [hEq]; exact host_cache_hop4_sixLim mem h2 s d tos x lim

private theorem host_set_now_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now x lim} (hEq : h1 = withSixLimHost h2 x lim) :
    Host.set_now mem h1 now = Std.bind (Host.set_now mem h2 now) (fun r => ok (withSixLimHost r x lim)) := by
  rw [hEq]; exact host_set_now_sixLim mem h2 now x lim

private theorem wrap6_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tos proto hops src dst out x lim} (hEq : h1 = withSixLimHost h2 x lim) :
    wrap6 mem h1 tos proto hops src dst out =
      Std.bind (wrap6 mem h2 tos proto hops src dst out) (fun p => ok (withSixLimHost p.1 x lim, p.2)) := by
  rw [hEq]; exact wrap6_sixLim mem h2 tos proto hops src dst out x lim

private theorem host_send_df4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (mode : fictionet_interface_datagrams.DfMode) (dst : U32)
    (x : Configured6) (lim : Usize × Usize) :
    Host.send_df4 mem (withSixLimHost h x lim) mode dst = Host.send_df4 mem h mode dst := rfl

private theorem host_id_lifetime_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Configured6) (lim : Usize × Usize) :
    Host.identification_lifetime mem (withSixLimHost h x lim) = Host.identification_lifetime mem h := rfl

private theorem host_send_df4_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {mode dst x lim} (hEq : h1 = withSixLimHost h2 x lim) :
    Host.send_df4 mem h1 mode dst = Host.send_df4 mem h2 mode dst := by rw [hEq]; rfl

theorem ip_layer_wrap_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (rq : IpSend U32 Unit) (out : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).wrap
        (withSixLimIp s x lim) now rq out =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).wrap s now rq out)
        (fun p => ok (withSixLimIp p.1 x lim, p.2)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro now1
  rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro i
  rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro ch
  cases hsrc : rq.source <;> cases hdst : rq.destination
  all_goals frame_steps [host_cache_hop4_sixLim, host_send_df4_sixLim, host_id_lifetime_sixLim,
    host_set_now_sixLim, wrap6_sixLim]
  all_goals first
    | (apply bind_congr_sixLim (wrap := fun r => withSixLimHost r x lim)
       <;> [ (apply host_cache_hop4_sixLim_eq mem (x := x) (lim := lim); rfl);
             (intro _; frame_steps [host_send_df4_sixLim, host_id_lifetime_sixLim]) ])
    | (apply bind_congr_read
       <;> [ (apply host_send_df4_sixLim_eq mem (x := x) (lim := lim); rfl);
             (intro df; cases df with
              | Set => frame_steps
              | Clear => frame_steps) ])
    | (apply bind_congr_sixLim (wrap := fun r => withSixLimHost r x lim)
       <;> [ (apply host_set_now_sixLim_eq mem (x := x) (lim := lim); rfl);
             (intro _; frame_steps [wrap6_sixLim]) ])
    | (apply bind_congr_sixLim (wrap := fun p => (withSixLimHost p.1 x lim, p.2))
       <;> [ (apply wrap6_sixLim_eq mem (x := x) (lim := lim); rfl); (intro _; frame_steps) ])

theorem ip_layer_want_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (rq : IpSend U32 Unit)
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).want
        (withSixLimIp s x lim) now rq =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).want s now rq)
        (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
  frame_steps [host_header_for_sixLim]

theorem ip_layer_unblocked_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).unblocked
        (withSixLimIp s x lim) =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).unblocked s)
        (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
  frame_steps

private def ipPrepareTail (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now1 : U64) :
    Result (Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) ×
      Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let h1 ← Host.path_mtu_clock mem h now1
  let h2 ← if (h1.icmp.len != 0#usize) = true then Host.settle_owed mem h1 now1 else ok h1
  let self1 ←
    if (s.reasm.earliest != core.num.U64.MAX) = true then do
      let eff ← if now1 > h2.now then ok now1 else ok h2.now
      let i20 ← reasm.Reassembly.wake mem s.reasm
      if i20 ≤ eff then Ip.expire mem { s with host := h2 } eff
      else ok { s with host := h2 }
    else ok { s with host := h2 }
  let o ← icmp.Icmp.front mem self1.host.icmp
  match o with
  | none => ok (none, self1)
  | some unit => do
    let eff ← lift (core.cmp.impls.OrdU64.max now1 self1.host.now)
    match self1.retry with
    | none => if self1.deferred_at = eff then ok (none, self1) else ok (o, self1)
    | some p5 =>
      let (hop, retry) := p5
      let b3 ← icmp.same_hop hop unit.requested.next_hop
      if b3 = true then
        match retry with
        | fictionet_core.layer.Retry.At at_ =>
          if eff ≥ at_ then do
            let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem self1
            ok (o, self2)
          else ok (none, self1)
        | fictionet_core.layer.Retry.OnLowerProgress => ok (none, self1)
      else do
        let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem self1
        ok (o, self2)

private theorem ip_prepare_tail_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now1 : U64) (x : Configured6) (lim : Usize × Usize) :
    ipPrepareTail mem s (withSixLimHost h x lim) now1 =
      Std.bind (ipPrepareTail mem s h now1) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold ipPrepareTail
  rw [host_path_mtu_clock_sixLim, Std.bind_assoc, Std.bind_assoc]
  apply IpLayerTop.bind_congr_fun; intro h1; rw [bind_ok]
  have hSettle :
      (if (h1.icmp.len != 0#usize) = true then Host.settle_owed mem (withSixLimHost h1 x lim) now1
        else ok (withSixLimHost h1 x lim)) =
      Std.bind (if (h1.icmp.len != 0#usize) = true then Host.settle_owed mem h1 now1 else ok h1)
        (fun r => ok (withSixLimHost r x lim)) := by
    split
    · exact host_settle_owed_sixLim mem h1 now1 x lim
    · rw [bind_ok]
  rw [Std.bind_assoc, hSettle, Std.bind_assoc]
  apply IpLayerTop.bind_congr_fun; intro h2; rw [bind_ok]
  have hExp :
      (if (s.reasm.earliest != core.num.U64.MAX) = true then do
          let eff ← if now1 > h2.now then ok now1 else ok h2.now
          let i20 ← reasm.Reassembly.wake mem s.reasm
          if i20 ≤ eff then Ip.expire mem { s with host := withSixLimHost h2 x lim } eff
          else ok { s with host := withSixLimHost h2 x lim }
        else ok { s with host := withSixLimHost h2 x lim }) =
      Std.bind (if (s.reasm.earliest != core.num.U64.MAX) = true then do
          let eff ← if now1 > h2.now then ok now1 else ok h2.now
          let i20 ← reasm.Reassembly.wake mem s.reasm
          if i20 ≤ eff then Ip.expire mem { s with host := h2 } eff
          else ok { s with host := h2 }
        else ok { s with host := h2 }) (fun r => ok (withSixLimIp r x lim)) := by
    split
    · rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro eff
      rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro i20
      split
      · exact ip_expire_sixLim mem { s with host := h2 } eff x lim
      · rw [bind_ok]
    · rw [bind_ok]
  rw [Std.bind_assoc, hExp, Std.bind_assoc]
  apply IpLayerTop.bind_congr_fun; intro self1; rw [bind_ok]
  frame_steps [ip_layer_unblocked_sixLim]
  all_goals first
    | rfl
    | rw [bind_ok]
    | (have hunb := ip_layer_unblocked_sixLim mem self1 x lim
       dsimp only [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal] at hunb
       rw [hunb, Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro _; rw [bind_ok])

theorem ip_layer_prepare_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).prepare
        (withSixLimIp s x lim) now =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).prepare s now)
        (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro now1
  rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro i
  rw [Std.bind_assoc]; apply IpLayerTop.bind_congr_fun; intro i1
  have hSet :
      (if i1 != 0#usize then Host.set_now mem { withSixLimHost s.host x lim with want_wake := i } now1
        else ok { withSixLimHost s.host x lim with want_wake := i }) =
      Std.bind (if i1 != 0#usize then Host.set_now mem { s.host with want_wake := i } now1
        else ok { s.host with want_wake := i }) (fun r => ok (withSixLimHost r x lim)) := by
    by_cases hi1 : (i1 != 0#usize) = true
    · simp only [hi1, ↓reduceIte]
      exact host_set_now_sixLim mem { s.host with want_wake := i } now1 x lim
    · simp only [hi1, Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [Std.bind_assoc, hSet, Std.bind_assoc]
  apply IpLayerTop.bind_congr_fun; intro h
  rw [bind_ok, Std.bind_assoc]
  by_cases h1 : (h.ident4_wake != 0#u64) = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : h.ident4_wake <= now1
    · simp only [h2, ↓reduceIte, host_tick_sixLim, Std.bind_assoc]
      apply IpLayerTop.bind_congr_fun; rintro ⟨_, h1⟩
      rw [bind_ok]
      change Std.bind (ok _) _ = Std.bind (ok _) _
      rw [bind_ok, bind_ok]
      exact ip_prepare_tail_sixLim mem s { h1 with ident4_wake := 0#u64 } now1 x lim
    · simp only [h2, ↓reduceIte]
      by_cases h3 : h.ident4_wake <= h.now
      · simp only [h3, ↓reduceIte, host_tick_sixLim, Std.bind_assoc]
        apply IpLayerTop.bind_congr_fun; rintro ⟨_, h1⟩
        rw [bind_ok]
        change Std.bind (ok _) _ = Std.bind (ok _) _
        rw [bind_ok, bind_ok]
        exact ip_prepare_tail_sixLim mem s { h1 with ident4_wake := 0#u64 } now1 x lim
      · simp only [h3, ↓reduceIte, bind_ok]
        exact ip_prepare_tail_sixLim mem s h now1 x lim
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact ip_prepare_tail_sixLim mem s h now1 x lim

theorem ip_layer_emit_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (out : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).emit
        (withSixLimIp s x lim) now out =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).emit s now out)
        (fun p => ok (withSixLimIp p.1 x lim, p.2)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
  frame_steps [host_tick_sixLim]

theorem ip_layer_unsent_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal)
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).unsent
        (withSixLimIp s x lim) now why =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).unsent s now why)
        (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
  frame_steps

theorem ip_layer_deferred_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).deferred
        (withSixLimIp s x lim) now =
      Std.bind ((Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).deferred s now)
        (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
  frame_steps

theorem ip_layer_wake_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).wake
        (withSixLimIp s x lim) =
      (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem).wake s := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake Ip.wake_deferred
  frame_steps

private theorem v4_held_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.held mem (withSixLimHost h x lim) cast unit = v4.held mem h cast unit := by
  unfold v4.held
  frame_steps [v4_host_addressed4_sixLim]

theorem v4_reassembled_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (at_ : Usize)
    (x : Configured6) (lim : Usize × Usize) :
    v4.reassembled mem (withSixLimIp s x lim) now at_ =
      Std.bind (v4.reassembled mem s now at_) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold v4.reassembled
  frame_steps [v4_held_sixLim, v4_host_addressed4_sixLim, v4_echo_sixLim,
    v4_handle_redirect_sixLim]

private theorem v4_reassembled_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s1 s2 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now at_ x lim} (hEq : s1 = withSixLimIp s2 x lim) :
    v4.reassembled mem s1 now at_ = Std.bind (v4.reassembled mem s2 now at_) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  rw [hEq]; exact v4_reassembled_sixLim mem s2 now at_ x lim

theorem v4_fragment_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.fragment mem (withSixLimIp s x lim) now link p =
      Std.bind (v4.fragment mem s now link p) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold v4.fragment
  frame_steps [ip_expire_key_sixLim, v4_reassembled_sixLim]
  repeat (any_goals first
    | (apply bind_congr_pair; intro _ _; try dsimp only)
    | (apply IpLayerTop.bind_congr_fun; intro _)
    | (apply IpLayerTop.ite_same <;> intro _))
  all_goals first
    | rfl
    | (apply v4_reassembled_sixLim_eq mem (x := x) (lim := lim); rfl)

theorem v4_arrive_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.arrive mem (withSixLimIp s x lim) now link p =
      Std.bind (v4.arrive mem s now link p) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold v4.arrive
  frame_steps [v4_host_addressed4_sixLim, v4_deliver_sixLim, v4_fragment_sixLim]

theorem v6_reassembled_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (at_ : Usize)
    (x : Configured6) (lim : Usize × Usize) :
    v6.reassembled mem (withSixLimIp s x lim) now at_ =
      Std.bind (v6.reassembled mem s now at_) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold v6.reassembled
  frame_steps [v6_echo_whole_sixLim, v6_parameter_sixLim]

private theorem v6_reassembled_sixLim_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s1 s2 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now at_ x lim} (hEq : s1 = withSixLimIp s2 x lim) :
    v6.reassembled mem s1 now at_ = Std.bind (v6.reassembled mem s2 now at_) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  rw [hEq]; exact v6_reassembled_sixLim mem s2 now at_ x lim

theorem v6_gather_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (pkt : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (x : Configured6) (lim : Usize × Usize) :
    v6.gather mem (withSixLimIp s x lim) now link p pkt at_ =
      Std.bind (v6.gather mem s now link p pkt at_) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold v6.gather
  frame_steps [ip_expire_key_sixLim, v6_reassembled_sixLim]
  repeat (any_goals first
    | (apply bind_congr_pair; intro _ _; try dsimp only)
    | (apply IpLayerTop.bind_congr_fun; intro _)
    | (apply IpLayerTop.ite_same <;> intro _))
  all_goals first
    | rfl
    | (apply v6_reassembled_sixLim_eq mem (x := x) (lim := lim); rfl)

theorem v6_arrive_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v6.arrive mem (withSixLimIp s x lim) now link p =
      Std.bind (v6.arrive mem s now link p) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold v6.arrive
  frame_steps [v6_host_for_us6_sixLim, v6_deliver_sixLim, v6_gather_sixLim,
    host_settle_owed_sixLim, host_tick_sixLim, v6_parameter_sixLim]

theorem ip_release_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (refused : Option (Option Refused))
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release (withSixLimIp s x lim) now refused =
      Std.bind ((Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release s now refused)
        (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused
    Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  frame_steps [host_tick_sixLim, v4_refused_sixLim, v6_refused_sixLim]

theorem ip_takes_refused_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).refused
        (withSixLimIp s x lim) now why =
      Std.bind ((Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).refused s now why)
        (fun r => ok (withSixLimIp r x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
  frame_steps [host_tick_sixLim, v4_refused_sixLim, v6_refused_sixLim]

theorem ip_takes_held_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Configured6) (lim : Usize × Usize) :
    (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).held
        (withSixLimIp s x lim) =
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).held s := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
  frame_steps [v4_held_sixLim]

/-! ### Shadow invariant & non-reconfiguring RFC step lifting -/

/-- Lift an `IpNativeEvolvedInv` post-state on `withShadowSix s' e6` back to
`IpNativeCapInv` on `s'` whenever `host.six`, `host.address_limits`, and `q.six`
are preserved. -/
theorem IpNativeCapInv.of_shadowStep
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState R MB} {q qSh' : Whole.State}
    (hOld : IpNativeCapInv c e4 e6 r4 r6 g4 g6 s q)
    (hSixEq : s'.host.six = s.host.six)
    (hLimEq : s'.host.address_limits = s.host.address_limits)
    (hQSixSh : qSh'.six = shadowQSixOf e6 s.host.six)
    (hSh : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 (withShadowSix s' e6) qSh') :
    IpNativeCapInv c e4 e6 r4 r6 g4 g6 s' { qSh' with six := q.six } where
  shadowInv := by
    have hEq : withShadowQSix { qSh' with six := q.six } s'.host.six e6 = qSh' := by
      unfold withShadowQSix; rw [hSixEq, ← hQSixSh]
    rw [hEq]; exact hSh
  sixLen := by rw [hSixEq]; exact hOld.sixLen
  sixValid := by rw [hSixEq]; exact hOld.sixValid
  six := by
    have hCap : stackV6Cap s' = stackV6Cap s := by unfold stackV6Cap; rw [hLimEq]
    rw [hCap, hSixEq]; exact hOld.six

private theorem state_owe_withSix (q : Whole.State) (paths : HostPaths)
    (owe : Option StackBoundary.Frame) (x : Whole.Six) :
    ({ q with six := x }.owe paths owe) = { q.owe paths owe with six := x } := by
  cases owe <;> rfl

/-- Any `Whole.Step` transfers across replacing `q.six` with `realSix`, keeping
`q'.six = q.six` and updating every other field identically. -/
theorem wholeStep_lift_six
    {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (hStep : Whole.Step cfg ipChoices q ev q') (realSix : Whole.Six) :
    q'.six = q.six ∧
      Whole.Step cfg ipChoices { q with six := realSix } ev { q' with six := realSix } := by
  have hKeep : q'.six = q.six := Whole.step_six hStep
  refine ⟨hKeep, ?_⟩
  cases ev with
  | recv4 _ _ _ | recv6 _ _ _ | send4Unsent _ _ _ _ _ _ _ | send6Unsent _ _ _ _ _ _
  | send6Refused _ _ | handBack4 _ _ _ _ _ => obtain ⟨h1, rfl⟩ := hStep; exact ⟨h1, rfl⟩
  | reject6 _ _ _ _ owe | handBack6 _ _ _ _ owe =>
    obtain ⟨h1, rfl⟩ := hStep; exact ⟨h1, by rw [state_owe_withSix]; rfl⟩
  | icmp4 _ _ _ _ _ _ => obtain ⟨a, b, c, paths, owed', d, e, rfl⟩ := hStep; exact ⟨a, b, c, paths, owed', d, e, rfl⟩
  | icmp6 _ _ _ _ _ _ => obtain ⟨a, pos, paths, sf, b, c, rfl⟩ := hStep; exact ⟨a, pos, paths, sf, b, c, rfl⟩
  | send4 _ _ _ _ _ _ => obtain ⟨a, paths, b, c, d, e, rfl⟩ := hStep; exact ⟨a, paths, b, c, d, e, rfl⟩
  | send4Refused _ _ _ _ | age _ _ _ => obtain ⟨a, b, rfl⟩ := hStep; exact ⟨a, b, rfl⟩
  | send6 _ _ _ _ => obtain ⟨a, b, c, d, e, paths, sf, f, rfl⟩ := hStep; exact ⟨a, b, c, d, e, paths, sf, f, rfl⟩
  | errorBack _ _ | linkUnreachable _ | setAcquiring4 _ | setLoopback _ | setAnyIp _ | linkMtu _ | linkAddress _
  | setGateway4 _ _ => subst hStep; rfl
  | setReassemblyTimeout _ _ =>
    obtain ⟨hok, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := hStep
    · exact ⟨hok, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨hok, Or.inr ⟨h1, rfl⟩⟩
  | out _ f =>
    obtain ⟨rest, paths, a, b, c, d, e, hTail⟩ := hStep
    refine ⟨rest, paths, a, b, c, d, e, ?_⟩
    by_cases h6 : decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) = true <;>
      simp only [h6, ↓reduceIte] at hTail ⊢
    · subst hTail; rfl
    · obtain ⟨dv, hdv, huniq, rfl⟩ := hTail; exact ⟨dv, hdv, huniq, rfl⟩
  | outUnsent _ _ => obtain ⟨rest, a, b, rfl⟩ := hStep; exact ⟨rest, a, b, rfl⟩
  | outTooBig _ _ => obtain ⟨rest, a, b, c, rfl⟩ := hStep; exact ⟨rest, a, b, c, rfl⟩
  | frag4 _ _ _ =>
    obtain ⟨a, b, c, d, e, f, r', g, hr⟩ := hStep
    exact ⟨a, b, c, d, e, f, r', g, hr.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, by rw [h2]⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, by rw [h2]⟩)⟩
  | discardOverlap4 _ _ _ => obtain ⟨a, b, c, d, e, r, f, g, h1, rfl⟩ := hStep; exact ⟨a, b, c, d, e, r, f, g, h1, rfl⟩
  | evictReasm4 _ _ _ _ =>
    obtain ⟨a, b, c, d, e, f, g, h1, i, hr⟩ := hStep
    exact ⟨a, b, c, d, e, f, g, h1, i, hr.elim (fun ⟨j, h2⟩ => Or.inl ⟨j, by rw [h2]⟩) (fun ⟨j, h2⟩ => Or.inr ⟨j, by rw [h2]⟩)⟩
  | completeReasm4 _ _ _ _ => obtain ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, rfl⟩ := hStep; exact ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, rfl⟩
  | completeReasmIcmp4 _ _ _ _ _ _ _ => obtain ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, k, paths, owed', m, p, rfl⟩ := hStep; exact ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, k, paths, owed', m, p, rfl⟩
  | dropReasm4 _ | dropReasm6 _ => obtain ⟨r, a, b, c, rfl⟩ := hStep; exact ⟨r, a, b, c, rfl⟩
  | expireReasm4 _ _ _ => obtain ⟨r, a, b, c, d, e, rfl⟩ := hStep; exact ⟨r, a, b, c, d, e, rfl⟩
  | frag6 _ _ _ _ _ =>
    obtain ⟨a, b, c, d, e, r', f, hr⟩ := hStep
    exact ⟨a, b, c, d, e, r', f, hr.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, by rw [h2]⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, by rw [h2]⟩)⟩
  | evictReasm6 _ _ _ _ _ _ =>
    obtain ⟨a, b, c, d, e, f, g, h1, hr⟩ := hStep
    exact ⟨a, b, c, d, e, f, g, h1, hr.elim (fun ⟨j, h2⟩ => Or.inl ⟨j, by rw [h2]⟩) (fun ⟨j, h2⟩ => Or.inr ⟨j, by rw [h2]⟩)⟩
  | completeReasm6 _ _ _ _ => obtain ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, k, rfl⟩ := hStep; exact ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, k, rfl⟩
  | completeReasmIcmp6 _ _ _ _ _ _ _ => obtain ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, pos, paths, sf, k, l, rfl⟩ := hStep; exact ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, pos, paths, sf, k, l, rfl⟩
  | completeReasmReject6 _ _ _ _ _ owe => obtain ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, rfl⟩ := hStep; exact ⟨r, n, z, body, code, a, b, c, d, e, f, g, h1, i, j, by rw [state_owe_withSix]; rfl⟩
  | releaseHeld _ _ _ => obtain ⟨a, r, n, z, paths, cache4, b, c, d, e, rfl⟩ := hStep; exact ⟨a, r, n, z, paths, cache4, b, c, d, e, rfl⟩
  | expireReasm6 _ _ owe => obtain ⟨r, a, b, c, d, e, rfl⟩ := hStep; exact ⟨r, a, b, c, d, e, by rw [state_owe_withSix]; rfl⟩
  | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ => obtain ⟨paths, a, rfl⟩ := hStep; exact ⟨paths, a, rfl⟩
  | maxSizes _ _ _ => obtain ⟨a, rfl⟩ := hStep; exact ⟨a, rfl⟩
  | pathTooBig _ _ => obtain ⟨paths, cache, a, rfl⟩ := hStep; exact ⟨paths, cache, a, rfl⟩

end SixLimFrameIp

end StackGlue.Poll
