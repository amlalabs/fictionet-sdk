import StackProofs.Top.Glue.PollNativeNoRedirectArrival
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

/-! # No call of IP that takes no Redirect brings one in force -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- With no Redirect in force, and none stored, a call that is no Redirect leaves none in force. -/
theorem IpNativeCall.no_redirect {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {l : List IpNativeRoutedEv} {h : List IpEv}
    {st : IpEvolvedState} {op : IpOp} {now : U64} {ip after : StackEffect.StackIp R MB}
    (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 ip l h st) (stored : ReasmNoRedirect4 st.q.reasm)
    (call : IpNativeCall op now ip after)
    (plain : ∀ p link answer, op = .arrive (.Packet (.Ipv4 p link)) answer → ¬ IsRedirect4 (wire p.val))
    (none_ : redirOf ip.host = none) : redirOf after.host = none := by
  have rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h := ⟨_, _, _, _, _, _, at_⟩
  have whole := at_.inv.toRoutedInv
  have group {before after : Stack R MB} {call : MulticastCall} {answer}
      (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) (none_ : redirOf before.ip.host = none)
      (run : call.run before = ok (answer, after)) : redirOf after.ip.host = none := by
    rw [ipNativeUnified_group_kept rel run]; exact none_
  cases call with
  | arrive run =>
    rename_i below answer
    rcases arrive_redirect4 StackDriven.ipMem_laws run with kept | ⟨brings, -⟩
    · exact kept.trans none_
    · obtain ⟨p, link, rfl⟩ : ∃ p link, below = .Packet (.Ipv4 p link) := by
        rcases below with (⟨p, link⟩ | _ | _) | _ | _ | _ <;> first | exact ⟨p, link, rfl⟩ | exact brings.elim
      exact at_.arrive_v4_no_redirect stored (plain p link answer rfl) none_ run
  | refused run => exact (congrArg Prod.snd (refused_held4 run)).trans none_
  | pull run => cases Library.ok_inj run; exact none_
  | release run => exact (congrArg Prod.snd (release_held4 run)).trans none_
  | header run => rw [((IpEffect.header_effect _ _ _ _ _).mp run).2]; exact none_
  | wrap run => exact (wrap_held4 run).2.elim (·.trans none_) id
  | want run => exact (congrArg Prod.snd (want_held4 run)).trans none_
  | prepare run => exact (congrArg Prod.snd (prepare_held4 StackDriven.ipMem_laws run)).trans none_
  | emit _ _ run => exact (congrArg Prod.snd (emit_held4 run)).trans none_
  | unsent run =>
    rename_i why
    exact (congrArg Prod.snd (unsent_held4 (now := now) (why := why) run)).trans none_
  | deferred run =>
    obtain ⟨_, ran, _⟩ := IpEffect.ip_deferred_effect (ipMem R MB) ip now
    cases Library.ok_inj (ran.symm.trans run); exact none_
  | deferredFor run => exact (congrArg Prod.snd (deferred_for_held4 run)).trans none_
  | takeFailed6 run =>
    cases Library.ok_inj ((IpEffect.ip_take_failed_v6_effect (ipMem R MB) ip).symm.trans run); exact none_
  | lowerProgress run =>
    rcases IpEffect.ip_lower_progress_effect (ipMem R MB) ip with ran | ran <;>
      (cases Library.ok_inj (ran.symm.trans run); exact none_)
  | unblocked run => cases Library.ok_inj ((IpEffect.ip_unblocked_effect (ipMem R MB) ip).symm.trans run); exact none_
  | pathTooBig run => exact (congrArg Prod.snd (path_too_big_held4 run)).trans none_
  | pathMtuClock run => exact (congrArg Prod.snd (path_mtu_clock_held4 run)).trans none_
  | acquiring run =>
    rename_i enabled
    cases enabled <;> (cases Library.ok_inj run; exact none_)
  | configure run =>
    rename_i accepted
    cases accepted with
    | false => rw [stack_configure_native_refused run]; exact none_
    | true =>
      obtain ⟨stages⟩ := Stack_configure_native_stages run
      have post := (stack_configure_post_commit_native stages whole.nativeBounds.toLiveBounds whole.owed).1
      exact post.redirect.elim (fun unset => by simp [redirOf, unset]) (·.trans none_)
  | setAnyIp run => rw [(ipNativeUnifiedRel_any_ip rel run).2.ip]; exact none_
  | setLoopback run =>
    cases Library.ok_inj ((StackEffect.set_loopback_eq _ _).symm.trans run); exact none_
  | setReassembly run =>
    rcases StackEffect.set_reassembly_timeout_cases run with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact none_
  | join4 run => exact group (call := .join4 _) rel none_ run
  | leave4 run => exact group (call := .leave4 _) rel none_ run
  | join6 run => exact group (call := .join6 _) rel none_ run
  | leave6 run => exact group (call := .leave6 _) rel none_ run

end StackGlue.Poll
