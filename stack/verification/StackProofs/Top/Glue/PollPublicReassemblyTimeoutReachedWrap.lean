import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedExpire
import IpLayer.Effect.Identification4
import IpLayer.Effect.Host.CacheHop4

/-! # IP's `wrap`, the call that writes an identification

A send without Don't Fragment draws from one counter of the IPv4 Identifications, which is then held
for 120 seconds, or the stored setting if that is longer, from the clock of the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}

/-- A call that draws one Identification with the lifetime the setting gives. -/
theorem IpTimed.of_draw {now lifetime : U64} {a b : StackEffect.StackIp R MB} {tuple : id4.Tuple} {id : U16}
    (setting : b.host.config.reassembly_timeout_ms = a.host.config.reassembly_timeout_ms)
    (clock : b.host.now = now) (slots : b.reasm.slots = a.reasm.slots)
    (life : lifetime.val = max a.host.config.reassembly_timeout_ms.val 120000)
    (take : id4.Identifications.take a.host.ident4 tuple now lifetime = ok (id, b.host.ident4)) :
    IpTimed now a b := by
  intro early below
  obtain ⟨_, _, taken, issue⟩ := IpLayerId4.take_issue a.host.ident4 tuple now lifetime
  cases Library.ok_inj (take.symm.trans taken)
  refine ⟨{ setting, clock := by rw [clock]; exact early, below := by rw [clock]; exact below
            slots := by rw [slots]; exact (SlotsKept.refl _).timed _ _ _
            counters := fun c => ?_ }, by rw [clock]⟩
  by_cases mine : c = IpLayerId4.bucketOf a.host.ident4 tuple
  · subst mine
    have held := issue.held
    rw [life] at held
    refine ⟨by omega, .inr ⟨now.val, early, by rw [clock], ?_, ?_⟩⟩ <;> unfold ident4End <;> omega
  · rw [issue.other c mine]; exact .refl _

theorem ip_wrap_timed {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')) : IpTimed now s s' := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap (ipMem R MB) s now rq out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  obtain ⟨now1, time, first⟩ := Library.bind_ok_inv h
  clear h
  obtain ⟨i, pick, next⟩ := Library.bind_ok_inv first
  clear first
  obtain ⟨⟨c, hops⟩, config, h⟩ := Library.bind_ok_inv next
  clear next
  simp only [Std.uncurry_apply_pair] at h
  have config : c = s.host.config := by split at config <;> exact (Library.ok_pair_inj config).1.symm
  subst config
  intro early below
  obtain rfl := call_time_of_lt below time
  obtain rfl : i = now1 := by
    split at pick
    · cases Library.ok_inj pick; rfl
    · rename_i order
      have order : ¬ s.host.now.val < now1.val := order
      cases Library.ok_inj pick
      exact UScalar.eq_of_val_eq (by omega)
  have at_ : HostTimed i s.host { s.host with now := i } := fun early _ => ⟨rfl, rfl, early, Nat.le_refl _⟩
  refine (?_ : IpTimed i s s') early below
  cases source : rq.source with
  | V4 _ =>
    rw [source] at h
    cases destination : rq.destination with
    | V6 _ => rw [destination] at h; cases (Library.ok_pair_inj h).1; exact .of_host at_ rfl
    | V4 _ =>
      rw [destination] at h; pop h; pop h
      obtain ⟨h1, cache, h⟩ := Library.bind_ok_inv h
      have kept : HostKept { s.host with now := i } h1 := by
        split at cache
        · obtain ⟨_, _, rfl⟩ := IpEffect.cache_hop4_writes cache; exact HostKept.refl _
        · cases Library.ok_inj cache; exact HostKept.refl _
      obtain ⟨df, -, h⟩ := Library.bind_ok_inv h
      cases df with
      | Set =>
        simp only [Std.bind_ok, Std.uncurry_apply_pair] at h
        pop2 h; cases (Library.ok_pair_inj h).1; exact .of_host (at_.trans kept.timed) rfl
      | Clear =>
        obtain ⟨⟨_, _⟩, draw, h⟩ := Library.bind_ok_inv h
        obtain ⟨lifetime, life, draw⟩ := Library.bind_ok_inv draw
        obtain ⟨⟨id, table⟩, take, draw⟩ := Library.bind_ok_inv draw
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj draw
        simp only [Std.bind_ok, Std.uncurry_apply_pair] at h
        pop2 h
        cases (Library.ok_pair_inj h).1
        obtain ⟨setting, sameTable, clock⟩ := kept
        rw [sameTable, clock] at take
        refine .of_draw setting clock rfl ?_ take
        have setting : h1.config.reassembly_timeout_ms = s.host.config.reassembly_timeout_ms := setting
        unfold Host.identification_lifetime at life
        rw [← setting]
        split at life <;> rename_i longer <;> cases Library.ok_inj life
        · have : 120000 < h1.config.reassembly_timeout_ms.val := longer
          omega
        · have : ¬ 120000 < h1.config.reassembly_timeout_ms.val := longer
          show 120000 = max _ 120000
          omega
  | V6 _ =>
    rw [source] at h
    cases destination : rq.destination with
    | V4 _ => rw [destination] at h; cases (Library.ok_pair_inj h).1; exact .of_host at_ rfl
    | V6 _ =>
      rw [destination] at h
      obtain ⟨h1, set, h⟩ := Library.bind_ok_inv h
      have first : HostTimed i s.host h1 := by
        split at set
        · exact at_.trans (host_set_now_timed set)
        · cases Library.ok_inj set; exact at_
      obtain ⟨⟨h2, _⟩, inner, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1
      unfold wrap6 at inner
      pop inner; pop inner; pop inner; pop2 inner
      cases (Library.ok_pair_inj inner).1
      exact .of_host first rfl

end StackGlue.Poll
