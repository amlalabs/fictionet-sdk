import FictionetStack.Groups.Stack_set_any_ip
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollRoutedLoopbackGeneration
import CoreProofs.Lemmas.Loop.Admissible

/-! # `set_any_ip` does not ask for a recheck

The sockets are checked again when the stack's stamp changes. The stamp takes `any_ip`
in its lowest bit, and that bit is then set whatever it was. So after `set_any_ip` alone
no poll runs `Udp.check_sources`: the checks UDP made before it stay. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private abbrev StackHostAt (R MB : Usize) := fictionet_layer_ip.Host (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
  (Std.Array fictionet_layer_ip.Cidr6 4#usize) (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
  (Std.Array fictionet_layer_ip.routes.Route6 8#usize) (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
  (Std.Array fictionet_layer_ip.icmp.Message 4#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
  (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- The address lists `Stack.copied` reads depend on the host's addresses alone. -/
private theorem all_addresses_loop_same {h h' : StackHostAt R MB} (v4 : h'.v4 = h.v4) (v6 : h'.v6 = h.v6)
    (len4 : h'.v4_len = h.v4_len) (len6 : h'.v6_len = h.v6_len) :
    ∀ (a4 : Std.Array U32 4#usize) (a6 : Std.Array U128 4#usize) (i : Usize) out,
      Stack.all_addresses_loop h a4 a6 i = ok out →
      out.1 = h ∧ Stack.all_addresses_loop h' a4 a6 i = ok (h', out.2.1, out.2.2) := by
  apply Stack.all_addresses_loop.fixpoint_induct h
    (motive := fun loop => ∀ a4 a6 i out, loop a4 a6 i = ok out →
      out.1 = h ∧ Stack.all_addresses_loop h' a4 a6 i = ok (h', out.2.1, out.2.2))
  · exact Loop.answers_admissible3 _
  · intro loop ih a4 a6 i out run
    dsimp only at run
    rw [Stack.all_addresses_loop]
    split at run
    · rename_i inside
      obtain ⟨b4, read4, run⟩ := Library.bind_ok_inv run
      obtain ⟨b6, read6, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
      rw [← len4, ← v4] at read4
      rw [← len6, ← v6] at read6
      simp only [inside, ↓reduceIte]
      rw [read4, Std.bind_ok, read6, Std.bind_ok, add, Std.bind_ok]
      exact ih _ _ _ _ run
    · rename_i outside
      cases Library.ok_inj run
      simp only [outside, ↓reduceIte, and_self]

/-- Two copies from hosts that differ in the owed messages and `any_ip` alone. -/
private theorem copied_same {t t' u u' : Stack R MB} {anyIp : Bool}
    (first : Stack.copied t = ok t') (second : Stack.copied u = ok u') (link : u.link = t.link)
    (host : u.ip.host = { t.ip.host with icmp := u.ip.host.icmp, config := { t.ip.host.config with any_ip := anyIp } }) :
    u'.config_gen = t'.config_gen ∧ u'.generation = t'.generation ∧ u'.sources = t'.sources ∧ u'.sizes = t'.sizes := by
  have config : u.ip.host.config = { t.ip.host.config with any_ip := anyIp } := by rw [host]
  have six : u.ip.host.six = t.ip.host.six := by rw [host]
  have v4 : u.ip.host.v4 = t.ip.host.v4 := by rw [host]
  have v6 : u.ip.host.v6 = t.ip.host.v6 := by rw [host]
  have len4 : u.ip.host.v4_len = t.ip.host.v4_len := by rw [host]
  have len6 : u.ip.host.v6_len = t.ip.host.v6_len := by rw [host]
  have lists : u'.generation = t'.generation ∧ u'.sources = t'.sources ∧ u'.sizes = t'.sizes ∧
      u'.addresses.v4 = t'.addresses.v4 ∧ u'.addresses.v6 = t'.addresses.v6 := by
    unfold Stack.copied fictionet_layer_ip.Host.configured6 at first second
    rw [Std.bind_ok] at first second
    obtain ⟨p, source, first⟩ := Library.bind_ok_inv first
    obtain ⟨p', source', second⟩ := Library.bind_ok_inv second
    obtain ⟨a, all, first⟩ := Library.bind_ok_inv first
    obtain ⟨a', all', second⟩ := Library.bind_ok_inv second
    have sameSource : p' = p := by
      unfold Stack.first_addresses at source source'
      dsimp only at source source'
      rw [len4, len6, v4, v6] at source'
      exact Library.ok_inj (source'.symm.trans source)
    have sameLists : a'.v4 = a.v4 ∧ a'.v6 = a.v6 := by
      unfold Stack.all_addresses at all all'
      obtain ⟨⟨h, b4, b6⟩, loop, all⟩ := Library.bind_ok_inv all
      obtain ⟨⟨h', b4', b6'⟩, loop', all'⟩ := Library.bind_ok_inv all'
      have again := (all_addresses_loop_same v4 v6 len4 len6 _ _ _ _ loop).2
      cases Library.ok_inj (again.symm.trans loop')
      rw [← Library.ok_inj all, ← Library.ok_inj all']
      exact ⟨rfl, rfl⟩
    rw [config, link, six] at second
    subst sameSource
    obtain ⟨s4, size4, first⟩ := Library.bind_ok_inv first
    obtain ⟨s4', size4', second⟩ := Library.bind_ok_inv second
    obtain rfl := Library.ok_inj (size4'.symm.trans size4)
    obtain ⟨off, disabled, first⟩ := Library.bind_ok_inv first
    obtain ⟨off', disabled', second⟩ := Library.bind_ok_inv second
    obtain rfl := Library.ok_inj (disabled'.symm.trans disabled)
    obtain ⟨s6, size6, first⟩ := Library.bind_ok_inv first
    obtain ⟨s6', size6', second⟩ := Library.bind_ok_inv second
    obtain rfl := Library.ok_inj (size6'.symm.trans size6)
    iterate 19 obtain ⟨_, _, first⟩ := Library.bind_ok_inv first
    iterate 19 obtain ⟨_, _, second⟩ := Library.bind_ok_inv second
    rw [← Library.ok_inj first, ← Library.ok_inj second]
    exact ⟨rfl, rfl, rfl, sameLists.1, sameLists.2⟩
  obtain ⟨generation, sources, sizes, list4, list6⟩ := lists
  refine ⟨?_, generation, sources, sizes⟩
  obtain ⟨base, K, r, h, baseRun, kRun, rRun, hRun, gen⟩ := routed_copied_config_gen t t' first
  obtain ⟨base', K', r', h', baseRun', kRun', rRun', hRun', gen'⟩ := routed_copied_config_gen u u' second
  rw [sources, sizes] at baseRun'
  rw [config] at kRun'
  rw [generation] at rRun'
  obtain rfl := Library.ok_inj (baseRun'.symm.trans baseRun)
  obtain rfl := Library.ok_inj (kRun'.symm.trans kRun)
  obtain rfl := Library.ok_inj (rRun'.symm.trans rRun)
  unfold addresses_hash at hRun hRun'
  rw [list4, list6] at hRun'
  obtain ⟨mix, mixed, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨mix', mixed', hRun'⟩ := Library.bind_ok_inv hRun'
  obtain rfl := Library.ok_inj (mixed'.symm.trans mixed)
  simp only [lift, Std.bind_ok] at hRun hRun'
  rw [gen, gen', ← Library.ok_inj hRun, ← Library.ok_inj hRun']
  refine congrArg (· &&& _) ?_
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change (base'.bv ^^^ ((K'.bv ^^^ r'.bv) ^^^ (mix'.bv ^^^ _))) ||| 1#64 =
    (base'.bv ^^^ ((K'.bv ^^^ r'.bv) ^^^ (mix'.bv ^^^ _))) ||| 1#64
  rw [UScalar.cast_fromBool_bv_eq, UScalar.cast_fromBool_bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  cases i with
  | zero => simp
  | succ i => cases u'.addresses.any_ip <;> cases t'.addresses.any_ip <;> simp [BitVec.getLsbD_one]

/-- What `set_any_ip` gives `Stack.copied`: the same host but for the owed messages and
the setting. -/
private theorem set_any_ip_copies {before after : Stack R MB} {anyIp : Bool}
    (ran : Stack.set_any_ip before anyIp = ok after) : ∃ mid : Stack R MB, Stack.copied mid = ok after ∧
      mid.link = before.link ∧ mid.ip.host = { before.ip.host with
        icmp := mid.ip.host.icmp, config := { before.ip.host.config with any_ip := anyIp } } := by
  unfold Stack.set_any_ip at ran
  obtain ⟨one, first, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨two, second, ran⟩ := Library.bind_ok_inv ran
  refine ⟨_, ran, rfl, ?_⟩
  have a := native_revalidate_owed_host_frame
    (before := { before with ip := { before.ip with host :=
      { before.ip.host with config := { before.ip.host.config with any_ip := anyIp } } } })
    (after := { before with ip := { before.ip with host := one } }) first
  have b := native_revalidate_owed_host_frame (before := { before with ip := { before.ip with host := one } })
    (after := { before with ip := { before.ip with host := two } }) second
  dsimp only at a b ⊢
  rw [b, a]

/-- The stamp after `set_any_ip` does not depend on the setting, on any stack. -/
theorem stack_set_any_ip_stamp {before on off : Stack R MB}
    (ranOn : Stack.set_any_ip before true = ok on) (ranOff : Stack.set_any_ip before false = ok off) :
    on.config_gen = off.config_gen := by
  obtain ⟨a, copiedA, linkA, hostA⟩ := set_any_ip_copies ranOn
  obtain ⟨b, copiedB, linkB, hostB⟩ := set_any_ip_copies ranOff
  refine (copied_same copiedB copiedA (linkA.trans linkB.symm) (anyIp := true) ?_).1
  rw [hostA, hostB]

/-- A stack whose stamp is up to date keeps it through `set_any_ip`, either way. -/
theorem stack_set_any_ip_keeps_stamp {before after : Stack R MB} {anyIp : Bool}
    (fresh : Stack.copied before = ok before) (ran : Stack.set_any_ip before anyIp = ok after) :
    after.config_gen = before.config_gen ∧ after.generation = before.generation ∧
      after.sources = before.sources ∧ after.sizes = before.sizes := by
  obtain ⟨_, copied, link, host⟩ := set_any_ip_copies ran
  exact copied_same fresh copied link host

end StackGlue.Poll
