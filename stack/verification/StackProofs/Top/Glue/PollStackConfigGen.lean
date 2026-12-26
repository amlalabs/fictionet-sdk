import Library
import FictionetStack.Groups.Stack_configure_loop0
import StackProofs.Effect.Stack.New
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.SetLoopback
import StackProofs.Top.Glue.PollConfigGenCount
import FictionetStack.Groups.iface_InterfaceOf_routes_due

/-! # The configuration generation of the stack

`Stack.configure` counts one copy when it applies and none when it refuses, so an
interface always holds a count that a new socket set does not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section ConfigGen

variable {R MB : Usize}

/-- `Stack.configure` counts one copy when it applies and changes nothing when it refuses. -/
theorem stack_configure_counts {st st' : Stack R MB} {applied : Bool}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing}
    (hCfg : Stack.configure st v4 n4 v6 n6 routing = ok (applied, st')) :
    if applied then next_config_gen st.config_gen = ok st'.config_gen else st' = st := by
  unfold Stack.configure at hCfg
  iterate 4 obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨valid, _, hCfg⟩ := Library.bind_ok_inv hCfg
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hCfg
    obtain ⟨rfl, rfl⟩ := hCfg
    simp
  | true =>
    simp only [↓reduceIte] at hCfg
    iterate 3 obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨⟨_, _, _, _⟩, _, hCfg⟩ := Library.bind_ok_inv hCfg
    iterate 10 obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨stCop, hCop, hCfg⟩ := Library.bind_ok_inv hCfg
    have counted := stack_copied_counts hCop
    rw [StackEffect.sync_link_due_eq] at hCfg
    split at hCfg <;>
    · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
      obtain ⟨rfl, rfl⟩ := hCfg
      simpa using counted

/-- An applied `Stack.configure` changes `config_gen`. -/
theorem stack_configure_config_gen_changes {st st' : Stack R MB}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing}
    (hCfg : Stack.configure st v4 n4 v6 n6 routing = ok (true, st')) :
    st'.config_gen ≠ st.config_gen := by
  obtain ⟨_, run, _, changed⟩ := next_config_gen_spec st.config_gen
  rwa [← Library.ok_inj (run.symm.trans (stack_configure_counts hCfg))]

/-- `Stack.configure` preserves `StackConfigGenMarked` on both applied and
rejected returns. -/
theorem stack_configure_preserves_config_gen_marked {st st' : Stack R MB} {applied : Bool}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing}
    (hBefore : StackConfigGenMarked st.config_gen)
    (hCfg : Stack.configure st v4 n4 v6 n6 routing = ok (applied, st')) :
    StackConfigGenMarked st'.config_gen := by
  have counted := stack_configure_counts hCfg
  cases applied with
  | false => exact (show st' = st from counted) ▸ hBefore
  | true =>
    obtain ⟨_, run, marked, _⟩ := next_config_gen_spec st.config_gen
    rwa [← Library.ok_inj (run.symm.trans counted)]

/-- The stack of a new interface is a configured one, which began with the count 1 and no lookup put off. -/
theorem iface_new_configured {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    ∃ (blank : Stack R MB), ∃ v4 n4 v6 n6 routing applied stack, Stack.configure blank v4 n4 v6 n6 routing = ok (applied, stack) ∧
      blank.config_gen = 1#u64 ∧ blank.lookups = .Last ∧
      s.stack.config_gen = stack.config_gen ∧ s.stack.lookups = stack.lookups := by
  unfold iface.InterfaceOf.new at hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew; obtain ⟨⟨_, _, _⟩, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew; obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew; obtain ⟨oStack, hStackNew, hNew⟩ := Library.bind_ok_inv hNew
  cases oStack with
  | none => cases (Prod.mk.inj (Library.ok_inj hNew)).1
  | some st0 =>
    obtain ⟨_, hSetLb, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨_, hMtu32, hNew⟩ := Library.bind_ok_inv hNew
    simp only [lift, ok.injEq] at hMtu32; subst hMtu32
    obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨hSome, _⟩ := Prod.mk.inj (Library.ok_inj hNew)
    cases Option.some.inj hSome
    rw [StackEffect.set_loopback_eq] at hSetLb; cases Library.ok_inj hSetLb
    rw [StackEffect.new_eq] at hStackNew
    obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
    obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
    split at hStackNew
    · cases Library.ok_inj hStackNew
    · obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
      obtain ⟨oLink, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
      cases oLink with
      | none => cases Library.ok_inj hStackNew
      | some _ =>
        obtain ⟨oIp, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
        cases oIp with
        | none => cases Library.ok_inj hStackNew
        | some _ =>
          obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
          obtain ⟨⟨_, stCfg⟩, hCfg, hStackNew⟩ := Library.bind_ok_inv hStackNew
          cases Option.some.inj (Library.ok_inj hStackNew)
          exact ⟨_, _, _, _, _, _, _, _, hCfg, rfl, rfl, rfl, rfl⟩

/-- Every interface created by `InterfaceOf.new` starts with a marked
`stack.config_gen`. -/
theorem iface_new_config_gen_marked {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    StackConfigGenMarked s.stack.config_gen := by
  obtain ⟨_, _, _, _, _, _, _, _, configured, one, -, same, -⟩ := iface_new_configured hNew
  rw [same]
  refine stack_configure_preserves_config_gen_marked ?_ configured
  rw [one]
  refine ⟨by decide, ?_⟩
  unfold facade.has_aux_flag
  simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
  decide

/-- Public `InterfaceOf.configure` preserves `StackConfigGenMarked` on both
applied and rejected returns. -/
theorem iface_configure_preserves_config_gen_marked {s s' : iface.InterfaceOf R MB}
    {addr : iface.Addressing} {applied : Bool}
    (hBefore : StackConfigGenMarked s.stack.config_gen)
    (hCfg : iface.InterfaceOf.configure s addr = ok (applied, s')) :
    StackConfigGenMarked s'.stack.config_gen := by
  unfold iface.InterfaceOf.configure at hCfg
  obtain ⟨⟨b, st'⟩, hSt, hTail⟩ := Library.bind_ok_inv hCfg
  have hM := stack_configure_preserves_config_gen_marked hBefore hSt
  change (if b = true then
      ok (true, { s with cx := { s.cx with addressing := addr }, changed := false, stack := st' })
    else ok (false, { s with stack := st' })) = ok (applied, s') at hTail
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨_, rfl⟩ := hTail
    exact hM
  | true =>
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨_, rfl⟩ := hTail
    exact hM

/-- Public `InterfaceOf.set_addressing` leaves `stack` (and its marked
`config_gen`) untouched while setting `changed = true` and replacing
`cx.addressing`. -/
theorem iface_set_addressing_fields {s s' : iface.InterfaceOf R MB} {addr : iface.Addressing}
    (hSet : iface.InterfaceOf.set_addressing s addr = ok s') :
    s' = { s with cx := { s.cx with addressing := addr }, changed := true } := by
  unfold iface.InterfaceOf.set_addressing at hSet
  exact (Library.ok_inj hSet).symm

/-- `InterfaceOf.routes_due` clears `changed`, applies `Stack.configure` to
`cx.addressing`, and preserves `StackConfigGenMarked`. -/
theorem iface_routes_due_preserves_config_gen_marked {s s' : iface.InterfaceOf R MB}
    (hBefore : StackConfigGenMarked s.stack.config_gen)
    (hDue : iface.InterfaceOf.routes_due s = ok s') :
    s'.changed = false ∧ s'.cx = s.cx ∧ s'.now = s.now ∧
    ∃ applied,
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (applied, s'.stack) ∧
      StackConfigGenMarked s'.stack.config_gen := by
  unfold iface.InterfaceOf.routes_due at hDue
  obtain ⟨⟨applied, st'⟩, hCfg, hTail⟩ := Library.bind_ok_inv hDue
  cases Library.ok_inj hTail
  exact ⟨rfl, rfl, rfl, applied, hCfg, stack_configure_preserves_config_gen_marked hBefore hCfg⟩

end ConfigGen

end StackGlue.Poll
