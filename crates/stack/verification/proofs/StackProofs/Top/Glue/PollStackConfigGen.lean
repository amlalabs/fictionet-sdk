import StackProofs.Acceptance.OnMemory
import Library
import FictionetStack.Groups.Stack_configure_loop0
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollConfigGenCount
import StackProofs.Top.Glue.PollStackConstructorConfigured
import FictionetStack.Groups.iface_InterfaceOf_routes_due

/-! # The configuration generation of the stack

`Stack.configure` counts one copy when it applies and none when it refuses, so an
interface always holds a count that a new socket set does not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section ConfigGen

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

/-- `Stack.configure` counts one copy when it applies and changes nothing when it refuses. -/
theorem stack_configure_counts {st st' : stackOn! lm im} {applied : Bool}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing}
    (hCfg : Stack.configure lm.mem im.mem st v4 n4 v6 n6 routing = ok (applied, st')) :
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
    iterate 4 obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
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
theorem stack_configure_config_gen_changes {st st' : stackOn! lm im}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing}
    (hCfg : Stack.configure lm.mem im.mem st v4 n4 v6 n6 routing = ok (true, st')) :
    st'.config_gen ≠ st.config_gen := by
  obtain ⟨_, run, _, changed⟩ := next_config_gen_spec st.config_gen
  rwa [← Library.ok_inj (run.symm.trans (stack_configure_counts hCfg))]

/-- `Stack.configure` preserves `StackConfigGenMarked` on both applied and
rejected returns. -/
theorem stack_configure_preserves_config_gen_marked {st st' : stackOn! lm im} {applied : Bool}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing}
    (hBefore : StackConfigGenMarked st.config_gen)
    (hCfg : Stack.configure lm.mem im.mem st v4 n4 v6 n6 routing = ok (applied, st')) :
    StackConfigGenMarked st'.config_gen := by
  have counted := stack_configure_counts hCfg
  cases applied with
  | false => exact (show st' = st from counted) ▸ hBefore
  | true =>
    obtain ⟨_, run, marked, _⟩ := next_config_gen_spec st.config_gen
    rwa [← Library.ok_inj (run.symm.trans counted)]

/-- Every interface created by `InterfaceOf.new` starts with a marked
`stack.config_gen`. -/
theorem iface_new_config_gen_marked {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : ifaceOn! lm im}
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    StackConfigGenMarked s.stack.config_gen := by
  obtain ⟨_, _, _, _, _, _, configured, one, -, stack⟩ := iface_new_configured hNew
  have first : StackConfigGenMarked 1#u64 := by
    refine ⟨by decide, ?_⟩
    unfold facade.has_aux_flag
    simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
    decide
  have kept := stack_configure_preserves_config_gen_marked (one ▸ first) configured
  rw [stack]
  exact kept

/-- Public `InterfaceOf.configure` preserves `StackConfigGenMarked` on both
applied and rejected returns. -/
theorem iface_configure_preserves_config_gen_marked {s s' : ifaceOn! lm im}
    {addr : iface.Addressing} {applied : Bool}
    (hBefore : StackConfigGenMarked s.stack.config_gen)
    (hCfg : iface.InterfaceOf.configure lm.mem im.mem s addr = ok (applied, s')) :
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
theorem iface_set_addressing_fields {s s' : ifaceOn! lm im} {addr : iface.Addressing}
    (hSet : iface.InterfaceOf.set_addressing lm.mem im.mem s addr = ok s') :
    s' = { s with cx := { s.cx with addressing := addr }, changed := true } := by
  unfold iface.InterfaceOf.set_addressing at hSet
  exact (Library.ok_inj hSet).symm

/-- `InterfaceOf.routes_due` clears `changed`, applies `Stack.configure` to
`cx.addressing`, and preserves `StackConfigGenMarked`. -/
theorem iface_routes_due_preserves_config_gen_marked {s s' : ifaceOn! lm im}
    (hBefore : StackConfigGenMarked s.stack.config_gen)
    (hDue : iface.InterfaceOf.routes_due lm.mem im.mem s = ok s') :
    s'.changed = false ∧ s'.cx = s.cx ∧ s'.now = s.now ∧
    ∃ applied,
      Stack.configure lm.mem im.mem s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (applied, s'.stack) ∧
      StackConfigGenMarked s'.stack.config_gen := by
  unfold iface.InterfaceOf.routes_due at hDue
  obtain ⟨⟨applied, st'⟩, hCfg, hTail⟩ := Library.bind_ok_inv hDue
  cases Library.ok_inj hTail
  exact ⟨rfl, rfl, rfl, applied, hCfg, stack_configure_preserves_config_gen_marked hBefore hCfg⟩

end ConfigGen

end StackGlue.Poll
