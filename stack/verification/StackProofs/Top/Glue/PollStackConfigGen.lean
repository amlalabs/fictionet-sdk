import Library
import StackProofs.Effect.Stack.Configure
import StackProofs.Effect.Stack.New
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.SetLoopback
import StackProofs.Top.Glue.PollReceivePrepBootstrap

/-! # The configuration generation of the stack

Every generation `Stack::copied` writes has its lowest bit set and the auxiliary
bit clear, so it differs from the generation of a new socket set. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section ConfigGenLowBit

variable {R MB : Usize}

/-- A stack configuration generation always keeps bit 0 set (`≠ 0`) and clears
`AUX_GEN_BIT`, distinguishing it from a fresh `SocketSet`'s `config_gen = 0`
even after `AUX_GEN_BIT` is toggled by IPv4 bootstrap registration. -/
def StackConfigGenMarked (g : U64) : Prop :=
  g.bv.getLsbD 0 = true ∧ facade.has_aux_flag g = ok false

/-- Any socket-set generation whose low bit is clear (`0#u64` or
`0#u64 ||| AUX_GEN_BIT`) differs from every marked stack generation and forces
`needs_config_sync = ok true`. -/
theorem cold_config_gen_needs_sync {ssGen stackGen : U64}
    (hCold : ssGen.bv.getLsbD 0 = false) (hStack : StackConfigGenMarked stackGen) :
    ssGen ≠ stackGen ∧
    (ssGen != stackGen) = true ∧
    facade.needs_config_sync ssGen stackGen = ok true := by
  have hNe : ssGen ≠ stackGen := by
    intro hEq
    have hb := congrArg (fun v : U64 => v.bv.getLsbD 0) hEq
    rw [hCold, hStack.1] at hb
    cases hb
  have hMaskNe : ssGen &&& ~~~9223372036854775808#u64 ≠ stackGen := by
    intro hEq
    have hb := congrArg (fun v : U64 => v.bv.getLsbD 0) hEq
    have h0 : (ssGen &&& ~~~9223372036854775808#u64).bv.getLsbD 0 = false := by
      change (ssGen.bv &&& ~~~9223372036854775808#64).getLsbD 0 = false
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hCold, Bool.false_and]
    rw [h0, hStack.1] at hb
    cases hb
  refine ⟨hNe, bne_iff_ne.mpr hNe, ?_⟩
  unfold facade.needs_config_sync
  simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
  exact bne_iff_ne.mpr hMaskNe

/-- Toggling `AUX_GEN_BIT` via `facade.aux_gen_set` preserves low bit 0. -/
theorem aux_gen_set_keeps_low_bit {g g' : U64} {active : Bool}
    (hSet : facade.aux_gen_set g active = ok g') :
    g'.bv.getLsbD 0 = g.bv.getLsbD 0 := by
  unfold facade.aux_gen_set at hSet
  cases active with
  | true =>
    simp only [↓reduceIte, aux_gen_bit_ok, Std.bind_ok, ok.injEq] at hSet
    subst hSet
    change (g.bv ||| 9223372036854775808#64).getLsbD 0 = g.bv.getLsbD 0
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq] at hSet
    subst hSet
    change (g.bv &&& ~~~9223372036854775808#64).getLsbD 0 = g.bv.getLsbD 0
    simp

/-- `Stack.copied` produces a marked `config_gen` (bit 0 set, `AUX_GEN_BIT` clear). -/
theorem stack_copied_config_gen_marked {st st' : Stack R MB}
    (hCopied : Stack.copied st = ok st') :
    StackConfigGenMarked st'.config_gen := by
  unfold Stack.copied at hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i11, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i12, hi12, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i13, hi13, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i14, hi14, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i15, hi15, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain rfl := Library.ok_inj hCopied
  rw [aux_gen_bit_ok, ok.injEq] at hi13
  subst hi13
  simp only [lift, ok.injEq] at hi12 hi14 hi15
  subst hi12 hi14 hi15
  refine ⟨?_, has_aux_flag_mask_aux (i11 ||| 1#u64)⟩
  change (((i11.bv : BitVec 64) ||| (1#u64.bv : BitVec 64)) &&&
    ~~~(9223372036854775808#u64.bv : BitVec 64)).getLsbD 0 = true
  simp

/-- `Stack.configure` preserves `StackConfigGenMarked` on both applied and
rejected returns. -/
theorem stack_configure_preserves_config_gen_marked {st st' : Stack R MB} {applied : Bool}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing}
    (hBefore : StackConfigGenMarked st.config_gen)
    (hCfg : Stack.configure st v4 n4 v6 n6 routing = ok (applied, st')) :
    StackConfigGenMarked st'.config_gen := by
  unfold Stack.configure at hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨valid, _, hCfg⟩ := Library.bind_ok_inv hCfg
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hCfg
    obtain ⟨_, rfl⟩ := hCfg
    exact hBefore
  | true =>
    simp only [↓reduceIte] at hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨⟨_, _, _, _⟩, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨stCop, hCop, hCfg⟩ := Library.bind_ok_inv hCfg
    have hMarked := stack_copied_config_gen_marked hCop
    rw [StackEffect.sync_link_due_eq] at hCfg
    split at hCfg
    · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
      rw [← hCfg.2]; exact hMarked
    · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
      rw [← hCfg.2]; exact hMarked

/-- Every interface created by `InterfaceOf.new` starts with a marked
`stack.config_gen`. -/
theorem iface_new_config_gen_marked {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    StackConfigGenMarked s.stack.config_gen := by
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
          have hOne : StackConfigGenMarked (1#u64) := by
            refine ⟨by decide, ?_⟩
            unfold facade.has_aux_flag
            simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
            decide
          exact show StackConfigGenMarked st0.config_gen from
            stack_configure_preserves_config_gen_marked hOne hCfg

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

end ConfigGenLowBit

#print axioms cold_config_gen_needs_sync
#print axioms aux_gen_set_keeps_low_bit
#print axioms stack_copied_config_gen_marked
#print axioms stack_configure_preserves_config_gen_marked
#print axioms iface_new_config_gen_marked
#print axioms iface_configure_preserves_config_gen_marked
#print axioms iface_set_addressing_fields
#print axioms iface_routes_due_preserves_config_gen_marked

end StackGlue.Poll
