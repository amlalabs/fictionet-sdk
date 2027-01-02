import LinkLayer.Top.Reading
import LinkLayer.Top.SendTo
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.TcpBareRetry
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Lemmas.StackMemory
import FictionetStack.Groups.tx_LowerStep_frame_len
import Library
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_send
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step

/-! The IP callbacks made by one native lower step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {im : IpMemory} {P : StackEffect.StackIp im → Prop} {D : Type}

/-- If `P` held before, it holds after. -/
def IpKept (P : StackEffect.StackIp im → Prop) (before after : StackEffect.StackIp im) : Prop :=
  P before → P after

theorem IpKept.refl {P : StackEffect.StackIp im → Prop} (ip : StackEffect.StackIp im) : IpKept P ip ip := id

theorem IpKept.trans {P : StackEffect.StackIp im → Prop} {a b c : StackEffect.StackIp im}
    (first : IpKept P a b) (next : IpKept P b c) : IpKept P a c := next ∘ first

/-- The callbacks used by native lower preparation and emission. -/
structure IpLowerKeeper (P : StackEffect.StackIp im → Prop) : Prop where
  lower_progress : ∀ {s s' : StackEffect.StackIp im}
    (_ : (ipTakes im).LayerInst.lower_progress s = ok s'),
    IpKept P s s'
  emit : ∀ {s s' : StackEffect.StackIp im} {now : U64} {out out' : Slice U8}
    (_ : (ipTakes im).LayerInst.emit s now out = ok (s', out')),
    IpKept P s s'
  unsent : ∀ {s s' : StackEffect.StackIp im} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (_ : (ipTakes im).LayerInst.unsent s now why = ok s'),
    IpKept P s s'
  prepare : ∀ {s s' : StackEffect.StackIp im} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (_ : (ipTakes im).LayerInst.prepare s now = ok (o, s')),
    IpKept P s s'
  path_mtu_clock : ∀ {ip : StackEffect.StackIp im} {host} {now : U64}
    (_ : Host.path_mtu_clock (ipMem im) ip.host now = ok host),
    IpKept P ip { ip with host }

/-- `P` is kept when IP is told to wait for Link. A Link of bare IP never makes IP wait. -/
def DeferralKeeps (medium : fictionet_layer_link.Medium) (P : StackEffect.StackIp im → Prop) : Prop :=
  medium ≠ .Ip → ∀ {s s' : StackEffect.StackIp im} {now : U64} {retry : layer.Retry},
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for
      (ipMem im) s now retry = ok s' → IpKept P s s'

private theorem sync_link_due_preserves_ip {s s' : stackOn! lm im}
    (h : Stack.sync_link_due lm.mem im.mem s = ok s') : s'.ip = s.ip := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> (cases Library.ok_inj h; rfl)

private theorem prepare_link_keeps_ip {s mid : stackOn! lm im} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link lm.mem im.mem s = ok (o, mid)) : mid.ip = s.ip := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
  cases next with
  | none =>
    cases (Library.ok_pair_inj h).2
    have hEq := sync_link_due_preserves_ip hsync; exact hEq
  | some _ =>
    dsimp only at h
    split at h <;> (cases (Library.ok_pair_inj h).2; have hEq := sync_link_due_preserves_ip hsync; exact hEq)

theorem prepare_ip_keeps_ip_property (keep : IpLowerKeeper P) {s mid : stackOn! lm im} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip lm.mem im.mem s = ok (o, mid)) :
    IpKept P s.ip mid.ip ∧ ((∃ retry, o = some (.DrainLink (some retry))) → s.link.medium ≠ .Ip) := by
  refine ⟨StackEffect.Tx.prepare_ip_ip h keep.prepare fun {_ _ why _} _ kept unsent =>
    kept.trans (keep.unsent (now := s.last_now) (why := why) unsent), ?_⟩
  rintro ⟨_, rfl⟩ bare
  obtain ⟨_, _, later⟩ := StackEffect.Tx.prepare_ip_waits h
  exact LinkLayerTop.header_bare_not_later bare later

private theorem prepare_lower_ip_keeps_ip_property (keep : IpLowerKeeper P) {s mid : stackOn! lm im} {o : Option tx.LowerStep}
    (deferral : DeferralKeeps s.link.medium P)
    (h : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (o, mid)) :
    IpKept P s.ip mid.ip := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hr1, waits⟩ := prepare_ip_keeps_ip_property keep h1
  cases o1 with
  | none => cases (Library.ok_pair_inj h).2; exact hr1
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj h).2; exact hr1
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, hpl, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      have hs2Ip := prepare_link_keeps_ip hpl
      obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
      have hr3 : IpKept P s2.ip s3.ip := by
        cases retry with
        | none => cases Library.ok_inj hs3; exact IpKept.refl _
        | some _ =>
          obtain ⟨⟨s4, _⟩, hs4, hs3'⟩ := Library.bind_ok_inv hs3
          have hs4Eq : s4 = s2 := by
            split_ifs at hs4
            · pop hs4; split_ifs at hs4
              · pop hs4; pop hs4; exact (Library.ok_pair_inj hs4).1.symm
              · exact (Library.ok_pair_inj hs4).1.symm
            · exact (Library.ok_pair_inj hs4).1.symm
          subst hs4Eq
          obtain ⟨_, hdef, hs3''⟩ := Library.bind_ok_inv hs3'
          cases Library.ok_inj hs3''
          exact deferral (waits ⟨_, rfl⟩) hdef
      cases next <;> (cases (Library.ok_pair_inj h).2; exact hr1.trans (hs2Ip ▸ hr3))

theorem native_lower_step_keeps_ip_property (keep : IpLowerKeeper P) {driver : device.Device D} {now : fictionet_core.Time}
    {s next : stackOn! lm im} {dev nextDev : D} {ans : iface.Went} (deferral : DeferralKeeps s.link.medium P)
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (ans, next, nextDev)) :
    IpKept P s.ip next.ip := by
  have hPrep : ∀ {a b : stackOn! lm im} {o : Option tx.LowerStep},
      DeferralKeeps a.link.medium P → tx.Stack.prepare_lower lm.mem im.mem a = ok (o, b) → IpKept P a.ip b.ip := by
    intro a b o deferral hp
    unfold tx.Stack.prepare_lower at hp
    obtain ⟨flag, -, hp⟩ := Library.bind_ok_inv hp
    cases flag with
    | true =>
      rw [ite_eq_left rfl] at hp
      unfold tx.Stack.prepare_lower_link at hp
      obtain ⟨⟨o1, _⟩, hpl, hp⟩ := Library.bind_ok_inv hp
      simp only [Std.uncurry_apply_pair] at hp
      have hplIp := prepare_link_keeps_ip hpl
      cases o1 with
      | some _ => cases (Library.ok_pair_inj hp).2; rw [hplIp]; exact IpKept.refl _
      | none =>
        obtain ⟨b1, -, hp⟩ := Library.bind_ok_inv hp
        cases b1 with
        | true =>
          rw [ite_eq_left rfl] at hp
          rw [← hplIp]; exact prepare_lower_ip_keeps_ip_property keep (prepare_link_keeps_medium hpl ▸ deferral) hp
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hp
          obtain ⟨_, hpmtu, hp⟩ := Library.bind_ok_inv hp
          cases (Library.ok_pair_inj hp).2
          rw [← hplIp]; exact keep.path_mtu_clock hpmtu
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hp
      obtain ⟨_, advance, hp⟩ := Library.bind_ok_inv hp
      obtain ⟨b1, -, hp⟩ := Library.bind_ok_inv hp
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at hp
        have hr := prepare_lower_ip_keeps_ip_property keep ((LinkLayerTop.Later.advance advance).medium ▸ deferral) hp; exact hr
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hp
        obtain ⟨_, hpmtu, hp⟩ := Library.bind_ok_inv hp
        cases (Library.ok_pair_inj hp).2
        exact keep.path_mtu_clock hpmtu
  have hEmit : ∀ {a b : stackOn! lm im} {st : tx.LowerStep} {buf out' : Slice U8},
      tx.Stack.emit_lower lm.mem im.mem a st buf = ok (b, out') → IpKept P a.ip b.ip := by
    intro a b st buf out' he
    unfold tx.Stack.emit_lower at he
    cases st with
    | Link _ =>
      unfold tx.Stack.emit_link at he; dsimp only at he
      split at he
      · pop2 he; pop2 he
        obtain ⟨_, hlp, he⟩ := Library.bind_ok_inv he
        pop he
        obtain ⟨_, hsync, he⟩ := Library.bind_ok_inv he
        cases (Library.ok_pair_inj he).1
        rw [sync_link_due_preserves_ip hsync]
        exact keep.lower_progress hlp
      · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
    | Ip _ =>
      unfold tx.Stack.emit_ip at he; dsimp only at he
      split at he
      · pop2 he
        obtain ⟨⟨_, _⟩, hemit, he⟩ := Library.bind_ok_inv he
        simp only [Std.uncurry_apply_pair] at he
        pop2 he; pop2 he; pop he
        obtain ⟨_, hsync, he⟩ := Library.bind_ok_inv he
        cases (Library.ok_pair_inj he).1
        rw [sync_link_due_preserves_ip hsync]
        exact keep.emit hemit
      · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  have hr1 := hPrep deferral hprep
  cases plan with
  | none => cases Library.ok_inj step; exact hr1
  | some lowerStep =>
    change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    pop step
    obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none => cases Library.ok_inj step; exact hr1
    | some _ =>
      obtain ⟨⟨_, _⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      pop step; cases Library.ok_inj step
      have kept := hEmit hemit
      exact hr1.trans kept

#print axioms native_lower_step_keeps_ip_property

end StackGlue.Poll
