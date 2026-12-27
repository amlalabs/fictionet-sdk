import CoreProofs.Lemmas.Loop.Admissible
import Library
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.TooLargeChosen
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_deferred
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_waiting_for_v6

/-! Unconditional preservation of `Tcp.too_big` across the TCP layer egress
operations (`prepare`, `emit`, `deferred`, `waiting_for_v6`, and `unsent`).

IP and link transmission refusals adjust connection MSS, deferral, or report
state rather than writing a transport PMTU lesson (`too_big`). -/

open Aeneas Aeneas.Std Result fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h:ident)

local macro "pop2 " h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h:ident; simp only [Std.uncurry_apply_pair] at $h:ident))

local macro "pop3 " h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, $h⟩ := Library.bind_ok_inv $h:ident; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {TM B G C O : Type}

private theorem tcp_clear_deferred_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (h : fictionet_layer_tcp.Tcp.clear_deferred mem t = ok t') :
    t'.too_big = t.too_big := by
  unfold fictionet_layer_tcp.Tcp.clear_deferred at h
  pop h; split at h
  · pop h; pop h; rw [← Library.ok_inj h]
  · rw [← Library.ok_inj h]

private theorem tcp_maybe_clear_deferred_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64}
    (h : fictionet_layer_tcp.Tcp.maybe_clear_deferred mem t now = ok t') :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at h
  split at h
  · exact tcp_clear_deferred_keeps_too_big mem h
  · rw [← Library.ok_inj h]

private theorem tcp_take_owed_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {ow : fictionet_layer_tcp.Owed}
    (h : fictionet_layer_tcp.Tcp.take_owed mem t = ok (ow, t')) :
    t'.too_big = t.too_big := by
  unfold fictionet_layer_tcp.Tcp.take_owed at h
  pop h; pop h; pop h; pop h; pop h; pop h
  split at h <;> (cases (Library.ok_pair_inj h).2; rfl)

private theorem tcp_owe_with_ts_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {ends : fictionet_layer_tcp.conn.Ends} {reply : fictionet_layer_tcp.arrive.Reply}
    {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32}
    (h : fictionet_layer_tcp.Tcp.owe_with_ts mem t ends reply tos hop tsp tsv tse = ok t') :
    t'.too_big = t.too_big := by
  cases (TcpEffect.owe_with_ts_effect mem t ends reply tos hop tsp tsv tse t').mp h with
  | none => rfl
  | advise => rfl
  | reset _ q | resetAck _ q => cases q <;> rfl

private theorem tcp_offer_reset_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {now : U64} {o : Option Usize}
    (h : fictionet_layer_tcp.Tcp.offer_reset mem t at_ now = ok (o, t')) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.offer_reset_eq] at h
  pop h; dsimp only at h; split at h
  · cases (Library.ok_pair_inj h).2; rfl
  · obtain ⟨⟨_, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h1 := TcpEffect.PathLesson.step_clock_keeps_lesson mem hclk
    obtain ⟨⟨slot, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases slot with
    | none => dsimp only at h; cases (Library.ok_pair_inj h).2; exact h1
    | some row =>
      dsimp only at h
      cases hres : row.reset with
      | None => simp only [hres] at h; cases (Library.ok_pair_inj h).2; exact h1
      | Owed _ _ _ _ _ _ _ =>
        simp only [hres] at h
        pop2 h; pop h
        obtain ⟨s2, howe, h⟩ := Library.bind_ok_inv h
        have h2 := tcp_owe_with_ts_keeps_too_big mem howe
        pop h; pop h; pop h
        cases (Library.ok_pair_inj h).2
        exact h2.trans h1

private theorem tcp_offer_after_tick_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {now eff : U64} {o : Option Usize}
    (h : fictionet_layer_tcp.Tcp.offer_after_tick mem t at_ now eff = ok (o, t')) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨⟨slot, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases slot with
  | none => dsimp only at h; cases (Library.ok_pair_inj h).2; rfl
  | some _ =>
    dsimp only at h
    pop2 h; pop2 h; pop h
    obtain ⟨⟨slot1, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases slot1 with
    | none => dsimp only at h; cases (Library.ok_pair_inj h).2; rfl
    | some _ =>
      dsimp only at h; split at h
      · obtain ⟨⟨_, b2⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h
          pop2 h; pop3 h; pop3 h; split at h
          · cases (Library.ok_pair_inj h).2; rfl
          · pop h; cases (Library.ok_pair_inj h).2; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have htb := tcp_offer_reset_keeps_too_big mem h; exact htb
      · cases (Library.ok_pair_inj h).2; rfl

private theorem tcp_offer_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {now : U64} {o : Option Usize}
    (h : fictionet_layer_tcp.Tcp.offer mem t at_ now = ok (o, t')) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨⟨slot, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases slot with
  | none => dsimp only at h; cases (Library.ok_pair_inj h).2; rfl
  | some _ =>
    dsimp only at h; split at h
    · pop h; split at h
      · have htb := tcp_offer_after_tick_keeps_too_big mem h; exact htb
      · split at h
        · obtain ⟨⟨_, b1⟩, _, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            pop2 h; pop3 h; pop3 h; split at h
            · cases (Library.ok_pair_inj h).2; rfl
            · pop h; cases (Library.ok_pair_inj h).2; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have htb := tcp_offer_reset_keeps_too_big mem h; exact htb
        · cases (Library.ok_pair_inj h).2; rfl
    · split at h
      · obtain ⟨⟨_, b1⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h
          pop2 h; pop3 h; pop3 h; split at h
          · cases (Library.ok_pair_inj h).2; rfl
          · pop h; cases (Library.ok_pair_inj h).2; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have htb := tcp_offer_reset_keeps_too_big mem h; exact htb
      · cases (Library.ok_pair_inj h).2; rfl

private theorem tcp_choose_rows_cold_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {o : Option (Usize × Usize)}
    (h : fictionet_layer_tcp.Tcp.choose_rows_cold mem t now = ok (o, t')) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.choose_rows_cold_eq] at h
  obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨at_, _, h⟩ := Library.bind_ok_inv h
  have hloop : ∀ s a seen res,
      fictionet_layer_tcp.Tcp.choose_rows_cold_loop mem s now count a seen = ok res →
      res.2.too_big = s.too_big := by
    apply fictionet_layer_tcp.Tcp.choose_rows_cold_loop.fixpoint_induct
      (motive := fun loop => ∀ s a seen res, loop s a seen = ok res → res.2.too_big = s.too_big)
    · exact Loop.answers_admissible3
        (fun (s : fictionet_layer_tcp.Tcp TM B G C O) (_ _ : Usize)
          (res : Option (Usize × Usize) × fictionet_layer_tcp.Tcp TM B G C O) =>
          res.2.too_big = s.too_big)
    · intro loop ih s a seen res hrun
      dsimp only at hrun; split at hrun
      · obtain ⟨⟨o1, s1⟩, hoff1, hrun⟩ := Library.bind_ok_inv hrun
        simp only [Std.uncurry_apply_pair] at hrun
        have htb1 := tcp_offer_keeps_too_big mem hoff1
        cases o1 with
        | none =>
          pop hrun; pop hrun; split at hrun <;> exact (ih _ _ _ res hrun).trans htb1
        | some _ =>
          cases hprep1 : s1.prepared with
          | Nothing | Row _ => simp only [hprep1] at hrun; cases Library.ok_inj hrun; exact htb1
          | Reset =>
            simp only [hprep1] at hrun
            obtain ⟨⟨o2, s2⟩, hoff2, hrun⟩ := Library.bind_ok_inv hrun
            simp only [Std.uncurry_apply_pair] at hrun
            have htb2 := (tcp_offer_keeps_too_big mem hoff2).trans htb1
            cases o2 with
            | none =>
              pop hrun; pop hrun; split at hrun <;> exact (ih _ _ _ res hrun).trans htb2
            | some _ =>
              cases hprep2 : s2.prepared with
              | Row _ => simp only [hprep2] at hrun; cases Library.ok_inj hrun; exact htb2
              | Nothing | Reset =>
                simp only [hprep2] at hrun; pop hrun; pop hrun
                split at hrun <;> exact (ih _ _ _ res hrun).trans htb2
      · cases Library.ok_inj hrun; rfl
  exact hloop t at_ 0#usize (o, t') h

private theorem tcp_choose_len_loop0_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (now : U64) (start : Usize) :
    ∀ s a b res,
      fictionet_layer_tcp.Tcp.choose_len_loop0 mem now s start a b = ok res →
      res.1.too_big = s.too_big := by
  apply fictionet_layer_tcp.Tcp.choose_len_loop0.fixpoint_induct
    (motive := fun loop => ∀ s a b res, loop s a b = ok res → res.1.too_big = s.too_big)
  · exact Loop.answers_admissible3
      (fun (s : fictionet_layer_tcp.Tcp TM B G C O) (_ _ : Usize)
        (res : fictionet_layer_tcp.Tcp TM B G C O × Option Usize) => res.1.too_big = s.too_big)
  · intro loop ih s a b res hrun
    dsimp only at hrun
    obtain ⟨⟨o, s1⟩, hoff, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    have htb := tcp_offer_keeps_too_big mem hoff
    cases o with
    | some _ => cases Library.ok_inj hrun; exact htb
    | none =>
      pop hrun; split at hrun
      · split at hrun
        · cases Library.ok_inj hrun; exact htb
        · split at hrun
          · cases Library.ok_inj hrun; exact htb
          · exact (ih _ _ _ res hrun).trans htb
      · exact (ih _ _ _ res hrun).trans htb

private theorem tcp_choose_len_loop1_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (now : U64) (start : Usize) :
    ∀ s a b res,
      fictionet_layer_tcp.Tcp.choose_len_loop1 mem now s start a b = ok res →
      res.1.too_big = s.too_big := by
  apply fictionet_layer_tcp.Tcp.choose_len_loop1.fixpoint_induct
    (motive := fun loop => ∀ s a b res, loop s a b = ok res → res.1.too_big = s.too_big)
  · exact Loop.answers_admissible3
      (fun (s : fictionet_layer_tcp.Tcp TM B G C O) (_ _ : Usize)
        (res : fictionet_layer_tcp.Tcp TM B G C O × Option Usize) => res.1.too_big = s.too_big)
  · intro loop ih s a b res hrun
    dsimp only at hrun
    obtain ⟨⟨o, s1⟩, hoff, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    have htb := tcp_offer_keeps_too_big mem hoff
    cases o with
    | some _ => cases Library.ok_inj hrun; exact htb
    | none =>
      pop hrun; split at hrun
      · split at hrun
        · cases Library.ok_inj hrun; exact htb
        · split at hrun
          · cases Library.ok_inj hrun; exact htb
          · exact (ih _ _ _ res hrun).trans htb
      · exact (ih _ _ _ res hrun).trans htb

private theorem tcp_choose_len_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {o : Option Usize}
    (h : fictionet_layer_tcp.Tcp.choose_len mem t now = ok (o, t')) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.choose_len_eq] at h
  obtain ⟨now1, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨⟨_, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have htb1 := TcpEffect.PathLesson.step_clock_keeps_lesson mem hclk
    obtain ⟨s2, hdef, h⟩ := Library.bind_ok_inv h
    have htb2 : s2.too_big = t.too_big := by
      split at hdef
      · exact (tcp_maybe_clear_deferred_keeps_too_big mem hdef).trans htb1
      · cases Library.ok_inj hdef; exact htb1
    split at h
    · pop h; split at h
      · obtain ⟨⟨oc, s3⟩, hcold, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        have htb3 := (tcp_choose_rows_cold_keeps_too_big mem hcold).trans htb2
        cases oc with
        | some _ => cases (Library.ok_pair_inj h).2; exact htb3
        | none =>
          pop h; split at h
          · cases (Library.ok_pair_inj h).2; exact htb3
          · pop h; pop h; pop h; cases (Library.ok_pair_inj h).2; exact htb3
      · pop h; pop h; pop h; cases (Library.ok_pair_inj h).2; exact htb2
    · pop h; split at h
      · obtain ⟨start, _, h⟩ := Library.bind_ok_inv h
        unfold TcpEffect.Tcp.chooseLenWalk₀ TcpEffect.Tcp.readChooseLen at h
        obtain ⟨⟨_, chosen⟩, hl, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        have htb3 := (tcp_choose_len_loop0_keeps_too_big mem now1 start s2 start _ _ hl).trans htb2
        cases chosen <;> (cases (Library.ok_pair_inj h).2; exact htb3)
      · cases (Library.ok_pair_inj h).2; exact htb2
  · pop h; split at h
    · obtain ⟨start, _, h⟩ := Library.bind_ok_inv h
      unfold TcpEffect.Tcp.chooseLenWalk₁ TcpEffect.Tcp.readChooseLen at h
      obtain ⟨⟨_, chosen⟩, hl, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      have htb3 := tcp_choose_len_loop1_keeps_too_big mem now1 start t start _ _ hl
      cases chosen <;> (cases (Library.ok_pair_inj h).2; exact htb3)
    · cases (Library.ok_pair_inj h).2; rfl

/-- `Tcp.prepare` preserves `too_big` unconditionally. -/
theorem tcp_prepare_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem t now = ok (o, t')) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.layer_prepare_eq] at h
  obtain ⟨⟨lenOpt, s1⟩, hch, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have htb1 := tcp_choose_len_keeps_too_big mem hch
  cases lenOpt with
  | none => cases (Library.ok_pair_inj h).2; exact htb1
  | some _ =>
    cases hprep : s1.prepared with
    | Nothing => simp only [hprep] at h; cases (Library.ok_pair_inj h).2; exact htb1
    | Reset =>
      simp only [hprep] at h; pop h; pop h; pop h; cases (Library.ok_pair_inj h).2; exact htb1
    | Row _ =>
      simp only [hprep] at h
      obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
      cases o1 with
      | none => cases (Library.ok_pair_inj h).2; exact htb1
      | some _ => pop h; pop3 h; pop h; cases (Library.ok_pair_inj h).2; exact htb1

private theorem tcp_write_reset_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {buf out : Slice U8}
    (h : fictionet_layer_tcp.Tcp.write_reset mem t buf = ok (t', out)) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.write_reset_eq] at h
  obtain ⟨⟨_, s1⟩, htake, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have htb1 := tcp_take_owed_keeps_too_big mem htake
  pop h
  obtain ⟨⟨s2, _⟩, hopts, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have htb2 : s2.too_big = t.too_big := by
    split at hopts
    · cases (Library.ok_pair_inj hopts).1; exact htb1
    · pop hopts; cases (Library.ok_pair_inj hopts).1; exact htb1
  pop h; pop h; pop2 h; split at h
  · split at h <;> (cases (Library.ok_pair_inj h).1; exact htb2)
  · cases (Library.ok_pair_inj h).1; exact htb2

/-- `Tcp.emit` preserves `too_big` unconditionally. -/
theorem tcp_emit_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {buf out : Slice U8}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      mem t now buf = ok (t', out)) :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq] at h
  obtain ⟨⟨_, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have htb1 := TcpEffect.PathLesson.step_clock_keeps_lesson mem hclk
  cases hprep : s1.prepared with
  | Nothing => simp only [hprep] at h; cases (Library.ok_pair_inj h).1; exact htb1
  | Reset =>
    simp only [hprep] at h
    obtain ⟨⟨s2, _⟩, hwr, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases (Library.ok_pair_inj h).1
    exact (tcp_write_reset_keeps_too_big mem hwr).trans htb1
  | Row _ =>
    simp only [hprep] at h; pop2 h; pop2 h; pop h; pop h
    split at h <;> (cases (Library.ok_pair_inj h).1; exact htb1)

/-- `Tcp.deferred` preserves `too_big` unconditionally. -/
theorem tcp_deferred_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      mem t now = ok t') :
    t'.too_big = t.too_big := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred at h
  rw [TcpEffect.Tcp.deferred_chosen_eq] at h
  obtain ⟨⟨_, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have htb1 := TcpEffect.PathLesson.step_clock_keeps_lesson mem hclk
  cases hprep : s1.prepared with
  | Nothing => simp only [hprep] at h; cases Library.ok_inj h; exact htb1
  | Reset =>
    simp only [hprep] at h; pop h; split at h
    · pop h; cases Library.ok_inj h; exact htb1
    · obtain ⟨⟨_, s2⟩, htake, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases Library.ok_inj h
      exact (tcp_take_owed_keeps_too_big mem htake).trans htb1
  | Row _ =>
    simp only [hprep] at h; pop2 h; pop2 h; pop h; pop h; pop h
    split at h <;> (cases Library.ok_inj h; exact htb1)

/-- `Tcp.waiting_for_v6` preserves `too_big` unconditionally. -/
theorem tcp_waiting_for_v6_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {hop : U128}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
      mem t hop = ok t') :
    t'.too_big = t.too_big := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at h
  cases hprep : t.prepared with
  | Nothing | Reset => simp only [hprep] at h; cases Library.ok_inj h; rfl
  | Row _ =>
    simp only [hprep] at h
    obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases o <;> (cases Library.ok_inj h; rfl)

private theorem tcp_unsent_chosen_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64}
    (h : fictionet_layer_tcp.Tcp.unsent_chosen mem t now = ok t') :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.unsent_chosen_eq] at h
  obtain ⟨⟨_, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have htb1 := TcpEffect.PathLesson.step_clock_keeps_lesson mem hclk
  cases hprep : s1.prepared with
  | Nothing => simp only [hprep] at h; cases Library.ok_inj h; exact htb1
  | Reset =>
    simp only [hprep] at h
    obtain ⟨⟨_, s2⟩, htake, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases Library.ok_inj h
    exact (tcp_take_owed_keeps_too_big mem htake).trans htb1
  | Row _ =>
    simp only [hprep] at h; pop2 h; pop h; pop h; pop h
    split at h <;> (cases Library.ok_inj h; exact htb1)

private theorem tcp_too_large_chosen_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {limit : fictionet_layer_tcp.icmp.Limit}
    (h : fictionet_layer_tcp.Tcp.too_large_chosen mem t now limit = ok t') :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.too_large_chosen_eq] at h
  cases hprep : t.prepared with
  | Nothing | Reset => simp only [hprep] at h; exact tcp_unsent_chosen_keeps_too_big mem h
  | Row _ =>
    simp only [hprep] at h
    obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases o with
    | none => dsimp only at h; have htb := tcp_unsent_chosen_keeps_too_big mem h; exact htb
    | some _ =>
      dsimp only at h; pop h; split at h
      · obtain ⟨⟨_, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases Library.ok_inj h
        have htb := TcpEffect.PathLesson.step_clock_keeps_lesson mem hclk; exact htb
      · have htb := tcp_unsent_chosen_keeps_too_big mem h; exact htb

/-- `Tcp.unsent` preserves `too_big` unconditionally across all `SendRefusal` arms
(including `TooLarge` MSS narrowing and `AddressUnreachable6` report marking). -/
theorem tcp_unsent_keeps_too_big
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      mem t now why = ok t') :
    t'.too_big = t.too_big := by
  rw [TcpEffect.Tcp.layer_unsent_eq] at h
  cases why with
  | TooLarge _ => exact tcp_too_large_chosen_keeps_too_big mem h
  | LocalNetwork => exact tcp_unsent_chosen_keeps_too_big mem h
  | Arguments | NoRoute =>
    cases chosen : t.prepared <;> rw [chosen] at h
    · exact tcp_unsent_chosen_keeps_too_big mem h
    · exact tcp_unsent_chosen_keeps_too_big mem h
    · exact tcp_deferred_keeps_too_big mem h
  | AddressUnreachable6 =>
    pop3 h; have htb := tcp_unsent_chosen_keeps_too_big mem h; exact htb

#print axioms tcp_prepare_keeps_too_big
#print axioms tcp_emit_keeps_too_big
#print axioms tcp_deferred_keeps_too_big
#print axioms tcp_waiting_for_v6_keeps_too_big
#print axioms tcp_unsent_keeps_too_big

end StackGlue.Poll
