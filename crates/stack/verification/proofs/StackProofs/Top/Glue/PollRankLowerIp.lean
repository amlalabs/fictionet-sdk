import IpLayer.Top.Join.Retries
import IpLayer.Top.Rfc.NoticeDone
import IpLayer.Top.Routed.Work
import LinkLayer.Top.FramesLeft
import StackProofs.Effect.Tx.Memory
import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkSend
import StackProofs.Top.Glue.PollPublicRun

/-! # What Link and IP have left to send, and what a lower step prepares

`lowerDrainRank` counts what IP has left and the frames Link can still send at the clock of the stack (`framesLeft`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open LinkLayerState LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-! ## Combined lower-drain rank -/

/-- What IP has left to do: the reassemblies that can end and the owed messages. -/
noncomputable abbrev ipLeft {im : IpMemory} (s : stackOn! lm im) : Nat := IpLayerExpire.ipBurst (StackEffect.Tx.ipMem im) s.ip

/-- The sockets `before` are as they were and IP has no more left to do, or IP has less left to do. -/
def InsideTakesWork {im : IpMemory} {U : Type} (s next : stackOn! lm im) (before after : U) : Prop :=
  after = before ∧ ipLeft next ≤ ipLeft s ∨ ipLeft next < ipLeft s

/-- What Link and IP have left to send at the clock of the stack. -/
noncomputable def lowerDrainRank {im : IpMemory} (s : stackOn! lm im) : Nat := ipLeft s + framesLeft s.last_now s.link

/-- IP and the rules agree, and IP's clock is not ahead of a call at `now`. -/
def IpReached {im : IpMemory} (ip : StackDriven.IpState im) (now : U64) : Prop :=
  (∃ c₀ hosted st, IpLayerTop.RoutedAt (StackEffect.Tx.ipMem im) c₀ hosted ip st) ∧
    ip.host.now.val ≤ (Machines.callNow now).val

/-- No call of a lower step gives Link more frames to send. -/
theorem link_frames (n : Nat) : LinkDrains (lm := lm) fun now link => LinkCalled .DEFAULT False link ∧ framesLeft now link ≤ n where
  advance before ran := ⟨before.1.advance ran, (advance_no_more before.1 ran).trans before.2⟩
  prepare before ran := ⟨before.1.prepare ran, (prepare_frames_no_more before.1 ran).trans before.2⟩
  emit before ran := ⟨before.1.emit ran, (emit_no_more before.1 ran).trans before.2⟩
  want_retry before ran := ⟨before.1.want_retry ran, (want_retry_no_more before.1 ran).trans before.2⟩
  header before ran := ⟨before.1.header ran, (header_no_more before.1 ran).trans before.2⟩
  wrap before ran := ⟨before.1.wrap ran, (wrap_no_more before.1 ran).trans before.2⟩

/-! ## Core IP burst lemmas -/

theorem ip_deferred_for_burst_eq {im : IpMemory}
    {ip ip' : StackDriven.IpState im} {now : U64} {retry : layer.Retry}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for
      (StackEffect.Tx.ipMem im) ip now retry = ok ip') :
    IpLayerExpire.ipBurst (StackEffect.Tx.ipMem im) ip' =
      IpLayerExpire.ipBurst (StackEffect.Tx.ipMem im) ip := by
  rw [IpLayerTop.deferred_for_shape h]
  rfl

theorem ip_lower_progress_burst_eq {im : IpMemory}
    {ip ip' : StackDriven.IpState im}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
      (StackEffect.Tx.ipMem im) ip = ok ip') :
    IpLayerExpire.ipBurst (StackEffect.Tx.ipMem im) ip' =
      IpLayerExpire.ipBurst (StackEffect.Tx.ipMem im) ip := by
  rw [IpLayerTop.lower_progress_shape (StackEffect.Tx.ipMem im) h]
  rfl

/-! ## `tx.Stack` lower preparation and emission lifts -/

/-- What `tx.Stack.prepare_lower` leaves when it has something to send. A frame of Link was prepared on a link `asked`
that the calls of a lower step lead to. -/
inductive LowerPrepared {im : IpMemory} (s mid : stackOn! lm im) : tx.LowerStep → Prop
  | link {plan : tx.LinkPlan} {asked : lm.State} {header : layer.Header fictionet_interface_frames.Device}
      (clock : mid.last_now = s.last_now)
      (kept : ∀ {Kept : U64 → lm.State → Prop}, LinkDrains Kept → Kept s.last_now s.link → Kept s.last_now asked)
      (ip : IpReached s.ip s.last_now → ipLeft mid ≤ ipLeft s)
      (prepared : lm.layer.prepare asked s.last_now = ok (some header, mid.link))
      (len : plan.len = header.len) (fits : plan.len ≤ plan.frame_len) :
      LowerPrepared s mid (.Link plan)
  | ip {plan : tx.IpOnlyPlan} {header : layer.Header (fictionet_interface_packets.Frame U32)}
      (clock : mid.last_now = s.last_now)
      (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare
        (StackEffect.Tx.ipMem im) s.ip s.last_now = ok (some header, mid.ip))
      (total : plan.link_len.val + header.len.val = plan.total.val)
      (fits : plan.link_len ≤ plan.total ∧ plan.total ≤ plan.frame_len) :
      LowerPrepared s mid (.Ip plan)

theorem prepare_link_spec {im : IpMemory} {s mid : stackOn! lm im} {o : Option tx.LinkPlan}
    (ran : tx.Stack.prepare_link lm.mem im.mem s = ok (o, mid)) :
    mid.last_now = s.last_now ∧ mid.ip = s.ip ∧ ∃ offered, lm.layer.prepare s.link s.last_now = ok (offered, mid.link) ∧
      ∀ plan, o = some plan → ∃ header, offered = some header ∧ plan.len = header.len ∧ plan.len ≤ plan.frame_len := by
  unfold tx.Stack.prepare_link at ran
  obtain ⟨⟨next, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨link, ip, clock⟩ := StackEffect.sync_link_due_frame due
  cases next with
  | none =>
    cases Library.ok_inj ran
    exact ⟨clock, ip, _, by rw [link]; exact prepared, nofun⟩
  | some header =>
    dsimp only at ran
    split at ran <;> cases Library.ok_inj ran <;> refine ⟨clock, ip, _, by rw [link]; exact prepared, ?_⟩ <;> rintro _ ⟨⟩
    · exact ⟨header, rfl, rfl, le_of_lt ‹_›⟩
    · exact ⟨header, rfl, rfl, le_refl _⟩

theorem prepare_lower_ip_spec {im : IpMemory}
    {s mid : stackOn! lm im} {step : tx.LowerStep}
    (h : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (some step, mid)) :
    LowerPrepared s mid step := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o, s1⟩, hpip, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Library.ok_inj h
  | some ipStep =>
    rw [StackEffect.Tx.prepare_ip_eq] at hpip
    obtain ⟨⟨oi, ip1⟩, hipPrep, hpip⟩ := Library.bind_ok_inv hpip
    simp only [Std.uncurry_apply_pair] at hpip
    cases oi with
    | none => cases Library.ok_inj hpip
    | some unit =>
      obtain ⟨⟨sending, l1⟩, hhdr, hpip⟩ := Library.bind_ok_inv hpip
      simp only [Std.uncurry_apply_pair] at hpip
      obtain ⟨⟨left, res⟩, hbranch, hpip⟩ := Library.bind_ok_inv hpip
      simp only [Std.uncurry_apply_pair] at hpip
      obtain ⟨s1', hsync, hpip⟩ := Library.bind_ok_inv hpip
      have hpipEq := Library.ok_inj hpip
      have hresEq : ipStep = res := Option.some.inj (Prod.mk.inj hpipEq).1.symm
      have hs1Eq : s1 = s1' := (Prod.mk.inj hpipEq).2.symm
      subst hresEq hs1Eq
      obtain ⟨hs1L, hs1I, hs1N⟩ := StackEffect.sync_link_due_frame hsync
      cases sending with
      | Now linkHdr =>
        obtain ⟨total, hadd, hbranch⟩ := Library.bind_ok_inv hbranch
        obtain ⟨frameLen, hfl, hbranch⟩ := Library.bind_ok_inv hbranch
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hbranch
        cases Library.ok_inj h
        have htotalVal : linkHdr.len.val + unit.len.val = total.val := by
          change UScalar.add linkHdr.len unit.len = ok total at hadd
          unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
          split_ifs at hadd
          · simp [Result.ofOption] at hadd; rw [← hadd]; simp
          · simp [Result.ofOption] at hadd
        have hflGe : total ≤ frameLen := by
          by_cases hlt : total < linkHdr.least
          · rw [ite_eq_left hlt] at hfl
            cases Library.ok_inj hfl
            exact le_of_lt hlt
          · rw [ite_eq_right hlt] at hfl
            cases Library.ok_inj hfl
            exact le_refl _
        exact .ip hs1N (by rw [hs1I]; exact hipPrep)
          htotalVal ⟨by scalar_tac, hflGe⟩
      | Later =>
        obtain ⟨⟨asked, retry⟩, hwr, hbranch⟩ := Library.bind_ok_inv hbranch
        simp only [Std.uncurry_apply_pair] at hbranch
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hbranch
        obtain ⟨hAskKept, hAskIp, hAskNow⟩ : (∀ {Kept : U64 → lm.State → Prop}, LinkDrains Kept →
            Kept s.last_now s.link → Kept s.last_now asked.link) ∧ asked.ip = ip1 ∧ asked.last_now = s.last_now := by
          rcases StackEffect.Tx.askRetry_ran hwr with ⟨_, want, rfl⟩ | ⟨⟨_, rfl⟩, _⟩
          · exact ⟨fun K ready => K.want_retry (K.header ready hhdr) want, rfl, rfl⟩
          · exact ⟨fun K ready => K.header ready hhdr, rfl, rfl⟩
        obtain ⟨⟨next, s2⟩, hplink, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨hs2N, hs2I, _, hlinkPrep, hs2Some⟩ := prepare_link_spec hplink
        obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
        cases next with
        | none => cases Library.ok_inj h
        | some plan =>
          have hs3Frame : s3.last_now = s2.last_now ∧ s3.link = s2.link ∧
              IpLayerExpire.ipBurst (StackEffect.Tx.ipMem im) s3.ip =
                IpLayerExpire.ipBurst (StackEffect.Tx.ipMem im) s2.ip := by
            cases retry with
            | none =>
              cases Library.ok_inj hs3
              exact ⟨rfl, rfl, rfl⟩
            | some r1 =>
              obtain ⟨⟨s4, r2⟩, hs4, hs3'⟩ := Library.bind_ok_inv hs3
              have hs4Eq : s4 = s2 := by
                simp only [core.option.Option.is_none] at hs4
                exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
              subst hs4Eq
              obtain ⟨ip3, hdef, hs3''⟩ := Library.bind_ok_inv hs3'
              cases Library.ok_inj hs3''
              exact ⟨rfl, rfl, ip_deferred_for_burst_eq hdef⟩
          cases Library.ok_inj h
          obtain ⟨_, rfl, hplen, hpbounds⟩ := hs2Some plan rfl
          refine .link (hs3Frame.1.trans (hs2N.trans (hs1N.trans hAskNow))) (fun K ready => hs1L ▸ hAskKept K ready)
            (fun ⟨⟨_, _, _, at_⟩, clock⟩ => by
              unfold ipLeft; rw [hs3Frame.2.2, hs2I, hs1I, hAskIp]; exact at_.prepare_burst clock hipPrep)
            (by rw [hs3Frame.2.1]; simpa only [hs1N, hAskNow] using hlinkPrep)
            hplen hpbounds
      | Never why =>
        obtain ⟨ipU, hunsent, hbranch⟩ := Library.bind_ok_inv hbranch
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hbranch
        obtain ⟨⟨next, s2⟩, hplink, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨hs2N, hs2I, _, hlinkPrep, hs2Some⟩ := prepare_link_spec hplink
        obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj hs3
        cases next with
        | none => cases Library.ok_inj h
        | some plan =>
          cases Library.ok_inj h
          obtain ⟨_, rfl, hplen, hpbounds⟩ := hs2Some plan rfl
          refine .link (asked := s1.link) (hs2N.trans hs1N) (fun K ready => by rw [hs1L]; exact K.header ready hhdr)
            (fun ⟨⟨_, _, _, at_⟩, clock⟩ => by
              unfold ipLeft; rw [hs2I, hs1I]; exact (at_.unsent_burst clock hipPrep hunsent).le)
            (by simpa only [hs1N] using hlinkPrep)
            hplen hpbounds

theorem prepare_lower_spec {im : IpMemory}
    {s mid : stackOn! lm im} {step : tx.LowerStep}
    (h : tx.Stack.prepare_lower lm.mem im.mem s = ok (some step, mid)) :
    LowerPrepared s mid step := by
  unfold tx.Stack.prepare_lower at h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    rw [ite_eq_left rfl] at h
    unfold tx.Stack.prepare_lower_link at h
    obtain ⟨⟨o, s1⟩, hplink, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨hs1N, hs1I, _, hs1Prep, hs1Some⟩ := prepare_link_spec hplink
    cases o with
    | none =>
      obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at h
        have hSub := prepare_lower_ip_spec h
        cases hSub with
        | link hN kept hIp hPrep hLen hBnd =>
          rw [hs1N] at kept hPrep
          exact .link (hN.trans hs1N) (fun K ready => kept K (K.prepare ready hs1Prep))
            (by unfold ipLeft at hIp ⊢; rwa [hs1I, hs1N] at hIp) hPrep hLen hBnd
        | ip hN hPrep hTot hBnd =>
          exact .ip (hN.trans hs1N) (by rw [hs1I, hs1N] at hPrep; exact hPrep) hTot hBnd
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
    | some plan =>
      cases Library.ok_inj h
      obtain ⟨_, rfl, hplen, hpbounds⟩ := hs1Some plan rfl
      exact .link hs1N (fun _ ready => ready) (fun _ => by unfold ipLeft; rw [hs1I]) hs1Prep hplen hpbounds
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    obtain ⟨link', hAdv, h⟩ := Library.bind_ok_inv h
    obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
    cases b1 with
    | true =>
      rw [ite_eq_left rfl] at h
      have hSub := prepare_lower_ip_spec (s := { s with link := link' }) h
      cases hSub with
      | link hN kept hIp hPrep hLen hBnd =>
        exact .link hN (fun K ready => kept K (K.advance ready hAdv)) hIp hPrep hLen hBnd
      | ip hN hPrep hTot hBnd => exact .ip hN hPrep hTot hBnd
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h

end StackGlue.Poll
