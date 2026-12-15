import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Step.NoHangs.Burst
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollEgressProgress
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollRankLowerEmit

/-! Concrete lower-drain rank and `EgressCalls.lower` discharge across Link
emits, ARP/ND resolution retries, `emit_link -> Ip.lower_progress`, and IP
emits. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Combined lower-drain rank and IP live predicate -/

/-- Combined lower-drain rank: strictly decreases on every `.Sent` step of
`InterfaceOf.lower_step` (direct Link emit, IP-retry Link emit + `lower_progress`,
and IP emit + `Link.wrap`). -/
noncomputable def lowerDrainRank {R MB : Usize} (s : Stack R MB) : Nat :=
  IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) s.ip +
    lowerLinkWork (lowerEffNow s.last_now s.link.now) s.link

/-- IP live predicate matching `IpLayerTop.IpRelHosts` from `StackHeadlineJoin`. -/
def IpLive {R MB : Usize}
    (H : FictionetSpec.Ip.Host.Whole.Hosts)
    (c₀ : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128)
    (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (ip : StackDriven.IpState R MB) : Prop :=
  ∃ l h, IpLayerTop.IpRelHosts (StackEffect.Tx.ipMem R MB) H c₀ e4 g4 g6 ct ip l h

/-! ## Core IP burst lemmas -/

theorem ip_prepare_burst_le {R MB : Usize}
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {ip ip' : StackDriven.IpState R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (live : IpLive H c₀ e4 g4 g6 ct ip)
    (hprep : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (StackEffect.Tx.ipMem R MB) ip now = ok (o, ip')) :
    IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip' ≤
      IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip := by
  obtain ⟨l, h, c, e6, _, q, hrq⟩ := live
  obtain ⟨q1, ag, ds, es, hp⟩ :=
    IpLayerExpire.ip_prepare_spec_at (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q now
      hrq.inv hrq.v6_entries (hrq.inv.unfinished hrq.runsInit) hprep
  have hact := hp.active_eq
  have howed := hp.owed_len_le
  unfold IpLayerExpire.ipBurst
  omega

theorem ip_emit_after_prepare_burst_lt {R MB : Usize}
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {ip ip1 ip2 : StackDriven.IpState R MB} {now : U64}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {out out' : Slice U8}
    (live : IpLive H c₀ e4 g4 g6 ct ip)
    (hprep : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (StackEffect.Tx.ipMem R MB) ip now = ok (some hd, ip1))
    (hlen : out.length = hd.len.val)
    (hemit : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      (StackEffect.Tx.ipMem R MB) ip1 now out = ok (ip2, out')) :
    IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip2 <
      IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip := by
  obtain ⟨l, h, c, e6, _, q, hrq⟩ := live
  exact IpLayerNoHangs.emit_burst_lt (StackEffect.Tx.ipMem R MB) hrq hprep hlen hemit

theorem ip_unsent_after_prepare_burst_lt {R MB : Usize}
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {ip ip1 ip2 : StackDriven.IpState R MB} {now : U64}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (live : IpLive H c₀ e4 g4 g6 ct ip)
    (hprep : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (StackEffect.Tx.ipMem R MB) ip now = ok (some hd, ip1))
    (hunsent : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (StackEffect.Tx.ipMem R MB) ip1 now why = ok ip2) :
    IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip2 <
      IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip := by
  obtain ⟨l, h, c, e6, _, q, hrq⟩ := live
  exact IpLayerNoHangs.unsent_burst_lt (StackEffect.Tx.ipMem R MB) hrq hprep hunsent

theorem ip_deferred_for_burst_eq {R MB : Usize}
    {ip ip' : StackDriven.IpState R MB} {now : U64} {retry : layer.Retry}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (StackEffect.Tx.ipMem R MB) ip now retry = ok ip') :
    IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip' =
      IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at h
  obtain ⟨ip1, hdef, h⟩ := Library.bind_ok_inv h
  have hdefEq : ip1.host = ip.host ∧ ip1.reasm = ip.reasm := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at hdef
    obtain ⟨_, -, hdef⟩ := Library.bind_ok_inv hdef
    split_ifs at hdef <;> (cases Library.ok_inj hdef; exact ⟨rfl, rfl⟩)
  obtain ⟨o, -, h⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    cases Library.ok_inj h
    unfold IpLayerExpire.ipBurst
    rw [hdefEq.1, hdefEq.2]
  | some _ =>
    cases Library.ok_inj h
    unfold IpLayerExpire.ipBurst
    rw [hdefEq.1, hdefEq.2]

theorem ip_lower_progress_burst_eq {R MB : Usize}
    {ip ip' : StackDriven.IpState R MB}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (StackEffect.Tx.ipMem R MB) ip = ok ip') :
    IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip' =
      IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) ip := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) ip with kept | cleared
  · have heq := Library.ok_inj (kept.symm.trans h)
    subst heq; rfl
  · have heq := Library.ok_inj (cleared.symm.trans h)
    subst heq; rfl

/-! ## `tx.Stack` lower preparation and emission lifts -/

theorem sync_link_due_frame {R MB : Usize} {s s' : Stack R MB}
    (h : Stack.sync_link_due s = ok s') :
    s'.link = s.link ∧ s'.ip = s.ip ∧ s'.last_now = s.last_now := by
  rw [StackEffect.sync_link_due_eq] at h
  split_ifs at h <;> (cases Library.ok_inj h; exact ⟨rfl, rfl, rfl⟩)

/-- Witness returned by `tx.Stack.prepare_lower` when it yields a step. -/
inductive LowerPrepared {R MB : Usize} (s mid : Stack R MB) : tx.LowerStep → Prop
  | link {plan : tx.LinkPlan} {lPre : ArrayLink}
      {hd : layer.Header fictionet_interface_frames.Device}
      (lastNow : mid.last_now = s.last_now)
      (effEq : lowerEffNow s.last_now lPre.now = lowerEffNow s.last_now s.link.now)
      (retransEq : lPre.nd.retrans_ms = s.link.nd.retrans_ms)
      (linkPreLe : lowerLinkWork (lowerEffNow s.last_now s.link.now) lPre ≤
        lowerLinkWork (lowerEffNow s.last_now s.link.now) s.link)
      (ipLe : IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) mid.ip ≤
        IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) s.ip)
      (linkPrep : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Mem lPre s.last_now = ok (some hd, mid.link))
      (planLen : plan.len = hd.len)
      (planBounds : plan.len ≤ plan.frame_len) :
      LowerPrepared s mid (.Link plan)
  | ip {plan : tx.IpOnlyPlan} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
      (lastNow : mid.last_now = s.last_now)
      (effEq : lowerEffNow s.last_now mid.link.now = lowerEffNow s.last_now s.link.now)
      (retransEq : mid.link.nd.retrans_ms = s.link.nd.retrans_ms)
      (linkLe : lowerLinkWork (lowerEffNow s.last_now s.link.now) mid.link ≤
        lowerLinkWork (lowerEffNow s.last_now s.link.now) s.link)
      (ipPrep : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (StackEffect.Tx.ipMem R MB) s.ip s.last_now = ok (some hd, mid.ip))
      (planTotal : plan.link_len.val + hd.len.val = plan.total.val)
      (planBounds : plan.link_len ≤ plan.total ∧ plan.total ≤ plan.frame_len) :
      LowerPrepared s mid (.Ip plan)

theorem prepare_link_spec {R MB : Usize} {s mid : Stack R MB} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link s = ok (o, mid)) :
    mid.last_now = s.last_now ∧
    mid.ip = s.ip ∧
    lowerEffNow s.last_now mid.link.now = lowerEffNow s.last_now s.link.now ∧
    mid.link.nd.retrans_ms = s.link.nd.retrans_ms ∧
    lowerLinkWork (lowerEffNow s.last_now s.link.now) mid.link ≤
      lowerLinkWork (lowerEffNow s.last_now s.link.now) s.link ∧
    (∀ plan, o = some plan →
      ∃ hd,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
          Mem s.link s.last_now = ok (some hd, mid.link) ∧
        plan.len = hd.len ∧ plan.len ≤ plan.frame_len) := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, l⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨self1, hsync, h⟩ := Library.bind_ok_inv h
  obtain ⟨hL, hI, hN⟩ := sync_link_due_frame hsync
  obtain ⟨hWork, hNow, hRet, _⟩ := link_prepare_work_le hprep
  have hEff : lowerEffNow s.last_now l.now = lowerEffNow s.last_now s.link.now := by
    rw [hNow]; exact lowerEffNow_idem s.last_now s.link.now
  cases next with
  | none =>
    cases Library.ok_inj h
    exact ⟨hN, hI, by rw [hL]; exact hEff, by rw [hL]; exact hRet, by rw [hL]; exact hWork,
      fun _ hc => by cases hc⟩
  | some hd =>
    dsimp only at h
    by_cases hlt : hd.len < hd.least
    · rw [ite_eq_left hlt] at h
      cases Library.ok_inj h
      exact ⟨hN, hI, by rw [hL]; exact hEff, by rw [hL]; exact hRet, by rw [hL]; exact hWork,
        fun plan hp => by
          cases hp
          exact ⟨hd, by rw [hL]; exact hprep, rfl, le_of_lt hlt⟩⟩
    · rw [ite_eq_right hlt] at h
      cases Library.ok_inj h
      exact ⟨hN, hI, by rw [hL]; exact hEff, by rw [hL]; exact hRet, by rw [hL]; exact hWork,
        fun plan hp => by
          cases hp
          exact ⟨hd, by rw [hL]; exact hprep, rfl, le_refl _⟩⟩

theorem prepare_lower_ip_spec {R MB : Usize}
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s mid : Stack R MB} {step : tx.LowerStep}
    (ipLive : IpLive H c₀ e4 g4 g6 ct s.ip)
    (h : tx.Stack.prepare_lower_ip s = ok (some step, mid)) :
    LowerPrepared s mid step := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o, s1⟩, hpip, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Library.ok_inj h
  | some ipStep =>
    unfold tx.Stack.prepare_ip at hpip
    obtain ⟨⟨oi, ip1⟩, hipPrep, hpip⟩ := Library.bind_ok_inv hpip
    simp only [Std.uncurry_apply_pair] at hpip
    cases oi with
    | none => cases Library.ok_inj hpip
    | some unit =>
      obtain ⟨⟨sending, l1⟩, hhdr, hpip⟩ := Library.bind_ok_inv hpip
      simp only [Std.uncurry_apply_pair] at hpip
      have hhdrLe := link_header_work_eq (lowerEffNow s.last_now s.link.now) hhdr
      obtain ⟨⟨l2, ip2, res⟩, hbranch, hpip⟩ := Library.bind_ok_inv hpip
      simp only [Std.uncurry_apply_pair] at hpip
      obtain ⟨s1', hsync, hpip⟩ := Library.bind_ok_inv hpip
      have hpipEq := Library.ok_inj hpip
      have hresEq : ipStep = res := Option.some.inj (Prod.mk.inj hpipEq).1.symm
      have hs1Eq : s1 = s1' := (Prod.mk.inj hpipEq).2.symm
      subst hresEq hs1Eq
      obtain ⟨hs1L, hs1I, hs1N⟩ := sync_link_due_frame hsync
      cases sending with
      | Now linkHdr =>
        obtain ⟨total, hadd, hbranch⟩ := Library.bind_ok_inv hbranch
        obtain ⟨frameLen, hfl, hbranch⟩ := Library.bind_ok_inv hbranch
        have hbrEq := Library.ok_inj hbranch
        have hl2 : l2 = l1 := (Prod.mk.inj hbrEq).1.symm
        have hip2 : ip2 = ip1 := (Prod.mk.inj (Prod.mk.inj hbrEq).2).1.symm
        have hresEmit : ipStep = .Emit { link_len := linkHdr.len, total, frame_len := frameLen, request := unit.requested } :=
          (Prod.mk.inj (Prod.mk.inj hbrEq).2).2.symm
        subst hl2 hip2 hresEmit
        cases Library.ok_inj h
        have htotalVal : linkHdr.len.val + unit.len.val = total.val := by
          have hspec := Usize.add_spec (x := linkHdr.len) (y := unit.len)
          -- Extract from `hadd : linkHdr.len + unit.len = ok total`
          unfold HAdd.hAdd instHAddOfAdd UScalar.add at hadd
          split_ifs at hadd
          · have heq := Library.ok_inj hadd
            subst heq
            simp [UScalar.val]
            omega
          · cases hadd
        have hflGe : total ≤ frameLen := by
          by_cases hlt : total < linkHdr.least
          · rw [ite_eq_left hlt] at hfl
            cases Library.ok_inj hfl
            exact le_of_lt hlt
          · rw [ite_eq_right hlt] at hfl
            cases Library.ok_inj hfl
            exact le_refl _
        exact .ip hs1N (by rw [hs1L, hhdrLe.now]) (by rw [hs1L, hhdrLe.retrans])
          (by rw [hs1L]; exact hhdrLe.work_le) (by rw [hs1I]; exact hipPrep)
          htotalVal ⟨by scalar_tac, hflGe⟩
      | Later =>
        obtain ⟨⟨retry, lW⟩, hwr, hbranch⟩ := Library.bind_ok_inv hbranch
        simp only [Std.uncurry_apply_pair] at hbranch
        have hbrEq := Library.ok_inj hbranch
        have hl2 : l2 = lW := (Prod.mk.inj hbrEq).1.symm
        have hip2 : ip2 = ip1 := (Prod.mk.inj (Prod.mk.inj hbrEq).2).1.symm
        have hresDr : ipStep = .DrainLink retry := (Prod.mk.inj (Prod.mk.inj hbrEq).2).2.symm
        subst hl2 hip2 hresDr
        obtain ⟨hwrWork, hwrEff, hwrRet⟩ := link_want_retry_work_le hwr
        have hEff1 : lowerEffNow s.last_now l1.now = lowerEffNow s.last_now s.link.now := by
          rw [hhdrLe.now]
        rw [hEff1] at hwrWork hwrEff
        obtain ⟨⟨next, s2⟩, hplink, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨hs2N, hs2I, _, _, _, hs2Some⟩ := prepare_link_spec hplink
        obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
        cases next with
        | none => cases Library.ok_inj h
        | some plan =>
          cases Library.ok_inj h
          obtain ⟨hd, hlinkPrep, hplen, hpbounds⟩ := hs2Some plan rfl
          have hs3Frame : s3.last_now = s2.last_now ∧ s3.link = s2.link ∧
              IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) s3.ip =
                IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) s2.ip := by
            cases retry with
            | none =>
              cases Library.ok_inj hs3
              exact ⟨rfl, rfl, rfl⟩
            | some r1 =>
              obtain ⟨⟨s4, r2⟩, hs4, hs3⟩ := Library.bind_ok_inv hs3
              simp only [Std.uncurry_apply_pair] at hs3
              have hs4Eq : s4 = s2 := by
                simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at hs4
                exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
              subst hs4Eq
              obtain ⟨ip3, hdef, hs3⟩ := Library.bind_ok_inv hs3
              cases Library.ok_inj hs3
              exact ⟨rfl, rfl, ip_deferred_for_burst_eq hdef⟩
          have hipLe1 := ip_prepare_burst_le ipLive hipPrep
          refine .link (hs3Frame.1.trans (hs2N.trans hs1N))
            (by rw [hs1L]; exact hwrEff)
            (by rw [hs1L, hwrRet, hhdrLe.retrans])
            (by rw [hs1L]; exact hwrWork.trans hhdrLe.work_le)
            (by rw [hs3Frame.2.2, hs2I, hs1I]; exact hipLe1)
            (by rw [hs3Frame.2.1]; simpa only [hs1N] using hlinkPrep)
            hplen hpbounds
      | Never why =>
        obtain ⟨ipU, hunsent, hbranch⟩ := Library.bind_ok_inv hbranch
        have hbrEq := Library.ok_inj hbranch
        have hl2 : l2 = l1 := (Prod.mk.inj hbrEq).1.symm
        have hip2 : ip2 = ipU := (Prod.mk.inj (Prod.mk.inj hbrEq).2).1.symm
        have hresDr : ipStep = .DrainLink none := (Prod.mk.inj (Prod.mk.inj hbrEq).2).2.symm
        subst hl2 hip2 hresDr
        obtain ⟨⟨next, s2⟩, hplink, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨hs2N, hs2I, _, _, _, hs2Some⟩ := prepare_link_spec hplink
        cases next with
        | none => cases Library.ok_inj h
        | some plan =>
          cases Library.ok_inj h
          obtain ⟨hd, hlinkPrep, hplen, hpbounds⟩ := hs2Some plan rfl
          have hipLt := ip_unsent_after_prepare_burst_lt ipLive hipPrep hunsent
          refine .link (hs2N.trans hs1N)
            (by rw [hs1L, hhdrLe.now])
            (by rw [hs1L, hhdrLe.retrans])
            (by rw [hs1L]; exact hhdrLe.work_le)
            (by rw [hs2I, hs1I]; exact le_of_lt hipLt)
            (by simpa only [hs1N] using hlinkPrep)
            hplen hpbounds

theorem prepare_lower_spec {R MB : Usize}
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s mid : Stack R MB} {step : tx.LowerStep}
    (ipLive : IpLive H c₀ e4 g4 g6 ct s.ip)
    (h : tx.Stack.prepare_lower s = ok (some step, mid)) :
    LowerPrepared s mid step := by
  unfold tx.Stack.prepare_lower at h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    rw [ite_eq_left rfl] at h
    unfold tx.Stack.prepare_lower_link at h
    obtain ⟨⟨o, s1⟩, hplink, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨hs1N, hs1I, hs1Eff, hs1Ret, hs1Work, hs1Some⟩ := prepare_link_spec hplink
    cases o with
    | none =>
      obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at h
        have hSub := prepare_lower_ip_spec (by rw [hs1I]; exact ipLive) h
        cases hSub with
        | link hN hEff hRet hPre hIp hPrep hLen hBnd =>
          exact .link (hN.trans hs1N) (by rw [hs1N] at hEff; exact hEff.trans hs1Eff) (hRet.trans hs1Ret)
            (by rw [hs1N] at hPre; rw [hs1Eff] at hPre; exact hPre.trans hs1Work)
            (by rw [hs1I] at hIp; exact hIp)
            (by rw [hs1N] at hPrep; exact hPrep) hLen hBnd
        | ip hN hEff hRet hLink hPrep hTot hBnd =>
          exact .ip (hN.trans hs1N) (by rw [hs1N] at hEff; exact hEff.trans hs1Eff) (hRet.trans hs1Ret)
            (by rw [hs1N] at hLink; rw [hs1Eff] at hLink; exact hLink.trans hs1Work)
            (by rw [hs1I, hs1N] at hPrep; exact hPrep) hTot hBnd
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
    | some plan =>
      cases Library.ok_inj h
      obtain ⟨hd, hlinkPrep, hplen, hpbounds⟩ := hs1Some plan rfl
      exact .link hs1N rfl rfl (Nat.le_refl _) (by rw [hs1I]) hlinkPrep hplen hpbounds
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    rw [LinkEffect.advance_eq, Std.bind_ok] at h
    obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
    cases b1 with
    | true =>
      rw [ite_eq_left rfl] at h
      have hSub := prepare_lower_ip_spec
        (s := { s with link := LinkEffect.advancedLink s.link s.last_now }) ipLive h
      have hEffAdv : lowerEffNow s.last_now (LinkEffect.advancedLink s.link s.last_now).now =
          lowerEffNow s.last_now s.link.now :=
        lowerEffNow_idem s.last_now s.link.now
      cases hSub with
      | link hN hEff hRet hPre hIp hPrep hLen hBnd =>
        exact .link hN (hEff.trans hEffAdv) hRet
          (by rw [hEffAdv] at hPre; exact hPre) hIp hPrep hLen hBnd
      | ip hN hEff hRet hLink hPrep hTot hBnd =>
        exact .ip hN (hEff.trans hEffAdv) hRet
          (by rw [hEffAdv] at hLink; exact hLink) hPrep hTot hBnd
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h

theorem prepare_lower_keeps_last_now {R MB : Usize} {s mid : Stack R MB}
    {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower s = ok (o, mid)) :
    mid.last_now = s.last_now ∧ mid.link.nd.retrans_ms = s.link.nd.retrans_ms := by
  have hpip : ∀ {a b : Stack R MB} {x : Option tx.LowerStep},
      tx.Stack.prepare_lower_ip a = ok (x, b) →
      b.last_now = a.last_now ∧ b.link.nd.retrans_ms = a.link.nd.retrans_ms := by
    intro a b x hp
    unfold tx.Stack.prepare_lower_ip at hp
    obtain ⟨⟨o1, s1⟩, h1, hp⟩ := Library.bind_ok_inv hp
    simp only [Std.uncurry_apply_pair] at hp
    have hs1 : s1.last_now = a.last_now ∧ s1.link.nd.retrans_ms = a.link.nd.retrans_ms := by
      unfold tx.Stack.prepare_ip at h1
      obtain ⟨⟨oi, _⟩, -, h1⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h1
      cases oi with
      | none =>
        cases Library.ok_inj h1; exact ⟨rfl, rfl⟩
      | some _ =>
        obtain ⟨⟨sending, l1⟩, hhdr, h1⟩ := Library.bind_ok_inv h1
        simp only [Std.uncurry_apply_pair] at h1
        have hhdrRet := (link_header_work_eq (lowerEffNow a.last_now a.link.now) hhdr).retrans
        obtain ⟨⟨l2, _, _⟩, hbr, h1⟩ := Library.bind_ok_inv h1
        simp only [Std.uncurry_apply_pair] at h1
        obtain ⟨s1', hsync, h1⟩ := Library.bind_ok_inv h1
        have hs1Eq := (Prod.mk.inj (Library.ok_inj h1)).2.symm
        subst hs1Eq
        obtain ⟨hL, _, hN⟩ := sync_link_due_frame hsync
        refine ⟨hN, ?_⟩
        rw [hL]
        cases sending with
        | Now _ =>
          obtain ⟨_, -, hbr⟩ := Library.bind_ok_inv hbr
          obtain ⟨_, -, hbr⟩ := Library.bind_ok_inv hbr
          have hl2 := (Prod.mk.inj (Library.ok_inj hbr)).1.symm
          rw [hl2]; exact hhdrRet
        | Later =>
          obtain ⟨⟨_, lW⟩, hwr, hbr⟩ := Library.bind_ok_inv hbr
          simp only [Std.uncurry_apply_pair] at hbr
          have hl2 := (Prod.mk.inj (Library.ok_inj hbr)).1.symm
          rw [hl2]
          exact (link_want_retry_work_le hwr).2.2.trans hhdrRet
        | Never _ =>
          obtain ⟨_, -, hbr⟩ := Library.bind_ok_inv hbr
          have hl2 := (Prod.mk.inj (Library.ok_inj hbr)).1.symm
          rw [hl2]; exact hhdrRet
    cases o1 with
    | none =>
      cases Library.ok_inj hp; exact hs1
    | some is =>
      cases is with
      | Emit _ =>
        cases Library.ok_inj hp; exact hs1
      | DrainLink retry =>
        obtain ⟨⟨next, s2⟩, hpl, hp⟩ := Library.bind_ok_inv hp
        simp only [Std.uncurry_apply_pair] at hp
        obtain ⟨hs2N, _, _, hs2Ret, _, _⟩ := prepare_link_spec hpl
        obtain ⟨s3, hs3, hp⟩ := Library.bind_ok_inv hp
        have hs3Eq : s3.last_now = s2.last_now ∧ s3.link = s2.link := by
          cases retry with
          | none => cases Library.ok_inj hs3; exact ⟨rfl, rfl⟩
          | some _ =>
            obtain ⟨⟨s4, r2⟩, hs4, hs3⟩ := Library.bind_ok_inv hs3
            dsimp only at hs3
            have hs4Eq : s4 = s2 := by
              split_ifs at hs4
              · obtain ⟨b1, -, hs4⟩ := Library.bind_ok_inv hs4
                split_ifs at hs4
                · obtain ⟨_, -, hs4⟩ := Library.bind_ok_inv hs4
                  obtain ⟨_, -, hs4⟩ := Library.bind_ok_inv hs4
                  exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
                · exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
              · exact (Prod.mk.inj (Library.ok_inj hs4)).1.symm
            subst hs4Eq
            obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
            cases Library.ok_inj hs3
            exact ⟨rfl, rfl⟩
        cases next <;> (cases Library.ok_inj hp; exact ⟨hs3Eq.1.trans (hs2N.trans hs1.1), by rw [hs3Eq.2]; exact hs2Ret.trans hs1.2⟩)
  unfold tx.Stack.prepare_lower at h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    rw [ite_eq_left rfl] at h
    unfold tx.Stack.prepare_lower_link at h
    obtain ⟨⟨o1, s1⟩, hpl, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨hs1N, _, _, hs1Ret, _, _⟩ := prepare_link_spec hpl
    cases o1 with
    | some _ => cases Library.ok_inj h; exact ⟨hs1N, hs1Ret⟩
    | none =>
      obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨hN, hR⟩ := hpip h
        exact ⟨hN.trans hs1N, hR.trans hs1Ret⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        exact ⟨hs1N, hs1Ret⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    rw [LinkEffect.advance_eq, Std.bind_ok] at h
    obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
    cases b1 with
    | true =>
      rw [ite_eq_left rfl] at h
      exact hpip (a := { s with link := LinkEffect.advancedLink s.link s.last_now }) h
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact ⟨rfl, rfl⟩

end StackGlue.Poll
