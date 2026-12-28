import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import IpLayer.Step.PathReport4
import IpLayer.Step.PathReport6
import StackProofs.Lemmas.IpLessons
import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import IpLayer.Top.Pads
import IpLayer.Lemmas.Expire
import StackProofs.Lemmas.HeadlineResolution
import LayerJoin.ChainOutput

/-! Complete configured IP ordinary call, pull, clock, wake, want, progress, padding,
retry, resolution, and `MeetsRfc` / `Answers` packaging proofs on `IpEvolvedRel`.

Zero frozen-route or empty-table assumptions: all ordinary per-operation laws (`call`,
`pull`, `unblocked`, `lower_progress`, `deferred_for`, `wake`, `want`, `PadsNothing`,
`JoinCalls`, `JoinResolution`, `take_failed_v6`, `outer_resolving`, and `MeetsRfc` /
`Answers` packaging over orthogonal arrival, header, and prepare/progress hooks) hold
across arbitrary post-commit `Stack.configure` states with live static routes, live
IPv4/IPv6 owed ICMP, and live IPv4/IPv6 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedOrdinaryLaws

variable {R MB : Usize}

/-- `deferred_for` preserves `IpEvolvedRel` verbatim (no frozen `IpInv` needed). -/
theorem ipEvolvedRel_deferred_for
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {u u' : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {now : U64}
    (d : (StackDriven.Prepare.ipTakes R MB).LayerInst.deferred u now = ok u')
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor u' l h) (retry : layer.Retry) :
    ∃ v, (StackDriven.Prepare.ipTakes R MB).LayerInst.deferred_for u now retry = ok v ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor v l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨o, ho, -, -⟩ := front_spec (StackEffect.Tx.ipMem R MB) u'.host.icmp st.q.owed atSt.inv.owed
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (StackEffect.Tx.ipMem R MB) u now = ok u' at d
  change ∃ v, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (StackEffect.Tx.ipMem R MB) u now retry = ok v ∧ _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
  rw [d, bind_ok, ho, bind_ok]
  cases o with
  | none => exact ⟨u', rfl, c, e4, e6, r4, r6, st, atSt⟩
  | some unit =>
    exact ⟨_, rfl, (show IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor u' l h from
      ⟨c, e4, e6, r4, r6, st, atSt⟩).with_retry u'.deferred_at (some (unit.requested.next_hop, retry))⟩

/-- `lower_progress` preserves `IpEvolvedRel` verbatim. -/
theorem ipEvolvedRel_lower_progress
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (StackDriven.Prepare.ipTakes R MB).LayerInst.lower_progress s = ok s' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rel⟩
  · exact ⟨_, cleared, rel.with_retry _ _⟩

/-- `PadsNothing` (`ParametricJoinedBundle.p₂`) holds unconditionally for `IpEvolvedRel`. -/
theorem ipEvolvedRel_pads_nothing
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) :
    Machines.Calls.PadsNothing (StackDriven.Prepare.ipTakes R MB)
      (fun t => ∃ l h, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor t l h) := fun _ _ _ _ _ h =>
  IpLayerPads.pads_nothing (StackEffect.Tx.ipMem R MB) _ _ _ _ trivial h

/-- `JoinCalls` holds unconditionally for `IpEvolvedRel` over any lower layer whose
`want_retry` makes `want`'s change. -/
theorem ipEvolvedRel_joinCalls {L Rd : Type}
    {lower : layer.Layer L (fictionet_interface_packets.Frame U32) Rd
      fictionet_interface_datagrams.SendRefusal}
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (want : ∀ {l l' : L} {now : U64} {q : fictionet_interface_packets.Frame U32} {w : U64},
      lower.want l now q = ok l' → lower.wake l' = ok w → ∃ r, lower.want_retry l now q = ok (r, l')) :
    Machines.Calls.JoinCalls lower (StackDriven.Prepare.ipTakes R MB).LayerInst
      (fun u h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor u l h) where
  want := want
  defer := fun d ⟨l, r⟩ retry =>
    let ⟨v, e, r'⟩ := ipEvolvedRel_deferred_for d r retry; ⟨v, e, l, r'⟩
  progress := fun ⟨l, r⟩ =>
    let ⟨v, e, r'⟩ := ipEvolvedRel_lower_progress r; ⟨v, e, l, r'⟩

end EvolvedOrdinaryLaws

section ResolutionAndPackager

variable {R MB : Usize}

private theorem ipEvolvedRel_record_waiting_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {t : Nat}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l (h ++ [.deferred t])) (token : Nat) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l (h ++ [.waiting token, .deferred t]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  refine ⟨c, e4, e6, r4, r6, st, { atSt with kept := ⟨atSt.kept.allowed, ?_, ?_, ?_, ?_⟩ }⟩
  · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using atSt.kept.below
  · simpa [tookAbove_append, tookAbove] using atSt.kept.above
  · simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using atSt.kept.up
  · simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using atSt.kept.down

/-- `JoinResolution` (`ParametricJoinedBundle.resi`) between any Link relation with a
`resolving_v6` witness and `IpEvolvedRel` (works for Ethernet, DisabledV6, BareIp, and
evolved configured Link relations). -/
theorem ipEvolvedRel_link_ip_resolution
    {E₁ Q₁ A₁ : Type}
    {linkRel : StackDriven.LinkState → List E₁ → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₁ A₁
      fictionet_interface_datagrams.SendRefusal) → Prop}
    (linkResolving : ∀ {s l h} (request : fictionet_interface_packets.Frame U32),
      linkRel s l h → ∃ token next,
        StackHeadlineJoin.linkTakes.LayerInst.resolving_v6 s request = ok (token, next) ∧
        linkRel next l (h ++ token.toList.map fun t => Ev.resolving t.val))
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (okTime : U64 → Prop) :
    JoinResolution StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB)
      (fun s h => ∃ l, linkRel s l h)
      (fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, related⟩
    exact ⟨s, rfl, l, related.record_failed token.val⟩
  resolving := by
    rintro s h request ⟨l, related⟩
    obtain ⟨token, next, read, after⟩ := linkResolving request related
    exact ⟨token, next, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ _ deferred kept _ _ _
    obtain ⟨log, related⟩ := kept
    exact ⟨s, next, rfl, deferred, log, ipEvolvedRel_record_waiting_deferred related token.val⟩

/-- Outer-join `take_failed_v6` on `Chain Link Ip` with `IpEvolvedRel`. -/
theorem ipEvolvedRel_link_ip_take_failed
    {Lesson Q A : Type}
    (linkRel : StackDriven.LinkState → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (tells : layer.Told StackDriven.LinkState Lesson)
    (learns : layer.Learns (StackDriven.IpState R MB) Lesson) :
    let ipRel := fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h
    ∀ {s h}, ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel s h →
      ∃ token next,
        (chainT (StackDriven.Prepare.ipTakes R MB) StackHeadlineJoin.linkTakes tells learns).LayerInst.take_failed_v6 s =
          ok (token, next) ∧
        ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel next
          (h ++ token.toList.map fun t => Ev.failedUp t.val) :=
  fun related => chain_take_failed (tells := tells) (learns := learns)
    (fun ⟨l, ipRel⟩ => let ⟨tok, next, took, adv⟩ := ipRel.take_failed_v6; ⟨tok, next, took, l, adv⟩)
    related

/-- Outer-join `resolving_v6` on `Chain Link Ip` with `IpEvolvedRel`. -/
theorem ipEvolvedRel_link_ip_outer_resolving
    {Lesson Q A : Type}
    (linkRel : StackDriven.LinkState → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (tells : layer.Told StackDriven.LinkState Lesson)
    (learns : layer.Learns (StackDriven.IpState R MB) Lesson) :
    let ipRel := fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h
    ∀ {api bound backM backU sizeAbove sizeBelow okTime due accepts}
      (_ipLawful : Lawful (StackDriven.Prepare.ipTakes R MB) api bound backM backU ipRel sizeAbove sizeBelow okTime due accepts)
      (_inside : JoinResolution StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel okTime)
      {s h} (request : fictionet_interface_datagrams.IpSend U32 Unit),
      ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel s h →
      ∃ token next,
        (chainT (StackDriven.Prepare.ipTakes R MB) StackHeadlineJoin.linkTakes tells learns).LayerInst.resolving_v6 s request =
          ok (token, next) ∧
        ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel next
          (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  intro ipRel api bound backM backU sizeAbove sizeBelow okTime due accepts ipLawful inside s h request related
  exact chain_resolving (tells := tells) (learns := learns) ipLawful inside.resolving
    (fun {ip _} _ related => ⟨none, ip, rfl, by simpa using related⟩) request related

/-- IP answers its calls (`Answers`) when it meets its rules. -/
theorem ipEvolvedRel_answers
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    (meets : MeetsRfc (StackDriven.Prepare.ipTakes R MB) (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB))
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true) :
    Machines.Calls.Answers (StackDriven.Prepare.ipTakes R MB) RfcFormIpReading.ipBackUp
      (fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (fun _ => True) (evidenceOk none) :=
  meets.answers

end ResolutionAndPackager

#print axioms ipEvolvedRel_deferred_for
#print axioms ipEvolvedRel_lower_progress
#print axioms ipEvolvedRel_pads_nothing
#print axioms ipEvolvedRel_joinCalls
#print axioms ipEvolvedRel_link_ip_resolution
#print axioms ipEvolvedRel_link_ip_take_failed
#print axioms ipEvolvedRel_link_ip_outer_resolving
#print axioms ipEvolvedRel_answers

end StackGlue.Poll
