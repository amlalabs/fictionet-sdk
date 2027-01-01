import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Driven.Counted
import LinkLayer.Top.LookupsKept
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull

/-! # The notices Link owes IP are all taken

The loop pulls one notice after another, and IP answers each with `Done`, so the assertion in it
holds. It ends since each pull leaves Link fewer (`LinkDriven.NoticesLeft`). Whoever sits above IP is told after each; `K` is
what it needs for that and keeps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls StackEffect
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- IP answers every notice with `Done`. -/
theorem ip_notice_done {ip ip' : StackDriven.IpState im} {now : U64}
    {x : fictionet_interface_packets.ToIp (Slice U8)} {a} (notice : ∀ packet, x ≠ .Packet packet)
    (run : (ipTakes im).arrive ip now x = ok (a, ip')) : a = .Done := by
  dsimp only [ipTakes] at run
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases x with
  | Packet packet => exact (notice packet rfl).elim
  | Address _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact (Library.ok_pair_inj run).1.symm
  | Unreachable _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact (Library.ok_pair_inj run).1.symm
  | Parameters _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact (Library.ok_pair_inj run).1.symm

/-- What an upper layer can do at any state with `K`: both calls the loop makes return and keep it.
A lookup that failed has a number other than 0. -/
structure UpperTold {U : Type} (upper : Upper U) (K : U → Prop) : Prop where
  unblocked : ∀ {u}, K u → ∃ u', upper.unblocked u = ok u' ∧ K u'
  failed : ∀ {u} (now : U64) (hop : U128), hop ≠ 0#u128 → K u → ∃ u', upper.failed_v6 u now hop = ok u' ∧ K u'

section Drain

variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : IpLayerTop.StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

/-- IP takes a notice and gives out the failed lookup it may hold. -/
private theorem ip_takes_notice {ip : StackDriven.IpState im} {mtu : U32} {now : U64}
    {x : fictionet_interface_packets.ToIp (Slice U8)} {l h}
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor ip l h) (ipMtu : cfg.mtu.val = mtu.val)
    (clock : ip.host.now.val ≤ callTime now) (notice : ∀ packet, x ≠ .Packet packet) (fits : linkSixNoticeMtuOk mtu x) :
    ∃ taken failure read l' h', deliver_link_up_notice im.mem ip now x = ok (true, taken) ∧
      takeResolutionFailure taken = ok (failure, read) ∧ (∀ hop, failure = some hop → hop ≠ 0#u128) ∧
      IpNativeUnifiedRel cfg e4 g4 g6 six ctor read l' h' ∧
      read.host.now.val ≤ callTime now := by
  obtain ⟨a, taken, ran, _, branches⟩ := ipNativeUnifiedRel_arrive ipMtu now x live clock fits
  obtain rfl := ip_notice_done notice ran
  have bound := ip_arrive_clock_le ran (clock.trans (Nat.min_le_left _ _)) (le_refl _)
  obtain ⟨l', h', reached⟩ : ∃ l' h', IpNativeUnifiedRel cfg e4 g4 g6 six ctor taken l' h' := by
    rcases branches with ⟨es, related, _⟩ | ⟨_, _, es, _, related, _⟩
    · exact ⟨_, _, related (by exact nofun)⟩
    · exact ⟨_, _, related⟩
  refine ⟨taken, _, _, l', h', ?_, IpEffect.ip_take_failed_v6_effect (StackEffect.Tx.ipMem im) taken, ?_, ?_,
    Nat.le_min.mpr ⟨bound, Nat.le_sub_one_of_lt reached.now_below_max⟩⟩
  · unfold deliver_link_up_notice
    rw [show fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
      _ ip now x = ok (.Done, taken) from ran, Std.bind_ok]
    rfl
  · intro hop gives zero
    split at gives
    · cases gives
    · rename_i nonzero
      exact nonzero (Option.some.inj gives |>.trans zero)
  · obtain ⟨c, e4', e6, r4, r6, q, rel⟩ := reached
    exact ⟨c, e4', e6, r4, r6, q, { rel with inv := rel.inv.with_failed_v6 0#u128 }⟩

/-- **The loop returns** from an IP at its history and a Link whose first pull is that of one at its own. -/
theorem notices_taken {U : Type} {upper : Upper U} {K : U → Prop} (above : UpperTold upper K)
    {linkBase : lm.State} {mtu : U32} {E : Type} {pack : LinkBundlePack linkBase mtu E}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val) {now : U64} {n : Nat}
    {from_ link : lm.State} (same : lm.takes.pull from_ now = lm.takes.pull link now)
    (counted : LinkDriven.NoticesLeft now n from_) {ip : StackDriven.IpState im} {u : U} {ll lh il ih}
    (linkLive : pack.Rel₁ link ll lh) (ipLive : IpNativeUnifiedRel cfg e4 g4 g6 six ctor ip il ih)
    (clock : ip.host.now.val ≤ callTime now) (told : K u) :
    ∃ last final u', DrainRun upper now from_ ip u (last, final, u') ∧ K u' ∧ (∃ l h, pack.Rel₁ last l h) ∧
      (∃ l h, IpNativeUnifiedRel cfg e4 g4 g6 six ctor final l h) ∧ final.host.now.val ≤ callTime now := by
  induction n using Nat.strong_induction_on generalizing from_ link ip u ll lh il ih with
  | _ n next =>
  obtain ⟨a, link', es, pull, reached, _⟩ := pack.m₁.pull now linkLive
  replace pull := same.trans pull
  cases a with
  | Nothing => exact ⟨_, _, _, .stop pull, told, ⟨_, _, reached⟩, ⟨_, _, ipLive⟩, clock⟩
  | Taken => exact (LinkLayerTop.pull_ne_taken _ _ _ pull).elim
  | Up x =>
    have fits := hands _ _ x ⟨ll ++ es, reached⟩ (by simp [Machines.Calls.pulled])
    obtain ⟨taken, failure, read, _, _, done, gave, named, ipNext, bound⟩ := ip_takes_notice ipLive ipMtu clock
      (LinkLayerTop.pull_no_packet pull) fits
    obtain ⟨u₁, handed, keep₁⟩ : ∃ u₁, (match (generalizing := false) failure with
        | none => ok u
        | some resolution => upper.failed_v6 u now resolution) = ok u₁ ∧ K u₁ := by
      cases failure with
      | none => exact ⟨u, rfl, told⟩
      | some hop => exact above.failed now hop (named hop rfl) told
    obtain ⟨u₂, unblocked, keep₂⟩ := above.unblocked keep₁
    obtain ⟨_, fewer, counted⟩ := counted.pull_up pull
    obtain ⟨last, final, u', rest, kept⟩ := next _ fewer rfl counted reached ipNext bound keep₂
    exact ⟨last, final, u', .up pull done gave handed unblocked rest, kept⟩

end Drain

#print axioms ip_notice_done
#print axioms notices_taken

end StackGlue.Poll
