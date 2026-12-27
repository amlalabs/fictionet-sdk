import IpLayer.Effect.V4.DeliverIcmp
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Top.Report4
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import IpLayer.Top.LaterClock
import IpLayer.Top.Routed.PathsHop
import IpLayer.Top.Routed.StaticHop4

/-! Routed native IPv4 Redirect invariant, first-hop bridge, and static-route
rerouting relation over arbitrary installed IPv4 routes, including zero or
unusable default IPv4 routers. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedRedirectInv

variable {R MB : Usize}

/-- The zero IPv4 address (`0.0.0.0`) is never a limited or directed broadcast
address of any IPv4 interface prefix list. -/
theorem bcastHop4_zero_false (e4 : List Cidr4) : bcastHop4 e4 0#u32 = false := by
  unfold bcastHop4 bcast4
  rw [show decide ((0#u32 : U32).val = 2852061183) = false by decide,
    show decide ((0#u32 : U32).val = 4294967295) = false by decide, Bool.false_or, Bool.false_or]
  rw [List.any_eq_false]
  intro e _
  simp only [decide_eq_true_eq, not_and]
  intro hlt hdir
  unfold directed RfcFormIpReading.ipDirected at hdir
  have hlow : (~~~RfcFormIpReading.ipMask4 e.«prefix».val).getLsbD 0 = true := by
    unfold RfcFormIpReading.ipMask4
    simp only [BitVec.getLsbD_not, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and, Bool.not_eq_true']
    by_cases hp0 : e.«prefix».val = 0
    · simp [hp0]
    · have hlt32 : ¬ (32 ≤ e.«prefix».val) := by omega
      simp only [hp0, hlt32, ↓reduceIte, BitVec.getLsbD_shiftLeft, show (0 : Nat) < 32 by decide]
      simp; omega
  have hbit : (((e.address.bv &&& RfcFormIpReading.ipMask4 e.«prefix».val) ||| ~~~RfcFormIpReading.ipMask4 e.«prefix».val).getLsbD 0) = true := by
    rw [BitVec.getLsbD_or, hlow, Bool.or_true]
  have hzero : ((e.address.bv &&& RfcFormIpReading.ipMask4 e.«prefix».val) ||| ~~~RfcFormIpReading.ipMask4 e.«prefix».val) = 0#32 :=
    BitVec.eq_of_toNat_eq (by simpa using hdir)
  rw [hzero] at hbit; simp at hbit

/-- The invariant of a host with static IPv4 routes. It is the native one, which asks for no
default router beside a Redirect. -/
abbrev IpNativeRoutedInv
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop :=
  IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q

theorem IpNativeRoutedInv.with_now {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) {now' : U64}
    (hle : s.host.now.val ≤ now'.val) (hlt : now'.val < U64.max) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := now' } } q :=
  { h with
    pmax := h.pmax.frame rfl rfl rfl, routeCache := h.routeCache.advance_now hle
    limitLeNow := le_trans h.limitLeNow hle, nowBelowMax := hlt
    agedLe := le_trans h.agedLe hle }

theorem IpNativeRoutedInv.age_step {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (t : Nat)
    (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age t keep4 keep6) qa ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s qa ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := t } := by
  obtain ⟨entries4, view4, cache4, floor4, times4⟩ := h.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := h.pmtu
  let keep4 := IpLayerPmtu.keep4At entries4 t s.host.config.path_mtu_expiry_ms.1
  let keep6 := IpLayerPmtu.keep6At t s.host.config.path_mtu_expiry_ms.2
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4
             paths := { q.paths with paths := q.paths.paths.filter keep6 }, aged := t }
  have floor6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val := by
    have := h.expiry6Min; rw [← h.expiryEq] at this; exact this
  have hAged : Whole.Aged q t keep4 keep6 qa :=
    ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
     fun e he hdrop => IpLayerPmtu.keep6At_dropped floor6 _ 0 e (paths6 ▸ he) hdrop, rfl⟩
  refine ⟨keep4, keep6, qa, hAged, { h with
    pmax := h.pmax.frame rfl rfl rfl
    paths := by
      exact { h.paths with learned := fun e he => h.paths.learned e (List.mem_of_mem_filter he) }
    agedLe := by_now
    pmtu := ⟨entries6, view6, count6, by
      change q.paths.paths.filter keep6 = _; rw [paths6]; exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm, table6⟩
    pmtu4 := ⟨entries4, view4, by
      change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
      rw [IpLayerPmtu.estimates4_keep, cache4]; exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm,
      floor4, IpLayerPmtu.times4_later after times4⟩ }, rfl⟩

/-- `Host.set_now` at any time keeps the relation: the clock becomes the later of itself and the time of the call. -/
theorem IpNativeRoutedInv.with_set_now_later {c e4 e6 r4 r6 g4 g6 s q}
    (hinv : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ h',
      Host.set_now (ipMem R MB) s.host now = ok h' ∧ h'.now.val = max s.host.now.val (callNow now).val ∧ h'.limit = s.host.limit ∧
      h'.icmp = s.host.icmp ∧ redirOf h' = redirOf s.host ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hct : fictionet_core.layer.call_time now = ok (callNow now) := call_time_eq now
  obtain ⟨moved, pick⟩ : ∃ moved : U64,
      (if callNow now > s.host.now then (ok (callNow now) : Result U64) else ok s.host.now) = ok moved := by
    split_ifs <;> exact ⟨_, rfl⟩
  have hmv : moved.val = max s.host.now.val (callNow now).val := IpLayerHost.later_clock_val pick
  have hle : s.host.now.val ≤ moved.val := hmv ▸ Nat.le_max_left _ _
  have hlt : moved.val < U64.max := by rw [hmv, callNow_val]; have := hinv.nowBelowMax; omega
  let p4 := if now >= s.host.last4_until then (0#u32, none) else s.host.last4
  let u4 := if now >= s.host.last4_until then core.num.U64.MAX else s.host.last4_until
  let p6 := if now >= s.host.last6_until then (0#u128, 0#u128, none) else s.host.last6
  let u6 := if now >= s.host.last6_until then core.num.U64.MAX else s.host.last6_until
  let h' : StackHost R MB :=
    { s.host with last4 := p4, last6 := p6, now := moved, last4_until := u4, last6_until := u6 }
  have hrun : Host.set_now (ipMem R MB) s.host now = ok h' := by
    unfold Host.set_now; rw [hct, bind_ok, pick, bind_ok]
    by_cases h4 : now >= s.host.last4_until <;> by_cases h6 : now >= s.host.last6_until <;>
      simp [h4, h6, h', p4, u4, p6, u6]
  have hinvNow := hinv.with_now hle hlt
  have hrc' : IpConfiguredRouteCache c e6 r4 r6 { s with host := h' } := by
    refine ⟨fun hr => ?_, fun src dst nh h6 => ?_⟩
    · dsimp only [h', p4]; by_cases h4 : now >= s.host.last4_until
      · simp [h4]
      · simp [h4, hinv.routeCache.last4_empty hr]
    · dsimp only [h', p6, u6] at h6 ⊢; split_ifs at h6 with hexp
      · cases h6
      · obtain ⟨hsrc, t₀, ht₀, hhop, hlim⟩ := hinv.routeCache.last6_valid src dst nh h6
        exact ⟨hsrc, t₀, le_trans ht₀ hle, hhop, by simp only [hexp, ↓reduceIte]; exact hlim⟩
  refine ⟨h', hrun, hmv, rfl, rfl, rfl, { hinvNow with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun d nh h => by
      dsimp only [h', p4] at h; by_cases h4 : now >= s.host.last4_until
      · simp [h4] at h
      · simp only [h4, ↓reduceIte] at h; exact hinv.last4 d nh h
    last4Redir := fun hr => by
      dsimp only [h', p4]; by_cases h4 : now >= s.host.last4_until
      · simp [h4]
      · simp [h4, hinv.last4Redir hr]
    routeCache := hrc' }⟩

/-- Owed-frame rerouting relation honoring live IPv4 and IPv6 static routes at
time `now`, reducing verbatim to `Whole.Rerouted` when static routes are empty. -/
def ReroutedWithStatic (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat)
    (owed owed' : List StackBoundary.Frame) : Prop :=
  List.Forall₂ (fun f f' =>
    f'.bytes = f.bytes ∧ f'.tos = f.tos ∧
    (f'.nextHop = f.nextHop ∨ FirstHopWithStatic cfg r4 r6 st now (Whole.frameKey f) f'.nextHop))
    owed owed'

end RoutedRedirectInv

#print axioms bcastHop4_zero_false
#print axioms IpNativeRoutedInv.with_now
#print axioms IpNativeRoutedInv.age_step

end StackGlue.Poll
