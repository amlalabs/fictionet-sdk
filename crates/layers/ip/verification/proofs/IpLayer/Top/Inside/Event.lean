import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Inside.Held4
import IpLayer.Top.Routed.Takes6

/-! # The event of a datagram that arrives inside

`inHost_step`: a step of the rules with the destination among the addresses of the host is the event `.inHost` of the
log. `RoutedAt.own_inside4` and `RoutedAt.own_inside6` name that destination, for a datagram to an address of the
host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

theorem inHost_step {ev : Whole.Ev} {taken : TakenAddress} {address : List UInt8} {q : Whole.State}
    (aged : st.q.aged ≤ now.val) (time : ∀ t, ipEvolvedTime c₀ (.normal ev) = some t → t = now.val)
    (takes : st.Taking c₀ now taken none) (self : st.ToSelf c₀ now.val address) (came : cameTo ev = some address)
    (own : (hostConfigTaking (st.hostConfig c₀) taken).local4 address = true ∨
      (hostConfigTaking (st.hostConfig c₀) taken).own6 address = true)
    (step : TakenStep (insideHost (hostConfigTaking (st.hostConfig c₀) taken)) (insideHost (st.hostConfig c₀)) ipChoices
      st.q ev q)
    (link : q.linkMtu6 = st.q.linkMtu6 := by rfl) :
    IpNativeRoutedStep c₀ st (.inHost now.val ev taken) { st with q } := by
  have arrives : sentTo ev = none := by cases ev <;> first | rfl | cases came
  have same (cfg : HostConfig) : sizesInside ev st.q cfg = cfg := by cases ev <;> first | rfl | cases came
  refine ⟨aged, time, ⟨now, rfl, takes⟩, ⟨address, self, .inr ⟨came, by rwa [same]⟩⟩, st.q, q, [], ?_,
    by rw [same, same]; exact .of_taken step, (absurd arrives ·), ?_⟩
  · cases ev <;> first | exact ⟨(ite_eq_left arrives).symm, rfl⟩ | cases came
  · simp only [ite_eq_left arrives, List.append_nil, ← link]

/-- An address off the networks of the host is no broadcast address of them. -/
theorem bcast4_off_net {e4 : List Cidr4} {d : U32} (unicast : unicastSource4 d = true) (off : onNet4 e4 d = false) :
    bcast4 e4 d = false := by
  rw [Bool.eq_false_iff]
  intro is
  unfold bcast4 at is
  rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at is
  rcases is with all | ⟨e, member, is⟩
  · simp [unicastSource4, all] at unicast
  · refine absurd (List.any_eq_true.mpr ⟨e, member, decide_eq_true ?_⟩) (Bool.eq_false_iff.mp off)
    have same : directed e = d.bv := BitVec.eq_of_toNat_eq (of_decide_eq_true is).2
    rw [← same]
    show _ = ((e.address.bv &&& maskOf e.«prefix».val) ||| ~~~(maskOf e.«prefix».val)) &&& maskOf e.«prefix».val
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
    cases e.address.bv[i] <;> cases (maskOf e.«prefix».val)[i] <;> rfl

/-- An IPv4 address of the host is one it holds, or one it takes in off its networks. -/
theorem RoutedAt.self4 (at_ : RoutedAt mem c₀ h s st) {t : Nat} {d : U32}
    (self : st.ToSelf c₀ t (natBytes 4 d.val)) :
    IsLocal4 h.addresses4 d ∨ ∃ clock : U64, clock.val = t ∧ st.takes4 clock d = true ∧
      onNet4 h.addresses4 d = false ∧ linkLocal4 (natBytes 4 d.val) = false := by
  rcases self with own | own | ⟨clock, when_, ⟨own, same, takes, off, far⟩ | ⟨own, same, -⟩⟩
  · rw [at_.host] at own
    exact .inl ((local4_hostOf_iff ..).mp own)
  · rw [at_.host, hostOf_own6, List.any_eq_true] at own
    obtain ⟨_, _, same⟩ := own
    have := congrArg List.length (eq_of_beq same)
    simp [natBytes] at this
  · obtain rfl : d = own := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) same)
    rw [at_.host, hostOf_onNet4] at off
    exact .inr ⟨clock, when_, takes, off, far⟩
  · have := congrArg List.length same
    simp [natBytes] at this

/-- An IPv6 address of the host is one it holds, or one it takes in. -/
theorem RoutedAt.self6 (at_ : RoutedAt mem c₀ h s st) {t : Nat} {d : U128}
    (self : st.ToSelf c₀ t (natBytes 16 d.val)) :
    (st.hostConfig c₀).own6 (natBytes 16 d.val) = true ∨ ∃ clock : U64, clock.val = t ∧ st.takes6 clock d = true ∧
      onLinkTo6 (st.hostConfig c₀) (natBytes 16 d.val) = false := by
  rcases self with own | own | ⟨clock, when_, ⟨own, same, -⟩ | ⟨own, same, takes, off⟩⟩
  · rw [at_.host] at own
    obtain ⟨_, _, same⟩ := List.any_eq_true.mp own
    have := congrArg List.length (eq_of_beq same)
    simp [natBytes] at this
  · exact .inl own
  · have := congrArg List.length same
    simp [natBytes] at this
  · obtain rfl : d = own := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) same)
    exact .inr ⟨clock, when_, takes, off⟩

/-- A host with an IPv6 address has an MTU that IPv6 may have. -/
theorem RoutedAt.self6_mtu (at_ : RoutedAt mem c₀ h s st) {t : Nat} {d : U128}
    (self : st.ToSelf c₀ t (natBytes 16 d.val)) : 1280 ≤ h.config.mtu.val := by
  refine at_.inv.cfgOk.mtu6 fun none_ => ?_
  rcases at_.self6 self with own | ⟨_, -, takes, -⟩
  · rw [at_.host, hostOf_own6, none_] at own; cases own
  · have held : st.q.six.held = [] := by rw [at_.inv.six.held, none_]; rfl
    simp [IpEvolvedState.takes6, held] at takes

/-- The same for a packet to one. -/
theorem RoutedAt.frame6_mtu (at_ : RoutedAt mem c₀ h s st) {t : Nat} {f : StackBoundary.Frame}
    (self : st.ToSelf c₀ t (frameKey f).destination) (six : (frameKey f).ipv6 = true) : 1280 ≤ h.config.mtu.val := by
  unfold frameKey at self six
  split at six
  · rename_i is
    rw [ite_eq_left is, Whole.key6, IpLayerV6.destination6_eq _ (of_decide_eq_true is).1, ← wireDestination6_val] at self
    exact at_.self6_mtu self
  · cases six

/-- No IPv4 address of the host is that of a group. -/
theorem RoutedAt.self_single4 (at_ : RoutedAt mem c₀ h s st) {t : Nat} {d : U32}
    (self : st.ToSelf c₀ t (natBytes 4 d.val)) : d.val / 2 ^ 28 < 14 := by
  rcases at_.self4 self with ⟨e, inside, same⟩ | ⟨_, -, takes, -⟩
  · have := (at_.inv.cfgOk.addrs4_ok e inside).net_below_multicast
    omega
  · simp only [IpEvolvedState.takes4, unicastSource4, Bool.and_eq_true, decide_eq_true_eq] at takes
    omega

/-- No IPv4 address of the host is in `0/8` or `127/8`. -/
theorem RoutedAt.self_defined4 (at_ : RoutedAt mem c₀ h s st) {t : Nat} {d : U32}
    (self : st.ToSelf c₀ t (natBytes 4 d.val)) : d.val / 2 ^ 24 ≠ 0 ∧ d.val / 2 ^ 24 ≠ 127 := by
  rcases at_.self4 self with ⟨e, inside, same⟩ | ⟨_, -, takes, -⟩
  · have ok := at_.inv.cfgOk.addrs4_ok e inside
    rw [← same]
    exact ⟨ok.net_ne_zero, ok.net_ne_loopback⟩
  · simp only [IpEvolvedState.takes4, unicastSource4, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at takes
    omega

/-- No IPv6 address of the host is that of a group. -/
theorem RoutedAt.self_single6 (at_ : RoutedAt mem c₀ h s st) {t : Nat} {d : U128}
    (self : st.ToSelf c₀ t (natBytes 16 d.val)) : multicast6 (natBytes 16 d.val) = false := by
  rw [IpLayerV6.multicast6_natBytes _ (u128_lt _)]
  rcases at_.self6 self with own | ⟨_, -, takes, -⟩
  · rw [at_.host, hostOf_own6, List.any_eq_true] at own
    obtain ⟨e, inside, same⟩ := own
    have same := natBytes16_inj _ _ (u128_lt _) (u128_lt _) (eq_of_beq same)
    simpa [v6IsMulticast, same] using (at_.inv.cfgOk.addrs6_ok e inside).2.1
  · simp only [IpEvolvedState.takes6, unicastSource6, Bool.and_eq_true, bne_iff_ne] at takes
    simpa [v6IsMulticast] using takes.1.1.2.2

/-- An IPv4 address of the host is one it holds, or one it takes in that is no broadcast address. With the one it takes in
it holds the address. -/
theorem RoutedAt.own_inside4 (at_ : RoutedAt mem c₀ h s st) (clock : h.routes4 = [] ∨ s.host.now = now) {d : U32}
    (self : st.ToSelf c₀ now.val (natBytes 4 d.val)) :
    (IsLocal4 h.addresses4 d ∨
      (hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host).takes4 d = true ∧
        bcast4 h.addresses4 d = false) ∧ st.Taking c₀ now (takenInside4 h.addresses4 d) none ∧
      (hostConfigTaking (st.hostConfig c₀) (takenInside4 h.addresses4 d)).local4 (natBytes 4 d.val) = true := by
  refine and_assoc.mp ⟨?_, at_.host ▸ local4_takenInside4⟩
  have held : (st.hostConfig c₀).local4 (natBytes 4 d.val) = true ↔ IsLocal4 h.addresses4 d := by
    rw [at_.host]; exact local4_hostOf_iff ..
  unfold takenInside4
  by_cases here : IsLocal4 h.addresses4 d
  · rw [ite_eq_left here]
    exact ⟨.inl here, nofun, nofun, nofun⟩
  rw [ite_eq_right here]
  obtain ⟨at_now, when_, takes, off, -⟩ := (at_.self4 self).resolve_left here
  obtain rfl : at_now = now := UScalar.eq_of_val_eq when_
  have unicast : unicastSource4 d = true := by
    simp only [IpEvolvedState.takes4, Bool.and_eq_true] at takes; exact takes.1.2
  refine ⟨.inr ⟨?_, bcast4_off_net unicast off⟩, fun _ named => by cases named; exact ⟨takes, by
    rw [Bool.eq_false_iff]; exact mt held.mp here⟩, nofun, nofun⟩
  rcases clock with none_ | rfl
  · unfold IpEvolvedState.takes4 at takes
    rw [at_.routes4, none_, selectRoute4_nil] at takes
    simp at takes
  · rwa [← IpEvolvedState.takes4_view (st := st)
      (view := hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host) at_.anyIp.symm at_.addresses4.symm ((at_.inv.tried4 _).trans at_.routes4.symm)]

/-- An IPv6 address of the host is its own when the one it takes in counts. -/
theorem RoutedAt.own_inside6 (at_ : RoutedAt mem c₀ h s st) {p : List UInt8} {d : U128}
    (to_ : destination6 p = natBytes 16 d.val) (self : st.ToSelf c₀ now.val (destination6 p)) :
    (hostConfigTaking (st.hostConfig c₀) (st.takenFor6 c₀ now p)).own6 (destination6 p) = true ∧
      st.Taking c₀ now (st.takenFor6 c₀ now p) none := by
  have there : (⟨addr6 (destination6 p)⟩ : U128) = d := by rw [to_, addr6_natBytes]
  unfold IpEvolvedState.takenFor6
  dsimp only
  rw [there]
  split
  · rename_i takes
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at takes
    refine ⟨?_, nofun, fun _ named => ?_, nofun⟩
    · show (_ || TakenAddress.names6 _ _) = true
      simp [TakenAddress.names6, to_]
    · cases named; rw [← to_]; exact ⟨takes.1.2, takes.2⟩
  · rename_i free
    refine ⟨?_, nofun, nofun, nofun⟩
    rw [hostConfigTaking_none]
    rw [to_] at self ⊢
    rcases at_.self6 self with own | ⟨at_now, when_, takes, -⟩
    · exact own
    · obtain rfl : at_now = now := UScalar.eq_of_val_eq when_
      rw [takes, to_, show (natBytes 16 d.val).length = 16 by simp [natBytes]] at free
      simpa using free

end IpLayerTop
