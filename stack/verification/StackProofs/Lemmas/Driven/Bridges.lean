import StackProofs.Lemmas.Driven.Holds
import LinkLayer.Step.Driven.Pads
import LinkLayer.Effect.Pull
import IpLayer.Effect.ArriveNotice
import IpLayer.Lemmas.Wire

/-! # What the driven steps read of the link and IP besides `MeetsRfc`

The step lemmas (`Step/Driven/`) are stated over any specs `r₁ … r₄` and
relations `Rel₁ … Rel₄` that meet `Machines.Calls.MeetsRfc`. The fused code
also makes layer calls no `MeetsRfc` clause covers, and the stack's own
facts (`Own`) read native fields no relation states. Each such fact is a
hypothesis here, named; the release (`D-M`) discharges each for the link's
and IP's relations. The native check of each is named with it.

Calls outside `MeetsRfc`, hypotheses here:
* `AdvanceKeeps` (`Rel.lean`, bridge L1): `Link::advance`.
* `TickKeeps`: IP's `Host::path_mtu_clock`, which `Stack::advance_clock`
  calls (`IpLayerDriven.ip_tick_keeps` proves it for IP's relation).
* `ExpireKeeps` (bridge I1, `IpLayerDriven.ip_expire_keeps` over IP's own
  relation): `Ip::expire` at a time not before IP's clock.
* `PullKeepsPlan`: `prepare_link` pulls the link's notices between the
  link's `prepare` and the `emit` of the frame it planned. From the first
  pull on, the plan is settled: `prepare` at that time answers the same
  header and changes nothing. Native: `layers/link/src/instant_tests.rs`
  (56019 plans, 30358 with notices pulled first), and
  `driven_step_tests.rs`.
* `PullsEnd`: from a related link, `pull`s that hand notices up at one
  time come to an end. A pull's timers and ARP failure pass may queue
  notices before it takes one, but only the first two pulls at a time
  find anything to do there, and the owed-up ring holds at most 32
  (`LinkDriven.pullsLeft_lowers`; `Plugged.link_bridges` gives it for the
  link the stack holds). Native: `layers/link/src/pulls_end_tests.rs`.

Facts of the native code, proved here for every relation:
* `prepare_pads_nothing`: the link's `prepare` asks no padding (every
  `Header` it answers has `least: 0`, `LinkDriven.prepare_least_zero`).
* `pulls_notices`, `takes_notices`: the link's `pull` hands up only
  notices (an address report, link parameters, a neighbour unreachable,
  `LinkEffect.pull_up_notice`), and IP answers `Done` to each
  (`IpEffect.arrive_notice_done`).
* `ipMem_laws`: IP's arenas, as the stack holds them, are slices.

What `Own` reads of the link and IP (`LinkOwn`, `IpOwn`), hypotheses here:
each relation fixes it. A related link's clock is its log's latest time,
and two related links have the same medium, and on the IP medium the same
device MTU and Neighbor Discovery link MTU; a related IP's clock is its
log's latest time, and two related IPs have the same MTU
(`LinkDriven.link_driven_meets_rfc`, `IpLayerDriven.ip_driven_meets_rfc`
give them for the layers' relations). So a call at `now` that keeps the
relation, its events at the call's clock, keeps what `Own` reads
(`LinkOwn.holds`, `IpOwn.holds`). Native: `own_tests.rs` checks `Own`
after every call the facade makes. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

/-- The link's arenas, as the stack holds them. -/
abbrev linkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- IP's arenas, as the stack holds them. -/
abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

/-! ## Native fields `Own` reads -/

/-- What a link call at `now` keeps of what `Own` reads: the medium, on the
IP medium the device MTU and Neighbor Discovery's link MTU, and a clock at
`now`. -/
def LinkKeeps (s s' : LinkState) (now : U64) : Prop :=
  s'.medium = s.medium ∧
    (s.medium = .Ip → s'.device_mtu = s.device_mtu ∧ s'.nd.link_mtu = s.nd.link_mtu) ∧
    (s.now.val = callTime now → s'.now.val = callTime now)

theorem LinkKeeps.refl (s : LinkState) (now : U64) : LinkKeeps s s now :=
  ⟨rfl, fun _ => ⟨rfl, rfl⟩, id⟩

theorem LinkKeeps.trans {s s' s'' : LinkState} {now : U64} (a : LinkKeeps s s' now)
    (b : LinkKeeps s' s'' now) : LinkKeeps s s'' now :=
  ⟨b.1.trans a.1,
    fun ip => ⟨(b.2.1 (a.1.trans ip)).1.trans (a.2.1 ip).1, (b.2.1 (a.1.trans ip)).2.trans (a.2.1 ip).2⟩,
    fun c => b.2.2 (a.2.2 c)⟩

/-- What an IP call at `now` keeps of what `Own` reads: IP's MTU, and IP's
clock no later than it was or `now`. -/
def IpKeeps (s s' : (IpState R MB)) (now : U64) : Prop :=
  s'.host.config.mtu = s.host.config.mtu ∧ s'.host.now.val ≤ max s.host.now.val (callTime now)

theorem IpKeeps.refl (s : (IpState R MB)) (now : U64) : IpKeeps s s now :=
  ⟨rfl, Nat.le_max_left _ _⟩

theorem IpKeeps.trans {s s' s'' : (IpState R MB)} {now : U64} (a : IpKeeps s s' now)
    (b : IpKeeps s' s'' now) : IpKeeps s s'' now :=
  ⟨b.1.trans a.1, by have := a.2; have := b.2; omega⟩

/-- **`Own` after a call at the stack's time** that changed the link and IP
only as `LinkKeeps` and `IpKeeps` allow, left the stack's clock and the
upper's device MTU, and set the stack's link deadline to the link's
earliest. -/
theorem own_of_keeps {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    {s s' : State M Bf Rn Rw Ow UX UM UP UR UAD} (own : Own s)
    (lk : LinkKeeps s.stack.link s'.stack.link s.stack.last_now)
    (ik : IpKeeps s.stack.ip s'.stack.ip s.stack.last_now)
    (last : s'.stack.last_now = s.stack.last_now) (dev : s'.up.device_ip_mtu = s.up.device_ip_mtu)
    (due : s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val) : Own s' := by
  refine own_frame own [.linkDue, .linkTimers, .medium, .linkNow, .linkMtus, .ipMtu, .ipNow] ?_ ?_
  · own_same
  · own_rest
    · exact due
    · intro heth
      rw [last]
      exact lk.2.2 (own.link_clock (lk.1.symm.trans heth))
    · rw [dev, ik.1]
      exact own.device_mtu
    · intro hip
      have hip₀ : s.stack.link.medium = .Ip := lk.1.symm.trans hip
      obtain ⟨e₁, e₂⟩ := lk.2.1 hip₀
      rw [e₁, e₂, ik.1]
      exact own.ip_fits_link hip₀
    · rw [last]
      have := ik.2
      have := own.ip_clock
      have : callTime s.stack.last_now ≤ s.stack.last_now.val := by unfold callTime; omega
      omega

variable {E₁ E₂ Q₁ A₁ Q₂ A₂ B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ : Type}

/-- **Bridge: what `Own` reads of the link, its relation fixes.** A related
link's clock is its log's latest time; two related links have the same
medium, and on the IP medium the same device MTU and Neighbor Discovery
link MTU. -/
structure LinkOwn (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop) : Prop where
  now : ∀ {s l h}, Rel₁ s l h → s.now.val = r₁.latest l
  fixed : ∀ {s l h s' l' h'}, Rel₁ s l h → Rel₁ s' l' h' → s'.medium = s.medium ∧
    (s.medium = .Ip → s'.device_mtu = s.device_mtu ∧ s'.nd.link_mtu = s.nd.link_mtu)

/-- **Bridge: what `Own` reads of IP, its relation fixes.** A related IP's
clock is its log's latest time; two related IPs have the same MTU. -/
structure IpOwn (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop) : Prop where
  now : ∀ {s l h}, Rel₂ s l h → s.host.now.val = r₂.latest l
  mtu : ∀ {s l h s' l' h'}, Rel₂ s l h → Rel₂ s' l' h' → s'.host.config.mtu = s.host.config.mtu

/-- A log `l` stamped from `g` at `T` is no later than the clock `g` reads
at `T`, which is `T`'s or `l`'s. -/
theorem stamped_latest {E B U W D : Type} {r : Rfc E B U W D} {g l : List E} {T : U64}
    (st : Stamped r g T l) :
    r.latest l ≤ r.clock g T ∧ r.latest g ≤ r.latest l ∧ r.clock g T ≤ max (callTime T) (r.latest l) := by
  obtain ⟨es, rfl, at', -⟩ := st
  have hes := Machines.Calls.latest_le_at at'
  rw [Machines.Calls.latest_append]
  unfold Rfc.clock at hes ⊢
  refine ⟨?_, Nat.le_max_left _ _, ?_⟩ <;> omega

/-- **A call that keeps the link's relation keeps what `Own` reads of the
link.** -/
theorem LinkOwn.holds {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop} (lo : LinkOwn r₁ Rel₁)
    {g l es : List E₁} {T : U64} {s s' : LinkState} {h h' : List (LinkEv Q₁ A₁)}
    (o : Holds Rel₁ r₁ g T s l h) (o' : Holds Rel₁ r₁ g T s' (l ++ es) h') : LinkKeeps s s' T := by
  obtain ⟨med, mtus⟩ := lo.fixed o.1 o'.1
  refine ⟨med, mtus, fun c => ?_⟩
  have n := lo.now o.1
  have n' := lo.now o'.1
  obtain ⟨a₁, a₂, a₃⟩ := stamped_latest o.2
  obtain ⟨b₁, b₂, b₃⟩ := stamped_latest o'.2
  have grow : r₁.latest l ≤ r₁.latest (l ++ es) := by
    rw [Machines.Calls.latest_append]
    exact Nat.le_max_left _ _
  omega

/-- **A call that keeps IP's relation keeps what `Own` reads of IP.** -/
theorem IpOwn.holds {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop} (io : IpOwn r₂ Rel₂)
    {g l l' : List E₂} {T : U64} {s s' : (IpState R MB)} {h h' : List (IpEv Q₂ A₂)}
    (o : Holds Rel₂ r₂ g T s l h) (o' : Holds Rel₂ r₂ g T s' l' h') : IpKeeps s s' T := by
  refine ⟨io.mtu o.1 o'.1, ?_⟩
  have n := io.now o.1
  have n' := io.now o'.1
  obtain ⟨a₁, a₂, a₃⟩ := stamped_latest o.2
  obtain ⟨b₁, b₂, b₃⟩ := stamped_latest o'.2
  omega

/-! ## Calls outside `MeetsRfc` -/

/-- **Bridge: IP's path-MTU clock** (`Host::path_mtu_clock`, which
`Stack::advance_clock` calls) keeps IP's relation, its log grown by events
at the call's clock that take nothing, and on time. -/
def TickKeeps (r₂ : Rfc E₂ B₂ U₂ W₂ D₂) (Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop) :
    Prop :=
  ∀ {s l h} (now : U64) {host'}, Rel₂ s l h →
    fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.host now = ok host' →
    ∃ es, Rel₂ { s with host := host' } (l ++ es) h ∧ r₂.At (r₂.clock l now) es ∧
      OnTime r₂ l es (r₂.clock l now) (r₂.clock l now)

/-- **Bridge I1: `Ip::expire`** at a time not before IP's clock returns and
keeps IP's relation, its log grown by events at the call's clock that take
nothing, and on time. -/
def ExpireKeeps (r₂ : Rfc E₂ B₂ U₂ W₂ D₂) (Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop) :
    Prop :=
  ∀ {s l h} (now : U64), Rel₂ s l h → s.host.now.val ≤ now.val →
    ∃ s' es, fictionet_layer_ip.Ip.expire (ipMem R MB) s now = ok s' ∧ Rel₂ s' (l ++ es) h ∧
      r₂.At (r₂.clock l now) es ∧ OnTime r₂ l es (r₂.clock l now) (r₂.clock l now)

/-- What the link's prepared frame's `emit` does from `s`. -/
abbrev Emits (r₁ : Rfc E₁ B₁ U₁ W₁ D₁) (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop)
    (s : LinkState) (l : List E₁) (h : List (LinkEv Q₁ A₁))
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device) (now : U64) : Prop :=
  EmitsAt linkTakes r₁ Rel₁ s l h hd now

/-- **Bridge: the link's plan stays settled through its pulls.** From a
related link whose `prepare` plans a frame and leaves notices owed up, a
`pull` at that time leaves a state at which `prepare` at the same time
answers the same header and changes nothing (`first`); and a `pull` at that
time from such a state leaves another (`pulled`): the timers and the ARP
failure pass a pull runs again at the plan's instant change nothing the
plan reads. So the frame the link planned is still the one its `emit`
writes after the pulls (`emits_of_settled`). Native:
`layers/link/src/instant_tests.rs`. -/
structure PullKeepsPlan (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop) : Prop where
  first : ∀ {s l h} (now : U64) {hd s' p s''}, Rel₁ s l h →
    linkTakes.LayerInst.prepare s now = ok (some hd, s') → 0 < s'.owed_up_len.val →
    linkTakes.pull s' now = ok (p, s'') →
    linkTakes.LayerInst.prepare s'' now = ok (some hd, s'')
  pulled : ∀ {s l h} (now : U64) {hd p s'}, Rel₁ s l h →
    linkTakes.LayerInst.prepare s now = ok (some hd, s) → linkTakes.pull s now = ok (p, s') →
    linkTakes.LayerInst.prepare s' now = ok (some hd, s')

/-- **Bridge: the link's `prepare` asks no padding.** -/
def PreparePadsNothing (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop) : Prop :=
  ∀ {s l h} (now : U64) {hd s'}, Rel₁ s l h →
    linkTakes.LayerInst.prepare s now = ok (some hd, s') → hd.least.val ≤ hd.len.val

/-- **The link's `prepare` asks no padding**, from any state: every header
it answers has `least = 0` (`LinkDriven.prepare_least_zero`). -/
theorem prepare_pads_nothing {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop} :
    PreparePadsNothing Rel₁ := by
  intro s l h now hd s' _ e
  rw [LinkDriven.prepare_least_zero linkMem s now e]
  exact Nat.zero_le _

/-- A notice of the link to IP: an address report, link parameters, a
neighbour unreachable; not a packet. -/
def IsNotice : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet _ => False
  | _ => True

/-- **Bridge: the link's `pull` hands up only notices.** -/
def PullsNotices (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop) : Prop :=
  ∀ {s l h} (now : U64) {x s'}, Rel₁ s l h → linkTakes.pull s now = ok (.Up x, s') → IsNotice x

/-- **The link's `pull` hands up only notices**, from any state
(`LinkEffect.pull_up_notice`). -/
theorem pulls_notices {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop} :
    PullsNotices Rel₁ := by
  intro s l h now x s' _ e
  have n := LinkEffect.pull_up_notice linkMem s now e
  cases x <;> exact n

/-- **Bridge: IP answers `Done` to each notice of the link.** -/
def TakesNotices (Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop) : Prop :=
  ∀ {s l h} (now : U64) {x a s'}, Rel₂ s l h → IsNotice x → ipTakes.arrive s now x = ok (a, s') →
    a = .Done

/-- **IP answers `Done` to each notice of the link**, from any state
(`IpEffect.arrive_notice_done`). -/
theorem takes_notices {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop} :
    TakesNotices Rel₂ := by
  intro s l h now x a s' _ n e
  exact IpEffect.arrive_notice_done (ipMem R MB) s now (by cases x <;> exact n) e

/-- **Bridge: the link's notices at one time come to an end.** -/
def PullsEnd (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop) : Prop :=
  ∃ μ : U64 → LinkState → Nat, ∀ {s l h} (now : U64) {x s'}, Rel₁ s l h →
    linkTakes.pull s now = ok (.Up x, s') → μ now s' < μ now s

/-- **IP's arenas, as the stack holds them, are slices.** -/
theorem ipMem_laws : IpLayerWire.MemLaws (ipMem R MB) where
  law4 := Machines.Storage.sliceLawful_array _ _
  law6 := Machines.Storage.sliceLawful_array _ _
  lawR4 := Machines.Storage.sliceLawful_array _ _
  lawR6 := Machines.Storage.sliceLawful_array _ _
  lawSl := Machines.Storage.sliceLawful_array _ _
  lawRe := Machines.Storage.sliceLawful_array _ _
  lawM := Machines.Storage.sliceLawful_array _ _
  lawB := Machines.Storage.sliceLawful_array _ _
  lawP4 := Machines.Storage.sliceLawful_array _ _
  lawP6 := Machines.Storage.sliceLawful_array _ _

end StackDriven
