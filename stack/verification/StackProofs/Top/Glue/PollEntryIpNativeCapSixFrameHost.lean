import StackProofs.Top.Glue.PollEntryIpNativeCapInv

/-! # Host-level parametric framing over `host.six` and `host.address_limits`

Provides `withSixLimHost`, `withSixLimIp`, the transport combinators
(`sixLim_transport`, `sixLim_transport_swap`, `sixLim_transport_state`,
`sixLim_transport_read`), and parametricity lemmas for every non-notice
`Host`, `v4`, and `v6` helper function. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section SixLimFrameHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {R MB : Usize}

/-- Replace `host.six` and `host.address_limits` simultaneously. -/
abbrev withSixLimHost (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (x : Configured6) (lim : Usize × Usize) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { h with six := x, address_limits := lim }

/-- Replace `ip.host.six` and `ip.host.address_limits` simultaneously. -/
abbrev withSixLimIp (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (x : Configured6) (lim : Usize × Usize) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { s with host := withSixLimHost s.host x lim }

/-- Transport a returning `(α × Ip)` native call from `withShadowSix s e6` to `s`. -/
theorem sixLim_transport {α : Type}
    {f : StackDriven.IpState R MB → Result (α × StackDriven.IpState R MB)}
    (hFrame : ∀ s x lim, f (withSixLimIp s x lim) =
      Std.bind (f s) (fun p => ok (p.1, withSixLimIp p.2 x lim)))
    {s rSh : StackDriven.IpState R MB} {e6 : List Cidr6} {a : α}
    (hRun : f (withShadowSix s e6) = ok (a, rSh)) :
    ∃ s', f s = ok (a, s') ∧
      s'.host.six = s.host.six ∧
      s'.host.address_limits = s.host.address_limits ∧
      withShadowSix s' e6 = rSh := by
  let s' := withSixLimIp rSh s.host.six s.host.address_limits
  have hReal : f s = ok (a, s') := by
    have h1 := hFrame (withShadowSix s e6) s.host.six s.host.address_limits
    rw [hRun, Std.bind_ok] at h1
    exact h1
  have hSameSh : withShadowSix s' e6 = rSh := by
    have h2 := hFrame (withShadowSix s e6)
      (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes)
      s.host.address_limits
    have hId : withSixLimIp (withShadowSix s e6)
        (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes)
        s.host.address_limits = withShadowSix s e6 := rfl
    rw [hId, hRun, Std.bind_ok] at h2
    exact (Prod.mk.inj (Result.ok_injective h2.symm)).2
  exact ⟨s', hReal, rfl, rfl, hSameSh⟩

/-- Transport a returning `(Ip × α)` native call from `withShadowSix s e6` to `s`. -/
theorem sixLim_transport_swap {α : Type}
    {f : StackDriven.IpState R MB → Result (StackDriven.IpState R MB × α)}
    (hFrame : ∀ s x lim, f (withSixLimIp s x lim) =
      Std.bind (f s) (fun p => ok (withSixLimIp p.1 x lim, p.2)))
    {s rSh : StackDriven.IpState R MB} {e6 : List Cidr6} {a : α}
    (hRun : f (withShadowSix s e6) = ok (rSh, a)) :
    ∃ s', f s = ok (s', a) ∧
      s'.host.six = s.host.six ∧
      s'.host.address_limits = s.host.address_limits ∧
      withShadowSix s' e6 = rSh := by
  let s' := withSixLimIp rSh s.host.six s.host.address_limits
  have hReal : f s = ok (s', a) := by
    have h1 := hFrame (withShadowSix s e6) s.host.six s.host.address_limits
    rw [hRun, Std.bind_ok] at h1
    exact h1
  have hSameSh : withShadowSix s' e6 = rSh := by
    have h2 := hFrame (withShadowSix s e6)
      (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes)
      s.host.address_limits
    have hId : withSixLimIp (withShadowSix s e6)
        (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes)
        s.host.address_limits = withShadowSix s e6 := rfl
    rw [hId, hRun, Std.bind_ok] at h2
    exact (Prod.mk.inj (Result.ok_injective h2.symm)).1
  exact ⟨s', hReal, rfl, rfl, hSameSh⟩

/-- Transport a state-updating `Ip → Result Ip` native call from `withShadowSix s e6` to `s`. -/
theorem sixLim_transport_state
    {f : StackDriven.IpState R MB → Result (StackDriven.IpState R MB)}
    (hFrame : ∀ s x lim, f (withSixLimIp s x lim) =
      Std.bind (f s) (fun r => ok (withSixLimIp r x lim)))
    {s rSh : StackDriven.IpState R MB} {e6 : List Cidr6}
    (hRun : f (withShadowSix s e6) = ok rSh) :
    ∃ s', f s = ok s' ∧
      s'.host.six = s.host.six ∧
      s'.host.address_limits = s.host.address_limits ∧
      withShadowSix s' e6 = rSh := by
  let s' := withSixLimIp rSh s.host.six s.host.address_limits
  have hReal : f s = ok s' := by
    have h1 := hFrame (withShadowSix s e6) s.host.six s.host.address_limits
    rw [hRun, Std.bind_ok] at h1
    exact h1
  have hSameSh : withShadowSix s' e6 = rSh := by
    have h2 := hFrame (withShadowSix s e6)
      (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes)
      s.host.address_limits
    have hId : withSixLimIp (withShadowSix s e6)
        (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes)
        s.host.address_limits = withShadowSix s e6 := rfl
    rw [hId, hRun, Std.bind_ok] at h2
    exact Result.ok_injective h2.symm
  exact ⟨s', hReal, rfl, rfl, hSameSh⟩

/-- Transport a read-only `Ip → Result α` native call from `withShadowSix s e6` to `s`. -/
theorem sixLim_transport_read {α : Type}
    {f : StackDriven.IpState R MB → Result α}
    (hFrame : ∀ s x lim, f (withSixLimIp s x lim) = f s)
    {s : StackDriven.IpState R MB} {e6 : List Cidr6} {a : α}
    (hRun : f (withShadowSix s e6) = ok a) :
    f s = ok a := by
  have h1 := hFrame s (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes)
    s.host.address_limits
  exact h1.symm.trans hRun

/-! ### Read-only Host helpers -/

private theorem next_hop4_v4_at_loop_sixLim_fuel
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 a a1 t5 p2 b1 b2 i15 i16 i17
      c1 c1' a2 t6 p3 p3' p4 dst now addrs} :
    ∀ n (at_ : Usize), i.val - at_.val ≤ n →
      Host.next_hop4_v4_at_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 dst now addrs at_ =
      Host.next_hop4_v4_at_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1' a2 t6 p3' p4 dst now addrs at_ := by
  intro n
  induction n with
  | zero =>
    intro at_ hk
    unfold Host.next_hop4_v4_at_loop
    have hge : ¬ at_ < i := by scalar_tac
    simp only [hge, ↓reduceIte]; rfl
  | succ n ih =>
    intro at_ hk
    unfold Host.next_hop4_v4_at_loop
    by_cases hlt : at_ < i
    · obtain ⟨at1, hat1, hval⟩ := Library.usize_add_ok at_ 1#usize (by scalar_tac)
      simp only [hlt, ↓reduceIte]
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.ite_same <;> intro _
      · rfl
      · simp only [hat1, bind_ok]
        have hltv : at_.val < i.val := hlt
        have hval' : at1.val = at_.val + 1 := by simpa using hval
        exact ih at1 (by omega)
    · simp only [hlt, ↓reduceIte]; rfl

theorem host_next_hop4_v4_at_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (d : U32) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    Host.next_hop4_v4_at mem (withSixLimHost h x lim) d now = Host.next_hop4_v4_at mem h d now := by
  unfold Host.next_hop4_v4_at
  frame_steps
  exact next_hop4_v4_at_loop_sixLim_fuel mem (i := h.v4_len) h.v4_len.val 0#usize (by scalar_tac)

theorem host_next_hop4_for_at_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s d : U32) (tos : U8) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    Host.next_hop4_for_at mem (withSixLimHost h x lim) s d tos now =
      Host.next_hop4_for_at mem h s d tos now := by
  unfold Host.next_hop4_for_at
  frame_steps [host_next_hop4_v4_at_sixLim]

theorem host_next_hop4_for_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s d : U32) (tos : U8)
    (x : Configured6) (lim : Usize × Usize) :
    Host.next_hop4_for mem (withSixLimHost h x lim) s d tos = Host.next_hop4_for mem h s d tos := by
  unfold Host.next_hop4_for
  frame_steps [host_next_hop4_for_at_sixLim]

theorem host_header4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : IpSend U32 Unit) (s d : U32)
    (hop : Option addresses.Address) (x : Configured6) (lim : Usize × Usize) :
    Host.header4 mem (withSixLimHost h x lim) send s d hop = Host.header4 mem h send s d hop := rfl

theorem host_header_any_ip4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : IpSend U32 Unit) (s d : U32)
    (x : Configured6) (lim : Usize × Usize) :
    Host.header_any_ip4 mem (withSixLimHost h x lim) send s d = Host.header_any_ip4 mem h send s d := by
  unfold Host.header_any_ip4
  frame_steps [host_next_hop4_v4_at_sixLim, host_next_hop4_for_at_sixLim, host_header4_sixLim]

theorem host_hop6_for_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : IpSend U32 Unit) (d : U128)
    (x : Configured6) (lim : Usize × Usize) :
    Host.hop6_for mem (withSixLimHost h x lim) send d = Host.hop6_for mem h send d := rfl

theorem host_header_for_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : IpSend U32 Unit)
    (x : Configured6) (lim : Usize × Usize) :
    Host.header_for mem (withSixLimHost h x lim) send = Host.header_for mem h send := by
  unfold Host.header_for
  frame_steps [host_next_hop4_for_at_sixLim, host_header4_sixLim, host_header_any_ip4_sixLim, host_hop6_for_sixLim]

private theorem v4_source_for_error4_loop_sixLim_fuel
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 a a1 t5 p2 b1 b2 i15 i16 i17
      c1 c1' a2 t6 p3 p3' p4 dst src addrs} :
    ∀ n (at_ : Usize), i.val - at_.val ≤ n →
      v4.source_for_error4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 dst src addrs at_ =
      v4.source_for_error4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1' a2 t6 p3' p4 dst src addrs at_ := by
  intro n
  induction n with
  | zero =>
    intro at_ hk
    unfold v4.source_for_error4_loop
    have hge : ¬ at_ < i := by scalar_tac
    simp only [hge, ↓reduceIte]
  | succ n ih =>
    intro at_ hk
    unfold v4.source_for_error4_loop
    by_cases hlt : at_ < i
    · obtain ⟨at1, hat1, hval⟩ := Library.usize_add_ok at_ 1#usize (by scalar_tac)
      simp only [hlt, ↓reduceIte]
      apply IpLayerTop.bind_congr_fun; intro c2
      let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { config := c, v4 := t, v4_len := i, v6 := t1, v6_len := i1, last4 := p, last6 := t2,
          limit := l, limit4 := l1, icmp := i2, payload_max := p1, routes4_len := i3,
          routes6_len := i4, now := i5, last4_until := i6, last6_until := i7, routes4 := t3,
          routes6 := t4, want_wake := i8, redirect4_src := i9, redirect4_dst := i10,
          redirect4_tos := i11, redirect4_set := b, redirect4_gw := i12, groups4_len := i13,
          groups6_len := i14, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
          has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i15, ident4_wake := i16, link_mtu6 := i17,
          six := c1', acquiring4 := a2, pmtu4 := t6, address_limits := p3', route_limits := p4 }
      have hnh : Host.next_hop4_for mem (withSixLimHost hBase c1 p3) c2.address src 0#u8 =
          Host.next_hop4_for mem hBase c2.address src 0#u8 :=
        host_next_hop4_for_sixLim mem hBase c2.address src 0#u8 c1 p3
      change (do let o ← Host.next_hop4_for mem (withSixLimHost hBase c1 p3) c2.address src 0#u8; _) =
        (do let o ← Host.next_hop4_for mem hBase c2.address src 0#u8; _)
      rw [hnh]
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.ite_same <;> intro _
      · rfl
      · simp only [hat1, bind_ok]
        have hltv : at_.val < i.val := hlt
        have hval' : at1.val = at_.val + 1 := by simpa using hval
        exact ih at1 (by omega)
    · simp only [hlt, ↓reduceIte]

theorem v4_source_for_error4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst src : U32)
    (x : Configured6) (lim : Usize × Usize) :
    v4.source_for_error4 mem (withSixLimHost h x lim) dst src = v4.source_for_error4 mem h dst src := by
  unfold v4.source_for_error4
  frame_steps
  exact v4_source_for_error4_loop_sixLim_fuel mem (i := h.v4_len) h.v4_len.val 0#usize (by scalar_tac)

private theorem v4_addressed4_loop_sixLim_fuel
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 a a1 t5 p2 b1 b2 i15 i16 i17
      c1 c1' a2 t6 p3 p3' p4 src dst link addrs} :
    ∀ n (cast : v4.Cast4) (at_ : Usize), i.val - at_.val ≤ n →
      v4.Host.addressed4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 src dst link cast addrs at_ =
      v4.Host.addressed4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1' a2 t6 p3' p4 src dst link cast addrs at_ := by
  intro n
  induction n with
  | zero =>
    intro cast at_ hk
    unfold v4.Host.addressed4_loop
    have hge : ¬ at_ < i := by scalar_tac
    simp only [hge, ↓reduceIte]; rfl
  | succ n ih =>
    intro cast at_ hk
    unfold v4.Host.addressed4_loop
    by_cases hlt : at_ < i
    · obtain ⟨at1, hat1, hval⟩ := Library.usize_add_ok at_ 1#usize (by scalar_tac)
      simp only [hlt, ↓reduceIte]
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.ite_same <;> intro _
      · apply IpLayerTop.bind_congr_fun; intro cast1
        simp only [hat1, bind_ok]
        have hltv : at_.val < i.val := hlt
        have hval' : at1.val = at_.val + 1 := by simpa using hval
        exact ih cast1 at1 (by omega)
      · rfl
    · simp only [hlt, ↓reduceIte]; rfl

theorem v4_host_addressed4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s d : U32)
    (link : fictionet_interface_packets.LinkCast) (x : Configured6) (lim : Usize × Usize) :
    v4.Host.addressed4 mem (withSixLimHost h x lim) s d link = v4.Host.addressed4 mem h s d link := by
  unfold v4.Host.addressed4
  frame_steps
  all_goals first
    | exact v4_addressed4_loop_sixLim_fuel mem (i := h.v4_len) h.v4_len.val _ 0#usize (by scalar_tac)
    | (apply IpLayerTop.ite_same <;> intro _ <;> apply IpLayerTop.bind_congr_fun <;> intro _ <;>
        exact v4_addressed4_loop_sixLim_fuel mem (i := h.v4_len) h.v4_len.val _ 0#usize (by scalar_tac))

private theorem v6_for_us6_loop_sixLim_fuel
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 a a1 t5 p2 b1 b2 i15 i16 i17
      c1 c1' a2 t6 p3 p3' p4 dst addrs} :
    ∀ n (at_ : Usize), i1.val - at_.val ≤ n →
      v6.Host.for_us6_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 dst addrs at_ =
      v6.Host.for_us6_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14
        a a1 t5 p2 b1 b2 i15 i16 i17 c1' a2 t6 p3' p4 dst addrs at_ := by
  intro n
  induction n with
  | zero =>
    intro at_ hk
    unfold v6.Host.for_us6_loop
    have hge : ¬ at_ < i1 := by scalar_tac
    simp only [hge, ↓reduceIte]; rfl
  | succ n ih =>
    intro at_ hk
    unfold v6.Host.for_us6_loop
    by_cases hlt : at_ < i1
    · obtain ⟨at1, hat1, hval⟩ := Library.usize_add_ok at_ 1#usize (by scalar_tac)
      simp only [hlt, ↓reduceIte]
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.bind_congr_fun; intro _
      apply IpLayerTop.ite_same <;> intro _
      · rfl
      · simp only [hat1, bind_ok]
        have hltv : at_.val < i1.val := hlt
        have hval' : at1.val = at_.val + 1 := by simpa using hval
        exact ih at1 (by omega)
    · simp only [hlt, ↓reduceIte]; rfl

theorem v6_host_for_us6_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (d : U128) (x : Configured6) (lim : Usize × Usize) :
    v6.Host.for_us6 mem (withSixLimHost h x lim) d = v6.Host.for_us6 mem h d := by
  unfold v6.Host.for_us6
  frame_steps
  exact v6_for_us6_loop_sixLim_fuel mem (i1 := h.v6_len) h.v6_len.val 0#usize (by scalar_tac)

/-! ### State-updating Host helpers -/

theorem v6_host_own6_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U128) (x : Configured6) (lim : Usize × Usize) :
    v6.Host.own6 mem (withSixLimHost h x lim) a = v6.Host.own6 mem h a := rfl

theorem host_tick_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (x : Configured6) (lim : Usize × Usize) :
    Host.tick mem (withSixLimHost h x lim) now =
      Std.bind (Host.tick mem h now) (fun p => ok (p.1, withSixLimHost p.2 x lim)) := by
  unfold Host.tick; frame_steps

theorem host_set_now_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (x : Configured6) (lim : Usize × Usize) :
    Host.set_now mem (withSixLimHost h x lim) now =
      Std.bind (Host.set_now mem h now) (fun r => ok (withSixLimHost r x lim)) := by
  unfold Host.set_now; frame_steps

private theorem host_tick_snd_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (x : Configured6) (lim : Usize × Usize) :
    (do let (_, self1) ← Host.tick mem (withSixLimHost h x lim) now; ok self1) =
      (do let p ← Host.tick mem h now; ok (withSixLimHost p.2 x lim)) := by
  rw [host_tick_sixLim]
  exact (Std.bind_assoc _ _ _).trans (IpLayerTop.bind_congr_fun fun p => by simp [bind_ok])

theorem host_path_mtu_clock_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (x : Configured6) (lim : Usize × Usize) :
    Host.path_mtu_clock mem (withSixLimHost h x lim) now =
      Std.bind (Host.path_mtu_clock mem h now) (fun r => ok (withSixLimHost r x lim)) := by
  unfold Host.path_mtu_clock
  frame_steps [← host_tick_snd_sixLim]

theorem host_settle_owed_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (x : Configured6) (lim : Usize × Usize) :
    Host.settle_owed mem (withSixLimHost h x lim) now =
      Std.bind (Host.settle_owed mem h now) (fun r => ok (withSixLimHost r x lim)) := by
  unfold Host.settle_owed
  frame_steps [← host_tick_snd_sixLim]

theorem host_lower_pmtu4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (d : U32) (mtu : U16)
    (x : Configured6) (lim : Usize × Usize) :
    Host.lower_pmtu4 mem (withSixLimHost h x lim) d mtu =
      Std.bind (Host.lower_pmtu4 mem h d mtu) (fun r => ok (withSixLimHost r x lim)) := by
  unfold Host.lower_pmtu4; frame_steps

private theorem lower_path_loop_sixLim_fuel (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Configured6) (lim : Usize × Usize)
    (dst : U32) (corr : U16) (plateaus : Array U16 9#usize) :
    ∀ n (index : Usize), Usize.max - index.val ≤ n →
      v4.lower_path_loop mem (withSixLimHost h x lim) dst corr plateaus index =
        Std.bind (v4.lower_path_loop mem h dst corr plateaus index)
          (fun r => ok (withSixLimHost r x lim)) := by
  intro n
  induction n with
  | zero =>
    intro index hk
    unfold v4.lower_path_loop
    simp only [lift, bind_ok]
    have hge : ¬ index < Slice.len (Array.to_slice plateaus) := by scalar_tac
    simp only [hge, ↓reduceIte]
    frame_steps [← host_lower_pmtu4_sixLim]
  | succ n ih =>
    intro index hk
    unfold v4.lower_path_loop
    simp only [lift, bind_ok]
    by_cases hlt : index < Slice.len (Array.to_slice plateaus)
    · obtain ⟨index1, hadd, hv⟩ := Library.usize_add_ok index 1#usize (by scalar_tac)
      have hfuel : Usize.max - index1.val ≤ n := by
        have : index.val < (Slice.len (Array.to_slice plateaus)).val := hlt
        have : (Slice.len (Array.to_slice plateaus)).val ≤ Usize.max := by scalar_tac
        have : index1.val = index.val + 1 := by simpa using hv
        omega
      simp only [hlt, ↓reduceIte, hadd, bind_ok]
      frame_steps [← host_lower_pmtu4_sixLim, ← ih index1 hfuel]
    · simp only [hlt, ↓reduceIte]
      frame_steps [← host_lower_pmtu4_sixLim]

theorem v4_lower_path_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (d : U32) (t : fictionet_interface_datagrams.TooBig)
    (x : Configured6) (lim : Usize × Usize) :
    v4.lower_path mem (withSixLimHost h x lim) d t =
      Std.bind (v4.lower_path mem h d t) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v4.lower_path
  have hloop : ∀ dst corr plateaus idx,
      v4.lower_path_loop mem (withSixLimHost h x lim) dst corr plateaus idx =
        Std.bind (v4.lower_path_loop mem h dst corr plateaus idx)
          (fun r => ok (withSixLimHost r x lim)) :=
    fun dst corr plateaus idx =>
      lower_path_loop_sixLim_fuel mem h x lim dst corr plateaus (Usize.max - idx.val) idx (le_refl _)
  frame_steps [← host_lower_pmtu4_sixLim, ← hloop]

theorem host_too_big6_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (d : U128) (mtu : U32)
    (x : Configured6) (lim : Usize × Usize) :
    Host.too_big6 mem (withSixLimHost h x lim) now d mtu =
      Std.bind (Host.too_big6 mem h now d mtu) (fun r => ok (withSixLimHost r x lim)) := by
  unfold Host.too_big6; frame_steps

theorem host_cache_hop4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s d : U32) (tos : U8)
    (x : Configured6) (lim : Usize × Usize) :
    Host.cache_hop4 mem (withSixLimHost h x lim) s d tos =
      Std.bind (Host.cache_hop4 mem h s d tos) (fun r => ok (withSixLimHost r x lim)) := by
  unfold Host.cache_hop4
  frame_steps [host_next_hop4_for_at_sixLim]

private theorem host_next_hop6_at_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (d : U128) (now : U64)
    (x : Configured6) (lim : Usize × Usize) :
    Host.next_hop6_at mem (withSixLimHost h x lim) d now = Host.next_hop6_at mem h d now := rfl

theorem wrap6_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tos proto hops : U8)
    (s d : Array U8 16#usize) (out : Slice U8) (x : Configured6) (lim : Usize × Usize) :
    wrap6 mem (withSixLimHost h x lim) tos proto hops s d out =
      Std.bind (wrap6 mem h tos proto hops s d out) (fun p => ok (withSixLimHost p.1 x lim, p.2)) := by
  unfold wrap6; frame_steps [host_next_hop6_at_sixLim]

theorem v4_send_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ends : U32 × U32)
    (msg : fictionet_proto_ip.icmp.Message) (body : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.send mem (withSixLimHost h x lim) ends msg body =
      Std.bind (v4.send mem h ends msg body) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v4.send
  frame_steps [host_next_hop4_for_sixLim]

theorem v4_report_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hdr : fictionet_proto_ip.ipv4.Header) (p : Slice U8)
    (err : fictionet_proto_ip.icmp.Message)
    (x : Configured6) (lim : Usize × Usize) :
    v4.report mem (withSixLimHost h x lim) now cast hdr p err =
      Std.bind (v4.report mem h now cast hdr p err) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v4.report
  frame_steps [v4_host_addressed4_sixLim, v4_source_for_error4_sixLim, ← v4_send_sixLim]

theorem host_sends_from4_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (address : U32)
    (x : Configured6) (lim : Usize × Usize) :
    Host.sends_from4 mem (withSixLimHost h x lim) address = Host.sends_from4 mem h address := rfl

theorem v4_echo_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hdr : fictionet_proto_ip.ipv4.Header)
    (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8) (x : Configured6) (lim : Usize × Usize) :
    v4.echo mem (withSixLimHost h x lim) hdr req p =
      Std.bind (v4.echo mem h hdr req p) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v4.echo
  frame_steps [host_sends_from4_sixLim, v4_send_sixLim]

theorem v4_handle_redirect_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (sender : U32) (msg : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.handle_redirect mem (withSixLimHost h x lim) sender msg =
      Std.bind (v4.handle_redirect mem h sender msg) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v4.handle_redirect
  frame_steps [host_next_hop4_for_sixLim]

theorem v4_icmp_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (arr : v4.Arrived) (d : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.icmp mem (withSixLimHost h x lim) now arr d =
      Std.bind (v4.icmp mem h now arr d) (fun p => ok (p.1, withSixLimHost p.2 x lim)) := by
  unfold v4.icmp
  frame_steps [host_tick_sixLim, host_set_now_sixLim, host_settle_owed_sixLim,
    v4_echo_sixLim, v4_handle_redirect_sixLim]

private theorem v4_datagram_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hdr : fictionet_proto_ip.ipv4.Header)
    (cast : v4.Cast4) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.datagram mem (withSixLimHost h x lim) hdr cast link p = v4.datagram mem h hdr cast link p := rfl

theorem v4_deliver_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (hdr : fictionet_proto_ip.ipv4.Header) (arr : v4.Arrived) (p : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v4.deliver mem (withSixLimHost h x lim) now hdr arr p =
      Std.bind (v4.deliver mem h now hdr arr p) (fun p => ok (p.1, withSixLimHost p.2 x lim)) := by
  unfold v4.deliver
  frame_steps [v4_icmp_sixLim, host_tick_sixLim, host_set_now_sixLim,
    host_settle_owed_sixLim, v4_report_sixLim, v4_datagram_sixLim]

theorem v4_refused_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (which : Refused)
    (x : Configured6) (lim : Usize × Usize) :
    v4.refused mem (withSixLimHost h x lim) now cast p which =
      Std.bind (v4.refused mem h now cast p which) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v4.refused
  frame_steps [v4_report_sixLim]

theorem v6_send_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ends : U128 × U128)
    (msg : fictionet_proto_ip.icmp.Message) (body : Array (Slice U8) 3#usize) (room : Usize)
    (x : Configured6) (lim : Usize × Usize) :
    v6.send mem (withSixLimHost h x lim) ends msg body room =
      Std.bind (v6.send mem h ends msg body room) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v6.send; frame_steps

theorem v6_report_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (invoking : Array (Slice U8) 3#usize) (kind : v6.Report6)
    (x : Configured6) (lim : Usize × Usize) :
    v6.report mem (withSixLimHost h x lim) now cast invoking kind =
      Std.bind (v6.report mem h now cast invoking kind) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v6.report
  frame_steps [← v6_send_sixLim]

theorem v6_echo_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pkt : fictionet_proto_ip.ipv6.Packet)
    (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v6.echo mem (withSixLimHost h x lim) pkt at_ req p =
      Std.bind (v6.echo mem h pkt at_ req p) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v6.echo
  frame_steps [v6_send_sixLim]

theorem v6_echo_whole_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pkt : fictionet_proto_ip.ipv6.Packet)
    (at_ : Usize) (p : Slice U8) (x : Configured6) (lim : Usize × Usize) :
    v6.echo_whole mem (withSixLimHost h x lim) pkt at_ p =
      Std.bind (v6.echo_whole mem h pkt at_ p) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v6.echo_whole
  frame_steps [v6_echo_sixLim]

theorem v6_parameter_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (prob : v6.Problem)
    (x : Configured6) (lim : Usize × Usize) :
    v6.parameter mem (withSixLimHost h x lim) now cast p prob =
      Std.bind (v6.parameter mem h now cast p prob) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v6.parameter
  frame_steps [v6_report_sixLim]

theorem v6_icmp_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (reassembled : Bool) (p : Slice U8)
    (x : Configured6) (lim : Usize × Usize) :
    v6.icmp mem (withSixLimHost h x lim) now reassembled p =
      Std.bind (v6.icmp mem h now reassembled p)
        (fun p => ok (p.1, withSixLimHost p.2 x lim)) := by
  unfold v6.icmp
  frame_steps [host_tick_sixLim, host_set_now_sixLim, host_settle_owed_sixLim,
    host_too_big6_sixLim, v6_echo_sixLim]

theorem v6_deliver_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (pkt : fictionet_proto_ip.ipv6.Packet) (link : fictionet_interface_packets.LinkCast)
    (reassembled : Bool) (p : Slice U8) (x : Configured6) (lim : Usize × Usize) :
    v6.deliver mem (withSixLimHost h x lim) now pkt link reassembled p =
      Std.bind (v6.deliver mem h now pkt link reassembled p)
        (fun p => ok (p.1, withSixLimHost p.2 x lim)) := by
  unfold v6.deliver
  frame_steps [v6_icmp_sixLim, host_tick_sixLim, host_set_now_sixLim,
    host_settle_owed_sixLim, v6_report_sixLim]

theorem v6_refused_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (which : Refused)
    (x : Configured6) (lim : Usize × Usize) :
    v6.refused mem (withSixLimHost h x lim) now cast p which =
      Std.bind (v6.refused mem h now cast p which) (fun r => ok (withSixLimHost r x lim)) := by
  unfold v6.refused
  frame_steps [v6_report_sixLim]

end SixLimFrameHost

end StackGlue.Poll
