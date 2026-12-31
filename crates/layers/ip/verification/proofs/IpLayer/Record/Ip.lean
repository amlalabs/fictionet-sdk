import FictionetLayerIp

/-! # Parts of the translated IP record

`Part` names each field of `fictionet_layer_ip.Ip`, splitting its `host`
record, the host's ICMP ring `host.icmp`, and its reassembly table `reasm`
into their fields. `Part.Same p s s'` says `s'` keeps part `p` of `s`.

Invariant frames name only the `Part`s a step changes; every other part is
carried from the old state. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip

set_option autoImplicit false

namespace IpRecord

/-- One field of `fictionet_layer_ip.Ip` (with `host`, `host.icmp` and `reasm`
split into their fields). -/
inductive Part where
  | config | v4 | v4Len | v6 | v6Len | last4 | last6 | limit | limit4 | icmpQueue | icmpBytes
  | icmpCount | icmpMost | icmpSize | icmpStart | icmpLen | payloadMax | routes4Len | routes6Len | default4 | default6 | now
  | last4Until | last6Until | routes4 | routes6 | wantWake | redirect4Src | redirect4Dst
  | redirect4Tos | redirect4Set | redirect4Gw | redirect4Router | groups4Len | groups6Len | groups4 | groups6 | reports
  | pmtu6 | pathMtuEntries | hasPmtu4 | hasPmtu6 | linkMtu6 | acquiring4 | pmtu4 | reasmMemory | reasmSlots | reasmCount
  | reasmDataMax | reasmHolding | reasmEarliest | deferredAt | ident4 | ident6 | six
  | addressLimits
  deriving DecidableEq, Repr

section Same

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `s'` keeps part `p` of `s`. -/
def Part.Same : Part → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop
  | .config, s, s' => s'.host.config = s.host.config
  | .v4, s, s' => s'.host.v4 = s.host.v4
  | .v4Len, s, s' => s'.host.v4_len = s.host.v4_len
  | .v6, s, s' => s'.host.v6 = s.host.v6
  | .v6Len, s, s' => s'.host.v6_len = s.host.v6_len
  | .last4, s, s' => s'.host.last4 = s.host.last4
  | .last6, s, s' => s'.host.last6 = s.host.last6
  | .limit, s, s' => s'.host.limit = s.host.limit
  | .limit4, s, s' => s'.host.limit4 = s.host.limit4
  | .icmpQueue, s, s' => s'.host.icmp.queue = s.host.icmp.queue
  | .icmpBytes, s, s' => s'.host.icmp.bytes = s.host.icmp.bytes
  | .icmpCount, s, s' => s'.host.icmp.count = s.host.icmp.count
  | .icmpMost, s, s' => s'.host.icmp.most = s.host.icmp.most
  | .icmpSize, s, s' => s'.host.icmp.size = s.host.icmp.size
  | .icmpStart, s, s' => s'.host.icmp.start = s.host.icmp.start
  | .icmpLen, s, s' => s'.host.icmp.len = s.host.icmp.len
  | .payloadMax, s, s' => s'.host.payload_max = s.host.payload_max
  | .routes4Len, s, s' => s'.host.routes4_len = s.host.routes4_len
  | .routes6Len, s, s' => s'.host.routes6_len = s.host.routes6_len
  | .default4, s, s' => s'.host.default4 = s.host.default4
  | .default6, s, s' => s'.host.default6 = s.host.default6
  | .now, s, s' => s'.host.now = s.host.now
  | .last4Until, s, s' => s'.host.last4_until = s.host.last4_until
  | .last6Until, s, s' => s'.host.last6_until = s.host.last6_until
  | .routes4, s, s' => s'.host.routes4 = s.host.routes4
  | .routes6, s, s' => s'.host.routes6 = s.host.routes6
  | .wantWake, s, s' => s'.host.want_wake = s.host.want_wake
  | .redirect4Src, s, s' => s'.host.redirect4_src = s.host.redirect4_src
  | .redirect4Dst, s, s' => s'.host.redirect4_dst = s.host.redirect4_dst
  | .redirect4Tos, s, s' => s'.host.redirect4_tos = s.host.redirect4_tos
  | .redirect4Set, s, s' => s'.host.redirect4_set = s.host.redirect4_set
  | .redirect4Gw, s, s' => s'.host.redirect4_gw = s.host.redirect4_gw
  | .redirect4Router, s, s' => s'.host.redirect4_router = s.host.redirect4_router
  | .groups4Len, s, s' => s'.host.groups4_len = s.host.groups4_len
  | .groups6Len, s, s' => s'.host.groups6_len = s.host.groups6_len
  | .groups4, s, s' => s'.host.groups4 = s.host.groups4
  | .groups6, s, s' => s'.host.groups6 = s.host.groups6
  | .reports, s, s' => s'.host.reports = s.host.reports
  | .pmtu6, s, s' => s'.host.pmtu6 = s.host.pmtu6
  | .pathMtuEntries, s, s' => s'.host.path_mtu_entries = s.host.path_mtu_entries
  | .hasPmtu4, s, s' => s'.host.has_pmtu4 = s.host.has_pmtu4
  | .hasPmtu6, s, s' => s'.host.has_pmtu6 = s.host.has_pmtu6
  | .linkMtu6, s, s' => s'.host.link_mtu6 = s.host.link_mtu6
  | .acquiring4, s, s' => s'.host.acquiring4 = s.host.acquiring4
  | .pmtu4, s, s' => s'.host.pmtu4 = s.host.pmtu4
  | .reasmMemory, s, s' => s'.reasm.memory = s.reasm.memory
  | .reasmSlots, s, s' => s'.reasm.slots = s.reasm.slots
  | .reasmCount, s, s' => s'.reasm.count = s.reasm.count
  | .reasmDataMax, s, s' => s'.reasm.data_max = s.reasm.data_max
  | .reasmHolding, s, s' => s'.reasm.holding = s.reasm.holding
  | .reasmEarliest, s, s' => s'.reasm.earliest = s.reasm.earliest
  | .ident4, s, s' => s'.host.ident4 = s.host.ident4
  | .ident6, s, s' => s'.host.ident6 = s.host.ident6
  | .deferredAt, s, s' => s'.deferred_at = s.deferred_at
  | .six, s, s' => s'.host.six = s.host.six
  | .addressLimits, s, s' => s'.host.address_limits = s.host.address_limits

/-- Every part in `ps` is kept from `s` to `s'`. -/
def IpAgree (ps : List Part) (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ∀ p ∈ ps, p.Same s s'

/-- Two ICMP rings with the same fields are equal. -/
theorem icmp_ext {a b : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (e0 : a.queue = b.queue) (e1 : a.bytes = b.bytes) (e2 : a.count = b.count)
    (e3 : a.most = b.most) (e4 : a.size = b.size) (e5 : a.start = b.start) (e6 : a.len = b.len) : a = b := by
  cases a; cases b
  simp only at e0 e1 e2 e3 e4 e5 e6
  subst e0 e1 e2 e3 e4 e5 e6; rfl

/-- Two reassembly tables with the same fields are equal. -/
theorem reasm_ext {a b : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (e0 : a.memory = b.memory) (e1 : a.slots = b.slots) (e2 : a.count = b.count)
    (e3 : a.data_max = b.data_max) (e4 : a.holding = b.holding) (e5 : a.earliest = b.earliest) :
    a = b := by
  cases a; cases b
  simp only at e0 e1 e2 e3 e4 e5
  subst e0 e1 e2 e3 e4 e5; rfl

end Same

end IpRecord
