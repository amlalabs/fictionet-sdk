import IpLayer.Top.Inv.CfgFrame
import IpLayer.Lemmas.Setters.HostCfg
import IpLayer.Lemmas.ConfigValid

/-! # The setter calls on IP's invariant

`Ip.set_loopback` and `Ip.set_reassembly_timeout_ms` change only IP's configuration. Each takes
`rfc/ip`'s host by the same call (`Ev.setLoopback`, `Ev.setReassemblyTimeout`) and keeps `IpInv`
for the configuration the call leaves: the new setting when the call is taken, the old one when
`Ip.set_reassembly_timeout_ms` refuses a time-out outside `reassemblyTimeoutOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame IpLayerSetters

set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP's invariant holds after its loopback and reassembly time-out settings change to `b` and a
time-out `ms` that `reassemblyTimeoutOk` takes, against the records with the same two settings. -/
theorem ipInv_setHost (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (b : Bool) (ms : U64)
    (taken : RfcFormIpReading.reassemblyTimeoutOk ms.val = true) (l : Bool) (t : Nat)
    (hl : l = b) (ht : t = ms.val) :
    IpInv mem { c with loopback := b, reassembly_timeout_ms := ms } e4 e6 g4 g6
      { s with host := { s.host with config := { c with loopback := b, reassembly_timeout_ms := ms } } }
      { q with loopback := l, timeout4 := t } := by
  have bounds : 0 < ms.val ∧ ms.val ≤ U64.max / 2 := of_decide_eq_true taken
  have ok0 := hinv.cfgOk
  have ok1 : ConfigOk { c with loopback := b, reassembly_timeout_ms := ms } e4 e6 g4 g6 :=
    { mtu_ge := ok0.mtu_ge, mtu_le := ok0.mtu_le, hop_limit_pos := ok0.hop_limit_pos,
      reassembly_timeout_pos := bounds.1, addrs4_ok := ok0.addrs4_ok, addrs6_ok := ok0.addrs6_ok,
      groups4_ok := ok0.groups4_ok, groups6_ok := ok0.groups6_ok }
  have reasm1 := reasmInv_setHost mem c b ms e4 e6 g4 g6 hinv.reasm
  obtain rfl := hinv.cfgEq
  refine inv_frame_cfg hinv [.config] [.loopback, .timeout4] (by ip_frame_same) (by ip_frame_same) ?_
  ip_frame_rest
  case base.cfgOk => exact ok1
  case base.ident4Key => exact hinv.ident4Key
  case base.loopback => exact hl
  case base.gateway4 => exact hinv.gateway4
  case base.redirStands => exact fun set => { hinv.redirStands set with }
  case base.timeout4 => exact ht
  case base.timeoutHalf => exact bounds.2
  case base.pmax =>
    exact
      { payload4 := hinv.pmax.payload4
        payload6 := hinv.pmax.payload6
        mtu6_eq := hinv.pmax.mtu6_eq
        mtu6_floor := hinv.pmax.mtu6_floor
        mtu6_le := hinv.pmax.mtu6_le }
  case base.reasm => exact reasm1
  case base.reasmV4Ok => exact v4Expirable_of_reasmInv mem _ e4 e6 g4 g6 ok1 reasm1
  case base.owedOk =>
    exact ⟨hinv.owedOk.wire, fun f there => legal_hostOf.mp (hinv.owedOk.legal f there), fun f there =>
        (owedFrameOk_setHost _ b ms e4 e6 g4 g6 _ f).2 (hinv.owedOk.ready f there)⟩
  case base.sixFit =>
    exact
      { valid := hinv.sixFit.valid
        limit := hinv.sixFit.limit
        arena := hinv.sixFit.arena
        mtu := hinv.sixFit.mtu }
  case base.addr6 => exact hinv.addr6
  case base.last4 => exact hinv.last4
  case base.redirGateway => exact hinv.redirGateway
  case base.last6 => exact hinv.last6
  case base.paths => exact hinv.paths
  case base.anyIp => exact hinv.anyIp
  case base.expiry6Min => exact hinv.expiry6Min
  case base.expiry4Min => exact hinv.expiry4Min
  case base.dataRoom => exact hinv.dataRoom
  case base.pmtu => exact hinv.pmtu
  case base.pmtu4 => exact hinv.pmtu4
  case base.six => exact hinv.six

/-- What `Ip.set_loopback` gives, and the formal host's step by the same call. -/
structure SetLoopbackPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (loopback : Bool)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  set_eq : Ip.set_loopback mem s loopback = ok s'
  ident4_eq : s'.host.ident4 = s.host.ident4
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.setLoopback loopback) q'
  inv : IpInv mem { c with loopback } e4 e6 g4 g6 s' q'

/-- `Ip.set_loopback` takes the formal host's `setLoopback` step and keeps the invariant for the
configuration with the new setting. -/
theorem set_loopback_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (loopback : Bool) :
    ∃ s' q', SetLoopbackPost mem c e4 e6 g4 g6 s q loopback s' q' := by
  have kept : RfcFormIpReading.reassemblyTimeoutOk c.reassembly_timeout_ms.val = true :=
    decide_eq_true ⟨hinv.cfgOk.reassembly_timeout_pos, hinv.timeoutHalf⟩
  have inv := ipInv_setHost mem hinv loopback c.reassembly_timeout_ms kept loopback q.timeout4 rfl
    hinv.timeout4
  obtain rfl := hinv.cfgEq
  exact ⟨_, _, { set_eq := rfl, ident4_eq := rfl, step := rfl, inv := inv }⟩

/-- What `Ip.set_reassembly_timeout_ms` gives, and the formal host's step by the same call: the
call is taken exactly when `reassemblyTimeoutOk` takes the time-out, and then the new time-out is
the configuration's; a refused call changes nothing. -/
structure SetReassemblyTimeoutPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (ms : U64) (accepted : Bool)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  set_eq : Ip.set_reassembly_timeout_ms mem s ms = ok (accepted, s')
  accepted_eq : accepted = RfcFormIpReading.reassemblyTimeoutOk ms.val
  ident4_eq : s'.host.ident4 = s.host.ident4
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.setReassemblyTimeout ms.val accepted) q'
  inv : IpInv mem (if accepted then { c with reassembly_timeout_ms := ms } else c) e4 e6 g4 g6 s' q'

/-- `Ip.set_reassembly_timeout_ms` takes the formal host's `setReassemblyTimeout` step, accepted
or refused as `reassemblyTimeoutOk` says, and keeps the invariant for the configuration it
leaves. -/
theorem set_reassembly_timeout_ms_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (ms : U64) :
    ∃ accepted s' q', SetReassemblyTimeoutPost mem c e4 e6 g4 g6 s q ms accepted s' q' := by
  by_cases taken : RfcFormIpReading.reassemblyTimeoutOk ms.val = true
  · have inv := ipInv_setHost mem hinv c.loopback ms taken q.loopback ms.val hinv.loopback rfl
    obtain rfl := hinv.cfgEq
    refine ⟨true, _, _, { set_eq := ?_, accepted_eq := taken.symm, ident4_eq := by rfl, step := ?_, inv := inv }⟩
    · unfold Ip.set_reassembly_timeout_ms
      have hc : decide (0 < ms.val ∧ ms.val ≤ U64.max / 2) = true := taken
      simp only [IpLayerConfigValid.reassembly_timeout_valid_eq, bind_ok, hc, ↓reduceIte]
    · exact ⟨taken.symm, Or.inl ⟨taken, rfl⟩⟩
  · have refused : RfcFormIpReading.reassemblyTimeoutOk ms.val = false := by simpa using taken
    refine ⟨false, s, q, { set_eq := ?_, accepted_eq := refused.symm, ident4_eq := rfl, step := ?_, inv := hinv }⟩
    · unfold Ip.set_reassembly_timeout_ms
      have hc : decide (0 < ms.val ∧ ms.val ≤ U64.max / 2) = false := refused
      simp only [IpLayerConfigValid.reassembly_timeout_valid_eq, bind_ok, hc, Bool.false_eq_true,
        ↓reduceIte]
    · exact ⟨refused.symm, Or.inr ⟨refused, rfl⟩⟩

end IpLayerSend
