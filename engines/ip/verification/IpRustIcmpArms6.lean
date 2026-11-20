import IpRustDispatch6
import IpRustIcmpArms4
import IpRustIcmpArms4b

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

section IcmpArms6

variable {B : Type} (bytes : B → List U8)

/-- An IPv6 user reply has only the user delivery action. -/
theorem icmpAction_user6 {cfg : IpSpec.Config} {m : IpSpec.Machine}
    {c : IpSpec.Control} {effect : IpSpec.IcmpEffect} (family : c.ipv6 = true)
    (kind : byteAt c.bytes 0 = 129) (action : IpSpec.IcmpAction cfg m c effect) :
    effect = { output := [.icmpUser c (.v6 (IpSpec.icmp6Message c.bytes))] } := by
  cases action <;> simp_all [IpSpec.icmp6Message]

/-- Draining one IPv6 user reply emits its control and decoded message. -/
theorem drain_user6 {cfg : IpSpec.Config} {m after : IpSpec.Machine}
    {c : IpSpec.Control} (controls : m.controls = []) (errors : m.errors = [])
    (family : c.ipv6 = true) (kind : byteAt c.bytes 0 = 129)
    (drain : IpSpec.IcmpDrain cfg { m with controls := [c] } after) :
    after = m.emit (.icmpUser c (.v6 (IpSpec.icmp6Message c.bytes))) := by
  cases drain with
  | done _ head => simp at head
  | error _ _ _ _ _ head => simp [errors] at head
  | control _ _ c' rest effect head action tail =>
    simp only [List.cons.injEq] at head
    obtain ⟨rfl, rfl⟩ := head
    have effectEq := icmpAction_user6 family kind action
    subst effect
    have applied :
        (IpSpec.IcmpEffect.apply
          { output := [.icmpUser c (.v6 (IpSpec.icmp6Message c.bytes))] }
          { m with controls := [] }) =
        m.emit (.icmpUser c (.v6 (IpSpec.icmp6Message c.bytes))) := by
      simp [IpSpec.IcmpEffect.apply, IpSpec.Machine.emit, ← controls]
    rw [applied] at tail
    exact drain_idle (by simpa [IpSpec.Machine.emit] using controls)
      (by simpa [IpSpec.Machine.emit] using errors) tail

/-- A valid IPv6 control outside Neighbor Discovery reaches `icmp6`. -/
theorem control6_valid {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft}
    (s : engine.Ip B Q S F H) (c : engine.Control B) (cin : ControlIn bytes c)
    (src dst : U128) (source : c.source = .V6 src) (destination : c.destination = .V6 dst)
    (released : receive6.Released S) (sl : Slice U8) (k : U8)
    (hsl : types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes = ok sl)
    (sv : octets sl.val = held bytes c.bytes) (hk : wire.byte_at sl 0#usize = ok k)
    (kv : k.val = byteAt (held bytes c.bytes) 0)
    (nd : ¬ (133 ≤ k.val ∧ k.val ≤ 137)) (valid : IpSpec.ValidIcmp (control bytes c)) :
    receive6.Ip.control6 inst s c src dst released =
      receive6.Ip.icmp6 inst s c k released := by
  obtain ⟨n, hn, nv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes cin.2
  obtain ⟨checked, hchecked, iff⟩ := icmp_checksum6_spec sl src dst
  have good : checked = true := by
    apply iff.mpr
    have checksum := valid.1
    change FictionetSpec.Ip.ChecksumVerifies
      (a16 src ++ a16 dst ++ FictionetSpec.Ip.natBytes 4 sl.val.length ++
        [0, 0, 0, 58] ++ octets sl.val)
    have cv : (control bytes c).checksumBytes =
        a16 src ++ a16 dst ++ FictionetSpec.Ip.natBytes 4 (held bytes c.bytes).length ++
          [0, 0, 0, 58] ++ held bytes c.bytes := by
      simp only [IpSpec.Control.checksumBytes, control, source, destination, isV6, addr, ↓reduceIte]
    change FictionetSpec.Ip.ChecksumVerifies (control bytes c).checksumBytes at checksum
    rw [cv, ← sv, octets_length] at checksum
    exact checksum
  have nd' : ((k >= 133#u8) && (k <= 137#u8)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv] at h
    exact nd h
  have tests : ((n >= 8#u64) && decide (k.val < 128 ∨ k.val = 128 ∨ k.val = 129 ∨
      k.val = 130 ∨ k.val = 131 ∨ k.val = 132 ∨ k.val = 143)) = true := by
    have long := valid.2.1
    have known := valid.2.2
    simp only [control, source, isV6, ↓reduceIte] at known
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, nv, kv]
    exact ⟨long, known⟩
  simp only [receive6.Ip.control6, hsl, hk, bind_ok, nd', Bool.false_eq_true, ↓reduceIte,
    hn, known_icmp6_spec, tests, hchecked, good]

/-- A bounded IPv6 packet leaves room for a control and two copies of its payload. -/
theorem control6_storage_bound (packet : B) (at_ : receive6.Walking) (position : Usize)
    (src dst : U128) (hop : U8) (spec : Option fictionet_core.net.header.Address)
    (hin : ControlIn bytes (builtControl6 packet at_ position src dst hop spec))
    (bounded : at_.limit.val ≤ 2 ^ 32 + 39) :
    (control bytes (builtControl6 packet at_ position src dst hop spec)).storage +
      2 * (held bytes (builtControl6 packet at_ position src dst hop spec).bytes).length + 1 <
        2 ^ 64 := by
  have sa : IpSpec.storageAddress (optAddr spec) ≤ 16 := by
    cases spec with
    | none => simp [optAddr, IpSpec.storageAddress]
    | some a => cases a <;> simp [optAddr, addr, IpSpec.storageAddress, length_a4, length_a16]
  have hh := held_length bytes _ hin.1
  have hb := held_length bytes _ hin.2
  have upper := hin.2.1
  simp only [control_storage_eq, builtControl6, addr, length_a16] at hh hb upper ⊢
  simp only [hh, hb, show (0#usize).val = 0 from rfl, Nat.sub_zero]
  omega

/-- RFC 4443 4.2, `IcmpAction.user6`: an Echo Reply goes to the ICMP user
interface exactly when the output fits. -/
theorem dispatch6_user6 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (kind : byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 = 129)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec)) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  let c := builtControl6 cloned at_ position src dst hop spec
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  have cb : held bytes c.bytes = FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val) := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (held bytes c.bytes) 0 := by simpa [pv] using kv
  have ke : k = 129#u8 := UScalar.eq_of_val_eq (by rw [kval, cb, kind]; rfl)
  have nd : ¬ (133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ≤ 137) := by omega
  have front := control6_valid bytes s c hin src dst rfl rfl released payload k hpayload pv hk
    kval (by rw [kval, cb]; exact nd) (by rw [view]; exact valid _)
  obtain ⟨row, inner, fr⟩ := (released_small bytes inst s m m1 rel released rs small).2.2
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have mb : (message true (held bytes c.bytes)).storage ≤ (held bytes c.bytes).length := by
    rw [message_storage]; split_ifs <;> omega
  have size : (output bytes (.IcmpUser c)).storage + 1 < 2 ^ 64 := by
    have total := control6_storage_bound bytes cloned at_ position src dst hop spec hin inp.bounded
    change (control bytes c).storage + 2 * (held bytes c.bytes).length + 1 < 2 ^ 64 at total
    change (control bytes c).storage + (message true (held bytes c.bytes)).storage + 1 < 2 ^ 64
    omega
  obtain ⟨charge, charged, cv⟩ := output_charge bytes laws (.IcmpUser c) hin (by omega)
  obtain ⟨r, s', run, cfg, hs, out⟩ := emit_released_spec bytes inst s m m1 rel released rs
    small (.IcmpUser c) charge charged cv (by omega) hin (fun _ => by trivial)
  have outputView : output bytes (.IcmpUser c) =
      .icmpUser (IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val at_.fragmented
        (optAddr spec)) (.v6 (IpSpec.icmp6Message
          (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
            (at_.limit.val - position.val)))) := by
    change IpSpec.Output.icmpUser (control bytes c)
      (.v6 (IpSpec.icmp6Message (held bytes c.bytes))) = _
    rw [show control bytes c = _ from view, cb]
  have mine := IpSpec.Dispatch6.icmp (cfg := conf s.config Q S F H)
    (p := octets (bytes packet)) (limit := at_.limit.val) (position := position.val)
    (fragmented := at_.fragmented) (linkGroup := at_.group) m1 (optAddr spec) icmp nd specific
    (valid (optAddr spec))
  have idle : IpSpec.IcmpDrain (conf s.config Q S F H)
      { m1 with controls := [IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val
        at_.fragmented (optAddr spec)] } (m1.emit (output bytes (.IcmpUser c))) := by
    rw [outputView]
    refine .control _ _ _ [] _ rfl (.user6 rfl kind) ?_
    simpa [IpSpec.IcmpEffect.apply, IpSpec.Machine.emit, ← rel1.controls, outputView,
      IpSpec.control6] using
      (IpSpec.IcmpDrain.done (cfg := conf s.config Q S F H)
        (m1.emit (output bytes (.IcmpUser c)))
        (by simpa [IpSpec.Machine.emit] using rel1.controls)
        (by simpa [IpSpec.Machine.emit] using rel1.errors))
  refine ⟨r, s', ?_, cfg, hs, ?_⟩
  · have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    rw [front, ke]
    exact run
  · cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, by simpa [rel1.controls] using mine, idle, out⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      refine ⟨out.1, ⟨_, _, by simpa [rel1.controls] using mine, idle⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | ipsec _ security => omega
      | upper _ other => exact other.1 icmp
      | neighbor _ _ nk => exact nd nk
      | neighborBad _ _ nk => exact nd nk
      | icmpBad spec' _ _ _ bad => exact bad (valid spec')
      | icmp spec' _ _ specific' _ =>
        have endState := drain_user6 rel1.controls rel1.errors rfl kind
          (by simpa [rel1.controls] using drain)
        rw [endState] at fit
        apply out.2
        rw [outputView]
        refine (emit_fits_iff ?_).mpr fit
        simp only [IpSpec.Output.storage]
        rw [control6_choice rel.valid specific specific']
        rfl

/-- Multicast Listener controls have only the service delivery action. -/
theorem icmpAction_service6 {cfg : IpSpec.Config} {m : IpSpec.Machine}
    {c : IpSpec.Control} {effect : IpSpec.IcmpEffect} (family : c.ipv6 = true)
    (kind : byteAt c.bytes 0 = 130 ∨ byteAt c.bytes 0 = 131 ∨
      byteAt c.bytes 0 = 132 ∨ byteAt c.bytes 0 = 143)
    (action : IpSpec.IcmpAction cfg m c effect) : effect = { output := [.icmp c] } := by
  rcases kind with kind | kind | kind | kind <;>
    cases action <;> simp_all [IpSpec.icmp6Message]

/-- Draining one Multicast Listener control emits it to the service. -/
theorem drain_service6 {cfg : IpSpec.Config} {m after : IpSpec.Machine}
    {c : IpSpec.Control} (controls : m.controls = []) (errors : m.errors = [])
    (family : c.ipv6 = true)
    (kind : byteAt c.bytes 0 = 130 ∨ byteAt c.bytes 0 = 131 ∨
      byteAt c.bytes 0 = 132 ∨ byteAt c.bytes 0 = 143)
    (drain : IpSpec.IcmpDrain cfg { m with controls := [c] } after) :
    after = m.emit (.icmp c) := by
  cases drain with
  | done _ head => simp at head
  | error _ _ _ _ _ head => simp [errors] at head
  | control _ _ c' rest effect head action tail =>
    simp only [List.cons.injEq] at head
    obtain ⟨rfl, rfl⟩ := head
    have effectEq := icmpAction_service6 family kind action
    subst effect
    have applied : (IpSpec.IcmpEffect.apply { output := [.icmp c] }
        { m with controls := [] }) = m.emit (.icmp c) := by
      simp [IpSpec.IcmpEffect.apply, IpSpec.Machine.emit, ← controls]
    rw [applied] at tail
    exact drain_idle (by simpa [IpSpec.Machine.emit] using controls)
      (by simpa [IpSpec.Machine.emit] using errors) tail

/-- RFC 3810 and RFC 2710, `IcmpAction.service6`: Multicast Listener
messages go to their service exactly when the output fits. -/
theorem dispatch6_service6 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (kind : byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 = 130 ∨
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 = 131 ∨
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 = 132 ∨
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 = 143)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec)) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  let c := builtControl6 cloned at_ position src dst hop spec
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  have cb : held bytes c.bytes = FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val) := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (held bytes c.bytes) 0 := by simpa [pv] using kv
  have kinds : k.val = 130 ∨ k.val = 131 ∨ k.val = 132 ∨ k.val = 143 := by
    rw [kval, cb]; exact kind
  have nd : ¬ (133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ≤ 137) := by omega
  have front := control6_valid bytes s c hin src dst rfl rfl released payload k hpayload pv hk
    kval (by rw [kval, cb]; exact nd) (by rw [view]; exact valid _)
  obtain ⟨row, inner, fr⟩ := (released_small bytes inst s m m1 rel released rs small).2.2
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  change (control bytes c).storage + 1 < 2 ^ 64 at bound
  obtain ⟨charge, charged, cv⟩ := output_charge bytes laws (.Icmp c) hin (by
    change (control bytes c).storage < 2 ^ 64; omega)
  obtain ⟨r, s', run, cfg, hs, out⟩ := emit_released_spec bytes inst s m m1 rel released rs
    small (.Icmp c) charge charged cv (by simpa only [cv, output, IpSpec.Output.storage] using bound) hin
    (fun _ => by trivial)
  have outputView : output bytes (.Icmp c) = .icmp
      (IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val at_.fragmented
        (optAddr spec)) := by
    change IpSpec.Output.icmp (control bytes c) = _
    rw [show control bytes c = _ from view]
  have mine := IpSpec.Dispatch6.icmp (cfg := conf s.config Q S F H)
    (p := octets (bytes packet)) (limit := at_.limit.val) (position := position.val)
    (fragmented := at_.fragmented) (linkGroup := at_.group) m1 (optAddr spec) icmp nd specific
    (valid (optAddr spec))
  have idle : IpSpec.IcmpDrain (conf s.config Q S F H)
      { m1 with controls := [IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val
        at_.fragmented (optAddr spec)] } (m1.emit (output bytes (.Icmp c))) := by
    rw [outputView]
    refine .control _ _ _ [] _ rfl (.service6 rfl kind) ?_
    simpa [IpSpec.IcmpEffect.apply, IpSpec.Machine.emit, ← rel1.controls, outputView] using
      (IpSpec.IcmpDrain.done (cfg := conf s.config Q S F H)
        (m1.emit (output bytes (.Icmp c)))
        (by simpa [IpSpec.Machine.emit] using rel1.controls)
        (by simpa [IpSpec.Machine.emit] using rel1.errors))
  refine ⟨r, s', ?_, cfg, hs, ?_⟩
  · have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    rw [front]
    have no128 : k ≠ 128#u8 := by intro h; rw [h] at kinds; simp at kinds
    have no129 : k ≠ 129#u8 := by intro h; rw [h] at kinds; simp at kinds
    have high : ¬ k < 128#u8 := by change ¬ k.val < 128; omega
    simpa only [receive6.Ip.icmp6, no128, no129, high, ↓reduceIte] using run
  · cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, by simpa [rel1.controls] using mine, idle, out⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      refine ⟨out.1, ⟨_, _, by simpa [rel1.controls] using mine, idle⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | ipsec _ security => omega
      | upper _ other => exact other.1 icmp
      | neighbor _ _ nk => exact nd nk
      | neighborBad _ _ nk => exact nd nk
      | icmpBad spec' _ _ _ bad => exact bad (valid spec')
      | icmp spec' _ _ specific' _ =>
        have endState := drain_service6 rel1.controls rel1.errors rfl kind
          (by simpa [rel1.controls] using drain)
        rw [endState] at fit
        apply out.2
        rw [outputView]
        refine (emit_fits_iff ?_).mpr fit
        exact control6_choice rel.valid specific specific'

/-- The received ICMPv6 errors `transport_error` takes from `icmp6`: every
error type (below 128, RFC 4443 2.1) except Packet Too Big with Path MTU
Discovery on (that one is `too_big6`'s, RFC 8201 4). -/
def Error6Kind (cfg : IpSpec.Config) (b : List UInt8) : Prop :=
  byteAt b 0 < 128 ∧ ¬ (byteAt b 0 = 2 ∧ cfg.discover6 = true)

/-- The transport report of a received IPv6 error. -/
def errorOutput6 (c : IpSpec.Control) : List IpSpec.Output :=
  match IpSpec.quotedProtocol6 (IpSpec.errorQuote c) with
  | none => []
  | some (p, pos) => [.transportError ⟨c, p, (IpSpec.errorQuote c).take pos,
      (IpSpec.errorQuote c).drop pos, .v6 (IpSpec.icmp6Message c.bytes)⟩]

/-- Only Packet Too Big with discovery enabled changes an IPv6 estimate. -/
theorem receivedPmtu_error6 {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (family : c.ipv6 = true) (kind : Error6Kind cfg c.bytes) :
    IpSpec.receivedPmtu cfg m c = m.pathMtu := by
  unfold IpSpec.receivedPmtu
  simp only [family, ↓reduceIte]
  by_cases big : byteAt c.bytes 0 = 2
  · have off : cfg.discover6 = false := by
      cases h : cfg.discover6
      · rfl
      · exact absurd ⟨big, h⟩ kind.2
    simp [off]
  · simp [big]

/-- Processing an ordinary received IPv6 error only appends its transport report. -/
theorem error6_apply {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (family : c.ipv6 = true) (kind : Error6Kind cfg c.bytes)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    (IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } =
      { m with received := m.received ++ errorOutput6 c } := by
  have pm : IpSpec.receivedPmtu cfg { m with controls := [c] } c = m.pathMtu :=
    receivedPmtu_error6 family kind
  have ordinary : (c.ipv6 && cfg.discover6 && (byteAt c.bytes 0 == 2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact kind.2 ⟨h.2, h.1.2⟩
  unfold IpSpec.reportReceived IpSpec.IcmpEffect.apply
  rw [ordinary]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pm, family]
  have none_ : (m.pathMtu.filter (fun e => decide (e.mtu <
      (({ m with controls := [c] } : IpSpec.Machine).knownMtu e.ipv6 e.source e.destination
        e.tos).getD (if e.ipv6 = true then cfg.mtu6 else cfg.mtu4)))) = [] :=
    no_changes (m := m) _ one normal
  rw [none_]
  cases m
  simp only at controls
  subst controls
  simp only [List.map_nil, List.nil_append, List.append_nil, Option.getD_some, Option.getD_none,
    errorOutput6]
  rfl

/-- An error's ICMP action is the received transport report. -/
theorem icmpAction_error6 {cfg : IpSpec.Config} {m : IpSpec.Machine}
    {c : IpSpec.Control} {effect : IpSpec.IcmpEffect} (family : c.ipv6 = true)
    (kind : byteAt c.bytes 0 < 128) (action : IpSpec.IcmpAction cfg m c effect) :
    effect = IpSpec.reportReceived cfg m c := by
  cases action <;> simp_all [IpSpec.icmp6Message]
  all_goals first | omega | (split at * <;> simp_all)

/-- Draining one ordinary IPv6 error appends exactly its transport report. -/
theorem drain_error6 {cfg : IpSpec.Config} {m after : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (errors : m.errors = []) (family : c.ipv6 = true)
    (kind : Error6Kind cfg c.bytes)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    IpSpec.IcmpDrain cfg { m with controls := [c] } after ↔
      after = { m with received := m.received ++ errorOutput6 c } := by
  constructor
  · intro drain
    cases drain with
    | done _ head => simp at head
    | error _ _ _ _ _ head => simp [errors] at head
    | control _ _ c' rest effect head action tail =>
      simp only [List.cons.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      have effectEq := icmpAction_error6 family kind.1 action
      subst effectEq
      rw [error6_apply controls family kind one normal] at tail
      exact drain_idle controls errors tail
  · rintro rfl
    refine .control _ _ c [] _ rfl (.error6 family kind.1) ?_
    rw [error6_apply controls family kind one normal]
    exact .done _ controls errors

/-- A quoted header walk starting inside the quote finishes inside it. -/
theorem quotedUpper_bound (p : List UInt8) (fuel nh pos protocol stop : Nat)
    (inside : pos ≤ p.length)
    (parsed : IpSpec.quotedUpper fuel p nh pos = some (protocol, stop)) : stop ≤ p.length := by
  induction fuel generalizing nh pos with
  | zero => simp [IpSpec.quotedUpper] at parsed
  | succ fuel ih =>
    simp only [IpSpec.quotedUpper] at parsed
    repeat' first
      | contradiction
      | exact ih _ _ (by omega) parsed
      | (cases parsed; exact inside)
      | split at parsed

/-- The received IPv6 error quote is parsed without changing its octets. -/
theorem transport_error_of6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (c : engine.Control B) (cin : ControlIn bytes c)
    (v6 : isV6 c.source = true) (long : 8 ≤ (held bytes c.bytes).length) :
    ∃ o, receive.Ip.transport_error_of inst s c true = ok o ∧
      match IpSpec.quotedProtocol6 ((held bytes c.bytes).drop 8) with
      | none => o = none
      | some (p, pos) => ∃ e, o = some (.TransportError e) ∧
          OutputIn bytes (.TransportError e) ∧
          output bytes (.TransportError e) =
            .transportError ⟨control bytes c, p, ((held bytes c.bytes).drop 8).take pos,
              ((held bytes c.bytes).drop 8).drop pos,
              .v6 (IpSpec.icmp6Message (held bytes c.bytes))⟩ := by
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws c.bytes cin.2
  have slen : sl.val.length = (held bytes c.bytes).length := by
    rw [← slv, octets_length]
  have not8 : ¬ Slice.len sl < 8#usize := by
    intro h
    have : sl.val.length < 8 := h
    omega
  obtain ⟨q, hq, hqv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 8#usize } sl
      (by simp [Slice.length]; omega))
  have qv : octets q.val = (held bytes c.bytes).drop 8 := by
    rw [hqv.1, ← slv]
    simp [octets, List.map_drop]
  have qlen : q.val.length = ((held bytes c.bytes).drop 8).length := by
    rw [← octets_length, qv]
  obtain ⟨b0, hb0, b0v⟩ := byte_at_spec q 0#usize
  obtain ⟨ver, hver, verv⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  have vv : ver.val = byteAt ((held bytes c.bytes).drop 8) 0 / 16 := by
    rw [verv.1, Nat.shiftRight_eq_div_pow, b0v, qv]
    rfl
  have cond : (40#usize ≤ Slice.len q ∧ ver = 6#u8) ↔
      (40 ≤ ((held bytes c.bytes).drop 8).length ∧
        byteAt ((held bytes c.bytes).drop 8) 0 / 16 = 6) := by
    rw [UScalar.le_equiv, u_eq, vv]
    change (40 ≤ q.val.length ∧ _) ↔ _
    rw [qlen]
    rfl
  obtain ⟨parsed, hp, pview⟩ : ∃ parsed : Option (U8 × Usize),
      (if (40#usize ≤ Slice.len q ∧ ver = 6#u8) then do
        let first ← wire.byte_at q 6#usize
        receive.quoted_upper q first 40#usize
      else ok none) = ok parsed ∧
      parsed.map (fun x => (x.1.val, x.2.val)) =
        IpSpec.quotedProtocol6 ((held bytes c.bytes).drop 8) := by
    by_cases good : 40#usize ≤ Slice.len q ∧ ver = 6#u8
    · obtain ⟨first, hf, fv⟩ := byte_at_spec q 6#usize
      obtain ⟨parsed, hp, pv⟩ := quoted_upper_spec q first 40#usize
      refine ⟨parsed, by simp only [good, hf, bind_ok]; exact hp, ?_⟩
      rw [pv]
      unfold IpSpec.quotedProtocol6
      rw [ite_eq_left (cond.mp good), fv, qv]
      simp only [show (6#usize).val = 6 from rfl, show (40#usize).val = 40 from rfl]
      apply quotedUpper_fuel <;> rw [← qlen] <;> have := cond.mp good <;> rw [← qlen] at this <;> omega
    · refine ⟨none, by simp only [good, ↓reduceIte], ?_⟩
      simp only [IpSpec.quotedProtocol6, ite_eq_right (fun h => good (cond.mpr h)), Option.map_none]
  have front : ∀ y, receive.Ip.transport_error_of inst s c true = y ↔
      (do
        let found ← ok parsed
        match found with
        | none => ok none
        | some (protocol, position) =>
          let base ← c.bytes.span.start + 8#usize
          let t ← inst.corecloneCloneInst.clone c.bytes.buf
          let stop ← base + position
          ok (some (engine.Output.TransportError
            { control := c, protocol,
              original_header := { buf := t, span := { start := base, «end» := stop } },
              quoted := { buf := t, span := { c.bytes.span with start := stop } } }))) = y := by
    intro y
    unfold receive.Ip.transport_error_of
    simp only [hsl, bind_ok, not8, ↓reduceIte, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      hq, hb0, hver, ge_iff_le, decide_eq_true_eq, Bool.and_eq_true, hp]
    cases parsed with
    | none => rfl
    | some pair => cases pair; rfl
  cases he : parsed with
  | none =>
    rw [he] at pview
    refine ⟨none, (front _).mpr (by simp [he]), ?_⟩
    rw [← pview]
    rfl
  | some pair =>
    obtain ⟨pr, pos⟩ := pair
    rw [he] at pview
    have posLe : pos.val ≤ ((held bytes c.bytes).drop 8).length := by
      have spec := pview.symm
      unfold IpSpec.quotedProtocol6 at spec
      split at spec
      · exact quotedUpper_bound _ _ _ _ _ _ (by omega) spec
      · contradiction
    have hin := cin.2
    have hlen := held_length bytes c.bytes hin
    have posEnd : pos.val + 8 ≤ (held bytes c.bytes).length := by
      rw [List.length_drop] at posLe
      omega
    obtain ⟨base, hbase, basev⟩ := ok_of_spec
      (Usize.add_spec (x := c.bytes.span.start) (y := 8#usize) (by scalar_tac))
    have basev' : base.val = c.bytes.span.start.val + 8 := by rw [basev]; rfl
    obtain ⟨t, ht, htv⟩ := laws.clone c.bytes.buf
    obtain ⟨stop, hstop, stopv⟩ := ok_of_spec
      (Usize.add_spec (x := base) (y := pos) (by scalar_tac))
    have stopv' : stop.val = c.bytes.span.start.val + 8 + pos.val := by rw [stopv, basev']
    refine ⟨some (.TransportError
      { control := c, protocol := pr,
        original_header := { buf := t, span := { start := base, «end» := stop } },
        quoted := { buf := t, span := { c.bytes.span with start := stop } } }),
      (front _).mpr (by simp only [he, bind_ok, hbase, ht, hstop]), ?_⟩
    rw [← pview]
    have ohIn : HeldIn bytes ({ buf := t, span := { start := base, «end» := stop } } : types.Held B) := by
      refine ⟨by simp only; omega, ?_⟩
      simp only [htv]
      have := hin.2
      omega
    have qIn : HeldIn bytes ({ buf := t, span := { c.bytes.span with start := stop } } : types.Held B) := by
      refine ⟨by simp only; omega, ?_⟩
      simp only [htv]
      exact hin.2
    refine ⟨_, rfl, ⟨cin, ohIn, qIn⟩, ?_⟩
    have oh : held bytes ({ buf := t, span := { start := base, «end» := stop } } : types.Held B) =
        ((held bytes c.bytes).drop 8).take pos.val := by
      rw [held_sub bytes c.bytes t htv base stop (by omega) (by omega), basev', stopv']
      congr 2 <;> omega
    have qq : held bytes ({ buf := t, span := { c.bytes.span with start := stop } } : types.Held B) =
        ((held bytes c.bytes).drop 8).drop pos.val := by
      rw [held_sub bytes c.bytes t htv stop c.bytes.span.end (by omega) (by omega), stopv',
        List.drop_drop]
      rw [show c.bytes.span.start.val + 8 + pos.val - c.bytes.span.start.val = 8 + pos.val by omega]
      apply List.take_of_length_le
      rw [List.length_drop, hlen]
      omega
    simp only [output, message, v6, ↓reduceIte, oh, qq]

/-- RFC 4443 2.4(a) and 3, `IcmpAction.error6` (`reportReceived`): a
received ICMPv6 error is handed to the quoted transport when its quote names
one, with the released row freed; the engine takes it exactly when that fits. -/
theorem dispatch6_error6 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (kind : Error6Kind (conf s.config Q S F H) (FictionetSpec.Ip.slice (octets (bytes packet))
      position.val (at_.limit.val - position.val)))
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec))
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  let c := builtControl6 cloned at_ position src dst hop spec
  set c6 := IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val at_.fragmented
    (optAddr spec) with hc6
  have c6b : c6.bytes = FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val) := rfl
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  have cb : held bytes c.bytes = c6.bytes := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (held bytes c.bytes) 0 := by simpa [pv] using kv
  have low : k.val < 128 := by rw [kval, cb, c6b]; exact kind.1
  have nd : ¬ (133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ≤ 137) := by have := kind.1; omega
  have front := control6_valid bytes s c hin src dst rfl rfl released payload k hpayload pv hk
    kval (by omega) (by rw [view]; exact valid _)
  obtain ⟨lend, settle, row, inner, fr⟩ := released_small bytes inst s m m1 rel released rs small
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have fcfg := (Freed.of_freedAt freed).config
  have normal1 : ∀ e ∈ m1.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos := by
    rw [frees_pathMtu fr]
    exact normal
  have no128 : k ≠ 128#u8 := by intro h; rw [h] at low; simp at low
  have no129 : k ≠ 129#u8 := by intro h; rw [h] at low; simp at low
  have notBig : (decide (k = 2#u8) && s.config.discover6) = false := by
    apply Bool.eq_false_iff.mpr
    intro both
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both
    obtain ⟨h, d⟩ := both
    apply kind.2
    refine ⟨?_, d⟩
    rw [← c6b, ← cb, ← kval, h]
    rfl
  have runFront : ∀ r t, receive.Ip.transport_error inst s c true row = ok (r, t) →
      receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, t) := by
    intro r t run
    have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    rw [front]
    simp only [receive6.Ip.icmp6, no128, no129, show k < 128#u8 from low, ↓reduceIte]
    simp only [lend, bind_ok, uncurry_apply_pair]
    simp only [notBig, Bool.false_eq_true, ↓reduceIte, inner, bind_ok]
    simp only [run, bind_ok, uncurry_apply_pair, settle]
  have long8 : 8 ≤ (held bytes c.bytes).length := by
    rw [cb, c6b]
    exact (valid (optAddr spec)).2.1
  obtain ⟨o, hte, oSpec⟩ := transport_error_of6_spec bytes laws s1 c hin rfl long8
  have comm := transport_error_freed bytes inst s s1 m m1 rel rel1 row freed c true
  have dr := fun after => drain_error6 (cfg := conf s.config Q S F H) (m := m1) (after := after)
    (c := c6) rel1.controls rel1.errors rfl (by rw [c6b]; exact kind) rel1.onePath normal1
  have mine : IpSpec.Dispatch6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      protocol.val position.val at_.fragmented at_.group m1 { m1 with controls := [c6] } := by
    simpa [rel1.controls] using IpSpec.Dispatch6.icmp (cfg := conf s.config Q S F H)
      (p := octets (bytes packet)) (limit := at_.limit.val) (position := position.val)
      (fragmented := at_.fragmented) (linkGroup := at_.group) m1 (optAddr spec) icmp nd specific
      (valid (optAddr spec))
  cases hq : IpSpec.quotedProtocol6 ((held bytes c.bytes).drop 8) with
  | none =>
    have hn : o = none := by simpa only [hq] using oSpec
    have eo : errorOutput6 c6 = [] := by
      simp only [errorOutput6, IpSpec.errorQuote, ← cb, hq]
    have run : receive.Ip.transport_error inst s c true row = ok (true, s1) := by
      rw [comm]
      simp only [receive.Ip.transport_error, hte, bind_ok, hn,
        free_slot_end bytes inst s1 m1 rel1, fromFreed_ok, ↓reduceIte]
    refine ⟨true, s1, runFront _ _ run, fcfg, (Freed.of_freedAt freed).handles, ?_⟩
    simp only [↓reduceIte]
    refine ⟨_, m1, mine, (dr m1).mpr ?_, ?_, rel1⟩
    · rw [eo, List.append_nil]
    · simpa [fcfg] using rel1.fits
  | some found =>
    obtain ⟨p, pos⟩ := found
    obtain ⟨e, rfl, ein, eout⟩ := (show ∃ e, o = some (.TransportError e) ∧
        OutputIn bytes (.TransportError e) ∧ output bytes (.TransportError e) =
          .transportError ⟨control bytes c, p, ((held bytes c.bytes).drop 8).take pos,
            ((held bytes c.bytes).drop 8).drop pos,
            .v6 (IpSpec.icmp6Message (held bytes c.bytes))⟩ by simpa only [hq] using oSpec)
    rw [view] at eout
    have eo : errorOutput6 c6 = [output bytes (.TransportError e)] := by
      rw [eout]
      simp only [errorOutput6, IpSpec.errorQuote, ← cb, hq]
    have mb : (message true (held bytes c.bytes)).storage ≤ (held bytes c.bytes).length := by
      rw [message_storage]; split_ifs <;> omega
    have size : (output bytes (.TransportError e)).storage + 1 < 2 ^ 64 := by
      have total := control6_storage_bound bytes cloned at_ position src dst hop spec hin inp.bounded
      change (control bytes c).storage + 2 * (held bytes c.bytes).length + 1 < 2 ^ 64 at total
      rw [view] at total
      rw [eout]
      change c6.storage + (((held bytes c.bytes).drop 8).take pos).length +
        (((held bytes c.bytes).drop 8).drop pos).length +
        (message true (held bytes c.bytes)).storage + 1 < 2 ^ 64
      simp only [List.length_take, List.length_drop]
      omega
    obtain ⟨charge, charged, cv⟩ := output_charge bytes laws (.TransportError e) ein (by omega)
    obtain ⟨r, t, run, cfg, hs, out⟩ := emit_spec bytes inst s1 m1 rel1 (.TransportError e)
      charge charged cv (by omega) ein (by trivial)
    have runTE : receive.Ip.transport_error inst s c true row =
        ok (r, if r then t else s) := by
      rw [comm]
      simp only [receive.Ip.transport_error, hte, bind_ok]
      change fromFreed s (engine.Ip.emit inst s1 (.TransportError e)) = _
      rw [run, fromFreed_ok]
    have emitEq : m1.emit (output bytes (.TransportError e)) =
        { m1 with received := m1.received ++ errorOutput6 c6 } := by rw [eo]; rfl
    refine ⟨r, if r then t else s, runFront _ _ runTE, ?_⟩
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      obtain ⟨l, ch, f, v, eq⟩ := Freed.of_freedAt freed
      have handles : HandlesStep s t := by rw [eq] at hs; exact hs
      exact ⟨cfg.trans fcfg, handles, _, _, mine, (dr _).mpr emitEq,
        by simpa [fcfg] using out⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      refine ⟨rfl, HandlesStep.refl s, rfl, ⟨_, _, mine, (dr _).mpr emitEq⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | ipsec _ security => omega
      | upper _ other => exact other.1 icmp
      | neighbor _ _ nk => exact nd nk
      | neighborBad _ _ nk => exact nd nk
      | icmpBad spec' _ _ _ bad => exact bad (valid spec')
      | icmp spec' _ _ specific' _ =>
        set c6' := IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val
          at_.fragmented spec' with hc6'
        have c6b' : c6'.bytes = held bytes c.bytes := cb.symm
        have endState := (drain_error6 (cfg := conf s.config Q S F H) (m := m1) (c := c6')
          rel1.controls rel1.errors rfl kind
          rel1.onePath normal1).mp (by simpa [rel1.controls] using drain)
        have eo' : errorOutput6 c6' = [.transportError ⟨c6', p,
            ((held bytes c.bytes).drop 8).take pos, ((held bytes c.bytes).drop 8).drop pos,
            .v6 (IpSpec.icmp6Message (held bytes c.bytes))⟩] := by
          simp only [errorOutput6, IpSpec.errorQuote, c6b', hq]
        rw [endState, eo'] at fit
        apply out.2
        rw [eout]
        refine (emit_fits_iff (o' := IpSpec.Output.transportError ⟨c6', p,
            ((held bytes c.bytes).drop 8).take pos, ((held bytes c.bytes).drop 8).drop pos,
            .v6 (IpSpec.icmp6Message (held bytes c.bytes))⟩) ?_).mpr (fcfg ▸ fit)
        simp only [IpSpec.Output.storage]
        rw [control6_choice rel.valid specific specific']


/-- An ICMPv6 message's checks read only its octets and addresses, not the
specific destination. -/
theorem valid_icmp6_any {p : List UInt8} {limit position : Nat} {fragmented : Bool}
    {spec spec' : Option (List UInt8)}
    (v : IpSpec.ValidIcmp (IpSpec.control6 p limit position fragmented spec)) :
    IpSpec.ValidIcmp (IpSpec.control6 p limit position fragmented spec') :=
  v

/-- `Dispatch6Arms` from the arms: every upper-layer header's dispatch, with
fewer than two released rows, is `Dispatched6`. IPsec, a transport (with a
serial left to hand out, owner decision 1), Neighbor Discovery with and
without a Fragment header, an ICMPv6 message failing its checks, the Echo
Reply, the Multicast Listener messages and the received errors are proved
here; the Echo Request (`echo6`) and Packet Too Big with discovery on
(`tooBig6`) are taken in the `Icmp6Arm` form. -/
theorem dispatch6_arms {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (serial : s.next_serial.val + 1 < 2 ^ 64)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos)
    (echo6 : Icmp6Arm bytes inst s m (fun b => byteAt b 0 = 128))
    (tooBig6 : Icmp6Arm bytes inst s m (fun b => byteAt b 0 = 2 ∧
      (conf s.config Q S F H).discover6 = true)) :
    Dispatch6Arms bytes inst s m := by
  intro m1 released rs small packet at_ protocol position inp
  by_cases sec : protocol.val = 50 ∨ protocol.val = 51
  · exact dispatch6_ipsec bytes laws s m m1 rel packet at_ protocol position released rs small
      inp sec
  by_cases ic : protocol.val = 58
  · by_cases nd : 133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ∧
        byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
          (at_.limit.val - position.val)) 0 ≤ 137
    · by_cases fr : at_.fragmented = true
      · exact dispatch6_neighbor_bad bytes laws s m m1 rel packet at_ protocol position released
          rs small inp ic nd fr
      · exact dispatch6_neighbor bytes laws s m m1 rel packet at_ protocol position released rs
          small inp ic nd (by simpa using fr)
    by_cases v : IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
        position.val at_.fragmented none)
    · have valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet))
          at_.limit.val position.val at_.fragmented spec) := fun _ => valid_icmp6_any v
      have k := v.2.2
      simp only [IpSpec.control6, ↓reduceIte] at k
      rcases k with k | k | k | k | k | k | k
      · by_cases big : byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
            (at_.limit.val - position.val)) 0 = 2 ∧ (conf s.config Q S F H).discover6 = true
        · exact tooBig6 m1 released rs small packet at_ protocol position inp ic valid big
        · exact dispatch6_error6 bytes laws s m m1 rel packet at_ protocol position released rs
            small inp ic ⟨k, big⟩ valid normal
      · exact echo6 m1 released rs small packet at_ protocol position inp ic valid k
      · exact dispatch6_user6 bytes laws s m m1 rel packet at_ protocol position released rs
          small inp ic k valid
      · exact dispatch6_service6 bytes laws s m m1 rel packet at_ protocol position released rs
          small inp ic (.inl k) valid
      · exact dispatch6_service6 bytes laws s m m1 rel packet at_ protocol position released rs
          small inp ic (.inr (.inl k)) valid
      · exact dispatch6_service6 bytes laws s m m1 rel packet at_ protocol position released rs
          small inp ic (.inr (.inr (.inl k))) valid
      · exact dispatch6_service6 bytes laws s m m1 rel packet at_ protocol position released rs
          small inp ic (.inr (.inr (.inr k))) valid
    · exact dispatch6_icmp_bad bytes laws s m m1 rel packet at_ protocol position released rs
        small inp ic nd (fun _ h => v (valid_icmp6_any h))
  · exact dispatch6_upper bytes laws s m m1 rel packet at_ protocol position released rs small
      inp ⟨ic, fun h => sec (.inl h), fun h => sec (.inr h)⟩ serial

end IcmpArms6
end IpRust

#print axioms IpRust.icmpAction_user6
#print axioms IpRust.drain_user6
#print axioms IpRust.control6_valid
#print axioms IpRust.control6_storage_bound
#print axioms IpRust.dispatch6_user6
#print axioms IpRust.icmpAction_service6
#print axioms IpRust.drain_service6
#print axioms IpRust.dispatch6_service6
#print axioms IpRust.receivedPmtu_error6
#print axioms IpRust.error6_apply
#print axioms IpRust.icmpAction_error6
#print axioms IpRust.drain_error6
#print axioms IpRust.quotedUpper_bound
#print axioms IpRust.transport_error_of6_spec
#print axioms IpRust.dispatch6_error6
#print axioms IpRust.valid_icmp6_any
#print axioms IpRust.dispatch6_arms
