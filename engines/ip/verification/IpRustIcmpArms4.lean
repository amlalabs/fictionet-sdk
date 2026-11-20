import IpRustWhole4
import IpRustValidIcmp4

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

/-- An IPv4 Echo Reply or Timestamp Reply has only the user delivery action. -/
theorem icmpAction_user4 {cfg : IpSpec.Config} {m : IpSpec.Machine}
    {c : IpSpec.Control} {effect : IpSpec.IcmpEffect} (family : c.ipv6 = false)
    (kind : FictionetSpec.Ip.byteAt c.bytes 0 = 0 ∨
      FictionetSpec.Ip.byteAt c.bytes 0 = 14)
    (action : IpSpec.IcmpAction cfg m c effect) :
    effect = { output := [.icmpUser c (.v4 (IpSpec.icmp4Message c.bytes))] } := by
  rcases kind with kind | kind <;> cases action <;> simp_all [IpSpec.icmp4Message]

/-- Draining one IPv4 user reply emits its control and decoded message. -/
theorem drain_user4 {cfg : IpSpec.Config} {m after : IpSpec.Machine}
    {c : IpSpec.Control} (controls : m.controls = []) (errors : m.errors = [])
    (family : c.ipv6 = false)
    (kind : FictionetSpec.Ip.byteAt c.bytes 0 = 0 ∨
      FictionetSpec.Ip.byteAt c.bytes 0 = 14)
    (drain : IpSpec.IcmpDrain cfg { m with controls := [c] } after) :
    after = m.emit (.icmpUser c (.v4 (IpSpec.icmp4Message c.bytes))) := by
  cases drain with
  | done _ head => simp at head
  | error _ _ _ _ _ head => simp [errors] at head
  | control _ _ c' rest effect head action tail =>
    simp only [List.cons.injEq] at head
    obtain ⟨rfl, rfl⟩ := head
    have effectEq := icmpAction_user4 family kind action
    subst effect
    have applied :
        (IpSpec.IcmpEffect.apply
          { output := [.icmpUser c (.v4 (IpSpec.icmp4Message c.bytes))] }
          { m with controls := [] }) =
        m.emit (.icmpUser c (.v4 (IpSpec.icmp4Message c.bytes))) := by
      simp [IpSpec.IcmpEffect.apply, IpSpec.Machine.emit, ← controls]
    rw [applied] at tail
    exact drain_idle (by simpa [IpSpec.Machine.emit] using controls)
      (by simpa [IpSpec.Machine.emit] using errors) tail

section Arms

variable {B : Type} (bytes : B → List U8)

/-- The control built by IPv4 dispatch reads as the spec control of the stamped header. -/
theorem control_view4 (m : IpSpec.Machine)
    {src dst : U32} {proto : U8} {header payload invoking h' : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (spec : Option fictionet_core.net.header.Address)
    (fragmented : Bool) (ttl : U8)
    (tv : ttl.val = FictionetSpec.Ip.byteAt (held bytes h') 8)
    (hv : held bytes h' = IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header)) :
    control bytes
      { source := .V4 src, destination := .V4 dst, hop_limit := ttl,
        fragment_header := fragmented, spec_dest := spec, header := h', bytes := payload } =
      IpSpec.control4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
        (held bytes payload) fragmented (optAddr spec) := by
  have addrs := IpSpec.Interface.stamp_addresses m.now (optAddr spec) (held bytes header) inp.long
  simp only [control, IpSpec.control4, isV6, addr, tv, hv, addrs.1, addrs.2,
    inp.source, inp.destination, FictionetSpec.Ip.v4Ttl]

/-- RFC 792 and RFC 1122 3.2.2: Echo Replies and Timestamp Replies go to the
user interface exactly when the output fits. -/
theorem dispatch4_user4 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 0 ∨
      FictionetSpec.Ip.byteAt (held bytes payload) 0 = 14)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m.now spec (held bytes header)) (held bytes payload) fragmented spec)) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws payload inp.payloadIn
  obtain ⟨k, hk, kv⟩ := byte_at_spec sl 0#usize
  obtain ⟨hdr, hhdr, hdrv⟩ := held_bytes bytes laws h' hin'
  obtain ⟨ttl, httl, tv⟩ := byte_at_spec hdr 8#usize
  let c : engine.Control B :=
    { source := .V4 src, destination := .V4 dst, hop_limit := ttl,
      fragment_header := fragmented, spec_dest := spec, header := h', bytes := payload }
  have view := control_view4 bytes m inp spec fragmented ttl (by simpa [hdrv] using tv) hv'
  obtain ⟨checkedKind, checked, iff⟩ := valid_icmp4_spec
    (IpSpec.control4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
      (held bytes payload) fragmented (optAddr spec)) rfl sl slv
  have accepted : checkedKind = true := iff.mpr (valid (optAddr spec))
  have pe : proto = 1#u8 := UScalar.eq_of_val_eq icmp
  have kinds : k = 0#u8 ∨ k = 14#u8 := by
    rw [slv] at kv
    rcases kind with kind | kind
    · exact .inl (UScalar.eq_of_val_eq (kv.trans kind))
    · exact .inr (UScalar.eq_of_val_eq (kv.trans kind))
  have noecho : (k = 8#u8) = False := by
    rcases kinds with rfl | rfl <;> decide
  have inside : OutputIn bytes (.IcmpUser c) := ⟨hin', inp.payloadIn⟩
  have bound : (output bytes (.IcmpUser c)).storage < 2 ^ 19 := by
    have db := (delivery_bound4 bytes inp spec v4 rep hin' hl').2
    have cb : (control bytes c).storage ≤
        (delivery bytes (built4 src dst proto spec rep h' payload invoking)).storage := by
      simp only [control_storage_eq, delivery_storage_eq, c, built4]
      omega
    have mb : (message false (held bytes payload)).storage ≤ (held bytes payload).length := by
      rw [message_storage]
      split_ifs <;> omega
    have small := inp.small
    change (control bytes c).storage + (message false (held bytes payload)).storage < 2 ^ 19
    omega
  obtain ⟨charge, charged, cv⟩ := output_charge bytes laws (.IcmpUser c) inside (by omega)
  obtain ⟨r, s', run, cfg', hs, out⟩ := emit_spec bytes inst s m rel (.IcmpUser c)
    charge charged cv (by omega) inside (by trivial)
  have outputView : output bytes (.IcmpUser c) =
      .icmpUser (IpSpec.control4
        (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
        (held bytes payload) fragmented (optAddr spec))
        (.v4 (IpSpec.icmp4Message (held bytes payload))) := by
    simp only [output, show control bytes c = _ from view, c, isV6, message,
      Bool.false_eq_true, ↓reduceIte]
  let mine := IpSpec.Dispatch4.icmp (cfg := conf s.config Q S F H)
    (h := held bytes header) (payload := held bytes payload) (fragmented := fragmented)
    (reportable := rep) (invoking := held bytes invoking) m (optAddr spec)
    (by rw [inp.protocol]; exact icmp) specific (valid (optAddr spec))
  have idle : IpSpec.IcmpDrain (conf s.config Q S F H)
      { m with controls := [IpSpec.control4
        (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
        (held bytes payload) fragmented (optAddr spec)] }
      (m.emit (output bytes (.IcmpUser c))) := by
    rw [outputView]
    refine .control _ _ _ [] _ rfl (.user4 rfl kind) ?_
    simpa [IpSpec.IcmpEffect.apply, IpSpec.Machine.emit, ← rel.controls, outputView,
      IpSpec.control4] using
      (IpSpec.IcmpDrain.done (cfg := conf s.config Q S F H)
        (m.emit (output bytes (.IcmpUser c)))
        (by simpa [IpSpec.Machine.emit] using rel.controls)
        (by simpa [IpSpec.Machine.emit] using rel.errors))
  refine ⟨r, s', ?_, cfg', hs, ?_⟩
  · unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, hsl, hk, noecho, Bool.and_false, hhdr, httl, checked, accepted]
    unfold receive.Ip.icmp4
    simp only [hsl, hk, bind_ok]
    rcases kinds with rfl | rfl <;> exact run
  · cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, by simpa [rel.controls] using mine, idle, out.1, out.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      obtain ⟨same, nofit⟩ := out
      refine ⟨same, ⟨_, _, by simpa [rel.controls] using mine, idle⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      have protocol : FictionetSpec.Ip.v4Protocol (held bytes header) = 1 := by
        rw [inp.protocol]; exact icmp
      cases step with
      | ipsec _ security => omega
      | upper _ protocol' => omega
      | unknown protocol' => omega
      | echoBroadcast _ echo => rcases kind with kind | kind <;> omega
      | icmpBad spec' _ _ bad => exact bad (valid spec')
      | icmp spec' _ specific' _ =>
        have endState := drain_user4 rel.controls rel.errors rfl kind
          (by simpa [rel.controls] using drain)
        rw [endState] at fit
        apply nofit
        rw [outputView]
        refine (emit_fits_iff ?_).mpr fit
        simp only [IpSpec.Output.storage]
        exact congrArg (· + (IpSpec.IcmpMessage.v4
          (IpSpec.icmp4Message (held bytes payload))).storage)
          (control4_choice rel.valid inp.long inp.exact inp.clean specific specific')

/-- RFC 1122 3.2.2.9: this host uses static Address Mask configuration and
silently ignores received mask messages. Timestamp service is an RFC 1122
3.2.2.8 MAY and is not enabled here. -/
theorem dispatch4_icmp_silent {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 13 ∨
      FictionetSpec.Ip.byteAt (held bytes payload) 0 = 17 ∨
      FictionetSpec.Ip.byteAt (held bytes payload) 0 = 18)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m.now spec (held bytes header)) (held bytes payload) fragmented spec)) :
    receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented types.END =
        ok (true, s) ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) true s := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws payload inp.payloadIn
  obtain ⟨k, hk, kv⟩ := byte_at_spec sl 0#usize
  obtain ⟨hdr, hhdr, hdrv⟩ := held_bytes bytes laws h' hin'
  obtain ⟨ttl, httl, tv⟩ := byte_at_spec hdr 8#usize
  obtain ⟨checkedKind, checked, iff⟩ := valid_icmp4_spec
    (IpSpec.control4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
      (held bytes payload) fragmented (optAddr spec)) rfl sl slv
  have accepted : checkedKind = true := iff.mpr (valid (optAddr spec))
  have pe : proto = 1#u8 := UScalar.eq_of_val_eq icmp
  have kinds : k = 13#u8 ∨ k = 17#u8 ∨ k = 18#u8 := by
    rw [slv] at kv
    rcases kind with kind | kind | kind
    · exact .inl (UScalar.eq_of_val_eq (kv.trans kind))
    · exact .inr (.inl (UScalar.eq_of_val_eq (kv.trans kind)))
    · exact .inr (.inr (UScalar.eq_of_val_eq (kv.trans kind)))
  have noecho : (k = 8#u8) = False := by
    rcases kinds with rfl | rfl | rfl <;> decide
  refine ⟨?_, rfl, HandlesStep.refl s, ?_⟩
  · unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, hsl, hk, noecho, Bool.and_false, hhdr, httl, checked, accepted]
    unfold receive.Ip.icmp4
    simp only [hsl, hk, bind_ok]
    rcases kinds with rfl | rfl | rfl <;>
      split <;> simp_all [free_slot_end bytes inst s m rel, u_eq, mk_val]
  · simp only [↓reduceIte]
    refine ⟨_, m, IpSpec.Dispatch4.icmp m (optAddr spec)
      (by rw [inp.protocol]; exact icmp) specific (valid (optAddr spec)), ?_, rel.fits, rel⟩
    simp only [rel.controls, List.nil_append]
    have action : IpSpec.IcmpAction (conf s.config Q S F H)
        { m with controls := [IpSpec.control4
          (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
          (held bytes payload) fragmented (optAddr spec)] }
        (IpSpec.control4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
          (held bytes payload) fragmented (optAddr spec)) {} := by
      rcases kind with kind | kind
      · exact .timestampDisabled rfl kind
      · exact .service4 rfl kind
    refine .control _ _ _ [] {} rfl action ?_
    simpa [IpSpec.IcmpEffect.apply, ← rel.controls] using
      (IpSpec.IcmpDrain.done (cfg := conf s.config Q S F H) m rel.controls rel.errors)

end Arms
end IpRust

#print axioms IpRust.icmpAction_user4
#print axioms IpRust.drain_user4
#print axioms IpRust.control_view4
#print axioms IpRust.dispatch4_user4
#print axioms IpRust.dispatch4_icmp_silent
