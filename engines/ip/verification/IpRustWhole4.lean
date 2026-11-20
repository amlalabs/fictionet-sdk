import IpRustDispatch4
import IpRustReport
import IpRustOptionArms4
import IpRustStamp4
import IpStampRoutes
import IpRustValidIcmp4

/-! # A whole IPv4 datagram goes to its protocol

Spec side: every specific destination `SpecDest` allows (RFC 1122 3.2.1.3)
gives a result of the same storage, so when the engine's choice does not
fit, no choice does (`specDest4_choices`, `stamp_choice`,
`delivery4_choice`, `control4_choice`).

Engine side: `dispatch4` with no reassembly to release (`END`) on a whole
datagram, arm by arm (`Dispatched`): IPsec (`dispatch4_ipsec`), a known
upper protocol (`dispatch4_upper`), an unknown one (`dispatch4_unknown`),
an Echo Request to a group (`dispatch4_echo_group`) and an ICMP message
that fails its checks (`dispatch4_icmp_bad`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Choices

open IpSpec

/-- RFC 1122 3.2.1.3: two specific destinations `SpecDest` allows for one
IPv4 destination are the same, or are both addresses of this host, of four
octets each. -/
theorem specDest4_choices {cfg : Config} (valid : cfg.Valid) {d : List UInt8}
    {spec spec' : Option (List UInt8)} (h : SpecDest cfg false d spec)
    (h' : SpecDest cfg false d spec') :
    spec = spec' ∨ ∃ a a', spec = some a ∧ spec' = some a' ∧ a.length = 4 ∧ a'.length = 4 := by
  unfold SpecDest at h h'
  by_cases g : (broadcastTo4 cfg d || multicast4 d) = true
  · simp only [Bool.false_eq_true, ↓reduceIte, g] at h h'
    obtain ⟨mine, none_⟩ := h
    obtain ⟨mine', none'⟩ := h'
    cases spec with
    | none =>
      cases spec' with
      | none => exact .inl rfl
      | some a' =>
        have := none_ rfl a'
        rw [mine' a' rfl] at this
        cases this
    | some a =>
      cases spec' with
      | none =>
        have := none' rfl a
        rw [mine a rfl] at this
        cases this
      | some a' =>
        exact .inr ⟨a, a', rfl, rfl, (valid.local4 a (mine a rfl)).1,
          (valid.local4 a' (mine' a' rfl)).1⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, g] at h h'
    exact .inl (h.trans h'.symm)

/-- Stamping a header whose options are sound with a four-octet address
keeps its length. -/
theorem stampHeader4_length {now : Nat} {a h : List UInt8} (four : a.length = 4)
    (long : 20 ≤ h.length) (exact : h.length = FictionetSpec.Ip.v4Ihl h * 4)
    (clean : optionsFault4 h = none) : (stampHeader4 now (some a) h).length = h.length := by
  have hdr : header4 h = h := by
    unfold header4
    rw [← exact, List.take_length]
  have accepted : optionFault h.length (h.drop 20) 20 = none := by
    simpa only [optionsFault4, hdr, ← exact] using clean
  exact (Interface.stampHeader4_routes now a h four long exact accepted).1

/-- Every choice of specific destination gives a stamped header of one
length and an address of one storage. -/
theorem stamp_choice {cfg : Config} (valid : cfg.Valid) {now : Nat} {h d : List UInt8}
    {spec spec' : Option (List UInt8)}
    (long : 20 ≤ h.length) (exact : h.length = FictionetSpec.Ip.v4Ihl h * 4)
    (clean : optionsFault4 h = none)
    (hs : SpecDest cfg false d spec) (hs' : SpecDest cfg false d spec') :
    (stampHeader4 now spec h).length = (stampHeader4 now spec' h).length ∧
      storageAddress spec = storageAddress spec' := by
  rcases specDest4_choices valid hs hs' with e | ⟨a, a', rfl, rfl, la, la'⟩
  · subst e
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [stampHeader4_length la long exact clean, stampHeader4_length la' long exact clean]
    · simp [storageAddress, la, la']

/-- The fixed part of a header is kept by stamping. -/
theorem stamp_take20 (now : Nat) (me : Option (List UInt8)) (h : List UInt8)
    (long : 20 ≤ h.length) : (stampHeader4 now me h).take 20 = h.take 20 := by
  have fixed : (h.take 20).length = 20 := by simp only [List.length_take]; omega
  unfold stampHeader4
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- An octet of the fixed header reads the same before and after stamping. -/
theorem stamp_byteAt (now : Nat) (me : Option (List UInt8)) (h : List UInt8)
    (long : 20 ≤ h.length) (i : Nat) (hi : i < 20) :
    FictionetSpec.Ip.byteAt (stampHeader4 now me h) i = FictionetSpec.Ip.byteAt h i := by
  have t := stamp_take20 now me h long
  have e : ∀ l : List UInt8, 20 ≤ l.length →
      FictionetSpec.Ip.byteAt l i = FictionetSpec.Ip.byteAt (l.take 20) i := by
    intro l _
    simp only [FictionetSpec.Ip.byteAt, List.getElem?_take, hi, ↓reduceIte]
  have ls : 20 ≤ (stampHeader4 now me h).length := by
    have := congrArg List.length t
    simp only [List.length_take] at this
    omega
  rw [e _ ls, e _ long, t]

/-- Every choice of specific destination gives a delivery of one storage. -/
theorem delivery4_choice {cfg : Config} (valid : cfg.Valid) {now : Nat}
    {h d payload invoking : List UInt8} {reportable : Bool} {spec spec' : Option (List UInt8)}
    (long : 20 ≤ h.length) (exact : h.length = FictionetSpec.Ip.v4Ihl h * 4)
    (clean : optionsFault4 h = none)
    (hs : SpecDest cfg false d spec) (hs' : SpecDest cfg false d spec') :
    (delivery4 (stampHeader4 now spec h) payload invoking reportable spec).storage =
      (delivery4 (stampHeader4 now spec' h) payload invoking reportable spec').storage := by
  obtain ⟨len, st⟩ := stamp_choice (now := now) valid long exact clean hs hs'
  simp only [Delivery.storage, delivery4, (Interface.stamp_addresses now spec h long).1,
    (Interface.stamp_addresses now spec h long).2, (Interface.stamp_addresses now spec' h long).1,
    (Interface.stamp_addresses now spec' h long).2, len, st]

/-- Every choice of specific destination gives an ICMP control of one
storage. -/
theorem control4_choice {cfg : Config} (valid : cfg.Valid) {now : Nat}
    {h d payload : List UInt8} {fragmented : Bool} {spec spec' : Option (List UInt8)}
    (long : 20 ≤ h.length) (exact : h.length = FictionetSpec.Ip.v4Ihl h * 4)
    (clean : optionsFault4 h = none)
    (hs : SpecDest cfg false d spec) (hs' : SpecDest cfg false d spec') :
    (control4 (stampHeader4 now spec h) payload fragmented spec).storage =
      (control4 (stampHeader4 now spec' h) payload fragmented spec').storage := by
  obtain ⟨len, st⟩ := stamp_choice (now := now) valid long exact clean hs hs'
  simp only [Control.storage, control4, (Interface.stamp_addresses now spec h long).1,
    (Interface.stamp_addresses now spec h long).2, (Interface.stamp_addresses now spec' h long).1,
    (Interface.stamp_addresses now spec' h long).2, len, st]

/-- A machine with no ICMP work drains to itself, and only to itself. -/
theorem drain_idle {cfg : Config} {m after : Machine} (hc : m.controls = []) (he : m.errors = [])
    (drain : IcmpDrain cfg m after) : after = m := by
  cases drain with
  | done => rfl
  | control => simp_all
  | error => simp_all

/-- Two machines that differ only in the storage of one queued output fit
alike. -/
theorem emit_fits_iff {cfg : Config} {m : Machine} {o o' : Output}
    (st : o.storage = o'.storage) : (m.emit o).Fits cfg ↔ (m.emit o').Fits cfg := by
  have e : (m.emit o).storage = (m.emit o').storage := by
    simp only [Machine.storage, Machine.emit, storageList, Admission.charge_append,
      Admission.charge_singleton, st]
  unfold Machine.Fits
  rw [e]
  simp [Machine.emit]

/-- Two deliveries of one storage fit alike. -/
theorem deliver_fits_iff {cfg : Config} {m : Machine} {d d' : Delivery}
    (st : d.storage = d'.storage) : (m.deliver d).Fits cfg ↔ (m.deliver d').Fits cfg := by
  have e : (m.deliver d).storage = (m.deliver d').storage := by
    rw [storage_deliver, storage_deliver, st]
  unfold Machine.Fits
  rw [e]
  simp [Machine.deliver]

end Choices

section Arms

variable {B : Type} (bytes : B → List U8)

/-- What `dispatch4` is given for a datagram with header `held header`: the
ranges lie in their buffers, the header frames with sound options, the
addresses and protocol are the header's, and the invoking datagram holds at
least the header. The lengths are those of one datagram (Total Length is 16
bits, RFC 791 3.1). -/
structure Input4 (src dst : U32) (proto : U8) (header payload invoking : types.Held B) : Prop where
  headerIn : HeldIn bytes header
  payloadIn : HeldIn bytes payload
  invokingIn : HeldIn bytes invoking
  long : 20 ≤ (held bytes header).length
  exact : (held bytes header).length = FictionetSpec.Ip.v4Ihl (held bytes header) * 4
  clean : IpSpec.optionsFault4 (held bytes header) = none
  source : IpSpec.source4 (held bytes header) = a4 src
  destination : IpSpec.destination4 (held bytes header) = a4 dst
  protocol : FictionetSpec.Ip.v4Protocol (held bytes header) = proto.val
  quoted : 20 ≤ (held bytes invoking).length
  small : (held bytes payload).length + (held bytes invoking).length < 2 ^ 17

/-- What `dispatch4` returns from `s`, against `IpSpec.Dispatch4` from the
spec start state `m` with no ICMP work: taken, a dispatch and its drain
that fit, related to the engine after; refused, the engine unchanged while a
dispatch and its drain exist and none of them fits (the spec's congested
case). With `END`, `m` is related to `s`; with a held row, `m` is the state
`Frees` names, `m.put k none` (`IpRustHeld4.dispatch4_frees`). -/
def Dispatched {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (h payload : List UInt8) (fragmented reportable : Bool) (invoking : List UInt8)
    (r : Bool) (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧ HandlesStep s s' ∧
    if r = true then
      ∃ mid after, IpSpec.Dispatch4 (conf s.config Q S F H) h payload fragmented reportable
          invoking m mid ∧ IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
        after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after
    else s' = s ∧
      (∃ mid after, IpSpec.Dispatch4 (conf s.config Q S F H) h payload fragmented reportable
          invoking m mid ∧ IpSpec.IcmpDrain (conf s.config Q S F H) mid after) ∧
      ¬ ∃ mid after, IpSpec.Dispatch4 (conf s.config Q S F H) h payload fragmented reportable
          invoking m mid ∧ IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
        after.Fits (conf s.config Q S F H)

/-- What `dispatch4` computes first: the specific destination (one
`SpecDest` allows, an IPv4 address) and the header stamped with it, of the
header's length. -/
theorem dispatch4_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) :
    ∃ spec h', receive.Ip.spec_dest4 inst s dst = ok spec ∧
      receive.Ip.stamped4 inst s header spec = ok h' ∧
      IpSpec.SpecDest (conf s.config Q S F H) false (IpSpec.destination4 (held bytes header))
        (optAddr spec) ∧
      (∀ a, spec = some a → ∃ x, a = .V4 x) ∧ HeldIn bytes h' ∧
      held bytes h' = IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header) ∧
      (held bytes h').length = (held bytes header).length := by
  obtain ⟨spec, hspec, specific, v4⟩ := spec_dest4_spec inst s rel.valid dst
  obtain ⟨h', hh', hin', hv', hl'⟩ := stamped4_spec bytes laws s header inp.headerIn spec v4
    inp.long inp.exact inp.clean
  refine ⟨spec, h', hspec, hh', ?_, v4, hin', ?_, hl'⟩
  · rw [inp.destination]; exact specific
  · rw [hv', rel.now]

/-- An IPv4 address the engine holds is four octets. -/
theorem optAddr_v4_storage (spec : Option fictionet_core.net.header.Address)
    (v4 : ∀ a, spec = some a → ∃ x, a = .V4 x) : IpSpec.storageAddress (optAddr spec) ≤ 4 := by
  cases spec with
  | none => simp [IpSpec.storageAddress, optAddr]
  | some a =>
    obtain ⟨x, rfl⟩ := v4 a rfl
    simp [IpSpec.storageAddress, optAddr, addr, a4, FictionetSpec.Ip.natBytes]

/-- The delivery `dispatch4` builds (for IPsec or a transport). -/
def built4 (src dst : U32) (proto : U8) (spec : Option fictionet_core.net.header.Address) (rep : Bool)
    (h' payload invoking : types.Held B) : engine.Delivery B :=
  { source := .V4 src, destination := .V4 dst, protocol := proto, spec_dest := spec,
    reportable := rep, header := h', payload := payload, invoking := invoking }

/-- The delivery `dispatch4` builds reads as the spec's `delivery4` of the
stamped header. -/
theorem delivery_view4 (m : IpSpec.Machine)
    {src dst : U32} {proto : U8} {header payload invoking h' : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (spec : Option fictionet_core.net.header.Address)
    (rep : Bool)
    (hv : held bytes h' = IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header)) :
    delivery bytes (built4 src dst proto spec rep h' payload invoking) =
      IpSpec.delivery4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
        (held bytes payload) (held bytes invoking) rep (optAddr spec) := by
  have addrs := IpSpec.Interface.stamp_addresses m.now (optAddr spec) (held bytes header) inp.long
  have pr := stamp_byteAt m.now (optAddr spec) (held bytes header) inp.long 9 (by omega)
  have p := inp.protocol
  simp only [FictionetSpec.Ip.v4Protocol] at p
  simp only [delivery, built4, IpSpec.delivery4, isV6, addr, hv, addrs.1, addrs.2, inp.source,
    inp.destination, FictionetSpec.Ip.v4Protocol, pr, p]

/-- The delivery `dispatch4` builds lies in its buffers and its spec
storage is within one datagram's. -/
theorem delivery_bound4
    {src dst : U32} {proto : U8} {header payload invoking h' : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (spec : Option fictionet_core.net.header.Address)
    (v4 : ∀ a, spec = some a → ∃ x, a = .V4 x) (rep : Bool) (hin' : HeldIn bytes h')
    (hl : (held bytes h').length = (held bytes header).length) :
    DeliveryIn bytes (built4 src dst proto spec rep h' payload invoking) ∧
      (delivery bytes (built4 src dst proto spec rep h' payload invoking)).storage < 2 ^ 18 := by
  refine ⟨⟨hin', inp.payloadIn, inp.invokingIn⟩, ?_⟩
  have sa := optAddr_v4_storage spec v4
  have hdr : (held bytes header).length ≤ 60 := by
    rw [inp.exact]
    have : FictionetSpec.Ip.v4Ihl (held bytes header) < 16 := by
      unfold FictionetSpec.Ip.v4Ihl; omega
    omega
  have small := inp.small
  have e : (delivery bytes (built4 src dst proto spec rep h' payload invoking)).storage =
      (a4 src).length + (a4 dst).length + (held bytes h').length +
        IpSpec.storageAddress (optAddr spec) + (held bytes payload).length +
        (held bytes invoking).length := rfl
  have four : ∀ x : U32, (a4 x).length = 4 := fun x => by simp [a4, FictionetSpec.Ip.natBytes]
  rw [e, four, four, hl]
  omega

/-- RFC 1122 3.2.1.3 and 3.4, `Dispatch4.upper`: a datagram for a known
upper protocol other than ICMP, AH and ESP goes to the transport. The engine
takes it when the delivery fits; otherwise it is unchanged and no choice of
specific destination fits. -/
theorem dispatch4_upper {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (np : proto.val ≠ 1 ∧ proto.val ≠ 50 ∧ proto.val ≠ 51)
    (known : (conf s.config Q S F H).upper4 proto.val = true)
    (serial : s.next_serial.val + 1 < 2 ^ 64) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨inside, bound⟩ := delivery_bound4 bytes inp spec v4 rep hin' hl'
  have view := delivery_view4 bytes m inp spec rep hv'
  obtain ⟨r, s', run, cfg', hs, out⟩ := deliver_spec bytes inst s m rel
    (built4 src dst proto spec rep h' payload invoking) inside (by omega) serial
  have p50 : ¬ (proto = 50#u8 ∨ proto = 51#u8) := by
    rintro (e | e) <;> (subst e; simp at np)
  have p1 : ¬ proto = 1#u8 := by intro e; subst e; simp at np
  have hp : proto.val = FictionetSpec.Ip.v4Protocol (held bytes header) := inp.protocol.symm
  have npH : FictionetSpec.Ip.v4Protocol (held bytes header) ≠ 1 ∧
      FictionetSpec.Ip.v4Protocol (held bytes header) ≠ 50 ∧
      FictionetSpec.Ip.v4Protocol (held bytes header) ≠ 51 := by rw [← hp]; exact np
  have knownH : (conf s.config Q S F H).upper4 (FictionetSpec.Ip.v4Protocol (held bytes header)) =
      true := by rw [← hp]; exact known
  refine ⟨r, s', ?_, cfg', hs, ?_⟩
  · unfold receive.Ip.dispatch4
    have hk : config.Set256.has s.config.upper4 proto = ok true := by
      rw [set256_has_spec]; exact congrArg ok known
    simp only [hspec, hh', bind_ok, p1, hk, ↓reduceIte]
    simp only [show ((proto = 50#u8) || (proto = 51#u8)) = false by simpa using p50,
      Bool.false_eq_true, ↓reduceIte]
    exact run
  · rw [view] at out
    let mine := IpSpec.Dispatch4.upper (cfg := conf s.config Q S F H) (h := held bytes header)
      (payload := held bytes payload) (fragmented := fragmented) (reportable := rep)
      (invoking := held bytes invoking) m (optAddr spec) npH knownH specific
    have idle : ∀ (x : IpSpec.Delivery), IpSpec.IcmpDrain (conf s.config Q S F H)
        (m.deliver x) (m.deliver x) := fun x =>
      .done _ (by simpa [IpSpec.Machine.deliver] using rel.controls)
        (by simpa [IpSpec.Machine.deliver] using rel.errors)
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      obtain ⟨fit, rel', -⟩ := out
      exact ⟨_, _, mine, idle _, fit, rel'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      obtain ⟨same, nofit⟩ := out
      refine ⟨same, ⟨_, _, mine, idle _⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | ipsec _ security => omega
      | icmp _ protocol => exact npH.1 protocol
      | echoBroadcast protocol => exact npH.1 protocol
      | icmpBad _ protocol => exact npH.1 protocol
      | unknown _ unknown => rw [knownH] at unknown; cases unknown
      | upper spec' _ _ specific' =>
        have e := drain_idle (by simpa [IpSpec.Machine.deliver] using rel.controls)
          (by simpa [IpSpec.Machine.deliver] using rel.errors) drain
        rw [e] at fit
        apply nofit
        refine (deliver_fits_iff ?_).mpr fit
        exact delivery4_choice rel.valid inp.long inp.exact inp.clean specific specific'

/-- RFC 4301: a datagram for AH or ESP is queued for IPsec exactly when the output
fits, independently of the choice of specific destination. -/
theorem dispatch4_ipsec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (security : proto.val = 50 ∨ proto.val = 51) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨inside, bound⟩ := delivery_bound4 bytes inp spec v4 rep hin' hl'
  have view := delivery_view4 bytes m inp spec rep hv'
  obtain ⟨charge, charged, cv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst
    (built4 src dst proto spec rep h' payload invoking) inside (by omega)
  obtain ⟨r, s', run, cfg', hs, out⟩ := emit_spec bytes inst s m rel
    (.Ipsec (built4 src dst proto spec rep h' payload invoking)) charge charged cv
    (by omega) inside (by trivial)
  have p50 : proto = 50#u8 ∨ proto = 51#u8 := by
    rcases security with h | h
    · exact .inl (UScalar.eq_of_val_eq h)
    · exact .inr (UScalar.eq_of_val_eq h)
  have securityH : FictionetSpec.Ip.v4Protocol (held bytes header) = 50 ∨
      FictionetSpec.Ip.v4Protocol (held bytes header) = 51 := by
    rw [inp.protocol]; exact security
  refine ⟨r, s', ?_, cfg', hs, ?_⟩
  · unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok,
      show ((proto = 50#u8) || (proto = 51#u8)) = true by simpa using p50, ↓reduceIte]
    exact run
  · simp only [output, view] at out
    let mine := IpSpec.Dispatch4.ipsec (cfg := conf s.config Q S F H) (h := held bytes header)
      (payload := held bytes payload) (fragmented := fragmented) (reportable := rep)
      (invoking := held bytes invoking) m (optAddr spec) securityH specific
    have idle : ∀ (x : IpSpec.Delivery), IpSpec.IcmpDrain (conf s.config Q S F H)
        (m.emit (.ipsec x)) (m.emit (.ipsec x)) := fun x =>
      .done _ (by simpa [IpSpec.Machine.emit] using rel.controls)
        (by simpa [IpSpec.Machine.emit] using rel.errors)
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, mine, idle _, out.1, out.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      obtain ⟨same, nofit⟩ := out
      refine ⟨same, ⟨_, _, mine, idle _⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | icmp _ protocol => omega
      | echoBroadcast protocol => omega
      | icmpBad _ protocol => omega
      | upper _ protocol => omega
      | unknown protocol => omega
      | ipsec spec' _ specific' =>
        have e := drain_idle (by simpa [IpSpec.Machine.emit] using rel.controls)
          (by simpa [IpSpec.Machine.emit] using rel.errors) drain
        rw [e] at fit
        apply nofit
        refine (emit_fits_iff ?_).mpr fit
        exact delivery4_choice rel.valid inp.long inp.exact inp.clean specific specific'

/-- RFC 1122 3.2.2.1: a host SHOULD generate Protocol Unreachable when the
transport protocol is unsupported. When reporting is permitted, the report
is submitted for draining; the datagram is taken exactly when a drain fits. -/
theorem dispatch4_unknown {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (np : proto.val ≠ 1 ∧ proto.val ≠ 50 ∧ proto.val ≠ 51)
    (unknown : (conf s.config Q S F H).upper4 proto.val = false) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  have p50 : ¬ (proto = 50#u8 ∨ proto = 51#u8) := by
    rintro (e | e) <;> (subst e; simp at np)
  have p1 : ¬ proto = 1#u8 := by intro e; subst e; simp at np
  have npH : FictionetSpec.Ip.v4Protocol (held bytes header) ≠ 1 ∧
      FictionetSpec.Ip.v4Protocol (held bytes header) ≠ 50 ∧
      FictionetSpec.Ip.v4Protocol (held bytes header) ≠ 51 := by rw [inp.protocol]; exact np
  have unknownH : (conf s.config Q S F H).upper4
      (FictionetSpec.Ip.v4Protocol (held bytes header)) = false := by
    rw [inp.protocol]; exact unknown
  have hk : config.Set256.has s.config.upper4 proto = ok false := by
    rw [set256_has_spec]; exact congrArg ok unknown
  have front : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
      types.END = if rep then receive.Ip.report inst s
        { ipv6 := false, kind := 3#u8, code := 2#u8, pointer := 0#u32, invoking }
        types.END else ok (true, s) := by
    unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, p1, hk, ↓reduceIte,
      show ((proto = 50#u8) || (proto = 51#u8)) = false by simpa using p50,
      Bool.false_eq_true, free_slot_end bytes inst s m rel]
  let mine := IpSpec.Dispatch4.unknown (cfg := conf s.config Q S F H) (h := held bytes header)
    (payload := held bytes payload) (fragmented := fragmented) (reportable := rep)
    (invoking := held bytes invoking) m npH unknownH
  cases rep with
  | false =>
    refine ⟨true, s, by simpa using front, rfl, HandlesStep.refl s, ?_⟩
    simp only [↓reduceIte]
    exact ⟨m, m, mine, .done _ rel.controls rel.errors, rel.fits, rel⟩
  | true =>
    obtain ⟨r, s', run, cfg', hs, out⟩ := report_spec bytes laws s m rel
      { ipv6 := false, kind := 3#u8, code := 2#u8, pointer := 0#u32, invoking }
      rfl inp.invokingIn (by change 16 ≤ (held bytes invoking).length; have := inp.quoted; omega)
    have reported : (m.report true (IpSpec.unreachable4 (held bytes invoking))).drop
        .protocol (held bytes header ++ held bytes payload) =
        { m with errors := [IpSpec.unreachable4 (held bytes invoking)] } := by
      simp [IpSpec.Machine.report, IpSpec.Machine.drop, rel.errors]
    change (if r then ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
      { m with errors := [IpSpec.unreachable4 (held bytes invoking)] } after ∧
      after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after else _) at out
    rw [reported] at mine
    refine ⟨r, s', by simpa [front] using run, cfg', hs, ?_⟩
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      obtain ⟨after, drain, fit, rel'⟩ := out
      exact ⟨_, after, mine, drain, fit, rel'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      obtain ⟨same, enabled, nofit⟩ := out
      obtain ⟨after, drain⟩ := enabled
      refine ⟨same, ⟨_, after, mine, drain⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | ipsec _ security => omega
      | icmp _ protocol => exact npH.1 protocol
      | echoBroadcast protocol => exact npH.1 protocol
      | icmpBad _ protocol => exact npH.1 protocol
      | upper _ _ known => rw [unknownH] at known; cases known
      | unknown =>
        apply nofit
        exact ⟨after, by
          simpa [IpSpec.Machine.report, IpSpec.Machine.drop, rel.errors, reportView,
            IpSpec.unreachable4] using drain, fit⟩

/-- RFC 1122 3.2.2.6: an ICMP Echo Request addressed to a broadcast or
multicast group MAY be silently discarded. -/
theorem dispatch4_echo_group {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (group : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) = true)
    (echo : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8) :
    receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented types.END =
        ok (true, s) ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) true s := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws payload inp.payloadIn
  obtain ⟨kind, hkind, kv⟩ := byte_at_spec sl 0#usize
  have pe : proto = 1#u8 := UScalar.eq_of_val_eq icmp
  have ke : kind = 8#u8 := UScalar.eq_of_val_eq (by simpa [slv, echo] using kv)
  refine ⟨?_, rfl, HandlesStep.refl s, ?_⟩
  · unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, hsl, hkind, ke, group, decide_true, Bool.and_self,
      free_slot_end bytes inst s m rel]
  · simp only [↓reduceIte]
    refine ⟨m, m, ?_, .done _ rel.controls rel.errors, rel.fits, rel⟩
    exact IpSpec.Dispatch4.echoBroadcast m (by rw [inp.protocol]; exact icmp)
      echo (by rw [inp.destination]; exact group)

/-- RFC 1122 3.2.2: an ICMP message outside the group Echo case is silently discarded
when every permitted specific destination fails the ICMP checks. -/
theorem dispatch4_icmp_bad {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (notEcho : ¬ ((IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) = true ∧ FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8))
    (bad : ∀ spec, ¬ IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m.now spec (held bytes header)) (held bytes payload) fragmented spec)) :
    receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented types.END =
        ok (true, s) ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) true s := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws payload inp.payloadIn
  obtain ⟨kind, hkind, kv⟩ := byte_at_spec sl 0#usize
  obtain ⟨hdr, hhdr, hdrv⟩ := held_bytes bytes laws h' hin'
  obtain ⟨ttl, httl, tv⟩ := byte_at_spec hdr 8#usize
  obtain ⟨valid, checked, iff⟩ := valid_icmp4_spec
    (IpSpec.control4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
      (held bytes payload) fragmented (optAddr spec)) rfl sl slv
  have invalid : valid = false := by
    cases valid with
    | false => rfl
    | true => exact False.elim (bad (optAddr spec) (iff.mp rfl))
  have pe : proto = 1#u8 := UScalar.eq_of_val_eq icmp
  have noecho : ((IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) && (kind = 8#u8)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨g, k⟩ := h
    apply notEcho
    refine ⟨g, ?_⟩
    have k : kind = 8#u8 := by simpa using k
    simpa [slv, k] using kv.symm
  refine ⟨?_, rfl, HandlesStep.refl s, ?_⟩
  · unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, hsl, hkind, noecho, hhdr, httl, checked, invalid,
      free_slot_end bytes inst s m rel]
  · simp only [↓reduceIte]
    refine ⟨m, m, ?_, .done _ rel.controls rel.errors, rel.fits, rel⟩
    exact IpSpec.Dispatch4.icmpBad m (optAddr spec) (by rw [inp.protocol]; exact icmp)
      specific (bad (optAddr spec))

end Arms
end IpRust

#print axioms IpRust.specDest4_choices
#print axioms IpRust.stampHeader4_length
#print axioms IpRust.stamp_choice
#print axioms IpRust.stamp_byteAt
#print axioms IpRust.delivery4_choice
#print axioms IpRust.control4_choice
#print axioms IpRust.drain_idle
#print axioms IpRust.emit_fits_iff
#print axioms IpRust.deliver_fits_iff
#print axioms IpRust.dispatch4_front
#print axioms IpRust.optAddr_v4_storage
#print axioms IpRust.delivery_view4
#print axioms IpRust.delivery_bound4
#print axioms IpRust.dispatch4_upper
#print axioms IpRust.dispatch4_ipsec
#print axioms IpRust.dispatch4_unknown
#print axioms IpRust.dispatch4_echo_group
#print axioms IpRust.dispatch4_icmp_bad
