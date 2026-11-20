import IpRustIcmpArms6
import IpRustReport6

/-! # The ICMPv6 Echo Request (RFC 4443 4.1, 4.2, `IcmpAction.echo6`)

* `drain_echo6`: from an idle machine given one Echo Request, the ICMP
  drain ends at the machine with an Echo Reply queued from a source
  `EchoSource6` allows, when the sender is neither unspecified nor
  loopback (`IcmpAction.echo6`), else at the machine itself
  (`echo6NoDestination`), and only there.
* `echo6_out`: the Echo Reply `echo6` builds reads as the spec's.
* `dispatch6_echo6`: `dispatch6` on an Echo Request, with fewer than two
  completed reassemblies on the way, a request carried in a jumbogram
  (RFC 2675) included, is a `Dispatched6` step.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Echo6

variable {B : Type} (bytes : B → List U8)

/-- The Echo Reply `IcmpAction.echo6` queues for the Echo Request `c`,
answered from `source`: the request's identifier, sequence number and whole
data. -/
def echoOut6 (m : IpSpec.Machine) (c : IpSpec.Control) (source : List UInt8) :
    IpSpec.IcmpOutgoing :=
  IpSpec.echoReply6 m c source (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 4))
    (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 6)) (c.bytes.drop 8)

/-- RFC 4443 4.2: from an idle machine given one Echo Request, the drain
queues an Echo Reply from a source `EchoSource6` allows when the sender is
neither unspecified nor loopback, and otherwise ends at the machine itself. -/
theorem drain_echo6 {cfg : IpSpec.Config} {m after : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (errors : m.errors = []) (family : c.ipv6 = true)
    (k128 : byteAt c.bytes 0 = 128) :
    IpSpec.IcmpDrain cfg { m with controls := [c] } after ↔
      if (IpSpec.unspecified6 c.source || IpSpec.loopback6 c.source) = true then after = m
      else ∃ source, IpSpec.EchoSource6 cfg c source ∧ after = queueOut m (echoOut6 m c source) := by
  have reply : ∀ source, (({ outgoing := [IpSpec.echoReply6 { m with controls := [c] } c source
      (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 4))
      (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 6)) (c.bytes.drop 8)] } :
        IpSpec.IcmpEffect).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] }) =
      queueOut m (echoOut6 m c source) := by
    intro source
    cases m
    simp only at controls
    subst controls
    simp only [IpSpec.IcmpEffect.apply, queueOut, List.append_nil, Option.getD_none]
    rfl
  have silent : ({} : IpSpec.IcmpEffect).apply
      { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } = m := by
    cases m
    simp only at controls
    subst controls
    simp only [IpSpec.IcmpEffect.apply, List.append_nil, Option.getD_none]
  have message : IpSpec.icmp6Message c.bytes =
      .echoRequest (BitVec.ofNat 8 (byteAt c.bytes 1))
        (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 4))
        (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 6)) (c.bytes.drop 8) := by
    simp only [IpSpec.icmp6Message, k128]
  constructor
  · intro drain
    cases drain with
    | done _ head => simp at head
    | error _ _ _ _ _ head => simp [errors] at head
    | control _ _ c' rest effect head action tail =>
      simp only [List.cons.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      cases action with
      | echo6 code id sq data source _ message' sourceValid replyable =>
        rw [message] at message'
        simp only [FictionetSpec.Ip.Icmp6Message.echoRequest.injEq] at message'
        obtain ⟨-, rfl, rfl, rfl⟩ := message'
        rw [reply] at tail
        have done := drain_idle (show (queueOut m (echoOut6 m c source)).controls = [] from controls)
          (show (queueOut m (echoOut6 m c source)).errors = [] from errors) tail
        simp only [replyable.1, replyable.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨source, sourceValid, done⟩
      | echo6NoDestination _ _ _ _ _ _ invalid =>
        rw [silent] at tail
        have done := drain_idle controls errors tail
        have bad : (IpSpec.unspecified6 c.source || IpSpec.loopback6 c.source) = true := by
          rcases invalid with h | h <;> simp [h]
        simp only [bad, ↓reduceIte]
        exact done
      | _ => simp_all [IpSpec.icmp6Message]
  · intro h
    by_cases bad : (IpSpec.unspecified6 c.source || IpSpec.loopback6 c.source) = true
    · simp only [bad, ↓reduceIte] at h
      subst h
      refine .control _ _ c [] {} rfl
        (.echo6NoDestination _ _ _ _ family message (by simpa using bad)) ?_
      rw [silent]
      exact .done _ controls errors
    · simp only [bad, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨source, sv, rfl⟩ := h
      have rep : IpSpec.unspecified6 c.source = false ∧ IpSpec.loopback6 c.source = false := by
        simpa using bad
      refine .control _ _ c [] _ rfl (.echo6 _ _ _ _ source family message sv rep) ?_
      rw [reply]
      exact .done _ controls errors

/-- The Echo Reply frame `echo6` queues (type 129, code 0, the request's
second word, the data) reads as an Echo Reply with the identifier and the
sequence number of that word. -/
theorem echo_reply_reads6 (rest : U32) (data : List UInt8) :
    message true ([octet 129#u8, octet 0#u8, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++
      data) =
      .v6 (.echoReply 0 (BitVec.ofNat 16 (rest.val / 65536)) (BitVec.ofNat 16 (rest.val % 65536))
        data) := by
  obtain ⟨b0, b1, -, -, b6, d8⟩ := frame_reads 129#u8 0#u8 rest data
  have hr : rest.val < 4294967296 := by scalar_tac
  have b4 : FictionetSpec.Ip.be16 ([octet 129#u8, octet 0#u8, 0, 0] ++
      FictionetSpec.Ip.natBytes 4 rest.val ++ data) 4 = rest.val / 65536 := by
    simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, FictionetSpec.Ip.byteAt, List.range_succ,
      FictionetSpec.Ip.natBytes]
    omega
  simp only [message, ↓reduceIte, IpSpec.icmp6Message, b0, b1, b4, b6, d8]
  rfl

/-- The Echo Reply `echo6` queues, answering the request `c` from `x`. -/
def echo6Reply (c : engine.Control B) (x sender : U128) (hop : U8) (idSeq : U32) (t : B)
    (i : Usize) : engine.IcmpOutgoing B :=
  { source := .V6 x, destination := .V6 sender, tos := 0#u8, hop_limit := hop,
    options := { c.bytes with span := { start := 0#usize, «end» := 0#usize } },
    message :=
      { kind := 129#u8, code := 0#u8, rest := idSeq,
        data := { buf := t, span := { c.bytes.span with start := i } } },
    fragment := true }

/-- The Echo Reply `echo6` builds is inside its buffers, small, and reads
as `echoOut6` from the related machine: the identifier, sequence number
and data of the request, to its sender, with the engine's Hop Limit. -/
theorem echo6_out {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (m : IpSpec.Machine) (hop : U8) (hopv : m.hopLimit = hop.val)
    (c : engine.Control B) (cin : ControlIn bytes c) (x sender : U128)
    (hsrc : c.source = .V6 sender) (long8 : 8 ≤ (held bytes c.bytes).length)
    (short : (held bytes c.bytes).length ≤ 2 ^ 32 - 1) :
    ∃ sl idSeq t i, types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes = ok sl ∧
      wire.be32 sl 4#usize = ok idSeq ∧ inst.corecloneCloneInst.clone c.bytes.buf = ok t ∧
      c.bytes.span.start + 8#usize = ok i ∧
      OutgoingIn bytes (echo6Reply c x sender hop idSeq t i) ∧
      (outgoing bytes (echo6Reply c x sender hop idSeq t i)).storage < 2 ^ 63 ∧
      outgoing bytes (echo6Reply c x sender hop idSeq t i) =
        echoOut6 m (control bytes c) (a16 x) := by
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws c.bytes cin.2
  have sllen : sl.val.length = (held bytes c.bytes).length := by rw [← slv, octets_length]
  obtain ⟨idSeq, hidSeq, idSeqv⟩ := ok_of_spec (be32_val sl 4#usize (by simp))
  have idSeqv' : idSeq.val = FictionetSpec.Ip.be32 (held bytes c.bytes) 4 := by
    rw [idSeqv, ← slv]
    simp [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ]
    ring
  obtain ⟨t, ht, htv⟩ := laws.clone c.bytes.buf
  have hl := held_length bytes c.bytes cin.2
  have endb := cin.2.2
  obtain ⟨i, hi, iv⟩ := ok_of_spec
    (Usize.add_spec (x := c.bytes.span.start) (y := 8#usize) (by scalar_tac))
  have iv' : i.val = c.bytes.span.start.val + 8 := by rw [iv]; rfl
  set o := echo6Reply c x sender hop idSeq t i with ho
  have dataIn : HeldIn bytes o.message.data := by
    refine ⟨by simp only [o, echo6Reply]; omega, ?_⟩
    simp only [o, echo6Reply, htv]
    omega
  have dataHeld : held bytes o.message.data = (held bytes c.bytes).drop 8 := by
    simp only [o, echo6Reply]
    rw [held_sub bytes c.bytes t htv i c.bytes.span.end (by omega) (le_refl _), iv']
    rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
    congr 1
    omega
  have optHeld : held bytes o.options = [] := by
    simp [o, echo6Reply, held, octets]
  have oin : OutgoingIn bytes o := by
    refine ⟨⟨by simp [o, echo6Reply], by simp [o, echo6Reply]⟩, dataIn,
      by simp [o, echo6Reply, QueuedKind, isV6], by simp [o, echo6Reply, RestOk, isV6], rfl, ?_⟩
    rw [dataHeld]
    simp only [List.length_drop]
    unfold maxDraft
    omega
  refine ⟨sl, idSeq, t, i, hsl, hidSeq, ht, hi, oin, ?_, ?_⟩
  · rw [outgoing_storage_view bytes o oin, optHeld, dataHeld]
    simp only [o, echo6Reply, addr, length_a16, List.length_nil, List.length_drop]
    omega
  · have r16 := be32_split (held bytes c.bytes) 4
    have cb : (control bytes c).bytes = held bytes c.bytes := rfl
    have cs : (control bytes c).source = a16 sender := by simp [control, hsrc, addr]
    simp only [outgoing, echo6Reply, addr, isV6, echo_reply_reads6, echoOut6,
      IpSpec.echoReply6]
    have dataHeld' : held bytes ({ buf := t, span := { start := i, «end» := c.bytes.span.end } } :
        types.Held B) = (held bytes c.bytes).drop 8 := dataHeld
    have optHeld' : held bytes
        ({ buf := c.bytes.buf, span := { start := 0#usize, «end» := 0#usize } } : types.Held B) =
        [] := optHeld
    rw [dataHeld', optHeld', cb, cs, hopv, idSeqv', r16]
    have id16 : (FictionetSpec.Ip.be16 (held bytes c.bytes) 4 * 65536 +
        FictionetSpec.Ip.be16 (held bytes c.bytes) 6) / 65536 =
          FictionetSpec.Ip.be16 (held bytes c.bytes) 4 := by
      have := be16_lt (held bytes c.bytes) 6
      omega
    have sq16 : (FictionetSpec.Ip.be16 (held bytes c.bytes) 4 * 65536 +
        FictionetSpec.Ip.be16 (held bytes c.bytes) 6) % 65536 =
          FictionetSpec.Ip.be16 (held bytes c.bytes) 6 := by
      have := be16_lt (held bytes c.bytes) 6
      omega
    rw [id16, sq16]
    rfl

/-- `a16 x` is unspecified exactly when `x` is zero, and loopback exactly
when it is `::1`. -/
theorem unspecified6_a16 (x : U128) : IpSpec.unspecified6 (a16 x) = decide (x = 0#u128) := by
  unfold IpSpec.unspecified6
  rw [Bool.eq_iff_iff, a16_zero, decide_eq_true_eq, u_eq]
  rfl

theorem loopback6_a16 (x : U128) :
    IpSpec.loopback6 (a16 x) = decide (x = config.LOOPBACK6) := by
  rw [Bool.eq_iff_iff]
  simp only [IpSpec.loopback6, beq_iff_eq, a16_loopback, decide_eq_true_eq]
  simp [config.LOOPBACK6, u_eq]

/-- Two queued messages of the same storage fit alike. -/
theorem queueOut_fits_iff {cfg : IpSpec.Config} {m : IpSpec.Machine}
    {o1 o2 : IpSpec.IcmpOutgoing} (h : o1.storage = o2.storage) :
    (queueOut m o1).Fits cfg ↔ (queueOut m o2).Fits cfg := by
  unfold IpSpec.Machine.Fits
  rw [storage_queueOut, storage_queueOut, h]
  simp [queueOut]

/-- RFC 4443 4.1, 4.2 (`IcmpAction.echo6`, `echo6NoDestination`): an Echo
Request is answered with an Echo Reply carrying its identifier, sequence
number and whole data, from the address it went to, or for a multicast or
anycast destination from the first own unicast address that can be a
source, to its sender, queued when it fits; from an unspecified or loopback
sender it is discarded. With fewer than two completed reassemblies on the
way. A request carried in a jumbogram (RFC 2675) is answered the same way:
its message is at most 2 ^ 32 - 1 octets (`Input6.bounded`), so the reply's
fits the engine's drafts (`maxDraft`). -/
theorem dispatch6_echo6 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec))
    (kind : byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 = 128) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  set cfg := conf s.config Q S F H with hcfg
  set p := octets (bytes packet) with hp
  let c := builtControl6 cloned at_ position src dst hop spec
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  have cb : held bytes c.bytes = FictionetSpec.Ip.slice p position.val
      (at_.limit.val - position.val) := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (held bytes c.bytes) 0 := by simpa [pv] using kv
  have ke : k = 128#u8 := UScalar.eq_of_val_eq (by rw [kval, cb, kind]; rfl)
  have nd : ¬ (133 ≤ byteAt (FictionetSpec.Ip.slice p position.val
      (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice p position.val (at_.limit.val - position.val)) 0 ≤ 137) := by
    omega
  have front := control6_valid bytes s c hin src dst rfl rfl released payload k hpayload pv hk
    kval (by rw [kval, cb]; exact nd) (by rw [view]; exact valid _)
  have toEcho : receive6.Ip.dispatch6 inst s packet at_ protocol position released =
      receive6.Ip.echo6 inst s c released := by
    have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    rw [front, ke]
    unfold receive6.Ip.icmp6
    simp
  -- The spec's control, whichever specific destination it takes.
  have c6src : ∀ sp, (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).source =
      a16 src := fun sp => by
    have h := congrArg IpSpec.Control.source view
    have e : (control bytes c).source = a16 src := by simp [c, control, builtControl6, addr]
    exact (show (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).source =
      (IpSpec.control6 p at_.limit.val position.val at_.fragmented (optAddr spec)).source
      from rfl).trans (h.symm.trans e)
  have c6dst : ∀ sp,
      (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).destination = a16 dst :=
    fun sp => by
      have h := congrArg IpSpec.Control.destination view
      have e : (control bytes c).destination = a16 dst := by simp [c, control, builtControl6, addr]
      exact (show (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).destination =
        (IpSpec.control6 p at_.limit.val position.val at_.fragmented (optAddr spec)).destination
        from rfl).trans (h.symm.trans e)
  have c6bytes : ∀ sp, (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).bytes =
      held bytes c.bytes := fun sp => cb.symm
  have k6 : ∀ sp,
      byteAt (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).bytes 0 = 128 :=
    fun sp => kind
  obtain ⟨-, -, row, inner, fr⟩ := released_small bytes inst s m m1 rel released rs small
  obtain ⟨lend, settle, -⟩ := released_small bytes inst s m m1 rel released rs small
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have dr := fun sp after => drain_echo6 (cfg := cfg) (m := m1) (after := after)
    (c := IpSpec.control6 p at_.limit.val position.val at_.fragmented sp)
    rel1.controls rel1.errors rfl (k6 sp)
  have mine : ∀ sp, IpSpec.SpecDest cfg true (IpSpec.destination6 p) sp →
      IpSpec.Dispatch6 cfg p at_.limit.val protocol.val position.val at_.fragmented at_.group m1
        { m1 with controls := [IpSpec.control6 p at_.limit.val position.val at_.fragmented sp] } :=
    fun sp h => by
      simpa [rel1.controls] using IpSpec.Dispatch6.icmp (cfg := cfg) (p := p)
        (limit := at_.limit.val) (position := position.val) (fragmented := at_.fragmented)
        (linkGroup := at_.group) m1 sp icmp nd h (valid sp)
  -- Every dispatch from `m1` with a drain is an Echo Request's.
  have every : ∀ mid after, IpSpec.Dispatch6 cfg p at_.limit.val protocol.val position.val
      at_.fragmented at_.group m1 mid → IpSpec.IcmpDrain cfg mid after →
      ∃ sp, IpSpec.IcmpDrain cfg
        { m1 with controls := [IpSpec.control6 p at_.limit.val position.val at_.fragmented sp] }
        after := by
    intro mid after step drain
    cases step with
    | ipsec _ security => omega
    | upper _ other => exact absurd icmp other.1
    | neighbor _ _ nk => exact absurd nk nd
    | neighborBad _ _ nk => exact absurd nk nd
    | icmpBad spec' _ _ _ bad => exact absurd (valid spec') bad
    | icmp spec' _ _ specific' _ => exact ⟨spec', by simpa [rel1.controls] using drain⟩
  have cfg1 : s1.config = s.config := (Freed.of_freedAt freed).config
  have bad6 : ∀ sp, (IpSpec.unspecified6
      (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).source ||
      IpSpec.loopback6 (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp).source) =
      ((src = 0#u128) || (src = config.LOOPBACK6)) := fun sp => by
    rw [c6src, unspecified6_a16, loopback6_a16]
  have csrc : c.source = .V6 src := rfl
  have cdst : c.destination = .V6 dst := rfl
  by_cases bad : ((src = 0#u128) || (src = config.LOOPBACK6)) = true
  · -- `echo6NoDestination`: the completed reassemblies are freed, nothing else.
    obtain ⟨s2, hs2, rel2, fd2⟩ := free_released_spec bytes inst s m rel released rs.1 m1
      (rs.frees bytes inst rel)
    refine ⟨true, s2, ?_, fd2.config, fd2.handles, ?_⟩
    · rw [toEcho]
      unfold receive6.Ip.echo6
      simp only [csrc, cdst, bind_ok, bad, ↓reduceIte, hs2]
    · simp only [↓reduceIte]
      exact ⟨_, m1, mine _ specific, (dr _ m1).mpr (by rw [bad6, bad]; rfl),
        by rw [← fd2.config]; exact rel2.fits, rel2⟩
  have good : ((src = 0#u128) || (src = config.LOOPBACK6)) = false := by simpa using bad
  -- The reply and its queueing, from any source `EchoSource6` allows.
  have long8 : 8 ≤ (held bytes c.bytes).length := by
    have := (valid (optAddr spec)).2.1
    rw [c6bytes] at this
    exact this
  have short' : (held bytes c.bytes).length ≤ 2 ^ 32 - 1 := by
    have bounded := inp.bounded
    have header := inp.header
    rw [cb]
    simp only [FictionetSpec.Ip.slice, List.length_take, List.length_drop]
    omega
  have hop1 : m1.hopLimit = s.hop_limit.val := by
    obtain ⟨-, l, ch, f, v, -, -, -, e, -⟩ := freed
    rw [rel1.hopLimit, e]
  have handles1 : ∀ t, HandlesStep s1 t → HandlesStep s t := by
    obtain ⟨-, l, ch, f, v, -, -, -, e, -⟩ := freed
    subst e
    exact fun t h => h
  have tail : ∀ x : U128, (∀ sp, IpSpec.EchoSource6 cfg
      (IpSpec.control6 p at_.limit.val position.val at_.fragmented sp) (a16 x)) →
      ∃ r s', (do
        let s0 ← types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes
        let id_sequence ← wire.be32 s0 4#usize
        let t ← inst.corecloneCloneInst.clone c.bytes.buf
        let i ← c.bytes.span.start + 8#usize
        let (lent, self1) ← receive6.Ip.lend inst s released
        let i1 ← receive6.Released.alone released
        let (taken, self2) ← receive.Ip.outgoing inst self1
          (echo6Reply c x src s.hop_limit id_sequence t i) i1
        let self3 ← receive6.Ip.settle inst self2 taken lent released
        ok (taken, self3)) = ok (r, s') ∧
      Dispatched6 bytes s m1 p at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
    intro x xOk
    obtain ⟨sl', idSeq, t, i, hsl', hid, ht, hi, oin, osmall, oview⟩ :=
      echo6_out bytes laws m1 s.hop_limit hop1 c hin x src rfl long8 short'
    set o := echo6Reply c x src s.hop_limit idSeq t i with ho
    obtain ⟨r, t', run, cfg', hs, out⟩ := outgoing_end_spec bytes inst s1 m1 rel1 o oin osmall
    have comm := outgoing_freed bytes inst s s1 m m1 rel rel1 row freed o
    rw [run, fromFreed_ok] at comm
    have cview : control bytes c = IpSpec.control6 p at_.limit.val position.val at_.fragmented
        (optAddr spec) := view
    rw [cview] at oview
    -- The drain to the queued reply, and every other one, fit alike.
    have queued : IpSpec.IcmpDrain cfg
        { m1 with controls := [IpSpec.control6 p at_.limit.val position.val at_.fragmented
          (optAddr spec)] } (queueOut m1 (outgoing bytes o)) := by
      rw [dr, bad6, good]
      exact ⟨a16 x, xOk _, by rw [oview]⟩
    have alike : ∀ mid after, IpSpec.Dispatch6 cfg p at_.limit.val protocol.val position.val
        at_.fragmented at_.group m1 mid → IpSpec.IcmpDrain cfg mid after →
        after.Fits cfg → (queueOut m1 (outgoing bytes o)).Fits cfg := by
      intro mid after step drain fit
      obtain ⟨sp, d⟩ := every mid after step drain
      have e := (dr sp after).mp d
      rw [bad6, good] at e
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨source, sv, rfl⟩ := e
      refine (queueOut_fits_iff ?_).mp fit
      rw [oview]
      have len : source.length = 16 := by
        unfold IpSpec.EchoSource6 at sv
        split at sv
        · exact sv.1
        · rw [sv, c6dst]; exact length_a16 dst
      simp only [echoOut6, IpSpec.echoReply6, IpSpec.IcmpOutgoing.storage, len, length_a16,
        c6src, c6bytes]
    refine ⟨r, if r then t' else s, ?_, ?_⟩
    · simp only [hsl', hid, ht, hi, bind_ok]
      rw [lend]
      rw [ho] at comm
      simp [inner, comm, settle]
    · rw [cfg1] at out
      cases r with
      | true =>
        simp only [↓reduceIte] at out ⊢
        exact ⟨cfg'.trans cfg1, handles1 t' hs, _, _, mine _ specific, queued, out.1, out.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
        refine ⟨rfl, HandlesStep.refl s, rfl, ⟨_, _, mine _ specific, queued⟩, ?_⟩
        rintro ⟨mid, after, step, drain, fit⟩
        exact out.2 (alike mid after step drain fit)
  -- The source the engine answers from.
  rw [toEcho]
  unfold receive6.Ip.echo6
  simp only [csrc, cdst, bind_ok, good, Bool.false_eq_true, ↓reduceIte, multicast6_spec,
    anycast6_spec s.config Q S F H dst]
  by_cases group : (IpSpec.multicast6 (a16 dst) || cfg.anycast6 (a16 dst)) = true
  · obtain ⟨o, ho, ov⟩ := first_source6_spec s.config
    simp only [← hcfg, group, ↓reduceIte, ho, bind_ok]
    cases o with
    | none =>
      exfalso
      obtain ⟨a, ea⟩ := IpSpec.echoSource6_exists cfg rel.valid
        (IpSpec.control6 p at_.limit.val position.val at_.fragmented none)
      simp only [IpSpec.EchoSource6, c6dst, group, ↓reduceIte] at ea
      obtain ⟨len, own, mc, an, un, lo⟩ := ea
      obtain ⟨y, ylist, rfl⟩ : ∃ y, y ∈ listed s.config.own6 ∧ a16 y = a := by
        simp only [hcfg, conf, List.any_eq_true, beq_iff_eq] at own
        obtain ⟨y, ym, ye⟩ := own
        exact ⟨y, ym, ye.symm⟩
      exact ov y ylist ((source6_iff s.config Q S F H y).mp ⟨own, mc, an, un, lo⟩).2
    | some a =>
      obtain ⟨al, au⟩ := ov
      obtain ⟨own, mc, an, un, lo⟩ := (source6_iff s.config Q S F H a).mpr ⟨al, au⟩
      exact tail a fun sp => by
        simp only [IpSpec.EchoSource6, c6dst, group, ↓reduceIte]
        exact ⟨length_a16 a, own, mc, an, un, lo⟩
  · have ng : (IpSpec.multicast6 (a16 dst) || cfg.anycast6 (a16 dst)) = false := by
      simpa using group
    simp only [← hcfg, ng, Bool.false_eq_true, ↓reduceIte]
    exact tail dst fun sp => by
      simp only [IpSpec.EchoSource6, c6dst, ng, Bool.false_eq_true, ↓reduceIte]

end Echo6

end IpRust

#print axioms IpRust.drain_echo6
#print axioms IpRust.echo_reply_reads6
#print axioms IpRust.echo6_out
#print axioms IpRust.unspecified6_a16
#print axioms IpRust.loopback6_a16
#print axioms IpRust.queueOut_fits_iff
#print axioms IpRust.dispatch6_echo6
